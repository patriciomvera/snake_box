import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s40897 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105557411561483) (lf 90117) (lf 90117)) (node (lf 10846892702916925472774) (lf 7822320301741961707564) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1712335) (lf 9150621008329054142554) (lf 1712335) (lf 1712335)) (node (lf 1859795) (lf 8560145008904202862600) (lf 1859795) (lf 1859795))) (node (node (lf 9887797105876965343236) (lf 1008926169741606923) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288719399) (lf 1026932871938015284) (lf 3288719399) (lf 3288719399)) (node (lf 12691900407449987383320) (lf 666609718516678668) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3416479) (lf 936849887495585812) (lf 3416479) (lf 3416479))) (node (node (lf 1220629) (lf 9150485864056349065240) (lf 1220629) (lf 1220629)) (node (lf 104465954029718) (lf 123157785346106) (lf 104465954029718) (lf 104465954029718)) (node (lf 12986944728738600452128) (lf 138002668584992) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457325) (lf 909828290939273254) (lf 3457325) (lf 3457325))) (node (node (lf 10335977612) (lf 981890277923356712) (lf 10335977612) (lf 10335977612)) (node (lf 116561924391044) (lf 116561923440716) (lf 116561924391044) (lf 116561924391044)) (node (lf 136904835915977) (lf 1130534361105285182) (lf 136904835915977) (lf 136904835915977)) (lf 3228003))) (node (node (node (lf 1335443) (lf 1008900880973791243) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 8412670155297269645356) (lf 57727649128457) (lf 57727649128457)) (node (lf 12396644407632502259728) (lf 15033417824) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988264583272) (lf 7010429357724455305228) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 647179) (lf 126453166194790) (lf 647179) (lf 647179)) (node (lf 12819226791) (lf 119853881704500) (lf 12819226791) (lf 12819226791)) (node (lf 120410684874907) (lf 1130488178797658132) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 828753601236353050) (lf 3162383) (lf 3162383))) (node (node (lf 1252013892092182534) (lf 9150566928849641881624) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 105015911211163) (lf 8412697187890150195264) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789603) (lf 1103509463061299236) (lf 15369789603) (lf 15369789603)) (node (lf 3506491) (lf 1044936280029069354) (lf 3506491) (lf 3506491))) (node (node (lf 10671579287) (lf 116556688949288) (lf 10671579287) (lf 10671579287)) (node (lf 1908937) (lf 1026932872340865100) (lf 1908937) (lf 1908937)) (node (lf 109412288176132714901618730) (lf 1103512766159634536) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3162479))) (node (node (node (lf 1220741) (lf 981886982677020730) (lf 1220741) (lf 1220741)) (node (lf 102815948431523) (lf 123156845821996) (lf 102815948431523) (lf 102815948431523)) (node (lf 1745107) (lf 136347898544234) (lf 1745107) (lf 1745107)) (node (lf 1007709) (lf 765688905285763084) (lf 1007709) (lf 1007709))) (node (node (lf 927837191354318986) (lf 10200875032) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 105564995961004) (lf 136347495776308) (lf 105564995961004) (lf 105564995961004)) (node (lf 15101305045) (lf 1130493676490096662) (lf 15101305045) (lf 15101305045)) (node (lf 3424537) (lf 7674593222366639472676) (lf 3424537) (lf 3424537))) (node (node (lf 18143619751945) (lf 1116976278928293912) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691405471) (lf 7822338331533634011208) (lf 106115691405471) (lf 106115691405471)) (node (lf 15906676901) (lf 138001058709546) (lf 15906676901) (lf 15906676901)) (node (lf 3260747) (lf 1044949475108126800) (lf 3260747) (lf 3260747))) (node (node (lf 2617548835) (lf 126450951569448) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385855918090) (lf 119860995244116) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324271) (lf 101164196823048) (lf 69826438324271) (lf 69826438324271)) (lf 3506553))) (node (node (node (lf 83572548509828) (lf 13422362635) (lf 83572548509828) (lf 83572548509828)) (node (lf 11068532859376786243596) (lf 102261695397940) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1098999269653364884) (lf 1103472077786349576) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826438225983) (lf 909828289194442764) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14026940553) (lf 83569997676568) (lf 14026940553) (lf 14026940553)) (node (lf 11363716796102272647188) (lf 8265060181606887161914) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12913288357382577569822) (lf 1130500273828397082) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162407) (lf 101166076330020) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 119852807651368) (lf 1269787) (lf 1269787)) (node (lf 140750441922744) (lf 1008916274808094792) (lf 140750441922744) (lf 140750441922744)) (node (lf 1071984270166999206) (lf 1130531061630828592) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3359067)) (node (node (lf 29139809902627) (lf 11543150636) (lf 29139809902627) (lf 29139809902627)) (node (lf 114912724082829) (lf 1117009263874359380) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 747672310840082440) (lf 974947) (lf 974947)) (lf 3539327)))) (node (node (node (node (lf 548871) (lf 9329000488) (lf 548871) (lf 548871)) (node (lf 11745419427) (lf 9150485875051465343020) (lf 11745419427) (lf 11745419427)) (node (lf 14966972619) (lf 136354072559706) (lf 14966972619) (lf 14966972619)) (node (lf 991349) (lf 1044909887320686600) (lf 991349) (lf 991349))) (node (node (lf 112711552868493) (lf 14630871130) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 112158642372660) (lf 4228243499) (lf 4228243499)) (node (lf 51133398212635) (lf 137998104789004) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178761) (lf 1071938082557329428) (lf 3178761) (lf 3178761))) (node (node (lf 10182981044251920580612) (lf 112160387203096) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711622809) (lf 12483117114) (lf 16711622809) (lf 16711622809)) (node (lf 1153045214564942032) (lf 138004279394336) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244337) (lf 1044936279760633894) (lf 3244337) (lf 3244337))) (node (node (lf 14765162636) (lf 1008916274136809512) (lf 14765162636) (lf 14765162636)) (node (lf 1695945) (lf 8412697194487219961932) (lf 1695945) (lf 1695945)) (node (lf 1117020816129425608) (lf 1103509465611436106) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457381))) (node (node (node (lf 1409359877) (lf 94566456066059) (lf 1409359877) (lf 1409359877)) (node (lf 10920940892388331913224) (lf 9150539918246993887276) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 123709085556937) (lf 15301689444) (lf 123709085556937) (lf 123709085556937)) (node (lf 140754200461544) (lf 8191020978444014092300) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 647215) (lf 868363) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 1026943867054456884) (lf 1450033) (lf 1450033)) (node (lf 9224362949183415074970) (lf 1130496974890811412) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293455) (lf 1044925280483049504) (lf 3293455) (lf 3293455))) (node (node (lf 10671562903) (lf 1008889886529028120) (lf 10671562903) (lf 10671562903)) (node (lf 1126002723126591642) (lf 981890280339488832) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13134604257418583777378) (lf 1130500274633703462) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3277119) (lf 101166881636400) (lf 3277119) (lf 3277119))) (node (node (lf 14966579351) (lf 14630469672) (lf 14966579351) (lf 14966579351)) (node (lf 15638012041) (lf 9150621000632472748108) (lf 15638012041) (lf 15638012041)) (node (lf 7315742765) (lf 6272523563778688778248) (lf 7315742765) (lf 7315742765)) (lf 3309935))) (node (node (node (lf 319495) (lf 1116994971498381370) (lf 319495) (lf 319495)) (node (lf 837765199746654346) (lf 125355869110316) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1728659) (lf 137999716098084) (lf 1728659) (lf 1728659)) (node (lf 2056429) (lf 8560027917512914272268) (lf 2056429) (lf 2056429))) (node (node (lf 3288473613) (lf 7527046284777389129752) (lf 3288473613) (lf 3288473613)) (node (lf 105564995944592) (lf 136347898544180) (lf 105564995944592) (lf 105564995944592)) (node (lf 1810645) (lf 138001058545686) (lf 1810645) (lf 1810645)) (node (lf 3195163) (lf 8781397866791225835556) (lf 3195163) (lf 3195163))) (node (node (lf 10330573015638421454868) (lf 918828887084204072) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12819325087) (lf 8265096218100487585864) (lf 12819325087) (lf 12819325087)) (node (lf 61029808365607) (lf 138000118513706) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211601) (lf 1044957171689521246) (lf 3211601) (lf 3211601))) (node (node (lf 6644129827) (lf 136347495776296) (lf 6644129827) (lf 6644129827)) (node (lf 113263389532298) (lf 8486511196778003169364) (lf 113263389532298) (lf 113263389532298)) (node (lf 13503584176538449985582) (lf 6272631650169745866760) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3375485))) (node (node (node (lf 109961364504713) (lf 1008918476045942860) (lf 109961364504713) (lf 109961364504713)) (node (lf 95119232770189) (lf 12885426228) (lf 95119232770189) (lf 95119232770189)) (node (lf 14899888278) (lf 1130496974085505032) (lf 14899888278) (lf 14899888278)) (node (lf 14093884496544365527102) (lf 7674755338759085572108) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1543675923) (lf 7527136356769936703512) (lf 1543675923) (lf 1543675923)) (node (lf 12416606375) (lf 112162668904506) (lf 12416606375) (lf 12416606375)) (node (lf 15101321423) (lf 1130517866014703642) (lf 15101321423) (lf 15101321423)) (node (lf 3309863) (lf 8560226089090658467876) (lf 3309863) (lf 3309863))) (node (node (lf 10404368998033136959498) (lf 136347495333928) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 6644392003) (lf 8486529204579442917448) (lf 6644392003) (lf 6644392003)) (node (lf 57731273498665) (lf 138002669437008) (lf 57731273498665) (lf 57731273498665)) (lf 3490139)) (node (node (lf 55528894341157) (lf 7527109346167288709164) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323533) (lf 1117009264277127252) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007699) (lf 6494019600652427411464) (lf 1007699) (lf 1007699)) (lf 900803497686532120)))) (node (node (node (node (lf 548883) (lf 8456044555) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 8265060173910305767468) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040845519) (lf 125359358771296) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 5534689831825006821388) (lf 2040053) (lf 2040053))) (node (node (lf 7527046280383705464964) (lf 123152416636939) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 1035944469373550644) (lf 7449600047) (lf 7449600047)) (node (lf 50033349713947) (lf 1130507969470382092) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293449) (lf 6272631657866327261206) (lf 3293449) (lf 3293449))) (node (node (lf 10268876933) (lf 8486457120597125791768) (lf 10268876933) (lf 10268876933)) (node (lf 34638576115755) (lf 12483280954) (lf 34638576115755) (lf 34638576115755)) (node (lf 140752589668560) (lf 1103478676735262756) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391797) (lf 8560226090190170095654) (lf 3391797) (lf 3391797))) (node (node (lf 4228128799) (lf 1008918473160097832) (lf 4228128799) (lf 4228128799)) (node (lf 15436726472) (lf 9150566957436944203852) (lf 15436726472) (lf 15436726472)) (node (lf 61030211084331) (lf 1130525566220091472) (lf 61030211084331) (lf 61030211084331)) (lf 3408231))) (node (node (node (lf 9463472261) (lf 125353654517812) (lf 9463472261) (lf 9463472261)) (node (lf 58827831894059) (lf 8486484153190006341676) (lf 58827831894059) (lf 58827831894059)) (node (lf 1008921229322191048) (lf 15301853284) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056315) (lf 6272568601973985820684) (lf 2056315) (lf 2056315))) (node (node (lf 1433745) (lf 16643981319) (lf 1433745) (lf 1433745)) (node (lf 35737416572945) (lf 125351439925300) (lf 35737416572945) (lf 35737416572945)) (node (lf 6241869901) (lf 1130514567077117972) (lf 6241869901) (lf 6241869901)) (node (lf 3227925) (lf 114361557975072) (lf 3227925) (lf 3227925))) (node (node (lf 1302679) (lf 125354526933016) (lf 1302679) (lf 1302679)) (node (lf 69823350956063) (lf 125357211287616) (lf 69823350956063) (lf 69823350956063)) (node (lf 13134604257418583777316) (lf 1130514568285077542) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3408193) (lf 1044931877553242160) (lf 3408193) (lf 3408193))) (node (node (lf 35736342700049) (lf 123152416636968) (lf 35736342700049) (lf 35736342700049)) (node (lf 128107132035209) (lf 112158642618444) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676941) (lf 666607513789169672) (lf 15906676941) (lf 15906676941)) (lf 3424627))) (node (node (node (lf 40134926082057) (lf 1008911876090232839) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055131685) (lf 9150620983040286703660) (lf 26941055131685) (lf 26941055131685)) (node (lf 51133264076821) (lf 134705744666728) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105565) (lf 7010528436916257636364) (lf 2105565) (lf 2105565))) (node (node (lf 5435957257) (lf 8486276976612030644248) (lf 5435957257) (lf 5435957257)) (node (lf 1532083) (lf 105565599039546) (lf 1532083) (lf 1532083)) (node (lf 69825498701915) (lf 137998776336406) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178785) (lf 8560054952304818077732) (lf 3178785) (lf 3178785))) (node (node (lf 101715094462601) (lf 1026915279751708712) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028272) (lf 954873080621727816) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638257891) (lf 1130534359763107882) (lf 15638257891) (lf 15638257891)) (node (lf 3375445) (lf 1044946171204403274) (lf 3375445) (lf 3375445))) (node (node (lf 15235063971) (lf 837764092583641132) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 1008922873220038740) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 738665111585325064) (lf 131407076245678) (lf 131407076245678)) (lf 3473789))) (node (node (node (lf 352267) (lf 1117004867103031372) (lf 352267) (lf 352267)) (node (lf 130303739076749) (lf 1008916274136809524) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426865737) (lf 1130507969201946632) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303889002688) (lf 1044912086343942156) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10134659219) (lf 105563317338136) (lf 10134659219) (lf 10134659219)) (node (lf 12416508055) (lf 116560715481146) (lf 12416508055) (lf 12416508055)) (node (lf 1008928926708908190) (lf 1130534358689366042) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522857) (lf 8781695104366632828964) (lf 3522857) (lf 3522857))) (node (node (lf 12550660251) (lf 981886979388424232) (lf 12550660251) (lf 12550660251)) (node (lf 15369674953) (lf 13422641224) (lf 15369674953) (lf 15369674953)) (node (lf 66527500738633) (lf 138004280049768) (lf 66527500738633) (lf 66527500738633)) (lf 3318163)) (node (node (lf 94569074278532) (lf 837764095804915756) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695823) (lf 123159932829786) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 792708307113869320) (lf 679987) (lf 679987)) (lf 1008889888743620632)))) (node (node (node (node (lf 1204357) (lf 864785690750451723) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 9150503889449974857772) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750395921) (lf 15033253984) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147495) (lf 6124985642184786214924) (lf 8121147495) (lf 8121147495))) (node (node (lf 385041) (lf 15301640199) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 116556688949300) (lf 16040468655) (lf 16040468655)) (node (lf 104576584816600607743361050) (lf 1130525561656688652) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 936849887629803542) (lf 3244301) (lf 3244301))) (node (node (lf 954846693886673028) (lf 954846692342661144) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957909034) (lf 8412634137495366893632) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181475939) (lf 1130507971080994852) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 828759099868315690) (lf 3522869) (lf 3522869))) (node (node (lf 6375596059) (lf 981901273039798312) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874249) (lf 1008918473831350348) (lf 57729796874249) (lf 57729796874249)) (node (lf 109412288176133265261609034) (lf 134705744511064) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3391851))) (node (node (node (lf 10000375941) (lf 8456142859) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 981879285223211052) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1008921229322158224) (lf 15436071014) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007675) (lf 7010456379322219577356) (lf 1007675) (lf 1007675))) (node (node (lf 1695883) (lf 774702701744554008) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681310224) (lf 15435874356) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15101305051) (lf 1130531059751780372) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 127550328864800) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346069) (lf 1116976278525526040) (lf 48929945346069) (lf 48929945346069)) (node (lf 11732696719620923834398) (lf 1116998268758081600) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15369789605) (lf 1103509463195516966) (lf 15369789605) (lf 15369789605)) (node (lf 3522881) (lf 936859785516154954) (lf 3522881) (lf 3522881))) (node (node (lf 10625756950164884619280) (lf 125351439925288) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 58829979639883) (lf 8265123246295321624660) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 675614713043927048) (lf 1957999) (lf 1957999)) (lf 3408249))) (node (node (node (lf 79791760605869320014209030) (lf 105561572507659) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926403964965) (lf 94566456573996) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308438262509879316) (lf 1130485978969063432) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153058959936815324) (lf 8560054939110678544396) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 9731940489) (lf 900803493190074392) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 8265042167208377647162) (lf 12550824083) (lf 12550824083)) (node (lf 69825364451359) (lf 137999044313114) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293473) (lf 792723700276658212) (lf 3293473) (lf 3293473))) (node (node (lf 101165338640532) (lf 1116987273641295912) (lf 101165338640532) (lf 101165338640532)) (node (lf 141300197744817) (lf 9150566955237920948296) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040911075) (lf 1130517867491098672) (lf 16040911075) (lf 16040911075)) (node (lf 3490133) (lf 1071984262045827160) (lf 3490133) (lf 3490133))) (node (node (lf 12013887651) (lf 954857684640104492) (lf 12013887651) (lf 12013887651)) (node (lf 12249124504285802504266) (lf 1035944469642133588) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 974965) (lf 6494001586253917896712) (lf 974965) (lf 974965)) (lf 3383707))) (node (node (node (lf 1400971) (lf 14227767303) (lf 1400971) (lf 1400971)) (node (lf 1062944631225090188) (lf 109959619084340) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287234073) (lf 1130525561388253192) (lf 53332287234073) (lf 53332287234073)) (node (lf 3285391) (lf 81369766297620) (lf 3285391) (lf 3285391))) (node (node (lf 10403111059) (lf 8265042148516679974936) (lf 10403111059) (lf 10403111059)) (node (lf 12819161239) (lf 119859250413626) (lf 12819161239) (lf 12819161239)) (node (lf 53332689952801) (lf 138000520839200) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260715) (lf 792724799788285990) (lf 3260715) (lf 3260715))) (node (node (lf 14698373275) (lf 102261695397928) (lf 14698373275) (lf 14698373275)) (node (lf 14295867525) (lf 8043735291414593568844) (lf 14295867525) (lf 14295867525)) (node (lf 13282128667113555558440) (lf 138001460691006) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440993)) (node (node (lf 1026915284114751620) (lf 864785693569187884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 1026940568922259546) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 101164197281800) (lf 2007219) (lf 2007219)) (lf 94560953106439))))) (node (node (node (node (node (lf 155653) (lf 123151745089543) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 8043681230626878980140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966989007) (lf 14630600794) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 936823495189987336) (lf 1859763) (lf 1859763))) (node (node (lf 81000834017446539126980612) (lf 1008926172627337306) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 112157300195380) (lf 4228259887) (lf 4228259887)) (node (lf 1794139) (lf 1103463281961631756) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 909808494495481876) (lf 3449251) (lf 3449251))) (node (node (lf 46732801155093) (lf 900803496814116888) (lf 46732801155093) (lf 46732801155093)) (node (lf 104465551376534) (lf 1026922976736215098) (lf 104465551376534) (lf 104465551376534)) (node (lf 12986944727638820388896) (lf 16845045792) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522861) (lf 936849888703545382) (lf 3522861) (lf 3522861))) (node (node (lf 14765211796) (lf 1026926274868150312) (lf 14765211796) (lf 14765211796)) (node (lf 125358017413252) (lf 9150539935839179931724) (lf 125358017413252) (lf 125358017413252)) (node (lf 136904835899593) (lf 1130517869235929162) (lf 136904835899593) (lf 136904835899593)) (lf 3375461))) (node (node (node (lf 89070240874628) (lf 1026915282369413164) (lf 89070240874628) (lf 89070240874628)) (node (lf 10920940892388331929636) (lf 8486457131592242069548) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 114912858317001) (lf 1117015861346893920) (lf 114912858317001) (lf 114912858317001)) (node (lf 1693419988264583256) (lf 7453151215494289850380) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 253959) (lf 15435874315) (lf 253959) (lf 253959)) (node (lf 16040452263) (lf 14630469684) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956933029675210) (lf 137998641659924) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211535) (lf 936849887898239002) (lf 3211535) (lf 3211535))) (node (node (lf 1252017190694215686) (lf 981868290106933272) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 1126004372998078634) (lf 981890278997311552) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15504007331) (lf 1130534359360454692) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 8191264189316566958122) (lf 3522875) (lf 3522875))) (node (node (lf 12819095707) (lf 1008926169741606952) (lf 12819095707) (lf 12819095707)) (node (lf 1646729) (lf 125358016593996) (lf 1646729) (lf 1646729)) (node (lf 1941613) (lf 1130534363923857512) (lf 1941613) (lf 1941613)) (lf 3244399))) (node (node (node (lf 1351813) (lf 1026922978950807610) (lf 1351813) (lf 1351813)) (node (lf 102816082649251) (lf 9150593961442522431532) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698586323) (lf 16644030584) (lf 14698586323) (lf 14698586323)) (node (lf 893021) (lf 909804095509102604) (lf 893021) (lf 893021))) (node (node (lf 1187857) (lf 83571339755544) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 8456585268) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101305037) (lf 1130494776001740822) (lf 15101305037) (lf 15101305037)) (node (lf 3490073) (lf 747687704002871332) (lf 3490073) (lf 3490073))) (node (node (lf 48930482233365) (lf 94561490010152) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953575599) (lf 112163608428616) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041039229092) (lf 1130507971483648042) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457357) (lf 1071971072872398928) (lf 3457357) (lf 3457357))) (node (node (lf 2885984291) (lf 15435874344) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 9150566961834990714964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438291535) (lf 74772696530952) (lf 69826438291535) (lf 69826438291535)) (lf 3539321))) (node (node (node (lf 900803498022609028) (lf 13422911560) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 97318390292645) (lf 12482723892) (lf 97318390292645) (lf 97318390292645)) (node (lf 1827027) (lf 1130493675550572552) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902529118) (lf 936849886958714892) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14027202705) (lf 10200973336) (lf 14027202705) (lf 14027202705)) (node (lf 11363716796102272647188) (lf 8412634134196832010298) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101321435) (lf 138001058578458) (lf 15101321435) (lf 15101321435)) (node (lf 3211559) (lf 1044936279626416164) (lf 3211559) (lf 3211559))) (node (node (lf 50031738740763) (lf 123151745187880) (lf 50031738740763) (lf 50031738740763)) (node (lf 140750441922736) (lf 123158724870216) (lf 140750441922736) (lf 140750441922736)) (node (lf 1908841) (lf 1130534360165761072) (lf 1908841) (lf 1908841)) (lf 3391835)) (node (node (lf 29140078370853) (lf 1116987273641361452) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980237) (lf 116556689129556) (lf 13758980237) (lf 13758980237)) (node (lf 974931) (lf 8191102041038283653128) (lf 974931) (lf 974931)) (lf 83565568262155)))) (node (node (node (node (lf 155659) (lf 327687) (lf 155659) (lf 155659)) (node (lf 15503515811) (lf 900814491930394668) (lf 15503515811) (lf 15503515811)) (node (lf 16040714443) (lf 14630764634) (lf 16040714443) (lf 16040714443)) (node (lf 958565) (lf 1071931485487562760) (lf 958565) (lf 958565))) (node (node (lf 11610988677) (lf 1117012563684425818) (lf 11610988677) (lf 11610988677)) (node (lf 7449468971) (lf 981901273039798324) (lf 7449468971) (lf 7449468971)) (node (lf 52232909905995) (lf 1130494775330652172) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211529) (lf 909809593067241494) (lf 3211529) (lf 3211529))) (node (node (lf 10268876947) (lf 918817895323631640) (lf 10268876947) (lf 10268876947)) (node (lf 136902151184537) (lf 1116994970223198266) (lf 136902151184537) (lf 136902151184537)) (node (lf 123709958095056) (lf 138004682096672) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260721) (lf 1071957877524906022) (lf 3260721) (lf 3260721))) (node (node (lf 1302559) (lf 13422362664) (lf 1302559) (lf 1302559)) (node (lf 15503843529) (lf 8486484170782192386124) (lf 15503843529) (lf 15503843529)) (node (lf 136355080093896) (lf 1130531063375659082) (lf 136355080093896) (lf 136355080093896)) (lf 3506533))) (node (node (node (lf 2483101701) (lf 102263909990452) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 954857687458938924) (lf 1400875) (lf 1400875)) (node (lf 114912724066449) (lf 1117018059967381604) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153058410180968632) (lf 8559955859918876213260) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 81605370723245044590002182) (lf 1138794) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622121) (lf 15033172020) (lf 35737416622121) (lf 35737416622121)) (node (lf 1810525) (lf 1130500273425743892) (lf 1810525) (lf 1810525)) (node (lf 3326223) (lf 101166210138144) (lf 3326223) (lf 3326223))) (node (node (lf 1253527) (lf 123155503644696) (lf 1253527) (lf 1253527)) (node (lf 1564735) (lf 1008911876761583680) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 134702523793446) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309887) (lf 1044936280431722544) (lf 3309887) (lf 3309887))) (node (node (lf 14966841503) (lf 119855223881768) (lf 14966841503) (lf 14966841503)) (node (lf 15638077641) (lf 1035940072937799756) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 6493884492663606050824) (lf 7315693645) (lf 7315693645)) (lf 3342703))) (node (node (node (lf 1122313) (lf 102263037575179) (lf 1122313) (lf 1122313)) (node (lf 837764100167843978) (lf 9150611975841031946284) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698569875) (lf 138000521404464) (lf 14698569875) (lf 14698569875)) (node (lf 2056413) (lf 828753600296828940) (lf 2056413) (lf 2056413))) (node (node (lf 5435957261) (lf 7822194189957278826520) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 8043645209526441345082) (lf 1466419) (lf 1466419)) (node (lf 1810637) (lf 1130507970141470742) (lf 1810637) (lf 1810637)) (node (lf 3244315) (lf 828755800930730020) (lf 3244315) (lf 3244315))) (node (node (lf 10330573015638421438472) (lf 954857684640038952) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 864796144299262110) (lf 954873079279550536) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 65428391780391) (lf 1130525563669954602) (lf 65428391780391) (lf 65428391780391)) (node (lf 3244369) (lf 1071984267011932264) (lf 3244369) (lf 3244369))) (node (node (lf 11208532131) (lf 8456585256) (lf 11208532131) (lf 11208532131)) (node (lf 981897982156300426) (lf 1008922871877861460) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13503584176538181550126) (lf 6493992579054663139336) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3391869))) (node (node (node (lf 1138699) (lf 112159515033676) (lf 1138699) (lf 1138699)) (node (lf 130303739125901) (lf 918844280247222324) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287332425) (lf 1103478674856214536) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018081) (lf 909804096448970764) (lf 17249018081) (lf 17249018081))) (node (node (lf 1812111379) (lf 8043645190834743672856) (lf 1812111379) (lf 1812111379)) (node (lf 12416606359) (lf 8265096210403906191418) (lf 12416606359) (lf 12416606359)) (node (lf 15101321375) (lf 137999044771866) (lf 15101321375) (lf 15101321375)) (node (lf 3326247) (lf 1044925280483475492) (lf 3326247) (lf 3326247))) (node (node (lf 10404369013426501148682) (lf 8456142888) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 14295867593) (lf 125357748158536) (lf 14295867593) (lf 14295867593)) (node (lf 66527500755017) (lf 16845832280) (lf 66527500755017) (lf 66527500755017)) (lf 3539291)) (node (node (lf 88255274378863047984037892) (lf 7822257251347178405932) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14832738445) (lf 8412724223781565628506) (lf 14832738445) (lf 14832738445)) (node (lf 1007667) (lf 828759097586614280) (lf 1007667) (lf 1007667)) (lf 918817891967762443)))) (node (node (node (node (lf 548899) (lf 94561490010123) (lf 548899) (lf 548899)) (node (lf 57727112241189) (lf 8412634126500250615852) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 126458870415456) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 5682263784414951669772) (lf 2007269) (lf 2007269))) (node (node (lf 139275) (lf 15033171979) (lf 139275) (lf 139275)) (node (lf 11879702699) (lf 116555346772020) (lf 11879702699) (lf 11879702699)) (node (lf 104576584825608357357961290) (lf 909804098395127820) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326217) (lf 6493992586751244533782) (lf 3326217) (lf 3326217))) (node (node (lf 14295441557) (lf 954846691000483864) (lf 14295441557) (lf 14295441557)) (node (lf 34638576115739) (lf 109964048269376) (lf 34638576115739) (lf 34638576115739)) (node (lf 140752589652176) (lf 792723702625468452) (lf 140752589652176) (lf 140752589652176)) (node (lf 3424565) (lf 1044926379995103270) (lf 3424565) (lf 3424565))) (node (node (lf 6375612447) (lf 1026932871938015272) (lf 6375612447) (lf 6375612447)) (node (lf 1646665) (lf 981896877409255500) (lf 1646665) (lf 1646665)) (node (lf 59930564976683) (lf 1103509466014089296) (lf 59930564976683) (lf 59930564976683)) (lf 3457383))) (node (node (node (lf 10000343173) (lf 425995) (lf 10000343173) (lf 10000343173)) (node (lf 58827831861283) (lf 981879283881033772) (lf 58827831861283) (lf 58827831861283)) (node (lf 8265082710607389065360) (lf 15435907174) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1040507) (lf 6493929530858903093260) (lf 1040507) (lf 1040507))) (node (node (lf 1695889) (lf 16643981323) (lf 1695889) (lf 1695889)) (node (lf 91880723694654925561987088) (lf 15301640244) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6510321749) (lf 137998642118676) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 104459510726688) (lf 3162391) (lf 3162391))) (node (node (lf 1253401) (lf 1026904286380720152) (lf 1253401) (lf 1253401)) (node (lf 69823216705583) (lf 1026926276613275712) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638241507) (lf 1130517866820010022) (lf 15638241507) (lf 15638241507)) (node (lf 3440961) (lf 1071953475720118320) (lf 3440961) (lf 3440961))) (node (node (lf 53328528744465) (lf 15033172008) (lf 53328528744465) (lf 53328528744465)) (node (lf 1663051) (lf 136353133035596) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 6493920521460625080328) (lf 15906676909) (lf 15906676909)) (lf 3539315))) (node (node (node (lf 79790579942186610048679940) (lf 1026926277485690944) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055131661) (lf 1035922480751755308) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308438262711230546) (lf 138004682154094) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2007277) (lf 7453250294686092181516) (lf 2007277) (lf 2007277))) (node (node (lf 3288604689) (lf 774702705905336344) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 864793391492759610) (lf 1466531) (lf 1466531)) (node (lf 69825498701903) (lf 1130525562327777302) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211553) (lf 828759099465662500) (lf 3211553) (lf 3211553))) (node (node (lf 101715094446217) (lf 1035922479140667432) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926223028256) (lf 8265123239698251857992) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040927463) (lf 138001058758704) (lf 16040927463) (lf 16040927463)) (node (lf 3391829) (lf 1044949469739286608) (lf 3391829) (lf 3391829))) (node (node (lf 11476983971) (lf 864785690750517292) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140427) (lf 1026937270387376212) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040706222) (lf 8191093033839028895752) (lf 16040706222) (lf 16040706222)) (lf 3506557))) (node (node (node (lf 614411) (lf 112158642372619) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 109958276907060) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972287513) (lf 1130514566271811592) (lf 48933972287513) (lf 48933972287513)) (node (lf 3187075) (lf 675621310113693716) (lf 3187075) (lf 3187075))) (node (node (lf 10403094675) (lf 864774699795087384) (lf 10403094675) (lf 10403094675)) (node (lf 12819259559) (lf 954865384040333370) (lf 12819259559) (lf 12819259559)) (node (lf 1843297) (lf 137999715434528) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 828755801064947750) (lf 3162411) (lf 3162411))) (node (node (lf 14698143899) (lf 1008908577555300392) (lf 14698143899) (lf 14698143899)) (node (lf 14295834757) (lf 109959619362888) (lf 14295834757) (lf 14295834757)) (node (lf 66527500738601) (lf 138004682702958) (lf 66527500738601) (lf 66527500738601)) (lf 3342687)) (node (node (lf 125355869642914) (lf 102266124582956) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465227) (lf 9150593986731289870426) (lf 5436465227) (lf 5436465227)) (node (lf 111830139851395718072385586) (lf 8560081958509419560968) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 83569997447179)))) (node (node (node (node (lf 1335429) (lf 954857684640038923) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 918828890439909420) (lf 26940786647049) (lf 26940786647049)) (node (lf 101553310987325458780586000) (lf 1117015860944126048) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 6272559594774731063308) (lf 8523800679) (lf 8523800679))) (node (node (lf 647185) (lf 15301640203) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 1008926169741606964) (lf 11745452199) (lf 11745452199)) (node (lf 121510733373595) (lf 1103509461450686476) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260685) (lf 1044936278686892054) (lf 3260685) (lf 3260685))) (node (node (lf 1237015) (lf 8412697165899917639704) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 112163071557696) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181492323) (lf 1130514568150859812) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 7010555475006696325162) (lf 3359035) (lf 3359035))) (node (node (lf 4228112407) (lf 1008922871206674472) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745161) (lf 123158993305676) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288176133265261609002) (lf 138004279394392) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3441003))) (node (node (node (lf 11074117765) (lf 9329164340) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 8412724198492798189612) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1008921229187940496) (lf 1117019159881777254) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056411) (lf 7453178237092054122508) (lf 2056411) (lf 2056411))) (node (node (lf 1433759) (lf 83566373699608) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 1117019159478976564) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832853205) (lf 1130534358286712852) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 1044957166320730144) (lf 3293463) (lf 3293463))) (node (node (lf 18143619768329) (lf 83571340296216) (lf 18143619768329) (lf 18143619768329)) (node (lf 11732696719070832476190) (lf 105561572851776) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15906709733) (lf 1130531060959739942) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 1044946176573243466) (lf 3547567) (lf 3547567))) (node (node (lf 10625756967207516225552) (lf 15301640232) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 58829979607107) (lf 8412697198885266473044) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324327) (lf 675614716802023432) (lf 69826438324327) (lf 69826438324327)) (lf 3424633))) (node (node (node (lf 110510650499205) (lf 1008916274136809479) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055082509) (lf 136350985551916) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308438262711230484) (lf 1130488177992351752) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 69826975227999) (lf 7010555458514021908492) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 11879456909) (lf 918817891967991832) (lf 11879456909) (lf 11879456909)) (node (lf 29140480991253) (lf 109963645616186) (lf 29140480991253) (lf 29140480991253)) (node (lf 12913153249393756454942) (lf 1130493676758532122) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326241) (lf 8560081973902582349860) (lf 3326241) (lf 3326241))) (node (node (lf 828746454143238280) (lf 94566456066088) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197695665) (lf 981894678385999944) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526567) (lf 138000521166896) (lf 131407143526567) (lf 131407143526567)) (lf 3539285)) (node (node (lf 15235113123) (lf 981879282806980652) (lf 15235113123) (lf 15235113123)) (node (lf 12249124504285601153036) (lf 126458065109076) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 958563) (lf 828753600028393480) (lf 958563) (lf 958563)) (lf 3408255))) (node (node (node (lf 1663115) (lf 14227767307) (lf 1663115) (lf 1663115)) (node (lf 1062946280693858444) (lf 954875276826345524) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526963769369) (lf 1103509461182251016) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293443) (lf 6493992585651732906004) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 8412616101106624823320) (lf 12013756563) (lf 12013756563)) (node (lf 104465954128038) (lf 981886981804605498) (lf 104465954128038) (lf 104465954128038)) (node (lf 53332287299617) (lf 16845832224) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309867) (lf 8560081975002093977638) (lf 3309867) (lf 3309867))) (node (node (lf 8043618172539877081226) (lf 12482723880) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15369609349) (lf 8265096220299510841420) (lf 15369609349) (lf 15369609349)) (node (lf 13282196222757367775272) (lf 1130525565012131902) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3490145)) (node (node (lf 125355869642884) (lf 105564659515436) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731147) (lf 125358956118106) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 1044936277747367944) (lf 2056419) (lf 2056419)) (lf 94560953106443))))) (node (node (node (node (node (lf 286725) (lf 125353654517800) (lf 286725) (lf 286725)) (node (lf 10847144907794660253702) (lf 8265042159511796252716) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 16040730831) (lf 1117012562409242714) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 8560226073697495678984) (lf 1728691) (lf 1728691))) (node (node (lf 11611021453) (lf 119856096428122) (lf 11611021453) (lf 11611021453)) (node (lf 7449485359) (lf 13690830900) (lf 7449485359) (lf 7449485359)) (node (lf 52233044189259) (lf 1130484879725854732) (lf 52233044189259) (lf 52233044189259)) (node (lf 3514795) (lf 936830092259754004) (lf 3514795) (lf 3514795))) (node (node (lf 46732801122309) (lf 8412634115505134338072) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953526425) (lf 125356808634426) (lf 12953526425) (lf 12953526425)) (node (lf 123710025212113) (lf 138003608223776) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178801) (lf 101166210547750) (lf 3178801) (lf 3178801))) (node (node (lf 14765211788) (lf 12885426216) (lf 14765211788) (lf 14765211788)) (node (lf 125358554284164) (lf 954875279644983372) (lf 125358554284164) (lf 125358554284164)) (node (lf 136355080093924) (lf 138002265997386) (lf 136355080093924) (lf 136355080093924)) (lf 3391845))) (node (node (node (lf 1089541) (lf 11543085067) (lf 1089541) (lf 1089541)) (node (lf 10920940888539839889416) (lf 954857686116761644) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 123709085573325) (lf 126459138850916) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988130267224) (lf 7674512144379207122956) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 385055) (lf 15436177510) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 1117012562409111604) (lf 16040583343) (lf 16040583343)) (node (lf 9224371956933029675162) (lf 1130493676355878932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244303) (lf 1044936278955327514) (lf 3244303) (lf 3244303))) (node (node (lf 1252017190627065862) (lf 8412724187497681911832) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1126004372998078618) (lf 119859653066816) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 126459139874978) (lf 1130496976098770982) (lf 126459139874978) (lf 126459139874978)) (node (lf 3162431) (lf 1044928579018358826) (lf 3162431) (lf 3162431))) (node (node (lf 14966579355) (lf 1026940568519524392) (lf 14966579355) (lf 14966579355)) (node (lf 15638077641) (lf 1026932873683042380) (lf 15638077641) (lf 15638077641)) (node (lf 7315742821) (lf 5460866824533992112136) (lf 7315742821) (lf 7315742821)) (lf 3260783))) (node (node (node (lf 73735) (lf 102263910383674) (lf 73735) (lf 73735)) (node (lf 6862972516324592599178) (lf 1008900882987483180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295916691) (lf 137997837049864) (lf 14295916691) (lf 14295916691)) (node (lf 1711434936395595868) (lf 7010501415318493364236) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1140957193) (lf 774702702281457688) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 16643981364) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1843421) (lf 1130496975025029142) (lf 1843421) (lf 1843421)) (node (lf 3522841) (lf 8191102056431446442020) (lf 3522841) (lf 3522841))) (node (node (lf 48929945329673) (lf 837764092583575592) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575583) (lf 918844283602698312) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 1130514568553513002) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 127555697705048) (lf 3490125) (lf 3490125))) (node (node (lf 2886000675) (lf 126452293746728) (lf 2886000675) (lf 2886000675)) (node (lf 120410416455883) (lf 981901275455766612) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503584176538450182190) (lf 1044909887320227848) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3187075))) (node (node (node (lf 109960827576452) (lf 981896878281670732) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390292621) (lf 1026926274868150324) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728663) (lf 1103473177297993736) (lf 1728663) (lf 1728663)) (node (lf 14093884496544902529086) (lf 1044936278015803404) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 936845489248239752) (lf 837753100688637976) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1387172460461588500) (lf 8486421110491804434490) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123710025195727) (lf 1130507970409906202) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227943) (lf 909817290588504100) (lf 3227943) (lf 3227943))) (node (node (lf 50031738707987) (lf 125351036878888) (lf 50031738707987) (lf 50031738707987)) (node (lf 140750441873584) (lf 9150593976835685220424) (lf 140750441873584) (lf 140750441873584)) (node (lf 66527500755045) (lf 138001461477438) (lf 66527500755045) (lf 66527500755045)) (lf 3440987)) (node (node (lf 55528357437477) (lf 94566456131628) (lf 55528357437477) (lf 55528357437477)) (node (lf 15906513101) (lf 136353669906516) (lf 15906513101) (lf 15906513101)) (node (lf 974899) (lf 8560036922513145774088) (lf 974899) (lf 974899)) (lf 774702701744422923)))) (node (node (node (node (lf 286731) (lf 327691) (lf 286731) (lf 286731)) (node (lf 126455515504802) (lf 7822338316140471222316) (lf 126455515504802) (lf 126455515504802)) (node (lf 1827023) (lf 1117012562812010586) (lf 1827023) (lf 1827023)) (node (lf 958549) (lf 8560289124092278980616) (lf 958549) (lf 958549))) (node (node (lf 13758472325) (lf 119855223881739) (lf 13758472325) (lf 13758472325)) (node (lf 4228243495) (lf 1008922871206674484) (lf 4228243495) (lf 4228243495)) (node (lf 52232909905947) (lf 1130496974353940492) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227913) (lf 936831191234117654) (lf 3227913) (lf 3227913))) (node (node (lf 117108257235091) (lf 8265096191712208519192) (lf 117108257235091) (lf 117108257235091)) (node (lf 136352328261784) (lf 102263037968442) (lf 136352328261784) (lf 136352328261784)) (node (lf 140752589668572) (lf 1130494776941264932) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309873) (lf 8560145025396877279270) (lf 3309873) (lf 3309873))) (node (node (lf 2214846491) (lf 1117002666804314152) (lf 2214846491) (lf 2214846491)) (node (lf 1892553) (lf 981896876067078220) (lf 1892553) (lf 1892553)) (node (lf 136355080077512) (lf 1071967769841221706) (lf 136355080077512) (lf 136355080077512)) (lf 3539301))) (node (node (node (lf 1409392645) (lf 105557411659787) (lf 1409392645) (lf 1409392645)) (node (lf 58827026571307) (lf 8265123224305089069100) (lf 58827026571307) (lf 58827026571307)) (node (lf 123709085556881) (lf 125352782151780) (lf 123709085556881) (lf 123709085556881)) (node (lf 140754200461496) (lf 8781316788803793485836) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1187979) (lf 136348770959466) (lf 1187979) (lf 1187979)) (node (lf 35737416605737) (lf 1117015860944044084) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510321755) (lf 138001058529300) (lf 6510321755) (lf 6510321755)) (node (lf 3178773) (lf 1044926379994693664) (lf 3178773) (lf 3178773))) (node (node (lf 10671546515) (lf 9150593950447406153752) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956091) (lf 123158187999296) (lf 69823350956091) (lf 69823350956091)) (node (lf 13134604255219359170596) (lf 138001058676774) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3350935) (lf 1071957878195994672) (lf 3350935) (lf 3350935))) (node (node (lf 999903581552459926) (lf 1026943867054456872) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14027399305) (lf 13691076684) (lf 14027399305) (lf 14027399305)) (node (lf 7315693613) (lf 7453115184498247565320) (lf 7315693613) (lf 7315693613)) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 102263910547514) (lf 22541666230281) (lf 22541666230281)) (node (lf 837765199679471754) (lf 1026915281496997932) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1744981) (lf 138001460928574) (lf 1744981) (lf 1744981)) (node (lf 2105589) (lf 7453232280287582666764) (lf 2105589) (lf 2105589))) (node (node (lf 2214731785) (lf 8043555118842196099096) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 8265006138411358617658) (lf 3959857203) (lf 3959857203)) (node (lf 1826911) (lf 1130514567211335702) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 7010528450110397169700) (lf 3277083) (lf 3277083))) (node (node (lf 84122774184073) (lf 981879282806915112) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 116561655005256) (lf 1581121) (lf 1581121)) (node (lf 13208400242012188368994) (lf 1103509463463952426) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3293521) (lf 936853182003937342) (lf 3293521) (lf 3293521))) (node (node (lf 11476967587) (lf 16643981352) (lf 11476967587) (lf 11476967587)) (node (lf 119860459298954) (lf 123159530176596) (lf 119860459298954) (lf 119860459298954)) (node (lf 16040902862) (lf 828752500516749320) (lf 16040902862) (lf 16040902862)) (lf 3416479))) (node (node (node (lf 106507) (lf 13690830855) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 954873077803057204) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769429) (lf 1130500272620437512) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018049) (lf 8191264172823892541452) (lf 17249018049) (lf 17249018049))) (node (node (lf 1812127763) (lf 8412580072309605793816) (lf 1812127763) (lf 1812127763)) (node (lf 12819308711) (lf 8412670162993851039802) (lf 12819308711) (lf 12819308711)) (node (lf 14967070927) (lf 1130525562596212762) (lf 14967070927) (lf 14967070927)) (node (lf 3408169) (lf 1071946878650351652) (lf 3408169) (lf 3408169))) (node (node (lf 85232590957989897410068490) (lf 918836583665713192) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15369609417) (lf 9150611991234194735176) (lf 15369609417) (lf 15369609417)) (node (lf 66527500754985) (lf 138003608961118) (lf 66527500754985) (lf 66527500754985)) (lf 3162463)) (node (node (lf 125905692565667) (lf 8043618180232095678508) (lf 125905692565667) (lf 125905692565667)) (node (lf 15906480269) (lf 8486511200076538052698) (lf 15906480269) (lf 15906480269)) (node (lf 811091) (lf 7010555456314998652936) (lf 811091) (lf 811091)) (lf 954846689523597323)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328546860) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 918828889097732140) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750395977) (lf 9150621011627589025888) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007253) (lf 666609712812425228) (lf 2007253) (lf 2007253))) (node (node (lf 139271) (lf 123153758814219) (lf 139271) (lf 139271)) (node (lf 11879702695) (lf 14227767348) (lf 11879702695) (lf 11879702695)) (node (lf 104576584825608357357961242) (lf 1130514566540247052) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 828753600967917590) (lf 3178765) (lf 3178765))) (node (node (lf 117108257235077) (lf 116558433779736) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576050203) (lf 8043699256020504772672) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 1130500274499485732) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 8560289140584953397286) (lf 3473717) (lf 3473717))) (node (node (lf 2080595991) (lf 112157300195368) (lf 2080595991) (lf 2080595991)) (node (lf 57730333810761) (lf 8412724216084984234060) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076604459) (lf 1130534362313244752) (lf 61030076604459) (lf 61030076604459)) (lf 3342697))) (node (node (node (lf 11074084997) (lf 1138740) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 119858310889516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 941365585509941392) (lf 126452293779558) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007723) (lf 7453160222693544607756) (lf 1007723) (lf 1007723))) (node (node (lf 1302667) (lf 16644137080) (lf 1302667) (lf 1302667)) (node (lf 11215841098488869093392) (lf 1117018059967332404) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510321741) (lf 1130525562193559572) (lf 6510321741) (lf 6510321741)) (node (lf 3211543) (lf 114355115524128) (lf 3211543) (lf 3211543))) (node (node (lf 18143619768341) (lf 126454038577176) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732417495893935505438) (lf 126456722931776) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 128108474425509) (lf 137999850078246) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473729) (lf 8781695110963702595632) (lf 3473729) (lf 3473729))) (node (node (lf 53330676293657) (lf 123153758814248) (lf 53330676293657) (lf 53330676293657)) (node (lf 50032947060803) (lf 13691240524) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906480301) (lf 666607517547266056) (lf 15906480301) (lf 15906480301)) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 105560230330375) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926672416811) (lf 11543593004) (lf 59926672416811) (lf 59926672416811)) (node (lf 102762974726248130400632852) (lf 1130480481410842632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007261) (lf 765688908372852748) (lf 2007261) (lf 2007261))) (node (node (lf 5436088337) (lf 94568200896536) (lf 5436088337) (lf 5436088337)) (node (lf 1466515) (lf 7822320309438543102010) (lf 1466515) (lf 1466515)) (node (lf 69825498701855) (lf 1103509462121775126) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244321) (lf 7010555471708161441828) (lf 3244321) (lf 3244321))) (node (node (lf 828746454143238280) (lf 94565113888808) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 175926222913568) (lf 981894677043822664) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777063) (lf 1130507971886301232) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424597) (lf 8560289163674697580624) (lf 3424597) (lf 3424597))) (node (node (lf 12013854883) (lf 900814488306352172) (lf 12013854883) (lf 12013854883)) (node (lf 59928820162635) (lf 125358553464916) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407076245678) (lf 8560027915313891016712) (lf 131407076245678) (lf 131407076245678)) (lf 3539325))) (node (node (node (lf 1155211) (lf 1026937269984591883) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907620) (lf 13422362676) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426865689) (lf 1130517864806744072) (lf 66526426865689) (lf 66526426865689)) (node (lf 3219847) (lf 675621313871790100) (lf 3219847) (lf 3219847))) (node (node (lf 12013707411) (lf 7822320290746845429784) (lf 12013707411) (lf 12013707411)) (node (lf 12819259543) (lf 8265123232001670463546) (lf 12819259543) (lf 12819259543)) (node (lf 53332690018385) (lf 137999849668640) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195179) (lf 828759099599880230) (lf 3195179) (lf 3195179))) (node (node (lf 12550627475) (lf 1026922976333217832) (lf 12550627475) (lf 12550627475)) (node (lf 15369576581) (lf 136352864600136) (lf 15369576581) (lf 15369576581)) (node (lf 57731139051561) (lf 1130514569895690302) (lf 57731139051561) (lf 57731139051561)) (lf 3375457)) (node (node (lf 1026915284114751620) (lf 8043645201829859950636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 1008926171754922074) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 8781442887394336833544) (lf 2056437) (lf 2056437)) (lf 83572212711448)))) (node (node (node (node (lf 1204363) (lf 981879282806915079) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 8043735273822407524396) (lf 57727649128485) (lf 57727649128485)) (node (lf 12396576851988690042896) (lf 123153758896224) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 6493920523659648335884) (lf 2039929) (lf 2039929))) (node (node (lf 253963) (lf 15301959780) (lf 253963) (lf 253963)) (node (lf 12819226795) (lf 1026940568519524404) (lf 12819226795) (lf 12819226795)) (node (lf 122610245066907) (lf 1130534357749841932) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293453) (lf 936831191771381782) (lf 3293453) (lf 3293453))) (node (node (lf 10256524826167014998022) (lf 981868288764755992) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104751532957843482) (lf 116561118134336) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 106993846205060452603936802) (lf 1130517866685792292) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3391803) (lf 792726998811541546) (lf 3391803) (lf 3391803))) (node (node (lf 6375596055) (lf 1026937269984591912) (lf 6375596055) (lf 6375596055)) (node (lf 12101532535098593320968) (lf 9150593979034708475980) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 109412288176133265261412394) (lf 138004682096728) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3457387))) (node (node (node (lf 1155205) (lf 864793387331960843) (lf 1155205) (lf 1155205)) (node (lf 96218878664867) (lf 8486511174787770613804) (lf 96218878664867) (lf 96218878664867)) (node (lf 1728595) (lf 16643981418) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 8191048000041778364428) (lf 2056379) (lf 2056379))) (node (node (lf 1695903) (lf 1026904284635398168) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 126452293746740) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832853197) (lf 1130488178931875862) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 6494001601647080685604) (lf 3326231) (lf 3326231))) (node (node (lf 48930482233367) (lf 136349643374616) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953575611) (lf 136352327729216) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132901) (lf 1130534359494672422) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408201) (lf 114361558040656) (lf 3408201) (lf 3408201))) (node (node (lf 87046201075363972919787536) (lf 1117018059967332392) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99739700883462732043010058) (lf 8486484175180238897236) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833871) (lf 738665108095631368) (lf 61030076833871) (lf 61030076833871)) (lf 3449251))) (node (node (node (lf 110511187370117) (lf 1008916277022687304) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068532859376786292772) (lf 11543756844) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14832804051) (lf 134699301470216) (lf 14832804051) (lf 14832804051)) (node (lf 69826975227967) (lf 792710506137124876) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14026940557) (lf 981868287690702872) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461703204) (lf 7822338323837052616762) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 105785658228184424664121374) (lf 1130494776270176282) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227941) (lf 8781442902787499622436) (lf 3227941) (lf 3227941))) (node (node (lf 101165338640520) (lf 105557411659816) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115624272048) (lf 8412724213885960978504) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007335) (lf 1130525564072607792) (lf 15504007335) (lf 15504007335)) (lf 3178841)) (node (node (lf 8338730055520019054755) (lf 1008900880973856812) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124504285802504204) (lf 1035944470984310868) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 958547) (lf 7010510420318724866056) (lf 958547) (lf 958547)) (lf 3441023))) (node (node (node (lf 1155085) (lf 1117009265149542484) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 981896874993221684) (lf 1433647) (lf 1433647)) (node (lf 66526426767385) (lf 1130531058946473992) (lf 66526426767385) (lf 66526426767385)) (node (lf 3318163) (lf 828753600833699860) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 900803495471939608) (lf 14161240211) (lf 14161240211)) (node (lf 104465954128022) (lf 8412724206189379584058) (lf 104465954128022) (lf 104465954128022)) (node (lf 12986944728738600517712) (lf 138001460477984) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391789) (lf 8781442903887011250214) (lf 3391789) (lf 3391789))) (node (node (lf 10403094669) (lf 1116994970222805032) (lf 10403094669) (lf 10403094669)) (node (lf 15369674885) (lf 8412670172889455689804) (lf 15369674885) (lf 15369674885)) (node (lf 136904835916005) (lf 1103509464806129726) (lf 136904835916005) (lf 136904835916005)) (lf 3514795)) (node (node (lf 1368103) (lf 864785694911365164) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 1026940570264436826) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 1071957875511640072) (lf 2056403) (lf 2056403)) (lf 94567328481320))))) (node (node (node (node (node (lf 548869) (lf 126453166161960) (lf 548869) (lf 548869)) (node (lf 10847144907794593103878) (lf 109962706092076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695947) (lf 119855224012890) (lf 1695947) (lf 1695947)) (node (lf 1126034062429536434) (lf 999873890375893000) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 13758505101) (lf 14630469643) (lf 13758505101) (lf 13758505101)) (node (lf 3154468903) (lf 1117004865827602484) (lf 3154468903) (lf 3154468903)) (node (lf 52233044189211) (lf 1130488178260787212) (lf 52233044189211) (lf 52233044189211)) (node (lf 3383707) (lf 1044916484390453268) (lf 3383707) (lf 3383707))) (node (node (lf 10182836929063844724740) (lf 918817893981454360) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16711688377) (lf 126456320278586) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490641) (lf 134705744511008) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211569) (lf 999900283486847014) (lf 3211569) (lf 3211569))) (node (node (lf 120956615032972) (lf 954873077803057192) (lf 120956615032972) (lf 120956615032972)) (node (lf 125358554316932) (lf 8265123241897275113548) (lf 125358554316932) (lf 125358554316932)) (node (lf 128108541542600) (lf 1130525565817438282) (lf 128108541542600) (lf 128108541542600)) (lf 3424613))) (node (node (node (lf 872488965) (lf 1116987274916986924) (lf 872488965) (lf 872488965)) (node (lf 10920940892388331929608) (lf 116559775957036) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 123709085573321) (lf 1035953267077333092) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303956185273) (lf 666609716570521612) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 647199) (lf 126453166358630) (lf 647199) (lf 647199)) (node (lf 8781505959783715651750) (lf 119855223881780) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9224371956933029609626) (lf 1130494775867523092) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260687) (lf 747687700647411744) (lf 3260687) (lf 3260687))) (node (node (lf 10268893331) (lf 8486511163792654336024) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998013082) (lf 9150566950839874437184) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876069) (lf 1103478676869480486) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 936849889374634032) (lf 3244351) (lf 3244351))) (node (node (lf 12819095703) (lf 119853881704488) (lf 12819095703) (lf 12819095703)) (node (lf 14027399305) (lf 126457528238156) (lf 14027399305) (lf 14027399305)) (node (lf 7315742797) (lf 6051162634893771505672) (lf 7315742797) (lf 7315742797)) (lf 3285391))) (node (node (node (lf 188423) (lf 12482723851) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 1026915280154820652) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1794259) (lf 137999045009434) (lf 1794259) (lf 1794259)) (node (lf 2105595) (lf 738667310608580620) (lf 2105595) (lf 2105595))) (node (node (lf 2214731789) (lf 7084324427007554584600) (lf 2214731789) (lf 2214731789)) (node (lf 105564995960976) (lf 1032244) (lf 105564995960976) (lf 105564995960976)) (node (lf 14832804045) (lf 1130500273559961622) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 8560036937906308562980) (lf 3162395) (lf 3162395))) (node (node (lf 48930482233353) (lf 864785690750451752) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819325103) (lf 8043735289215570313288) (lf 12819325103) (lf 12819325103)) (node (lf 61029942616103) (lf 1130517867088445482) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178833) (lf 130854232637528) (lf 3178833) (lf 3178833))) (node (node (lf 3422904355) (lf 868392) (lf 3422904355) (lf 3422904355)) (node (lf 981897982156300426) (lf 8412724220483030745172) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13503516619794991923246) (lf 6125057697579801018376) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3219847))) (node (node (node (lf 109961364447364) (lf 1008918473160097803) (lf 109961364447364) (lf 109961364447364)) (node (lf 130304007577771) (lf 105560230330420) (lf 130304007577771) (lf 130304007577771)) (node (lf 1826967) (lf 1130494775062216712) (lf 1826967) (lf 1826967)) (node (lf 14093884496544902398014) (lf 7453340366678639755276) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1204243) (lf 102264782405656) (lf 1204243) (lf 1204243)) (node (lf 12819308723) (lf 918836585679126586) (lf 12819308723) (lf 12819308723)) (node (lf 123710025195679) (lf 1130514567479771162) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260711) (lf 936838888352776228) (lf 3260711) (lf 3260711))) (node (node (lf 10404224882845061103626) (lf 426024) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 5570650179) (lf 1008916276150272072) (lf 5570650179) (lf 5570650179)) (node (lf 57731273498697) (lf 138002266783818) (lf 57731273498697) (lf 57731273498697)) (lf 3473755)) (node (node (lf 55528894308389) (lf 7084387488397454164012) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027432077) (lf 14228111444) (lf 14027432077) (lf 14027432077)) (node (lf 1007715) (lf 8781397851398063046664) (lf 1007715) (lf 1007715)) (lf 864774695634010119)))) (node (node (node (node (lf 286739) (lf 1138728) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 8043699245025388494892) (lf 26940786663461) (lf 26940786663461)) (node (lf 1958095) (lf 1026943867457142880) (lf 1958095) (lf 1958095)) (node (lf 958517) (lf 8781695088973470040072) (lf 958517) (lf 958517))) (node (node (lf 13758734477) (lf 119856096591962) (lf 13758734477) (lf 13758734477)) (node (lf 7449468967) (lf 1026937269984591924) (lf 7449468967) (lf 7449468967)) (node (lf 52232909840411) (lf 1130500272888872972) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 82469277925398) (lf 3260681) (lf 3260681))) (node (node (lf 14295408787) (lf 8412670144302153367576) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 136351925076026) (lf 1531963) (lf 1531963)) (node (lf 1153045214564942032) (lf 1130496975964553252) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375413) (lf 936839987864404006) (lf 3375413) (lf 3375413))) (node (node (lf 2214846487) (lf 981896874993221672) (lf 2214846487) (lf 2214846487)) (node (lf 1892559) (lf 119860458373196) (lf 1892559) (lf 1892559)) (node (lf 61030211084363) (lf 1130534361910591562) (lf 61030211084363) (lf 61030211084363)) (lf 3359079))) (node (node (node (lf 2483134469) (lf 105562444922932) (lf 2483134469) (lf 2483134469)) (node (lf 58827831877675) (lf 8412697176895033917484) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085524113) (lf 136354743648356) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905574121656) (lf 6051207673089068548108) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1302673) (lf 8456585227) (lf 1302673) (lf 1302673)) (node (lf 35737416605713) (lf 123153758814260) (lf 35737416605713) (lf 35737416605713)) (node (lf 6241869909) (lf 1130507970007253012) (lf 6241869909) (lf 6241869909)) (node (lf 3195157) (lf 101166881308704) (lf 3195157) (lf 3195157))) (node (node (lf 1237139) (lf 1026904285038542872) (lf 1237139) (lf 1237139)) (node (lf 69823350956079) (lf 1026926275271098432) (lf 69823350956079) (lf 69823350956079)) (node (lf 13134604257418382426148) (lf 1130507971215212582) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375425) (lf 8560145030894435418160) (lf 3375425) (lf 3375425))) (node (node (lf 35736342749209) (lf 1035951066443415592) (lf 35736342749209) (lf 35736342749209)) (node (lf 15638012041) (lf 1117004865827848268) (lf 15638012041) (lf 15638012041)) (node (lf 7315497005) (lf 5534689829625983565832) (lf 7315497005) (lf 7315497005)) (lf 3359091))) (node (node (node (lf 40134926016521) (lf 900825483422728199) (lf 40134926016521) (lf 40134926016521)) (node (lf 1417261) (lf 126455380754476) (lf 1417261) (lf 1417261)) (node (lf 48933972369429) (lf 138002266234954) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105581) (lf 828755799320117260) (lf 2105581) (lf 2105581))) (node (node (lf 3288473609) (lf 8412490000317058220056) (lf 3288473609) (lf 3288473609)) (node (lf 3557187603) (lf 864793390150582330) (lf 3557187603) (lf 3557187603)) (node (lf 53332690034767) (lf 1130517865746268182) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 765702102512386084) (lf 3293467) (lf 3293467))) (node (node (lf 101715094462613) (lf 1008900880973791272) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356162593) (lf 9150539933640156676168) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214782563847118798886) (lf 1130531061228175402) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342673) (lf 1044939574134636606) (lf 3342673) (lf 3342673))) (node (node (lf 12013838499) (lf 1032232) (lf 12013838499) (lf 12013838499)) (node (lf 119860593516682) (lf 9150593983432754987092) (lf 119860593516682) (lf 119860593516682)) (node (lf 16040902830) (lf 7674584199774221926408) (lf 16040902830) (lf 16040902830)) (lf 3441021))) (node (node (node (lf 221195) (lf 13690830859) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 981894675969933364) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287332377) (lf 138001058430984) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248821441) (lf 8781559983183671934988) (lf 17248821441) (lf 17248821441))) (node (node (lf 5570224147) (lf 864774698452910104) (lf 5570224147) (lf 5570224147)) (node (lf 12819308695) (lf 954865382698156090) (lf 12819308695) (lf 12819308695)) (node (lf 14967070879) (lf 1130531060154433562) (lf 14967070879) (lf 14967070879)) (node (lf 3457321) (lf 8560289139485441769508) (lf 3457321) (lf 3457321))) (node (node (lf 10671579283) (lf 954865381221548072) (lf 10671579283) (lf 10671579283)) (node (lf 13758963845) (lf 126457259802696) (lf 13758963845) (lf 13758963845)) (node (lf 57731273269289) (lf 134705745166440) (lf 57731273269289) (lf 57731273269289)) (lf 3277151)) (node (node (lf 125905692565637) (lf 8412553061706957799468) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707854109071898132620) (lf 1008926170412744794) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811059) (lf 7674638242969750470664) (lf 811059) (lf 811059)) (lf 981868287690473483)))) (node (node (node (node (lf 1138821) (lf 837764092583575563) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 112161729380396) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388905489) (lf 1035951068054077536) (lf 44535388905489) (lf 44535388905489)) (node (lf 8523817079) (lf 6051198665889813790732) (lf 8523817079) (lf 8523817079))) (node (node (lf 253969) (lf 125353654567012) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 1117009263874179124) (lf 12819243183) (lf 12819243183)) (node (lf 104576584825608357357895706) (lf 1130517865075179532) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195149) (lf 6494019608349008805910) (lf 3195149) (lf 3195149))) (node (node (lf 14295408773) (lf 9150539907251877609496) (lf 14295408773) (lf 14295408773)) (node (lf 32439015923739) (lf 8265060184905422045248) (lf 32439015923739) (lf 32439015923739)) (node (lf 6913040483) (lf 138001058660388) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 8781695105466144456742) (lf 3506485) (lf 3506485))) (node (node (lf 4228112411) (lf 13690830888) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852041) (lf 8486511192379956658252) (lf 48933703852041) (lf 48933703852041)) (node (lf 58830516477995) (lf 138003608223832) (lf 58830516477995) (lf 58830516477995)) (lf 3359083))) (node (node (node (lf 1122437) (lf 136348770959412) (lf 1122437) (lf 1122437)) (node (lf 90068884478223274941366282) (lf 9150566939844758159404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1008921229322190992) (lf 136354877866086) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007707) (lf 6272586616372495335436) (lf 1007707) (lf 1007707))) (node (node (lf 1433739) (lf 1032203) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681342992) (lf 125352782102580) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6241820749) (lf 1103509461987557396) (lf 6241820749) (lf 6241820749)) (node (lf 3227927) (lf 1044949469739221024) (lf 3227927) (lf 3227927))) (node (node (lf 13745439023113) (lf 10201415704) (lf 13745439023113) (lf 13745439023113)) (node (lf 96114251527134608856825886) (lf 12885770304) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15906676963) (lf 1130525563401519142) (lf 15906676963) (lf 15906676963)) (node (lf 3506497) (lf 104465953390654) (lf 3506497) (lf 3506497))) (node (node (lf 10625612834976808763408) (lf 1035953265466703912) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 58829979623499) (lf 1117004866230616140) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307430383788) (lf 8559955857719852957704) (lf 130307430383788) (lf 130307430383788)) (lf 3375481))) (node (node (node (lf 79791760605864921497911300) (lf 12885426187) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 1116987273641803820) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308436063486623764) (lf 1130484879457419272) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1941725) (lf 8191120057635816423436) (lf 1941725) (lf 1941725))) (node (node (lf 5436219409) (lf 774702707247513624) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 8043681238323460374586) (lf 12550824099) (lf 12550824099)) (node (lf 69825364451407) (lf 1130534358420930582) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277089) (lf 7674638258362913259556) (lf 3277089) (lf 3277089))) (node (node (lf 84122707067016) (lf 11543085096) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115691389105) (lf 119860189937736) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638257831) (lf 1130514568956166192) (lf 15638257831) (lf 15638257831)) (node (lf 3473749) (lf 1044957166320730200) (lf 3473749) (lf 3473749))) (node (node (lf 15235080355) (lf 918828887084269612) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 1026937271729553492) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407076245678) (lf 8781388844198808289288) (lf 131407076245678) (lf 131407076245678)) (lf 3359103))) (node (node (node (lf 1269899) (lf 116557561544788) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907596) (lf 1117002666804314164) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526963769417) (lf 137997836812296) (lf 66526963769417) (lf 66526963769417)) (node (lf 3252619) (lf 936830091722489876) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 8043681219631762702360) (lf 14161191059) (lf 14161191059)) (node (lf 12013854871) (lf 981886980462428218) (lf 12013854871) (lf 12013854871)) (node (lf 53332690018337) (lf 138000118136864) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244331) (lf 7010555472807673069606) (lf 3244331) (lf 3244331))) (node (node (lf 14698111123) (lf 1035930175722176552) (lf 14698111123) (lf 14698111123)) (node (lf 15369674957) (lf 13422805064) (lf 15369674957) (lf 15369674957)) (node (lf 66527500509225) (lf 1130517868430622782) (lf 66527500509225) (lf 66527500509225)) (lf 3408225)) (node (node (lf 125355399856260) (lf 8412580083304722071596) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449747535) (lf 8486529214475047567450) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 936849886690279432) (lf 2007251) (lf 2007251)) (lf 10200743947)))) (node (node (node (node (lf 1335435) (lf 981879286095626284) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 8265096202707324796972) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396644407632502292496) (lf 136354475212896) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 13872496543863466164312) (lf 828743704692031500) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 385035) (lf 125353654730852) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 1035947767908483124) (lf 16040452267) (lf 16040452267)) (node (lf 122610245001371) (lf 1130485979774369812) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 1044917583902081046) (lf 3326221) (lf 3326221))) (node (node (lf 10256524826167014998022) (lf 119856968712216) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104749883086422042) (lf 8265123235300205346880) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15504023779) (lf 1130525563267301412) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 8560081977201117233194) (lf 3440955) (lf 3440955))) (node (node (lf 6375858207) (lf 14227767336) (lf 6375858207) (lf 6375858207)) (node (lf 1712329) (lf 1008918475173527628) (lf 1712329) (lf 1712329)) (node (lf 109412288167125515646877738) (lf 1130534363252768862) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3506539))) (node (node (node (lf 11074183301) (lf 918836587893719098) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 1008900881645305900) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107603027) (lf 1032298) (lf 6107603027) (lf 6107603027)) (node (lf 1007725) (lf 8781343810401557757964) (lf 1007725) (lf 1007725))) (node (node (lf 1695919) (lf 83569997578264) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 868404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1810651) (lf 137998775877654) (lf 1810651) (lf 1810651)) (node (lf 3408153) (lf 828753601907441700) (lf 3408153) (lf 3408153))) (node (node (lf 48929945346057) (lf 10201579544) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691405487) (lf 12885934144) (lf 106115691405487) (lf 106115691405487)) (node (lf 15638241445) (lf 1130500274902138922) (lf 15638241445) (lf 15638241445)) (node (lf 3195211) (lf 999913478834339920) (lf 3195211) (lf 3195211))) (node (node (lf 1335331) (lf 125352782102568) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 981901274113589332) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324303) (lf 747672307484590088) (lf 69826438324303) (lf 69826438324303)) (lf 3473785))) (node (node (node (lf 110511187435657) (lf 13422362631) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068532857727317475340) (lf 1116987274044571692) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916693) (lf 137997836353544) (lf 14295916693) (lf 14295916693)) (node (lf 69826975096895) (lf 8560081960708442816524) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 11879456905) (lf 1026904284635496472) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460461703188) (lf 8043699252721969889338) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12913288357932668928030) (lf 1130496975293464602) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3309861) (lf 936849888569327652) (lf 3309861) (lf 3309861))) (node (node (lf 101165338624136) (lf 116553870114856) (lf 101165338624136) (lf 101165338624136)) (node (lf 1153027620231119024) (lf 8486511190180933402696) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040911015) (lf 1103509463866605616) (lf 16040911015) (lf 16040911015)) (lf 3342681)) (node (node (lf 1351717) (lf 94565113954348) (lf 1351717) (lf 1351717)) (node (lf 14027432139) (lf 14227947604) (lf 14027432139) (lf 14027432139)) (node (lf 1007735) (lf 7674593206973476683784) (lf 1007735) (lf 1007735)) (lf 3506559))) (node (node (node (lf 9887652990688889487364) (lf 116556688949259) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719403) (lf 1008918473160097844) (lf 3288719403) (lf 3288719403)) (node (lf 12691792317210304249880) (lf 1130534357481406472) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3350935) (lf 765693306419363860) (lf 3350935) (lf 3350935))) (node (node (lf 7748434236364146507923) (lf 109961363914776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101167016493206) (lf 1008908578226700346) (lf 101167016493206) (lf 101167016493206)) (node (lf 12986944728738600517664) (lf 138002265882656) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440941) (lf 855785095410728998) (lf 3440941) (lf 3440941))) (node (node (lf 14832328853) (lf 102263037575208) (lf 14832328853) (lf 14832328853)) (node (lf 125358554317000) (lf 954875278302806092) (lf 125358554317000) (lf 125358554317000)) (node (lf 128108608659657) (lf 1130531062570352702) (lf 128108608659657) (lf 128108608659657)) (lf 3539297)) (node (node (lf 56628003282983) (lf 7527172396562072010796) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027448523) (lf 126458467762266) (lf 14027448523) (lf 14027448523)) (node (lf 2056371) (lf 855758701897170952) (lf 2056371) (lf 2056371)) (lf 9328558120))))))
set_option maxRecDepth 524288 in
private def p40897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x342c1b28c7f1b1e4104176804500e634f4140821520611d063e386a2801305a436486cd0cea19e43518741015600241de4233846635ca83cc6cd0f4e1d0283bc67320eb1b440dc507381da011c835504fa09e1aa27c3c6470c7a3e1a838c63d069603041a683f120c706dc0558c9da0661b42119c63d20c608cc6b18357069602bc15f4233a0ae354411982511a46094c64e90631a16419c63f870b808a034c820827f00e21c2c0d581a70346367c66b8cf1205204ec837c0ed20db02ac835c6a520d319dc35b811e8e1709fc31e834b05de0bb41a68cd71a7a04ec38550678076192c06c81f100c200840a9818320cb068c808470b842a034c82081b70dae19e438582b8a0c702c482b8d5104660a5c6b182511a46094c64e82a11a7a071413e80bb05de418c66b505f8092080437086730d12033c820905f0276000c0295063807607c4010901119e20654076902f1a16417c63f906182a6018282fc0490276085408e820120bb1ae43d386e6a05f192c0c149ed823a014c40fc6b3103b1f1434446af8da60f363e386ae846720746b983571ac608cc1e681f31a46083c1768d3c903b207431e881f06952076817881c903f08cc1e682a1052e34f46b1820f03e6348a40ec63b103e207482190571aa202bc0d581a70346367c66b8cf101da27b4813505b87a20ef282cc3571ae5415e31e904580f2411282ac3e10795406e07380ed20353e9603d8fa4a09f0804823c67d0dd140be31d902e846718ec4a68233205f06ac0d18d9f19e21fe624790268467255431e89450ffa411c6a8823104660f3452485a50a321fe43fd863b129a256c821832b205e0d2c15082971a7a358c10086e50cee1a9482780ab20a7034c685505180620182827c63120520ee43348599209b1f6c3ccc7cd0f3140be6b9834d12aa18f44a287fd208e354411887f90ff6410c1ab8d0b1ac6034c81b83f1205d412e06d82c2a0931ba4055867d0d5140e631e863b2071411e31e9045853a09220f9c1f3003607ea821cd0b2083062c31e863b031a063c6788cd7207f01dc81c40a3814a028c81ec1c5040140ee2788d9ea00b401466b503981f205ea81bc2b3206b02ac38290338f8a1a82818c63b01ae0acc38286730d4202ac1f99026a05f18ec06982b30e0a1c2c33986790d421b5c05590291b3e40b6278902b89e606ea4f6ccf11a1640a4037864b0c7a18ec2478a3313da08c40b4818503061b2401c80910cea1a8c05580d507ce3652814c63b07f2409e7dd8d8ea04b06ac0d390238bfa11a2810c2a1203f072c1064f878162037c629c365069518b630b86651ec6187a1e6c6490c8e17ec2fa8d9d18a60f3431685430c52368c0218a09072a0e6c6ca8f8718fd18b680f8c53079a191c2fa862d0afa402e177900aa03f314c52d501d806e3e1a80dd01119e1406606c8064879b0f342c18a5aa02f186c80ac66520271f5c34387c98f9219121e6c6470c7617d4314836d14ae28dc4138a19079a0edc6c74c53a00a314a808c63d0c76403e03b817a98a7401c31d85fd0bf60cac629856108d206ac2068f89201b141c2784c5398a618c42b18f6514b24034505857f14a6146c30c86210f6e1a1c3c7854ca01b367423e847111ae3f8c5154f658c2e3d92805c5fd20130e442068468a00f0bb46b9500585de35ca801c30502560b4c17e4fdd9fba1c6a800c6150c5907560ea81d70c0d1a1630885810c51188e22a87590c461a143e04fff82560bfa7fec6190ad6187a7fdc6171fc13f4e7e9871a9ff31ee47fbc7cd0e213f9e32285011fce1f2a7fac6110cda0c1c3164ff38ef61a1439b83529fe33e9c0114fef8d0e1cba7f6c1b506a53fae27e8fe98ea63f9e3e687769fcb044c0c14fe38c2a1104264811308c13f8631986668d071c4c1a986830e653f7e3eb8fdd8fb21c3a7edc2df1f5319147d487129fb3182431147b18f6217ca3aac7bd0ea91b0e34286c29faf1da43be87209fab1d443b0c7d90ec13f4e3ec87b69fa318f4192832705ae091a7e7c7bd0e253f3601085249f97132c7e4c08703093f1e14d82468ef313f421dc7bb0f7a1de2218c431016610ea7e2c01907013f0e0e781cd06513f0619283291f7f01e40e6829d048d3ef606f80609f7701ec20383ce9f730ad47dbc6e10f8a1c12194c63d06511c963e287249f6b1e9c35c4fb3880e3ec61c885510c0d3ebe05c80229f5b182c2988fab8c8a1e1c7d4c7bd0f9d3e9e0e781d10c0d3e9620483ce9f4710440604fa189860fba7cfc60108d13e7626885008edb1f143b64f9b876201927ccc6110c593e5e20184389f2b037c0324f93875e01927c8c7c50e8d3e3e14c85d4878f01ec20383c68a0f191c32585128a0b141c28286589f1b100c21c80af09e13e2e639848f18f13e0603d8f809f1310041cf83909f0f03847c2c3ad00c93e0e20083a707213e061ef83ff078d3d7632283510f961f3439846818f9e1a0c38987cb0d021ee47ae4f7f899619627bec4b10c6e0edc2d384931ef719143b08f798fb21f222cec6370b4e0edc2ce4f778c1218842958f758f721e163e687849ee718dc25885af1ee3097432287010f5a1f427b7c4c30cb13db631b84b1076e12627b5c4ad09293da607e81829ecf109c21780c09ecb18843328f638f6e3d863ec87d69ebf11140114f5d8c46179416e4f5b8b52271a30fc6090c3d) (q (ReplayFast.packedGroup 6 0x3224680834d20ae01b4850825319ed43c63258019006241940c250ef82a20182876c6d50d1b1ed434650db8c763eec63950cf8092085486750af85de002485790ed1986436c0c78cf4a15f18f4035806f00e2337469281a3215d43b60698cf4a1b7002466190db0e164394142870ca1d7011c08f50e98b2a34c2873c13b036d439631d83fb21c73eec698470d808e1c3286dc0e701da436a870c0d70155437e16e8fdd063543763ec871aa1b7419466e50d98c763eea86bc0d3019e317a86ac60f05ba434e7fc8620a18f415c86350d1831e065466c47078dea1c1c15a50cf8052014a866c71105b91a5e3e386969ef340d415a47af8be619147bc87aea027404c33346878d0e1f5c7f050cb88ce3642864c073218e01242338d4b0332431686280aaa18f034c67b50c58d4a19dc3728204a1871b8c860c7c70de942fe02490b2a17b34c463990b3019e3ee285dc6a10f8a1a5285cc64b006200cc0c3505587fe415233fc0ab0cfe1aaa85bc6a5015542d61778d6ca1670714101505580ea18ec82a50b18bfe0bfa857d011053a42b6010824ca1570a7412650998c760fec84bcfbb1aad40e603b9038a08724d449f8cad8b7624da004c00920fa415c1768d410e160bb415086470c7a01c484c836506960be4057818b0356068c6648cfb2086425c099813500c200cc65650a99f76339a853c9c7045e25ea852c0532147000c08e4f9b806a3e6a850c0d707ee0ada383c7c70e0d42661768d52a12700cc030505380f60ffc060400985da0024150870b20a6424c0c581ab034e068c84c509fa13602aa84ec7b50d6d426603a9007211a354c84c803b00c204cc821c285199233ec671804701da034c08e904321371adc3da86a4a1334234664909798de011c14280cf19f6338c821813b01da41aa84acfb50239424e15086470c7a314a386c0ab0d4a19dc35b8124856f02ac35482b70cfb19f43865091a12233b40ce8cbca12306540cc8cd2a11f1654666508d80de01c466f5089807607c2004c2a10c8e18f40049088a0b333840ca8cc687c3337c0ca8cc4812b1f14359400980120a8403a90070e16192c057818b0356069c0d1895300e20a2c1f0809505da416401880612117060c0858022a0f3079c4f043e19a2a330466d8cf31a3e034c1fe906f026604d409d8ca518c600e403040958e160a8403a900712a60a2c03881a3034e06ac0c580af0c9209d431d809519f233846638d5d07fa41e463680310122422c83780d51ab20f846ab8595091e269a837c04720dd422e0998060a0f3011c01580cd027640ce0298977815640cc34440958e160a8403a900712a6070c0d181a70356062c05e864904ea0944176897700ea18ec04a80d301ae4234680905519fd25de145807112ee1c1433986a1208733246b6804707fa02aa4bbc28b0569254e1768d40801319241508075200e09d4385864b0c76006c010906512a6422c05780bd031606ac04883cf03060f4400481a712ed00260109065037e006c32482a1200e09d4038828b2086011c004908f19c235746ab80ed07fa123c2ca83c120f205a2366c7a70d99423e10d8251211a359c8308c72a11b0a2c038863b07f6165451982370dea19d435180ab01a633642478d048013345466d8cf31a3e346c07680d30011422e15086470c7a42261a582ed06c941666a9821b18dd410e17682f9199125de8218cc492a719241508075200e09d438582ed0416254c4e389771a81414e323863d015e314a4bbc63d045e25fc2dd897692a725544ad85bb12a5410e67b8d3f19be352c6a280d3050a01bc076800987fa123c00450078c7a074c126470ba00e0222119c34d036d02263858d2320b2022469e82330422084c63f8da300623e4a119d04304653ede1a690848cf33edc15942338e16348c69e81c10092416403a80890466414c6b1829704ca354403882870cf2422410086e50f6a1a9406083f101554226119905904ca35441438071009206ac6cf9029210f02ac35290738cee1b9481e46799a7a08cc82c90531ac609946a882870e16342c69181c100ea022406680d518fe36540189073034e068c66b8cf101da012410086e700c219e409986b9023941ce14b905f88020302829c70b1a4634f40e0905900ea08cc324863d055209d414e824d00424194678806f20be414c820505f853a416403a808907e240a406081ab1b3d4106140903b8092207682780aa8e174164044823304d209b401d8d511ac601c413f870b031606ac0d381a31b3e335c6788d0b2052011c06980ab0d4a19dc37290071a7a40f410a8c7f00c204cc83946e1903a1b8280dc1950239401615082fe8e17342c82c823304da358c31d904101a61c2c05f82a11a7a01248028c7f210e04cc6b982ef19ae367480d811d0d6619cc36881b909e613dc81d50058e160a8469e9059046609b46b1821504d235440e2827f20be4012843d05900760224030508585663edc10050838f8a1b82385d059046609b46b182691aa200ec04486470c7a0d2c1b283050e16018463f50598c964164840c1a303094166119907d052e18f482c834aa0ff1f1c364507d8c9218f413b827b00f20a7483d40898466192431e80ad015e02c41a582bd011209dc13d907b839a0932044c2330c7a02bc058834b057a358c1a680b3015a093c323863b0112037406c83cb1b2a) (ReplayFast.packedGroup 6 0x336c0c280db22b545be1788ce2a2c31d3c396869e95ff18f48b046f3a05e32844e385ff228a33943798aff00a20b1c14a829905f644a46788467029e33b4330893aa28b18f42fe82970696069c8a246f38de633bc8178ca1138e339457f916d19ba08441468cdb007e14fc0f981f7049e09b413181bf190e337c84680c5004e08dc03f8b2b8df61a763b8869c95ff33ac32586470c7a038c6748cd90a2613ec57f8c1d065a2caa868c0db04da0afa379c045205e32844e385f50c8e158c10f82190c52338c66d8cdd007e072c17882ed061a07c465e8ce50266093c136826321a233646438cdf211a0334013828900aa1a243e286b30de604740078236a2db0a54163516b8aae3e228b4c7a70df208da8b3c1010305459689c87328cff19fc3a751638c6218f449d88e511de0cb483351619276239419688eea05f0404817515f83a60a6c126515d881a13c233dd0392045005637d80150ee219ea8adc26d0585456631091578c8a1ee43e687caa0d306dc83486d4a2ab1c548a9c7ad0ddd33466818cd0a2a31e9c3534d039a0632fc0a38c589a0704fc09e8c5e99a33344681813b18ed453e0579092a29b191c0a78360a297192c32383630a1e452614c8c528c47182421f8475095e188a21dc43b09fd451e1078d18a28b06ac23451438c2e18828a0c51309e144fe03b863b0c7a05ec3258021003203cc0f8826d031142be8578d288ec71f343b1513d874a10d289dc5fd099a11a289cc7bd0f7544de35480aaa26b339481c8ccaa26740e467147538f9a1d4a898c60f225f0b3416f512d849a350a895c63d161127e631e89f114b20cb44fc51298bfe0c0a893c35719c53fbe1a88fef0e35449611d86f70f6a1b9485991238a8a1732890c2cd05b9447e86c8d74a23b35d41fd8d80a23701dc31e824b0492008405d9010a23306fc12546818d02191281cc1a12071445e0138029192205f46575113827604dc6514d71854a314e20285d28faf1f643eb8ffa8147028c4ab494d99be165467340a38552253400480a31a5a083c10a82171a2e31bc6b88c531f0f02bc7c34c53806a3e4a4a6c0a30552191c31e82a5129a314a7c5cf8b18b540960b184d919d934ee20885d2929b0a9405180bd034e175c2af90b08ff7101406041fb84fe0a0469240a38552028c85782a5204a2534889902f05da1fec633821b0442343469d803f03f51fee01987faa1c70fe48715113855242bc15290650042006417687fb18ce07c4888c21b1a19253605182a9215e444431d894d12b6192c32384050822143c176894f09a234da888c0a3055242bc878c2a50ba541060799064a04b028c1549025215d19d60e581f08147192c33a82a5014641040a990c70346060a863c63d2221419e3079066a083028c33a82a521e21fee03080b30ba5028e051867520ae192c86b87fb00324194846911305de431c82090f5222b00ec0c251138cea4096152863d20491fee33a82a50c7a1fec812d02522230c141a547fb85de415c3fd9065211a19d486b80a3218e410410a821721ea31f40fdc53f03f5431e6348cf7198a085409d88b8a0830a940e2867920811fee33a82a50ff6425605e85d28ff7008433a82a521ae028c14080490c7a0d2c1a681f121ea1fec81b867987e2174a051c675054a0a0482b864b0c7a062c04b8ca506960bbc1a683051a124044010801901e606240f890f321ea19e405146758cea431c0c5863b207242543859057194a16547dd90df99fe063c66650958cea062c31d863d146625544f8820f02c64254863c2ef1a11425631e89f1065618c48088021003207c462489df20cf0b3486f4d09a1a232f40c68cbe994b062c67b818d031e337c81c8cc491873eec85e4675a18e085c10a820f0e16415c6848ca518d2230c33a4ca5a18e083c10b8d090552442452e81330e160bbc140804920ae054c8338d0f1982329403881c501d24254887506785524424325815320cd443e02486a70dce02ac2e18206a0cf419c0c44d098186435c06b80d31a1234047cd8cf2a18f29743858281009218ec4aa87fb0b7e3eec7bc90c701a644362ca8cfe8e8308dc05587410de9442e3e286f2a21319cc88383a300cd441e325803100660622879c0d900c1436e07083a700d141f61fd83f721b232546c19019874e19de01890188ce743cc38590af05de19cc33b88c387f6436a33bc70b215e0bbc879867318b2034c33b907d18d119d6024870b050a01c405586a30cea1bd40e288c2a0fb43646398595126e04f463b48c3846e165486d46778c7a01e414e8249049a41f41348021037e43d4832904100de316a339c0d30c7a08543398079053a0924126907d0042419433b910100de1f8c09d8cbc8cef18ec1f883f707f60ff41e78d831b0e03740d580c08ce7085433b867307f64364666813b118616fc45f51058c7643fe7dd8d448cef01c43f1813b198919ce10a80d300920a1405586a10d4a19cc33b86890dca421c662813b00a6230c45f80050b76080a843c049050a421a879d0af0e1618ec87990d718be085487f91039f7633fa87fc049050a01cc1fd80ab0d4a19dc37290ff19ee440603c829d0c7a09340df9040a1ff0124142903ca1fb1ed437250fb81da1c3287cccc5195231a487bc137023943d6107821518c543ce02482850c7a43c403080af01620364070834b20fa))) (q (ReplayFast.packedGroup 6 0x33486b8cf893db011485287710dd20804007800513d9429602286910d7642928a2c3fd2051450e35c818b227f011409d8122a2771e9c394512f8ba6342a889c18b21cd32760558c9d0379433605780bb058d41ee31d83f91f763332119c18b015e02ec324827919e608cc15f504182ce1c4c84e86ca8df71dc437d4d6b828e35aa817c63d1a2a34fc03c907aa00f401c67848ef839a23ba803c3151aa11b3e0cb806f0d9d3fbe0e682769f2301d431e82650491345e14c85d28d9f0cd40b3872b0ee21b3a687d0bb0155343601d8269198307340f84c498d4602aa623c0ab08423e443504b3b819a33d2585c0eb01d2337481c8cc293e334fc18a8d54927301e431548ef8c7a01e4131824a8f7704dc47747b386ae0c0a3c0c68d0d311c4e076811c8e230c5411a46678c7a14760d18155852e0d2a026c2e302aa1c44025804d0dde40e403b866685b718248a1415585c640e40aa8077009617fc324804d01de0b6c181862b0a3a09e216dc6490346431c14e81e1852e09d20aac15505b60b8c4e3804b0e26078402680ef060a1e0417681a3218e343414b82151a291e0688d8d0f189240e42ff863d060634644fc871d1a2a08841569143159e299c3dc83110f9a433238ec64b052a0afc05780db0e37404407981888e270b8c37781f10e2340e42ff80210396419418146f9855a0d52377c64b0db300fc01d81888d5b0ab459b42db82aa078430489c7043e086c171804b0c7a450c3dd87bd0e66013416d80ef060a298453385f5865a0d42267c29304990786171804b009a07840778309158107860aa804d05c6012c0778309060a271c318863d16722c2c19681e085b7271c0f1821f0436077c02682e3009603bc182860f02aa40e403b85ff0c9218f48a184cf0f760b3416d87bd159e27c4399835106560c0c31585f504f205f465444cf938e087c30782e3009601340aa91430f721f343889039099d18ae31e915e8beb19243154155809a0b8c02590390c7a2c34561860f059a133c0aa8631138e0b8c025804d01de18f4586830516762b0c0f082cd2072192438787130fb21ef438d8733063e0d5411582a9055a27e413b851d82fa055a0aac631138e0b8c025804d01de18f4586830516762b0c1848c4103c240e42ff8155060607f4166860f00ee17d42fd8649069e147416e87150f5a1bbc11185630ada15cc61a8c2d0416150c0218667804603cc0ab451d8c62271c171804b009a03bc31e8b0d060a2cec56181e1207217fc0aa8303059a19240ef81e313f214743ec871b063e18ae115827504f2036c8b6451d8c1e1c3c267c2df0202055a0f0c2cd20ce0c6c10d8fee82ab18c419582ed0346419c863821b04220a5c69440efa07217fc0aa904105f9013602282e3207201dc4e3863b0bfe199c1a681e10176062c0d181a50606401c077804d0a3a301c457862b027644d46698cc505120ce439587710d521b6405584cf037518ae0228cfd1a0a33dc14483390e561dc435480ab07f217ce86c8cfe8a3b068c0d280bd0176147467e8d050cc20964685451da072068c0d280bd017604ec89a8cd30cc2335c12cc55f0bad03be17181e1034a068c0c586670c560c1c1a690390c7624ec48e88e112720964077913519a6134433089292296335a077c0cd1276185c31e88e5059a183c4e386311942004400780ef01d244bc38c81b70e761b543e187b30f6a450c2f987810ae615b428e42598c76247449d8cfd1a0a134433089292296342a0f0c6670c560c1c1a6804500960b8c81c8077138e18ec2ff86310c7a404407380f315fe24ec47287f3123a238449c82cd188e328465186ad023a1ae412c87a70132435c37c8cf906ae44fc1818cf3052a07840f19007046e33da356c19d03363fec18d87db06671f3438e425980520b3430780450d661ae43e287a70d121ab437c8055021215dc25791430f721f343e587110e3a191416e831b063e09640f08333046d328602280cd031e41a264fd09d0da9311e333862b05c62bfc47087f30c7a239449d9039138e18c43238cbf019a311c663836304360cac8334c4785c640e465f8077069a271c2ff8357227e0c0c89a8cc1052a064419981e103c6401c0db8cc522d21b5a57fd01101e640e457f462b8cce0b8c81c85ff0c8e0d9417e9041034644fc3158affa226327c477c141197d18ae2ff82e320720bf414b82ff138e4194010820d0c7a17d419586310c8e24ec47288e1059a0c6c38d87d90f6e23bc49c85570c5523be3079143043e345a333c2e3138e311c57f88ef0cce0d4410d916311c1199e31d891d0c7a239449d864b0c62191c39887390f9a1cec38e87e10636179433384cd09a214344944c47809640e466846f3815e0b1a171c9c70c8e0b8c67086f319b2311c62d821519c6337417682f119ca0d8c65e813b15fd311e379902f1942192c01990f303091bce4e3902f19420b8c67086f318b6086c110821519b633bc66e803f039614fc0fb46f382a6338a171d02f1942192c31d85ff0c8e0b8c01980df00ca01840a9814d05fa45141a2913b19da0e241d3914085c7316c37991270de617fc1718cbd05fa0c1466c813b126d0b8e379902f194245348ad829505c633640a38cea85c718f4472893b205e311c4e385ff05f633741838211043224e44709143059a3fe4171515b938e192c8b78cdd0422) (q (ReplayFast.packedGroup 6 0xa241168ce1062a312c846818b017a02ec022863b0c6218f405586a30f8e1b2437a873f1f76355c1dd82591ac616545868af7047608e41df865d091212440e481c70b5e1eba1ddc289062a0044009816d077608ea2f9c66106750ade05e80bb0ba60adc3fc800919fa46343fc893900120adc11686470c7a342c66c8cf706c60c542f98acea33b02ac35387a70e520cd28c6c2b71a16011411687f9056e002449c918719fa463467b85f38b2a17ca8cdc63b22f5466635387a70e520cea8c6d08d05c6463467b5197a1f633128c6c18b062a463437a87c70d46440c055518d8c7a08e41568978a14f08ec0078166856f191c3fc80bd0176174c0048363127208b431d863d056e429c59f8b2515a22cdc1178d5119be350c33081651a9606a4662911f82763282853c9390c7a0d3c15690a71a850ade3fc8939017a02ec2e98009230e191c1b1822d0316011488f908d0c7a0adc59f8ad1166e16fc8038d80a23f0d3c6c0918d07f6447a8c6c34f045a33943fc8939211a062c02280ab0d4a46343da8ccb0d6e465609d8712a32735ec0d48ccaa3231a84055518f869e0c544f3518d85e235928c3d17d0506350a3fcc0bd0176174c3fc51758c760fe4854514b8aa63582814c31515e9408e31d83f910b33eec6ba47f9a046069c3fc881d903a0a3c1488d2e903b34f41468d808ff345d481181a7229608b40c580bb016a011431e881d1a7a33c46858d811b3e40a403780ab0d421f1434487f91aa209340e68d2321fe051c6ce47f9845a33c4037818b008a40a405586a30f8e1b2431d83150ff205aa40ed1752046069c8a5822d0c76207469b8d7b19da21646a58315230e462e1fd917aa30f21646a581c5045a33b4037818b008a18ec05586a30f8e1bd411d8b3b8b2a45ea42cc22d19da01bc0c580bd017602d4022863b0c7a09340df81cd079e347c6c3821100560fec8c7481da2ea408c0d3863b0c8e46341b1918710b2462c40e8cf51a5e34c469486612321207605d8b3b103a0854108902e9677191c0d38363017602d431d863d037e070459d824d205e198467b8d4523230d3c2478b28903b0ff40c5804500de207288bc24f056921663239023034e0d8c1fe822d031633746728cd919c2198410a834f10b2445a8c3d023034e46341fe822d031601c48c38cdd19ca33646708215069e445a8c6c3fd22ea08b431d918d009a33748c88fbb12994646116818b017a02ec05a80450c7a09347c888ef037e321c66d806d004e08448c7c0ab2227412435085450f8a1a24889518d87fa45d40c5804500de02ac8c3918b0d4e1e9c3b786a10f8a1a5481181a7017602d431e918f0cc246342478d4504923e441278b0b1929463e03780bb016a18f46a182491f22093c5858c90a31b062c270518b817a02d48c4c63b079d461e1fe91750316011403780ab0d4e1e9c39486a30f8e1cfc3649023034e18ec7dd918580de0ff40c591811aea123c8c1c595229a0f0a8c0c661062a0cea8b8c63b0c7a45c467e517f8b2a2bda8bad023034e452c11680bb0c7618f406680cf018a034466c8cfd1a0a342c67c8c891a023e4482a8cf722e333fc18a8595091e2bda811d14b204541268248202a29b00440b4514b8bfe06ac8a1c1a90605440e31d83fb220544b62ca8d42a22f0a3c02280cf01561a843e287050571444e1c8839300ad1a7603f869d0dd143fe02282110056014a83dc0bd196b02ec2e94ca381da01bc8204b3b817602d431e81bf038a44b2585c02700fd1eee09d80cd042a0a044f646ef9aa223bc691422d831602f405d80b50c76068c8a6907b045a2cec6978cf522e645d4692911b049e0f3c69880730dde0d3c69491431f221e9c645869b00fd1bbe09d9173167606dc65086d716161e9c653869b02fa01fc645422d817a02ec49c8cb5046645c411642338c7601c403990fe845b24e40d1818b008a08b46a18cf7019a1bbc11980aa8ddf24e405e80bb052209646a84233a0f624e467b813b222508b683d81a32072062c0228233045a1eec09d8cfd19460a2401380ab0d421f1434a807f049e095c3778cf2845b08cc83d81a3031601141168003222e0474144909e84670314119422d809608b48a581a3045a45f40c58045222602aa8bec28904fe3552116c1a3031602f405d8045045a08cc88980ab225f0a2414582591b01444e83d818b008a444c3524ca3991205f4651423382c2013405e80bb019a03446808c8920aa44bc67f422d92720584026818b008a01f4062917d049e08b412b80ab0d421f1436882330ddf072c37781f0a2fb031483d818b008a01fc34c91138f6a1adc0914cb5927241ec0d281a3031602bc05d80451af634146a580cd027601c4144917d01561a8435287c50f6a1a5436886b7222604741a6834f000603a46ae8cb5057e05f4127807f193145f60d2863b22f345e48bdcfbb1b0d45e605e80bb07f609646cf51778b2a361a8bad14d02c2013405e80bb21b234c42ca85d31a7945ce0138029191605f465350e38c76438a8b8c3fd0ba640a28b7c2911aa144be2ca912ea2d30d3c15c507ba0720694669907b0346332c8a68cc3127233141448cbf019a062c022807101561a9c3d3872922c6335c3308339069e456c6635163817a02ec12c515f89f210828adc18b015e02ec3308339069a0b1a8a6c1a3207217fc0fe8302a297) (ReplayFast.packedGroup 6 0x33fa426cd450c7a0c54330884d0182038c4a94c4f88020c4a246c0b3058d121e0b2848f1b1e45140cc806f090e413c8894487819e03146ab8f9119290c4e0b2848f1b1e121c2469145033201bc6c180d121120c4c6a291251aea0a8414b854b9a62355c2a4c215210d0c4e8a2806f0332360c068804504fa02ac35487710f5202dc6c78c4f0c6218f414e862b052635d46988d570cc208542e48b110b963de4189854b0a9216a43d75089891e360c06881651b1e45140cc806f008a46348898d45051602ac35286a70f6a1e9c35b86e50e5245c48448d7516770be459d9181a32a33fa8b8c28b002a18f469891811aea45c41a55181851606648c05113808a18f403c862b049a34c40df81cd051e346c05582110056444a8c6c48f1b0603440b28d8f228a06640378015008a18f48278d45051602ac35287b50dca44948d5834b22e234c41768d66a2e3011481e82151ace0d5c6ab5125891e42266c783150cc218f4588504f817205942478d8f228a066403780450c7a18ac1268d31037e07341478d1b0156084482741658c763eec8b8816500de01146c3918d080a463c13e829905460a9414f8d5d1a6e35ec6a580cf038a08540cb908907724492844c405008a42228c7cc53231b45c46c3806f008a364406883f3188e02fc13e829905460a9414f8d5d1a6e35ec6a58215038a065c8444d6d86ae35b2116c0450c7a18ac1268d37039a0a341168d1ea2e3311c247819902ca01bc31d8fbb22e145e606780c5191d45c614f82a3053209f405f80451a8a355c69880cf042a071431e85cd0a8a412426b8b10838f071c05550b58e8e1072844d1232091311e20785d292a7355c6a2832b0c8e192431e80dd19fe0d8c3fccc9504ee094c8c744898c9218f403c8249049a03040e6895282cb058c0b28c470912422415287f91af5422666980150c7a1fe46bd834b069a447c68244898912422415291aaa113422485a40a384a2028a85ac489091e311c0b280150c7a2cec6ba82a506960d3488f8cfe988f058c62387f9216a35ea3fcc06f0c7a0c546a580790c560a7c3fc824d1a6e361c0df81cd051a347c108917118a636428b8c04501a20fcc8248545081e175a623c48923560a942478c472113102c2e94c479aea0bbc6b34489891e058c037863d062a46a403c862b053e09340df81cd0ff2314c244495381ba09ea3fcc0790c76102c1e74489808a360c6988d1b081e03441fa828d0422175c2a29048876b101412cc29f0ba508b605582110056071e352868d00ad005605d80bd045a071c06280d1002a321c67490550ba6463200ac1c7019a1fe400a82ed19f500560e380cd018a32240688d0120aa33fc3fc893919ee41ec68585950c7618f467e8015062a2bdc1da83e715cd00560e380cd018a32240688d0120aa33fc3fc893919ee41ec6858595019e33e404c822d211a33f48b883151a0a06a465f80ed002a33cc0e5826d21110056022802b0386005411d41c78ff202f405d863b038e3eec12c918c838f071c11687f9127242340c580bd0176011431d863d12a606ac0d4912f20f63eec62391790d921f1c35180ab2326447418a8afb15ee12242df8d0aa2f305a40b580ed062a332a623c0bb017a1fe40d5912f045a24e4846818b008a0cdc62380aa92a71fe449c917920f602ec05e912f0e160a2c4a95179a0f61fe48bc81c7045a24e4846818b008a02ac8cf82ed034e1c2c11687f9127242340c5804501561a8c3e3873f038e18ec8d38fbb234a004407683c31999469667d822d0ff224e4846818b008a02ac35287b50d6e46928d3c7f9127235028cfc6a30f8e1cfc364908d031618ec0b58169002245dc18a8d811f760f0c6ba51778d4e1e9c3b78d4319ee352c6a8866109ba13dc6a4508f8cc245da355c6ab01552cee669848f1999071e3fc818b017a02ec31d81c7035606a4897908f22c63eec12c911d062a464c2448b3aa327335c1fd8ccc8913011424451639272096419b512fa25e24e46a182590cb9423e0e381a9045a1fe449c908d031602f405d80450c7602ac35187c70d921bd47dd8259188e458c0b3800f01da08ec8478cd6a2c7071c62386a50f6a1adc0d584cd0316059418a919319f9311e35287b50d6e1fe449c8c4719ed2cee8818d0a866f44141fd8d50846b19748d341c7845a1fe449c908d031601148d49179038e06b411a870b051602ac35287b50d6e0cdc66991951a090cde3fc8939235208b40e381ad046a1c2c1459179211a062c31d848f1f7633fc666813b20dd08d68b187f8838f1fe48bc8939235208b4846818b008a18ec0d391ab062a0a2405586a30f8e1b2437a907b02ce003c11a823b049e071c59d8d9e838f08b43fc8939211a062c02280ab0d4e1e9c39481c7015e02ec24790270cc2467c19b5179817a02ec31d85d3228a45e2813c63b204d46ae31d8d7b1f76123c6ba51a9a20a123c6a551a79a860a2c6c05193a346464a8d2d1a31991138633084e0a347011409d811ea34302bc05d82c2a33f0d3415f518d8ff224e4116916f809a328e4a68cf0878716541e14c47845a1fe449c8cdf031601140d4919519891976144916e8923192c0c244898276328a1ddc4f9188d0ade1768d6c83931a343a541c78ff202f405d82b7038e355412c8008838f0adc05e80bb038e42642e98d62838f1fe449c82b71a7e)))) (q (q (ReplayFast.packedGroup 6 0x1cfa003c00708260054325863b0c8e1bbc8a04c8980f20a4c06043cb80f60f2a377c40d000f059403780450c76001c64c86ef1af606647dd8d751a2e20742a580ab0d461f1c364873f19120ef264cc63b07ea0fcc8bd46ef800e345c40e806f032e011405586a30f8e1b240cb816500de40940b5863b1f761a8c3e3873f02ca01bc3778c9907871984605422d81b60302008c04501561a843e2868900ae0014824400782ca01bc022863b0c6202e405f83f1045a35ec62681991f76103c6ba881d0a9602ac35086a30f8a1f1c34a86c90dea1cfc1de80070022004c1b3836902da0f0c6a183170b2a301c11b83c10cb616bc1e987ae878718f415b82491922093c1eb8082877b0f0c1de8d4307ae0adc6484c999b0e352c1de82b707ae3262116c04502ca103c1f8806f032e207405590870d4e1e9c3b7822d072e065c1f884e11b2d08b6812822ca10f1a8c3e386c9032e059403790298dde05ae18a816a845b18ec7dd86a70f4e1dbc35187c70e7e059431e822d0dde0c541c48ad6845b065c1f880bf0172059403784e1045a361c1e18d4aa04b1a8c3e386c9032e32260b2806f229919ce20986470c96143c0b2863b0c7a367c68586ef09f240a20b2c01502ca409433980c3019a033c06280d119fa33e4644829700ea3404681c403018119ce0b28673210e340c1508d3b0011421e339863b02ca00548db84f102c2192c28380e3238a46b2339c63b02ca00548db84f109e6058402591c10b7246f48e591b11f76119c68490b119a242bc339910321321eec8c946738b7201bc02280ab0d421a943e287b50d121b4435b8673053a473410a908700a6428c66251cd99f2331c863c0ed234519ce00a804b0c7a0d2c863834d0ce606f467c51cba37a059400a91b702c2192c80682972393038c8e3c0c1238b01d40c251bda38216e4812863b237a470e7dd911ca38346dc812854b21e2340a8dfd0f10a95340e0b29025236e18ec00a84f109e6012c6bc8cfd08ce340c0c68ccb01da468c83b86b2a37b20748de500d8c7640328dec165204a01bc0228467199635e40768195027e41b28ddc161031a342417c8cfc879f01ec1e751b98e8e10828dbc40d02c946d64e189c70b76273a8d9ccff223e33328d8c285051e34a2812c165002a17fc19590250186033406780c519f2322403a840d235a3e428d7d0cb060546b614a80c0a35333dc15b8c88a34f325c15b8d46a04b18ec7dd9024a3130fdc844cd1f204d410603d9188a04b409418a819702ca01bc022908908ce33346c280ed027e4102844d02521120c5431e83b9161146361a78acea30343b40de5089a04a0a240cb816500de011405586a30d4a1f1c3da86c90dea1adc8c6908908ce4604666518da04a0a240378197008a02ac35287b50d6e059420691a71a3e46328d3c045231e03b408f813f1b39469614a85d2a31b46340b2519f8b9a452e02285452092085410c914aa31f119c66b50fb832e01bc87d518d8656445e2ff8f90a14f02cc05f82c2a1130c54144819700de1654853504f880610446ca50258c763eec0cb8165002a272c812904f07f60cdc23380790c56464c8728cff0f7646346ab504fa04a0a440cb816500de011405586a50f6a1adc82789391a93119c66280ed023e04fc6a4504fa04a0594827918f02ca065c148806f008a02ac35287b50d6e422469ac04508ce330c076811f027e34d2844c0790522011405586a50f6a1adc35087c50e0a18f42338d5b042a422488b824aa1131a943da86e5008a42226adc0451ab6331c09f8122a333085415a518f80f2059400a918d852645c6325863b0c8e103427880c101c6144a827c29100de065c2339196a04b05944e5832b0bfe354403c862b1f23119c18146ef8d4a1ed43728d5100f218ac69e832b103a01143778211038208024e5c4111396347e15185d2939710440cb831312f2119c12c8d251a9234fc662813f042a27b24bcc283051a34a2189c4111a2d059631d8fbb062605940668d04856f0a4c7c8416582ca0c4c6cf8d8707f6413c6bd8d1f1a9616544bc82b71a6d25e60b283131b3e347c6a5806f02c218f46b68d5d042a272c843902512f135b600a863d052e35b41a54d1f80de011431e80790c560a7469b824d051e06fc0e68d1f0422080437487710d5202ac892c18d1a09413e0b283131b3e0fec0378045032e0a4405586a30f8e1b2437a904f1272352c2ca8315214d413e0b283131b3e0fec0378197008a0a4405586a30f8e1bd469b904f1a96165418a81c50475413e1898d3702ca367c1fd806f032e011414880ab209e357410a80790522444e05586a50f6a1b9431e8f79049e092c844c1bf0401413e03c86a10f8a1a54189806f0c7a0a4c7c8824919322c2e1278b0a9b0342bc696484d80f60ffc07180c08a971c2c6c043138c763eec1894487804e020a189c48f02ca45140cc806f1b1e121c1898d45109a35d4150829712a6152a627c4f309bd21360b2848f1b1e0c4c6a2848704fa45140cc806f008a21344a980aa909b198418a819923310c4e0b2914500de0664243827d008a123c1498d57019e363c14e8d750cc20c4c4268b3b8a8a3e22426c0ab0d521dc43d485ca890f0c4c0b2848f1b1e45140cc806f002a01142438d450516313c4268d7512a602ac35286a70f6a1e9c35b86e50e522cec8b84953819a) (q (ReplayFast.packedGroup 6 0x34fc2ca8af7180e269c18b8219042235846a983a516aa014448e83091542301416e861721a51c4e14e84888cb70f4c1958089000e35642dc8405237d0f4e003806f008a35540cb8d6d1ac60a4405586a50d4e1ed43d386b70ede35546b1819702ca356c2708d5c811317fc04483f107ee0fcc64c9027231243c47c842358c76425a044c00702ca18ec6a48235001202244d483c3842a3602044c0071a9208d4004808906ce01bc0b080451a520f0c055819920b2119c6ae43c3808a18f435287b50dca0f0c69f8079053a093481781bf042208021e1c63b1f76355c0b2888e846b35240b2806f008a18ec31e8d9d127208d4650819701561a943da86b70e260f0c57c83d3062a196a389cd491b3a24e40b28ca102c21c4a6cec3691a922074812816500de011431e8d9d0a9634bc65083bd042a01e42a28f792092093c88c4d9d9a922074037804501561a943da86b70d421f14382902502ca18ec31e8d9d0786302c57c832d0572085469a8d369b3b352440e806f008a02ac35087c50d12409469e82152112015c1cb8d9ca11300148034ca18c76152c6a18fbb1941401e037804501561a943da86e5042a0802389d0070e250f0e31d83c2a04b001c6a4806f008a35546b18197052202ac35287b50d6e356c8128d5c9ab7119c6ad5025832e01bc022829101561a9c3d3876f204935266a49087881e43c26a4cd491b23103c68f4d499a920da60cb819506d135266b6840f000e01bc6a48d2f04b20a046b48d429a9335b41418d491ada103c2e685d3053e33ec2a983991a9d35b6003806f1aaa065c20782591a3e34fc69489791ad307148cf4d49862a1c4a67dc06f1a4a08548918010994335d4447c59518051c4e0b286738c7618f457c43bd8c76302c60185bb17fd0d9e40e91b1011107ee0fd82871a51001e0b280150c76001c49c829506ce0fc41de91630ba619cc2a583fb0e26038c060888f0b7e2212339d14502ca005431d863d0ce60f4a389d0411b050ef61f883f707e642221b3c007077a0d9c0038295127201bc0b08015008a192c31e871306960d3417c8d490ba61c2c650828b01561a943da86b7239233ea650ccf7198a04ec0768ca09a9301bc0228d491ad20a2c05586a50f6a1adc2008cfb808a34048ca8cce8e270d9c0038295127205940378015008a35b42e9912f01561a943da86b7189a1c4c67d8d90989b35dc2a580e3109a31340604cfb8c7618f418a8d6b108233ea6c8c63b1aa2350c6a3866101c6223c0604d6d881a103c6a48d6920520f4c6b5c63b0c7a0c543308afa9ad3103c2008d949a9310046a34cfb8182038c6ca4cc9882210146c84367800e0d9c1dec19723750da66b3846719950d9e1b38007052a0be4176832b06d224e41de90ae86cf0da4003829502ca01bc00a80450c7644bc05586a50f6a1adc1b38d1f0e26152c6bd8fbb22e231368518d748e270a5449c8165002a18ec31e83d30cb619ce18a884122e1196e0228d4887a718ec31e8d4b1b3e3eec18a917f1b0d0d9e037804506d2001c14a912f01561a8c3e3873f1272059431d86310c7a0f4c32d8c4d1a86152c7dd83671ae9196e35387a70ede1334003893902ca18ec31e86730cc22bec26e831509f233da1e9c369234a001a1b4c00712720da419582ed23760be4207870b077b01bc0228d41051602ac35287b50d6e3324389813b19f50da61b4840d1acd0da60038939081e08d40b2806f008a18ec318863d01561a8c3e3873f1ad231346a1854b1f7610346ba8d7b06cf16541de8af7180e0f041b38369062e196c1e983d50f5d35a60038939081e08d4037804501561a9c3d3876f02ca18ec31e908709c235a418a8af89ad310346a54d67832e06646bd4007802a17fc31e8007052e0d2c1ab82ff1ace0fc46b48d17052e1c2c8a283fb219621342338d869ad30fc4209900d1931359e00381651ad635b468b870b0c7a0a5c00a834b06ae18ec6b48fbb01c6359c0608079110a16546a04d6d9ad6001c00a81650c9618ec3238413201a143c6b68cf51a6e423e27c8bf09adb423c14b832b1ada42be2e9854a9adb42c42098015052e18f41a5834d0c96191c28790af1ad942c600a82970c7a0d2c1ab8cfaa15f01bc022828f01561a843e287470da2059431d84f917ea2fbc0de85bb218a01448af4d6b800e005414b863d06960d5c6b5818d19f535ae20780070e1618f414b801506960d5c6968015000e0a5c31e834b06ae0d340378045051e02ac35087c519f61b446b581b6a11f06648924b0b850e40f2003c63b1616001c1f88d172385001e0038b0b1aee01bc022908f1af633f4201818d1a2e207405586a508ce1ed466586b7218d423e0038b0b1aee038c0b2806f002a011431d8199211e345c40e854b01561a8c3e386c90e7e3eec6ba90a301820a4c8c18d42a14718ec03c912d1109423e0038b0b205310046bb4b0b8bfe2c2c7c8863b205245148c58d9ea0530fc468b4b0ba22e2c2a6cbc14703712c2e0cb806f008a001c5858d17103a02ac35387a70ede059431d863d1f76365c814831515ee423c57d5029802a40a46c88d4b01c63222814c197204b05942704d97832e01bc02280ab0d461f1c364816520512c2e0cb800702ca01bc022863b0c7a02e405f840f103a02ac35087c50d2a10046c88d950cc22bec18a8d47234e2c2c12446ef8f8e) (ReplayFast.packedGroup 6 0x312e05980bf000e0134163834d15ae312c2ca91b29897335c88f8d0a95af331488f8cf6929b001c026801519d233c4426894c9397001c3548981009e02fc05c8489002a18ec31e881d139640e40bd802101ce03cc1268fbb02d610041e149cb880233a24c0c0bf0172001c02680150c7618f4201904f081233a46c1817b0b2a00841268d468d5302fc05c8489000e005431d863d081a013c4e589390cba260481c817b004203cc106854512721974003804f01a20fc402680450aae0e2c56b807101561a8435487c50ee21a243d48c4b0b2a466c33085ca989703440228cd71976368c01481370732015256bcd511a96353c330839916ed272e003840d009e122440e80d1017e02e400a863b0c7a260481c817b0042039c079824d1f7605ae1f88007009a01140b5807101561a943da86b71356165466690f7196126ae0228cd7134f43dc65d416b87e202fc05c8045009605ac03980ab213643e24c0c0d107e202fc05c8007009a011431d863d19e23eec4a68ce711de0adc124807319b6321c12780ab00560f5c85d8082911f40e489447138336335c666865b8b2a3312244c299188d0f861468d24866f01dc0bd80f3066e03021e1c0cd01a2340219bc0db03110c5e00380150c7618f46728d4302cb01dc0b2416b800e005431d863d19ce35140b2d0ad02f5013e0cd819f19a640e46764007802a18ec0b280070186033c068816b062e45e46ac807520aa254c1e1870b001234a420087131a7e16544d3804f04320cdc5aa43c3854a1fea18bc16b000e0334858416b800e033c0668cf902ca001c0b5831701a200541f082952052313218bc3c3062a00540b28007019e0314068816b062e030c1f0863d0c76210420091ac87c30f0c0b28007019e0314068816b062e18ec1f08c910a9634bc82a8d750b2a269c1e1816b0a96059400380cf018a034418b8c9120aa35d42ca863b009e08645aa83a51afd0f861e18165000e033431d863d062a2bdc7dd910d0c7618f40b283c3062a05ac69e897102ca001c06780c501a205ac18b863b0c7a013c10c8ad7074a368a1e1c007019e033467c8007018a03348d443178c7618f46ac8d771b2a469c18a8af70b2a12220b5c00701a2033c0618165002a18ec31e816b080a345c18b91791aaa01d418a80c1054634a44b88007019e059431d863d009e086456b8337874a35820b5c00701a2031406780c3002a356464b829900ea022620780c0800f059400a800702d60fc4054808907861c2c00483d30cb643943898337042a0f821e1c08902d60fc4878408982d6001c0b2863b0c8e18f41e1808907a6223c18a8af715f616fc1b18d0b11870d3c565488f82d6022431d91c2811305ac0448679854619e2044c089111e0f0c0b580a70152011446190231a5e35ec10a8cfd08ce332c07691a30d721e9c3738c4a918717fc7c888c30c7a18ec0b283c3062a223c69b821512e1230e0b5888f21c608541e183150c7a059431d8970811305ac1f880890c7617fc68f8fbb1b060fe48d7488f82d60fc468f800702d617fc11a83f90c573e446ae43c382d6001c0b285ff078645141e9867307f60cdc03c862b1f22466a339c63b0c8e152c6a880790c5634f41b18d0b042a0d3c4c0465b82d6022431d8d9507f612267dd8d8287a742646b143c382d60d9c6a1910507f2272c6a5436787e2096218bcd591a7e0a7c244416b800e059418b816b0cb61c2c004836707a60f0c1f0c045009618ec31e89711356269c2dd822f0b2a230a1e9c00702d6196c00483670e160c5c044816500de058400a80450c760f4c33987131a4a08544d589a70b76441486483e1218919ce0b58089062e10041e9cd47053a0f4a32dc16b054a022418b865b04fe19cc629806f1a660be466780ed032a1c32339c3170cb609fc0b582a5011201bc0228215207a1ba43b886a90156066466485d28cb70c5c044816b054a35c41e9c0150c7a0d2c1a680451a8e01e43159057049a34cc12781bf042a0a04842416b862e001c0b2806f008a18ec1b483d31272461c05586a30f8e1b2439f816b0cb619cc2a58fbb230635d2339c3150ce5196e1e989391a820f4c49c8369062e001c8c3893900de0bc48cb416b81120da40378045062e001c1e98939230e02ac35187c70d92223c0b5865b1aed05ae0b2806f02d5223e49c8d470cb7101468f43d381120da418b806f008a0f4c40e80ab0d4a1ed4372865b111e35dc697821518972cec859488f82ca207431d863d062a2bdc86c888f21d234f2447c045042a40f232dc08906d201bc02283d3103a0c5c0038165002a18ec4478d77205234bc6a18fbb091208546ba80b11f1202ac35187c70e7e17ec2a2856120920e9432d488f86d201bc02283d3103a02ac35387a70ede1a943da86b702ca312c69e8d35111d312e044836900de01141e9881d062e059410a8c4b16764312625cd95218a15141de488f89c234da1e9c369000e01bc20783d322fa223c6b48d2e911f01bc02280ab0d461f1c364816502d50f4e20783d304b2350a1e9c3d306d2103c18b828304b244146928cfb072601bc02280ab0d461f1c39f840f000e05942e985cd0162452c32dc4350026416a1e9c317011218f46998d471aee0a3403c829f049a065c0df9006862f02240038165002a18ec31e8d5918960f4c32d8d63001234a411a84010e26))) (q (ReplayFast.packedGroup 6 0x35ac57a84f91a1508c6003863b0c7a31c46398c7f062a165457b84671f1503be0038c5f01aa31d200acd45091235441fd8d250092001c63480df19be0054846864b19ee03bc05580c7191a00c40fdc18302d7053403040ef88ce35441fd8d4b091e45da026c03121e5005600a8289050e34ba00ac3e11a85002627c84da800f18f400a816b01de0134150834b069a0be400380091a1208c420483368013001c026800902d5001e0b5804d002a18f415082ed0696191c1b281fb02d6013400a863d05420be41a5834d12720cdc003823108221c2a0fdc16b009a0be449c80ef21221acc4a6404d8c763eec0b580150c7618f40fd807702f6008485581fb207205ac11a870b000f03bc003804d194a165486f423582d6005431e82a506960d3469d82318c7618f403b801502f6039c81c80ef0462447c0ce8d04846332fc0c98cd283f70c5c0778097014a05ac0038015008a18f466e8ce1042a07ec03c9057053a0934127834b037e3eda0fdc16b210e2532004c235001103be86c816b000e013400a863b0c7a07ec49c82a106960d3417c80ef0786254c2a4807702f6312c073914915ae165438540ef82d607ec15082f905da24e432e863b0c7a199c03b801502f6039c0b5834b069a001c026804b15fe03bc56b823111cd199e623894c8cbb05ac0fd80150c7a0a84176834b0c8e19741b2863b0c7a01dc00a817b01ce05ac15082f906960d3449c8045066e2bfc56b80b307e201c483880ab0ce632fa32ec16b03f60bb40038ce283f705ac2ff81fb0a9240e462585bd8cce0d5c17f4549819a001c66c41fb82d6005431d85ff0c7a152413e834b069a16f403b903902f60bfc01080e706ae09340fd8ad68b7b18f40b5801504fa0d2c0038cdd0502449c670454982d6005431d863d0cba01dc0bd80212156152418b816b000e0134022804b0c7a19e43858c9707f643942de85bf220a08544bf822f217919e62a483f121e205aa2a4c65d02d619e414e854900e201cc6a24549800e013418b816b0cba19e414e82a5192e1c2c02280ab0d421f1434486a90b2a152469846798c7618f403b801502f6039c010903902d601141a5824d069a2bfc56b807101561a8435287c50f6a1b4435b81b7023a32fa32ec31702d60cac0038ce119ce337432e83f107f646fa32ec215000e339c039816b008a02ac88086a520e6337a18bc16b000e00542ff863d052e0d2c1ab913305fd05ae31d816b10b2001c0b5913519ca18ec31e8077002a05ec0798caf026e039c18b8c4b009a01cc32e8d2f1272350c4c085950a9619e434a819d1af61ace2088d1e8d2b011433980aa8cbb001c0b591350cba063c67e465d862e05ac6aa8007226a339431d863d00ee00540bd80f3195e04dc62590cf0d121f1435980e7008a047a0b5c63b1f7605aa11ac40b1a3d05ae003804d190e05ac49c894d20721c4c643816b1272253431d863d00ee00540bd80f301ce0c5c6259039000e013464b865d008a012c3238235204e33346588d45026e01c433980ab0b7e0d8c881834f02ae23ca339c04520d508d6643816b1272253431d863d00ee00540bd80f301ce0c5c6259039000e013464b865d008a012c32380730cb608d405583fb077232ec09b83631a16055c1a788ea846b001c02689390cb6011435287b50d6e08d42ca8c98846b1a943da86b7008a269a0b5cc87062e2074654903902d6066c0c88cbe82d70c5c643881d195218ec31e8077002a05ec0798c4b207205ac626823482d7321c40e8317195201dc81c8c4b0c7618f400a817b0042039c079816b000e01344d5822b0d2a0f4c1fd83b90ce51a5688d824f00e618ec31e8077002a05ec07980e7189640e402280ab0d421a943e287b50d2a1a2435b89cb195645cc6618ca700fe04dc645805304d24442655c073008a02ac35087c50e0a093c8cc49cb808a331c87b8caa935718ec31e8077002a05ec07980e72072272c4d54ca9800e33c44a68ce119ce337403983fb1952066c0278467197932a610a80cf00f201148894ca1869e06da64cd0f71951196e32d8cd6992f355c69f85951ac505ae31e80bf049a05aa643c40f1a3e103c18b888f12f2001c6708ce719ba033c10a8c8708ce32f4675819b027e27b2643c00704b2337c0e2807319c2033c0278ced22ea467a245c48b090a1eba626cd31199a32c410a813713d9312e06680cf19f11aa631d863d00ee00540bd80f3207234fc6548cc50d5234924c0d17d230e34fa354c137219d0c5e003804d0c761224354854b062e165442c43178d520c5c1498d428d53122400a863b0d52260449c8295066e0f3c4a649818c763eec244881d0d52001c0268015008a18ec31e898100ee40e40bd833701ce03cc14989ab189616546988ccd1962071409b81210d721e9c37382070a8a151c1c883a11b15312e81c8d45198a066c4e549ab808a335c6a88d3d033607144d586b90f4e1b9c103903d0a8a08641c883a11b45272e31d863d00ee00540bd80f301ce40e4003804d008a01cc1fd85951952331409b811d0d721e9c35380ab019a33da4c0c007002a33c466e894d00f223bc149917119b633b41088661139d0cde325863b0c7a0cda4a6c00722dd1aa624480070d52260402789cb1272197405f84891272253481c863b0c7a02e400a817b01ce0fc4625884d0786333c6a380710e19) (q (ReplayFast.packedGroup 6 0x124676917501561a843e287050da20d3c1719169000e316c070820f042e336c7cd8cee85c733b466c80d3000e316c67382e30c9618ec323864919d2143c27c8b1f037a0edc0998b17009a0fba004c367002a35d40378cfd031a002488e83b50d5a35946aa8cfd01a634bc024828101561a8c3e386f50a96001c63883d301c20ec435480651a86005c26e46ad8a963554069818d1a5e0a04024806f1afe085c2a390c48d530a040038c710c9607142ca823704a2094c68c8c91006a1a96879865f82a6060a1e9cd5519fa034c69780490502152c32383630c7a0f4c03c865f0492093412781cd228e3de232fc0bb017e40321e9c0d300920a0405586a30f8e1bd46a181c50b2a08dc35689c6876b152c6ba800718e235ec24790a3076a0f4c26e854b0bf615841de44dd81c2192431e83b11f36019400d803104f6092a1e9c00718e235d46bd848f076a0384209854b214633f40c6806f1aaa034c69780490502447405586a70f4e1ca435187c70e7e1b246a182a7230a40a406043b59af633f4325863b0c8e35dc287908e8013355467e8d2f0502001c6388009076a03841d383d307c234640e08411031a01242e685451af2119c1018ccb0dd203b409e87710d76047a1f0c03500c90f4e0038c71041e019401a8d18876b104465a900c801333f40c6806f1af60fe42478009076a35540698049050202ac35287b50dca350c0038c7101c210146aa8281009218ec324863d0b9a2be46018545045e42cc51a8275042e3e6c6bf400999fa06340378d5501a601241408d7b07f202ac35387a70ede123c0048d76862f18f46348315062d0d9e1b3801512f217fc26e83d31a62355c67f8049069e034c35b91431b0d0f4e26e85ff2286191c00a836306ce001c32f8c6d1a5233e41e98d631aba01241f046678c7618f45658acf091e16546cf44dd802a0d9c4bc819700de001c31d84dd18e634c46ab8d8f19fe01241a780d30cce1adc6c3849100fa1aa4278902b0dae1e9c353907d01551aa61f886a88d6f33fc0cb806f228a02ac35087c50da206ec27b8d848ccf355c67f834f0c8e0d8c31e8d450c570c5456844dd8c8e00541b38979032e01bc003864b0c7618ac26e865f0922199c67a8c5f1a1600c406c87f90092440c03c863d017e100c1248d01049e09a406b8cf3041e3de2333c979032e01bc31d834f01a6199c69e90e5081a13c481586d70f4e1a9c055804708ce330a333c0d3069e065c037863b0092199c1fd80ab0d421f14368902d0d53012403c863d017e100c124824f04d2428481b820f1a39199e02480d3069e065c037863b0cce13c481586d50f6a1adc8c780ed0249199e02480790c7a02fc8278249049e09a4818820f1a45197e323801506c60d9c248865f000e18ec63f8c5f1f1631e41a7866116511376323836312f2001c325863b18da34a467c83d31ac601241f08d5d09ba00c406c840d0ff1137664780c721f6119c66343e192f2065c037863b0bfe123c33083e116520c0c0a88923036a06c426e80ab22a21dba315c647002a0d8c1b382a70c56199c33c849100ea036420680c08cf3001c31e8c7f18d2317c2ca8315231918ae2ff863d192e27c46b18b0d0cc218aa1b3c6790c7a0a7c03c824d039a0924127801512f2065c03786a91a62355c68d8cff0092083c1a780d306ce40da354c0150cf20a7c84a864900f20a7c31e8249049a073413d824f12f2065c037800706ce1aa420880c101b21c4c63646a98c8e0d8c4bc819700de1aa438980d901111c4e0038c6718be435c87a8049069e40da354c0070c9618ec323863d18da33e46ae80d9091e0304202850f1ab213e458f8af5065a2fd233cd07b002a19e46a28315000e31cc6ab864b0c76191c1b18cff069e1aa406c80310e2610443fcc4f11f0a144a389c63b0c7a2b2c569864b0c8e361c268850d15991aa66a28d570c9218f43fc46798c8e00541b189790cce124433c83150d52197c003863b0c7a317c86b834f159e2b2c1dc90fb08ce3162354c0150922001c32f8c6c8cf3001c32f8c688ce71a9c05546678c8e00541b1865d0922197e01885ff07c20c0c0a890f28cbb001c31d863d18d231b462f8f8b062a230a245c3f321c10f862ff82fa86d30fcc05580d701aa33e2189c6470c96143c31d8d3f19ee352c6a3834f091e13e458f40158bfe005418142b7800e192c63f8f8b18f235ac63482b7030900560988014846b123c6b58234802b17fc1818313000e316c31e801500f20a4c126836919c50c4e1f0863d002a01e4149824d0036001c1898c710a96037c06091710cba46ac1de431380de0f8431e801500f20a4c124824f056e23bc0cb854909160c4a32ec0df07160192189c007062631ca2a4c0e320bd122e00a80790c7a0a4c126801b01be03041c480648627001c63f83fb18ce0124189436981be0da2244c0e31a050f8600a840f0526174a1b4c01b21dd0c4e0038c6718ea318c62a828d005e0f5c065804f9a1e020a00ac015009e0da419b404f87c23394189804e87c30c4c6b343c3800e31c48d583c306230e9c85c8064802b17fc00a83028463197c188848a802b00542448231066d0f0e6bd8cfd0c9618ec323850f1aee13e45f742359b3e192c3238234846308c406f81fb8c9642e40fd42358a1e08d46ca433799460b8a18bc595161108d631d863d062a) (ReplayFast.packedGroup 6 0x1c4388478987ea457a3c3c28322d113861fe84e08efb0aa4884477b8c663d923b9c63d1f8100560c780148ee3063c8d1476f831e1eea243c06d090d1da631c90668c5b18cc3164057808a015a029c04500a50156022805480b3011402c45a18c6a16822cfc6350b3d166e31a859a8b3318d42cc44978c6e125a249c637092514b6305852c8a5f182c297416780de059a100c0490401020e0368082846f01c411b416980de05a20b6c06f02d901fe036807e840f012410342038092080a102c0490409049602381248243011c0904123808e048a1e0c07307810206036808085c3183c17042df8c1e0b7a172c60f05c9115e306845688b7183422d44598c1a116222ac60d08a90b7630782dc847701c411d46218c121882331c6330cc50c6631c8318893318dc24c44958c6e12523afc6371ed50c7e31c831e863b18e418e431b8c720c6a312c6090c49114e30684528ccb18cc33246698c6619a211cc071047114c630585308a53182c294452b8c1614aa3acc7bd0f611b063de86c08e9f1ef43c346ad8f9a1ab237ec7cd0df91b763da86dc8d631ed435847458f8a464239dc7c50f411ce639d87388e471cec39147198e761c62381c73b0e051bc639d86f08d8b1cec36247438efa1dea39fc77d0ed11cb63be87588e571df43a247298f5a1e72393c7ad0f251c763d687428e271eb43c447018fb21e5a37ac7d90f1d1bce39687aa8dd31cb43ca46e58e5a1dca36fc72d0ebd1b5e396874e8d931dc43d446c78ee21b7a35cc7a70edd1ade3d386d68c8b1f5432246b38fa61912356c7cb0c891aa63e886448d4f1f3c32246a580922c2a351c0ed008e406a350c4c91fc91a7630791208cf701e47e3409180ea02422a1c6130a850f2603d83c8849b01e4126424580f20912123c079048d092603c8248849701e412543258c7a0c92314c6110c51118630a8460894b18ec25244a78c76129a254c63b0951128e31d84a28c5f184431743278c7a0c9a191c63d0645047e1d9811e866f01e419b4679806a3e52333c00718fd197e0038c768cbb001c63a465b800e31ca318c00718d918ae0038c688b7b001c6334597800e318a2c9c00718bd152e0038c5889bb001c62d44cf800e31c2248c00718f9122e2d8865886771c54188c7ad0e010ace14180d3069e0aca171c4f1088e12a2118d0a503f71dc4395417b851a065c18a903d06761b943da8726823f00242ff811f207216f208fc17b023e037c2ff81fb05fd05ae019816a82f70c5c08fc0090c7a0a5c1ab86f3069504763e286c680270a04064903d04a61a72004c0092072004c2ff82fc815701b4064825b005e01fa009c009000e0c440558c71023a35e40048161226a33f46578135002635546ba800718e2441c0c7804712722604325818906d203647c28d768157004c0048007015631cc6ab8cff023a034c1a79039199a32c4074800718e61244099804719fe437c83440ab80260c4449c864706c60024118811d0156069433d40ab8012004c32383631272260411884910266122c0cd8047220e01dc325863b0c7a05ec0c480e701b2019417180ab023d0b8e1f880c105460e9c17140ab8d721e9c1d386a70155122e0398013127226043238363001240e465f8cc7069e122c2678d912325122e49c88551b22196a118d039000e31b486b8c5918be066c1a7823118ae03a409a80072072316402390688463001c6348c6d188a18ec31886490c7a05f40798c5504ee404412989f913ea06944fe89e70b26165c1188c7886d3034c039848b09f641dc35040ab80e60da40558d5901a63402267d039197e331c0c880d3069e418a248d1070c9643cc0c4411d81e6054c8a79010802b03a409a811c80270c440098014877f037c0308295077d004e00490390bfe004c17e43d384f20f0e06d82c680270c4414a801301be441c03083bf860a0b1a009c311052a24e4004800718e631a46c88c7f0026038c0778c790cc20b1c2ca83fb0512001c81c8c59008e317c0c88073060a0f0c49d80ab026a031c62b817d18a903be03b81a50911004e003893918d216541fd8289207231640238c5f032201cc14a8c7501de02ac35187c70dea1cfc1e1871d049e08dc00981c3077e318c1eb90d118a90f0e35387a70e520a240038c5f032201dc1a683390cc231e40d29170866f18f42674317800e31ba188c88f001108d60f38f768013002449c82351b220cda15bc2950aaa173a11ac235000e31c4325849100621a946b242358c8e0adc1b18009127218f411a8d5719fe35141a7862a846b191c15b836300120c5c11a80e106210ed60e581f68627049c07f42e387e60fec6ca423580120adc3238363062e24e417190b9046a192c2ff831300c2119c32f82fc8627192c31d8647015e02cc8a04235862608d418a8d5d1a0a0d3c33343179272001c636865d0d6619e215bc2b700120056003801518e10ade15b800718e6005400442b780120adc18b801581be0a5400a4317800e31fc0038939062d0ade15b8009052a34ea15bc0091272001c15b8c711aea350c06f8d910a9616541e1436781561a9c3d3876f09b50ade004829505c60adc06f8015858e037c14a89390c8e19241b0801506ce09e4161436781be0c1482842e39b22002200ac035060a3ef2004d117002a0024672864706c633744bc8ce119b2034c67380730322))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc1ec50b18882181a857c66f0cb1342601980668eb7161c31444578eb6115c2f685f10a5e416c16f475b8eae1d6c38987191a1142b62f782e0a157146429450a38bc6179481850a1898a143a84fc4471a86128a385c70b054a173a84dc6170c3d426632b9097830a060c01c809099ef3f3c3a78cf705bd425625684d1092542462da808f04ed423e1ba80229f53183c7d4508d9de63c042ca8f0aa11319b4314508780ea01dc0c046e18dc2015a842c25b1c9d41f60f28530a0f719b480050778a2e182c3d7507580f601dc25f84a6a0e7356427f50718852144a836c075003a005c03b8119030d41ae26583eea0d31ee47fb9130927724ec0de506785be418638c87c31fb1404e03a807904ee09cc2d99012a0bf14ac82dc7130e2941660808186a0af3f3c34e4e5b84ae094472d4fa99f521a7276ac7b91fee1a72722ce4504a63b523ffc7ff03c607a440247ff8ffe079441850518a3214aa827c3b70b3141261db8492a07b11bc81dc43f08a940ae03d8077097640aa81bc3b70b3d40c622a902f85be40b638c875a98c701d400e801700ee318c0c0502b888612a2814c017003e07c2813c02700a540961638272a0471aa43898528a03709dc05b80ad058d405e28f8606a027005c00f81f6a01b32d42cd48ab8c721ab244ec89d0b4a22aa803c43907dd3f961668fda9f8f134424a4fc180f601dc7dec44709513ee603a8077098a06127dbc0b7015a0b0a66cccd90d4d3e8e67f84529f370a6c0e9820c9f2b0a5480f4f8b807a02427b5c12b088211a42068c569ecb18cc2d485bb202d39fe86e83189b4719343238d9f83b2076c3034d9d8c0e076c1944d958ec61ddc27f4d9180e209fc89b4d8f87920f3c25e8cbc9b0f01cc1fc87449b0b08847844d83851a067c85b4d81827e048a26fc4f509bd35fe06d8265012135ee30d86649af30a4c1614d77880210d2122c29304c607341224d758ae22dba6b8c56b0aca2daa3ebc7d70f6d35b67ba86209ad714642974d699aae030403b83289acf39fc2ca8e889acb389c09f8e109ac716543834d61804e0f5c0404d5d807e04626adc43f1ef935663a186b29aaf01e414e80c09aab03a40768e129aa703ec8074d51808e41b20b3c1950f961b2c0b34d4f8086008a6a5c0b30162174a6a4c27f0386094411b4d47817e02cc106801b00c9350e20383909a83063c84f81229a7f166c69ec32b04560c8a69dc5e10cc50b2606d809085830b2405882c09a6f3f3c3994d35867a34ce16883229a63135c2df86629a5f132c04781889a532b144b385731565349668f83649a473d843314d1f8912144a68ec5170a55346e27f87430fbd346633686589a2f185c3114d0f89ca0f22185c66d06163e62685c74f0f3534261708d058bde14ba680c0dd012133fe39686b299fb134425684fe99f712ec221846099f316946514cf78bde14a267ac7530f0a14a42f6845299e70cb418e4cf1897a023c677c179030d33b635487290b3d33ae300854300860e02674c4c119cf1104230471f8e3e3f3c8984ce582560bf2671c32b0649337625f8cdc99c31ddc27e4cdf825611a266ec1790949336e268849699b31d5422a4cd78c2e3f62669c29d0695333e25e8613091533360da85029993332416f4ccb8a42008a664c5e51fb1331e20984fc998b11b422a81010311330e22184a2997f05e465ec447094932462578c909977044c2304cb58e521aa2658c6450bbe3f62657c7c9059a437418f4caba2ae187a654c71d0ecd329e166831e994b07341234ca380e601c464b4c9fa2ae3f6264cc76522723f6264bc5190b3d324621f8498991f00640f84c8b89963f2c8e34c87807e07da63fc4c50311144627684470945142e28886510a1531f606f8c79806e3e4a63bc19b21d531d622384b909c6128a383c2510e0d31ce16180bf086931c607182c298df14943034c6d89921962370c6e1040531a614b835718b1319e200839098c7046462fc4c903091fe613787f898b710fc249481d8382207487f4c5981c60b1a62bc3a1072131561fa8744989b14fc2c64c4b8f020202623c0df00664182622cad706952cae14381c500e240ea594d09d02452c2e25686a695ff0a6415f4af7851642da56bc2d106512b4e1ab8297058d2b3e1a080c089130a5c0d58488959b06ac4f84acb8a8a0e424fec1b901021a5c36949f9896e19124fac2810a8e171a4f8c2a51f451ac6358869893cf417410247cd84ae1f324e5c2cd063126ae34e8fdd0631269e0a18e6a930313ec0dc497f9f4e07da219c401086525e613886588def1bdc84e86a292a70e5c02c41078ed2041a4a6c4f7037224ee64f90ea92730a042a38fb9040523ce3a2907491df1d1485a48eb854a1752461cfc303e1172636485c8911f3e9c0fc48598dc21a9242ac40f07211eee06783970f752076344908304011fe61f480908fb30a9404447d587420e123e9cfab0a5d1f4607b86068f9f03741f380908f9b00bc0e1807f165608da3e5d09d21d51c1e13f81c30e0e08da3e3c6450e720d4a3e2c03b04e20fb404847bd80a6207c35147bb87ee10723dac0530d121ec604a90ea8f5b12c435647ab8dce3ed409247a9a1fa1a923d3c13b0d451e8684e81248f3b03b4092401380da004a027c06d009d1e5e02490488f2b012486247938c66404a3c7c28f221d05ee024817a8e23) (q (ReplayFast.packedGroup 6 0x426a936c72d08b549ae0f38d1ca4d31c5c38c872d0c8a17a422c52678b5642ea932c60f193d48662d39218a4c7101c1e4449782c2125a930c3490645497e0f3925d8c6a14642d2925b9f5614aa8f3c83323ce226a92cc0b3079d26de2bb856b136d495e90b8fd88c5b486c31652558ae229d2929c6331ab1494623b847b11f5493e2f18fe0a49b18243058ab4a4970a4c12652498042093405f83cea48f02f41e75245853a068c1a5524381c20192653c161194d33162368cc50c4942d685a8abca48311b4312442b8856030291fc6170c4548f6308866b0cb1188e0818622992f169464b523b8be20b7291cc10102c2061a8e1c1710309331626587b90ea633127eecfdd13953fe631c8fe58c1e3f927e9c32d05b63f4c4e545dd8e5a1e2a2edd1311ff20b6a24cd1c30bb617742cf90c50931470e3e48ced0ec2470a91bc1db039a150a91ac61708da326490a51f3a3e61f72919c46d08e22d82918c46d08e22d8a917cfdf0cc9477e7ec87b91fee1d4c8ef522d8be2115288bd1170c4947b631991eca44b18cc91251b18c2e46c43cd522b8f721892893c6ad0d4e1ee47e791270c4148a620583cea44f17b46764cff99fe1162912cf7b24291d660b0832b0eb20b2c192522386920bf2910c5bb16dd487e2dd8c12a43b16ec5ed521b8b762ae290cc51b19d9485e89087b8a42b10fc84a521380460b64908c4490c0d483621f920d1921483e84a920d9faa114a905c5bb0c594826300812f01fd481e2689132a40b010c0fb52039a6e0d52900c0d711dd08d62b98234a3ff11b422d51fd857a09ea68cc6111a3147ee6538fdd0d3947e63eb8fd88b43146c2dd85a0a3ef10a428451f58e320b7a8f9d13905b547c67e782dea3df18243068a96a3db1ab43dc82da9a83011c6a04ced8c6a33b23b4c32d0ed147ae3dc861ea3d3116c81682e4a3cf183c8ed51e583a60a6c12651e38b4a30428f0c5a517a9476e31a85a523b5477e22a91dd8be20b7a657c639195d476e28c8ceca3b318cc8ebc617193d455e8ab862494c318e431a8a60a3ab11ac2368a76a3a718cc31a8ac2a31f2acc2d28abea1931314864494d83262532009c049002545c6068918ea177159485d4e5b818e45c2722ce5b1c8947462238cdea39f035c15c4d838092360a6cbc0cd1b2d137e1fa84de9273085c49c49f180ea27c2041c02f010540f6257903ca39b169485550b18c2a42c26bac5651ae9472e0718d7682cf03b40b351c9805a01fa66dc4ad19b51c4614487108f1303543c4478781a61e1a270c19f09c11dee304877a9f3b12b47ce51af897646ba0fac04303e9173e0d285cea2a300b48a84d6b8b4a35aa65fc4bf197d1fe606e87f8802b011c00a4f9381be3e4a243c0c5090d42a6037863b00e642a224ec1a50939471e3358f98a37746ec048801b048e02fc1e451c38bda12628e0c179094a181419451bf80de01c465351bd8cae193c28451bb81660f22651c8a9194620ca8dbc411053e0302651c60f194618d42d188250d5201b4038831104be078c4064ca38c6a168c2d9889b196a328a8d9c6330c6e22328d8d1390c4146be0bc9188a35715f431451a98c1e32d28d3c2d105f546962b481e50b5a34728d1c021003207da8cfc13b2245466e30282fe8567094415950d3838a434a8cccf3b1e9616547905197a32e30a42d58baca32f169c2d28ba2a32b2de42d78a1ca3271304230519181be0b1a6b8c46705fd2da65b68d7116d1127607e849c93e303644f8518f872e13ec210518da0ba048a8c5c1c1051a08020fac2630a7e07340fa5189888612928c3c607230b148c01151838aa6215233dc1d30cf5173e204849f09e117362e680bf0b9d45fe0ea917d852a08328bdc5ab0a5142ee30c8517217618828bcc4cb03111b7634c86dd03d545de257843f08a545d62579169887e45a28b9c6631ec63f628b8c02d13f944be0e0912ea2df04046744d599ab2140a8b1c18f22c524ee0c7893aa2d31d4c229516381a635428afc3df1f0233ec1c05151818e02028a7c4c919cd1ac601680c70d61020e12d8082a29b1efc312514b86b619628a4c67f083d451e0e08200a28b1c6417251438c423fe416f5141838a1e5a89ad05b0a6142fe14390be903b084440e51338fae0b6a897c20f21dd028e051862a823f047c32d512d82f243a281dc4af207541868309130a253084476f51278bca0b7a892c5190b4a14aa6f9c51f0a8537966f98de4a2470a344f651219fee0b9273ac13b1ce9447630b8662a2330cb47fd506f832a41ba88bc7b922273fdc16e511183ce1a72834d0690c49443e0f485ad0a611ac604086b10211443625984fea0fb16b483e51098b661962883c10308b5441610782111be1348e82d82dc8f571eac10347759a461dd2881c35122031ce43f04df3841e37ca87dc4bf02f2060a87cc4bf0cb143de81691309d833b0410c8dcea1eb08541088ed29c0b084470250f3903e048a877c2810f2d43a61688324a1cb12fc0c450e383820a3c10150e18062036403150df9f5e0e4286cc557203d127624e900e8be7067c14885f28f3b06543ce50d7808e067489b50d3850e081a868c19b0249144625e83c50a21433e7b38508a197131428650c9830a31fc079900ea18f102c1e450c58e521d9a85ec20d003e030285dc7b90f0a14a285cc63d0cb142d630c861ea167) (ReplayFast.packedGroup 6 0xdec5468341067e0e3c6455375a70216c41bd937500ee4df469a45d38ac20e3c2e95375a7060db49ba858a96cb11bc2398b64a6eb01dc9bd817526ea18149c7c4650605330666081f1271b0b5c191538b8c1e30346028a371eca30029c4c4af17e14e1e03b93858a424d729c1c33d270319c499451d58c06148497d4bf3896612bc5f94aad8c7a4d5c3034a8d864a4dfc16b935c94ef04640c14a718c322af2536c61917b924b61568350922f245c53b8aad08d62a5a48bc91723aa11dc536491794e211c45464901925a2404235891696a72d4c236847711e92d4e5a9847112194c8605a9320a00f01d403d80ad0172401a9bfc07726c147fe25991fea41b12bc906537da46e4d727abcf531d7213e47ab537b8cf64de69ab8322a6ef077412180c0a6eb184c992523f895a2f0a5a9c8f916ce2d245b2923f16a54dce03b801f25f54dc656184d115414dbe30486aca6db18dc31a8aa0a6d74c7c5428aa3157e4d2c563504b86460d8c149904aa6d3259c2bb8a74a2af18248ab53678b5e2a0a85ad09b21694d9625a84ad14f94d8e1be8fe308824d24631935ca6c30c94193807926ad4d7e03b8079064d42ce39590b2a6bb4d5c9adc02326b305d497d535785ae0b640115355831203640ab53538a4207727edc60f1fb54d4631b8635180932c63e18cb0a69f0a4c12346af82121abc0dc534d8f921d847b6534b876e4bc29a4c6130c7a0b5c2908606a68f4d1c2d385a914354d1e52c85af17614d1661f85a914b94d0e1b58438a68304045c9531fa63e169c2d48a169ab311e46ac51dda3ba125299fcfe3123d4cf628d85bb1a7e35ea99dcc030b5228d299ccc3d0b52296a5d7cbaf0b4e16a450c4baf94ae16bc5d752a384564a8a99bc57d0c5d4cd698f85a7171d4cce0898188a207440c332533183c60b72997c5a9148112162b582db23da1edc7b0848525654c8605d81ab1fa1483e9908cbf144e4c845f3920f26422f342d4860f07664bc45e053298c2616c495f52f1895a18d43e487610d521ca42688cdb212a05842f685e30b3e1e4c11592f0a51f3e9c0f852258a3e4bb282cc1e712a9301e3198637180d0c4630786a70d523f3c18882e104be01f482c520f87664c849079067183232fc912520fa6420ecc994836d251e30649938bdf187e2dc4601846b087e483a996c63725614cae356873106a94ca665f83c6a44b183c9938bdf1806489461f5327896612b45df53258c7a4c8e01182d7230d4c868d78fbaa50f34d419e9286a63f2eb42d78a54a63b058493c5067985216b452a4b939726177c2f59066a6370b6c98ccf770f7217bc88953178bca348a98ac73f0b561aca989c4b5095a2e32607c10119cd131e51f8c0f0b5a131c51f8c0f03d24c4c230836b02262d8423e8928a6273f643dc87851fee3412988ca590b5a30b2987d05b1a394bb631e92eca5df078c9774b89896a12b45c4530d83d2079c4a7530b83d24b82984d309096212b45ce530997e612d45c853079f9e42b2982c4d125654c0e2918606a60307a40f38958a5ff29fc2588a9a887706d421d52fd8cf60c8a97dc329064a47c614e8246972718248f84b17962e12b425a8b92963f182464f4b17973e12c45fa4b15962a2c5c2588b1e962b12b425a8b14a5f32e542588beaa5ef15c423b92e90a554bd60809256a5e708ac6764cab8c1232aa978c32b064d4bbe30b9256887710ec7ec52ed85a242c2975c1e524b94ba67ba861ea5cf01041c151b18ad646c493f51f1a4ca1a9c2f291f0a42f3f640ef92169757185c30c8baaa5cb040497052e383c626b2970d2951ad5445e2f29116a5bf07944b1529f8b4a4a7a82fd05f05c94b761688c23868e0c8a60acc2324fe3052897c0d3225d4b6e26887650fba336c96ccffb02c2338a96bc2ad1eb941362dd927f209a35ea96acbc509622e12969c6110c7a0b4430352d18c1e1ab26b6c5a51ada42aa967d27f209a4aca966c71323494b2e2d686ac928f07a40f38946a59312bc25b8b88a58f3eac85552c5895e4a4a961c4af096e29f2960c10308a9341668282dc8d034b043068c07158629646208c1d0c6e16b40f4846d0d014ab638c92aca58312bc2598beea57f18f47bf52bd895e12dc5c952bb8e9e1cca95cc04307094ade2d486b2a56b1f7c959c5bb0c36198a958c43f1f454abe2369292a55b179416e52ab85960c8a954c5a725254a9e25784b315352e1e25784b709662e1a952c4af09662fd28efc10323bd4a8e0b08326a54307a492e529f8b5227da94ec1e31339325e1158c96a4db40bc22d478ba4da1e2a94dc2d11a6a0cf4183867b05f54a660f3895aa52f150c1bd8ccaa52b416c17252938c66185c93252918ae626826acc1b51ab14a3e25e817907c60612946c7390df11b0639986c102953e8e3068fa2a4f718f493d528b9fb21ee43c28d6aa4f705e493d52899a6e0b92943c67b234d2aee56485bb15754a162b891cc944718d45068a230b4e4a02941c5a70c1a1acc35391db0e561d3c1ed82571ad5470625f91c0a28b451432252818d521ca493f4a138b4a284a93fc51b0b76166293ec5a90b4e275a93dc4a50bee196293cc2d1067a0c925d0cba10b5a16ac50a4ba1948e16bc5d0527783d235aa509c5a90b4e284a93ac78b0f1a1c643969271a4e20b82939c46d23bf428c8ef52718be21162937d17b1eea))) (q (ReplayFast.packedGroup 6 0x2f025cfd20f173e2d660bc93631916160c5ac4b9f9916160c907931f151a183c9b18bdf173e49060b0924094ef006c0108a76a4834d8c5acc2d116b1483e546936319164ca43138bdf0b06483a913c2d106524bec33d802105fe04ac53b520f8582295459b89c716e246ee156846b1e512e7e60384b30d661cfc61f84b31f8e300a546cc21151a2e7c3078c8b183246ec5c3d20f170d46ee3199393191615f48dd86ad0f921f6c3809227197e13349598c12a44f2fc45cd8c13076e49fa8ddd363202f405c5e64a8d984216c45cf8a8d170f0b445a34a8d86f6322c5cf860f170e306431a932f0d5a1f6c2be921f151a0cac6bd8c12970f322c5cf8b8723764e227e1c4cb0b620db41bd90071f8548662e68edca377475422392d2973f05e42c781610c1e322c9b191bb2726198c35987c90e7e1c0460c8bcd173e2fc4168860f0c7a10fc7b68a11092e2e5c2be8b4117eb2fd4907c64f0c512fd62be838d19d52e7e5cf8bb917e946ee64585b106f646ec60c860f00ee4e145208c2102f2163c99787c90e020b4424b8c1326ba15f410592370ac20c8c15285d2a37705e49c48b86a2d3193c1b24fd1a64218f40c2909900ea02c40598fd1188a46ec1715017896e2e6a645cc8b02cd3dee31986351881322e0bc82d125f6111c9a44c3b888e181a60ac40907912a4e25a8b8082cf059c5498aa296f347645534a9382ce2b14645816715564d8c5bc8a9492272a4c561846d23b10f56081903c82cf322c1ea816718124d8c331935112263dec3078c1526a22ebc359873f22d205841688329045630ec80b8a1898770edc90a92191875405e1689351175e1f243808bb7092e0e345d44c15a6c6198c9a88baf0f921c045ce83b7071a30527bdcbaf0c1e1a9c7e787c91ec21acc39f8c1b188245a42688e8b82c2295c168832506563f842f282dd03c6272261dc38d1875244e9b18be482cf322c1ea816726c6198c99a89131d1611b499a860f26c6198c6018635202d3d960e6934e9d174d8c5e0491392262fd269fc47523bd244e307858f145a1f243808bef0c1e0b4424b838d17d9059e64583d502ce244c5bcd3630cc611b498f932c92270b449b186630c6e183c9c987c90e021acc39f8c19087e244c1db8f6d02c20ca41158ced0bc217bc30786a7227218847ed856302022de45a3491385a2183c5088b9f092e0e345cb44979eca16ec28d8d3e82cf489c5c39363164e18dc307866305a2244c1db92410d661cfc7bd847b123204ac0b3843d2692337c97d84cd092d059e1db860f061e3df47b684cd09ee059c9078e8a9ef7183c31b86b30e7e0edc93e81611ef63db293ec2d10c1e0ca411592650bc233b2920c60f25e1244e168860f17c6185c268879306560c8c33d83030256476423d8912a44f4d8c5c04ce1836a0d525c3d3631799198e5c386628e3b10fc20a871d22ee0edc3a9937119c1465621f83b7220f11ac38ec41508a60f6438e87569ef7178c9324493876e0f641ed84f504ae489c24947798ef23f62593cb270b5e169c5124b2796fe16a45064a6f9ef62c9a1ead36307aa245c645892123de4b0c859936d05a218f435687b91ffa29bc5524ffda1664cb25bcc657030529be9618a6f1ffa3e8c5bc8a9ea16749f49b389de92434d8c54a43d599160f544904b27887e1d7a490d36321664d449848baf0c1e2c9c93c928702c20c145b28c1f0d661cb439f9169220e2482593d36321664c245d7860f05a2307c8ca867b164e2d665c292fa964f4d44359873f05a20584190916917222c9c5ac84151ab22484915c12b060546565d7860f26a21acc39f82d10c7a0ca41918161065645a45ac938b08d62d0421e8fa2a2d33f1c6488bb7076e3102859cbaf0c1e2f0c5e78be117060edc9788be899630cf48d34bb9887e3db25c2c01b07012dee2ef8b8496a71d4c35685e908a5163e31b863517dd0f561688c8b26c6163c2d18b5307a92de621e8b4096a7301c3078b8719622e1c91891d887ab301c30783d50cc7198c25a84ad16f1198e5bd84b11771163e645858f170e301c30782d126c618f4331856319d62d045a3816116a64d1c658ccb108da405e64f8b858bc63e8a5a3d1d50ee6150a5a0c613202d198e5c38c070cc64d1c9204663970e47b416d9393266a1ee423691688b1f4d8c603860f05a2322c9c183d5a4560f545c29347178a2d445e88a2b17c61acc20a83b721650f563079391168e46541ea84771682169c5a543d589a2185c7ec87b70f8244e47b0874325b6198c27e858f07aa2dfa5a3d1d908ee2d045a3934b16954e463078b7b143e2d245dc8bcb27224a4c1db86b3072a42ca915cc07272e4d1c5a88bd10d5a11dc91553978c2e47b416d919527221edc89c84d125b63d84331858f144a16bc5bf538399164d8c1c0803d00824e0a91ac3b7246949063568cb10f724902603c635180d32c65c38b6717ea11c49964c9999621c6416e85eb0bca327a5a9cb870c2e2d4c9c9933508da32647e34b538c66183c8ec87c908da11c423a923316a63d8466f8b5f272b13349594fc7887e3f1a9c9d3930b4e16a45085393973216bc51f539196f6169c5e55383895606229c0d33b0d593f0e8ea85b10a863f0c9ae4b6596ca24029bec46d08e211d447c537b97be16a451353758c6e18d45df4c8b86da16c49ba91d506f6230c9c085430b16) (q (ReplayFast.packedGroup 6 0x4dac1688a77045641cc4e343b9895a182c3e487610c8a1c0c1dc8a83142a0b4453b8995045641ca1dcca170c164bc41dc84d1095a182c3e4870119f22a1443692a110f2158c5de890894470abc0b38a13207a288a883c167055e3f9c3058a13167e2c6c9a58b36a0e707a4156825c9fcf40f451a903d180640f4157816714262e3c25a860b180e1aa43899277154534ee1db928294ef1344256832306520cac0b087930bc61d7a477c1e923a91d460a182e4855f40f4603816707a2419c1578c3116622fec524889b113230a426884ad1566183c53992f10e7e0ee443c89311fc646ec3a88bd490f3183c3568731036a3fb48398fe706aa0cbc1988479240119a6268860d0d5a19a43ed8d3a855f059c2659067207a301c3058a23220e12b41578fe310f223bc5ef48799fc612b4305887911df1f243b08fc702c246ea43cc60b152a483c51342afa07a132c0b390671446301c88384d1095a182c91682af126e06d4839846f08f22f7c1b58b70855f40f460384cb02ce419c5119107245a318c26884ad0c160abc43c88d5036a11bc8394879889a12b43058a730e7e3f1c0b082d114ed0abe26884ad0c160abc46a8a27036a0dac8398479140d0abe26884ad0c16132c1e886110d5a1aa497887db0e2601cc1dc92b3055e1104673810f022e35ac99281e915710abe3568731122a21e47f681b5065e0cc48398fe706aa11e415788eea45b12b43058a69166e27ec913c1e9169d441e3058a3518062a8c0f49107123e4cfc7e8920fa54248362b18bbca20f182c8ea8fd1220e2f028ead2e519cd288e3058c071816297461f84ad158e4a842b1862f0612288a8ddc2d106123ffc33d8328a36311bc08186a71fb61d54916466989a212b435687c90fb61d8438086691f8e166c19592a2a2cf12cc883c1032289419e83385a90b4a2922862c7850a5d1dd63ba84fe862307a41884c8b966624cc5268bfd191626fa81ec1790c22111c1688d9d8c7a367497d502f86123e627fec635258d3f560f4910f04be1c0c3c64fd18966483a7e1c4b3095a2eea7b1cfd52079356625984ad151522ee0f288ba99833f8c4a54c979a464142362c6c50efd322e25689d497eb3fb45d0cd3705bd29de53b92fa973f006c215c0210231108e211842a953b32448628598944b3f8c51248e19fc623821ecc3b707b11d5e1db9177241a1d5c0b08729192e0ca24b0ca9d13b64bac4b04a1394262e825c3c60b24b92d6631a860d169f3eac6b54b47a2ba11a2546c183030a00e408c4921820649b224bc04303e1059e0b384971241059e24b8aab092e2afc0b38179092e322c54693291f86189c2be85830b9a29d42358ac724363d1a546c167197e05e425f844714ff13b41e484a894e718d495b4a6f9fb23d8c3324a6b88f22d3a38ec60923b1059e0b384971555059e0b3836d0e39288e59f89cf14ba24fc4eac1b5251a191238ec49726c6288c54a41678e3a059a3a8c1611f8d121624291b08e3b125c9b18a8d0e3a15f424b936315562a545638abf0582173490d8a7508d63ccc4f08a69055a259a38ec4971556125c9b18a950e3a301c24b8aa3096610fc4ea846b08a61d443b08a6b1f8e05847e14a6ba68a4cb24eac4b30c1a125c4ea8a7914e63f0c2d484d102c229ba38ec71d092e29ac53f4a7d8ec21252535d3630e3a125c53d871d092e29f49b186630e3a125c535846b1ff929ae24b8a6a8e3b125c9b18aab07a21c745458a238c1a4daa38ec3d10cc62a541e890b30e3a288c5394a8d8cda4ca45558a852166198c5518a75152a1c76235871c94470edc306843f25e2441c53c4a0d9fd645da3b2c7650eaa45da24bcc8b2536125a47ec415169923de081902f2079174e20a8d58892f288c24b8179097e32fc7e182d11fa22d1a24bca230ba623f45118a8d0c1e322c24b936305a22e1c0b08c07263e198c50644978b6223f45118a8d19164d8c1688b4702c24a1c1b682d126e60dec2d88c0726c6125c5ac8bc509664e1447b4b59895a2f9c996846b08de18bc1848902892f16c41688b4702c20dec603860f26c62d645cf87c90e02125c9c388f78c1e1a9c3aa86450e32150c96981df087a49c47d1810308d623dc5dec3090c5d125e50e849717792e7e9b184b317812d661689373095a1344359873f270a125421e92d291fb288c54688fd191511568b384548ba7322c28f936325a6174c5fa4aad85da0c8a2e9c2d126e6147c2d8837b0a864d7466081cb068e174a47ed3630c1e23f498f8b8702c22ab247ec36d05a216c45a3816126c64c9c556937b268a4cec7e387650eaa45dc235846f0c5e0c2447e4aada64e301c359873f17be300c7e38c3e94472ab45ac9363155a198c5cf8c8b0afa160c546860f05a2490431a931f141b1acc39f8a0d14462ed45dc8c0a944749f45154a0d8c6a1acc39f8a0d25864cd2506d27d144628341db8a1c955b322c2c186130b62132c80391bb02f2475491384471559489e265808d030946ee1bd8c8b2652189c2658b9f0afa160c546936305a246ec0b09226a37746ec943c64326f64d1499d85a91f8e1344527873f256946ee31a860f250e12cc359873f2376297499ac4b31f8e28d28ddc60f05824b0c59f89cf23762dda961c63509661f2438086b30e7e125c7e38bfea50f183c9078a2724fb2f9c31a87c90e02125c5ed520f895a) (ReplayFast.packedGroup 6 0x1a0630a844302f23672249caab07ab1a0446e84ad0926236423d846d07aa232c26888d1144a234a468c6170c6e182c2d689229197244c1eac68111b211b423d849311ba12b42d2851907aa185c26882351432330455893730c7a232c30a84c9088223446734a198c2e169431b860b124707a43c986a70d660cac7e7873f064a0b740b085f109290f562d2868111b211ec24988dd095a18dc55893730c7a0f5430a84c91246339c2208fe311a3045c8c390bb11a1248e2d288e18c16489a46cc49311ba1a040b388e11432419c49184d10c2e12b47ec88d90bda08d44aa4923895a182c4914a1991c2244e24988dd095a18dc52c85ad104d238624988dd0d02244c47049db91b23f62489c5a5095a4a4a470c3d50992169424988dd095a1a049a08ce691b710fc46cc7b90f6e1d8c7b092d90929124e46e84ad0d02182c4ed847b08da23642d6849311c2244a46cc9d91fc62312249c5190b4a1a044ed847b08ee237425686370c1628647f188d914e60dac395873f0d4e236c3a784930a5d286634089db13bf11b454a49db91ba12b431b86810c16276c4ef85ad23ae2b0a4edc5a511ba12b431b86810c16475c56349418c2e47e2491c5ad23b12476259899891bb1a049b9860b0c7a250430a84c91fc611046ce817911ba301c4918617123a28cc46685a508f6327c7ec84b50f721edc50787991ec20de499e8995146124760f489db08f6339c972891c93b7185c2d6863d216214540f48fd9218a1ee2491c941088218546ce8179180e1a0446e863d216214547f1933b1472248c0f4882708f62c5c1b58b5b25ee15c488b48dd888218546ce81791fc64dcc305863d13b62a8446e85ad08f62a9c5bc861726ca3f641bc87b90f6e1e647b0933d132a2a7a4a0c68107aa272450c89410c2e16b4528846d143a2efa528c5ad0c2e182c8ec93270966287628c82351331286630589db151635642d6846d16f127260bc8447197e12fc19284a909de13b41a383c91f9235a24cad30326b925065198a1d0b4a12cc95748278c1607a43b9c7030d4d1a0634084ad0c6e0abc562914d0c161a9c98087038e9e3f3c682468186221854157914d15624dcc305863d0d0218cc2208d9d02f22a9451b8c0503d235ac3c187131ec21c04354933d261230041bc91868d030c4430a82af088236740bc8c0c88ab19ec1814341a6e60d021eac3110c120abc1ea8c07132a115434085a50d521c4c81e8a3924ee2a9a22ac9950c1228ac5f18a9925224a821eac3110c12059c5f384b308da0f5452c9311205a2b0a1eac31117ce11b42598179065208ac25f86090c6a169435391db0eaa0ecc254843d08a90c4688382af183e0abc1888a5a868305e4194877325f619ec0bc832903b60c941a084bf197e111c27684a926ee3f2c1e443118622346c25982af229a182c7bd866907aa1c0c60287c90ec24c747e34703855e45347bd8ac503d2182c2598b4e87ab12cc3058f7b159230340f486450d4e1c0c3aa83d5128234d419e830504560d74154825c8cd305e493c43119a3612cc157914d0c163dec4e4831114be295c4138a3726961f243348a190ec216ec2658fc714a20584168832506521dcc97d83490cf6076c7e4838f26ed0c4616882af229a182c7bd8d1b09661f243b086450e321ab43ed89c9062231045608c0509a23a2c7e343118c160abc7bd914d1a3612cc3e487010ec21ab43ed89c918864cf45ac831117222a1c5d486691f8e29dc95085b902c219ec2b1856103b64bea188c2af1a3645344e48c430c163dec25987c90d521c4c3b0831102c23f1c93b8aa486230abc68d89c918864dcc8a68f7b06521dcc97d867b06212d66259860b26962aee5ac81e915490c4628c860b09661f2438083290456166c35687db064a0cac0ed933d09963f241a493771f7a13443c985e506220e3c55d4fbd871e30024e4c2af1a3612cc3058179097e0b4419489c90456295c8ed83b31f7927261578f7b0c16453468d84b30c8a1c0c0bc83290456483c5608b3920e62722907c179064a0cac157914d0c163dec68d84b30d4e1d5425f920f197e060c26681010f26178c22c521fa6e605e4192832925f6076c33d8773097e3f241a4851126ed483e56481e916b146ee37e8730a29b16b42d28a56a20f059c828c2af185d40f623684b3265940b60f48c989fcf1c4c8a64d3b88f62452599cb330c49346e1578be4935f15942b989ae97a34a2c22892e0978b187c599cf7520a12a6e816845891df08ac2cf42af855e059c60882af18322f1481e82af153629042648b3311de4bfa599c5a50c6a182c3548713166635aa54dca410c1618d42d286630d521c4c5e68a9b17a22e6a54dd27715352f4631a8d3a978b0abc52082af099640f455581e9178a47545e64bc583d22fc42d286350c1612bc5a74b3383d24b7a590c2d125fa469a58cd2a517a12ac60109358811b02348bc4a8380f60302511d21f18410abe94d82ae877307a41dc4a1589662a524cac4b3095a2f1243cc161030521b62668d1b1fc10ee694c89e4855f059c81e8c07055e284c1dc8b8910da2fec6188ba310f22ac4523860f0f921d841688a77045626e40f182ad1ee521e69a5860f156521b65978b3316322c849a5860f14c90ee60b382af142640f4603860b1fce441c51183b9269612b43058c070f921d84322870314aa)))) (q (q (ReplayFast.packedGroup 6 0x124c168816707d22f7c2388c03187e2afc5b884af0852232c46843e98682021c8338493180e182c0b38bdf07d230f46018abf0cd63e6425781e906121a9c3228937138e3f3c39c87510df10fa65338b39164607a43358629095e158c7d64087a0ce0d0428c83e9010e278452e8617046a255a043c493180e0b443058167098a238452f842914a2185c4698aa30a16021c46c48d383d22f444694a51958e294460548e18a322f9c54a86170d9f08d44cf43e98926059c1f48a2714b6182c33586290ac6278451a8957095e497a1f4c3e90682419c28c8493180e0b4430581670d9e238425786a90e262b140f4852e8d9f182c33586290ac61b3c25792a124ba07944b346cf8d9e11449858aa287d3419c28c8167098a18f45f2923d0cd618a4289856307d2062454a8101147307a482f449385a2487a043c087099a124c2748a3d02c228e2539cfa51f41297e2388a7516ae294625788d2947b10fc257845494730c946ab8328946744d416e4a2f8c7a059c26286150cde19641f2851286830b441a08a2f14a2419c31287b90f0a42ac298910f20b126564ca8d9d0a4a05c40be8d9f184628e21a0ca2f068229448338167098a28f45198ce70202297c30b8b9324ae07a451a84b1142d297e9a08bb50962302a51eca2f0ae20d04528816706d628f45bb81e90c2e4bd46744a51a0ce28bc1a08abf02ce1314673851915624dcc30a863d022e11048c38a5114af159455c4a518a523dd485a4a458b1a3d1251fc1e9263528f62b88a06946f05e42544a2f868218540b384c50c7a28dc1689373156233a422089612162045c6ce93250a4a05c40be8ff10b9a367c191834714720f1c61e892f145d28e60ed88d89467059c2218179146528de168834102ce131431e923d0b6e19ac30a8ce908820dac08b89950eb528ce26291af1a1e12a24cad3730c7a2652518c30d05fd28be7678ee50b2a3bb2512c4c503b6144a50cc5190b31159e2b38c3693b715c42b9898a848f0b4455881670cde34d419e836306c20a4c18282472096272600d811918fd1a0625784b717190d0634090670682301c4ed89c914322afc61f92c51805272652e8617139128663058a1903d232642578bd1143b185c6054a19958e2a8c30b84af1956159492a838d1571276e5f38bdf144e2a5430b81e9178a15942b88bdb071a2d324e4c9e1146a12bc93249918c6618d45f14905978212c45c047578ae62612340c2d10c16059c340890512c20c444c893510eae30148bb875514261a9a3abc1670d0224144b083111322059c4b08a1313921d5c5d949c9957628da4c8c681120a2f924b0c4e3197d24160b384c50c7a16dc91e46818d022412497ca5b03d22b12489c66f0b1d24165f28f7b229a238425792b091c3272460448d98a16144c274864f079e3e82465c4cd0a15209e335858e8d03059c31e84c50cd648f41f286808d9f182c95089608d03059c2c7c4c50a25131e38c923a892705c4990445594fa1f2221dd1010cc910b63358684884b19ac8384311862212bc2588b8286232f0c25b8b9083b710b421280c082cf0c440ed816718210abe264846083b70c44157816703b630ac2498455095a12cc5fc843b17a5124e236847b17a63f8c497445582ce0c440ed82af18561824616906723b110ee168868086830b444e441db85a210ec18881670682131c0b384550876419c1a0937309260c4431e8d351fc642c40ed824704fa163c928837326b9163e1a68635061e163c367861709a23f643db87c122723d843a192db1fc234c427f84fd00e6064406a83352276226433946cf8c122adc52689bf0c8a327c0f192ac8b1f18248ec8bfc88ab10ec188816708aa0d047e1443b85a2124c18881670c7a4dcc21d8643095a163c30a868108823f8c5c48bfd12360de430b847b1fb21ee43db87991ec24cf44ca8bf68b1f0c440b389c91f8510ee249831102ce11543408fe30b1e4a7c2d48a4d145e233c30b84d108f610ea2c7c6090c6a163c23d9251123624cc1b5934b1209163e30491d70c12322a22ac4930622059c4e484550b5228845268a2f08da10fc30b84d113b5115630486350b1e11b423d8a2117ae2eec4878a730c2e1344095873f0f2629dc19584548b1f18248eb8609156e293464c81e3137d131e2568bfa8927059c828831185a20c42242c29101d61b3a1eac4b117310c46188849307aa0abc0b38681090a163c5f78c1b147e16b4220882709622e6426386171839121646585a506221a0424983d5099218549b9860b0c7a110446c8617122628b447085f11b3a05844918a1106d60de45028485132a28f2491c63509624d32470c5a50c6a2382489c5a51196146424988d90c2e08d418886350d020f540f488271eee15942b889a309622644220861526e618f41b58379132a2d7a46cc3d511b22912470c8e1140a0dac5088ce7096204047ed48e18ae235b246cc311119614642d286350d02124c1ea81e9104e23642b88f7711bb4c5c29548d9962e0dac5b348cb87aa0abc60f431189260f544658a3f03d216b41888c1d0c2e4c6c2b989b091a7169431a88e091970f5424983111392232c46985a50a32185c11a930d13363ddc23889af071a2622469c5a50c6a182c5228b19244d232e1ea8493062216944e488cb0b4a146430b8235261a266c5e892929197182c5228b192059) (q (ReplayFast.packedGroup 6 0x1854636529b83d2237294cccf523d54a461208328a51b01046734f7583ce237277dc5b30a853b1e7ba80229bcb3b1c6f28dd49d8f3b1c10a82111db53b1e763821b1df506ee27c81baa23b195c0c24a3f8c2e16b451f4f0d89a24472357c0e9031e1aba018c0311e19274601d8d00928b27bc4e881e71289337e2208cdea50b4a1423892e8a51701046744411882243c2943c0f301ee1292941c655030549f61468204a4ef031402b4f2ba4ee3b8c795820f1e1149de93b821d04263bd293bced3042e3afa939c635095a12624b4c56524e627324acc9bd12d207a44ac4ab583c6079455a4565a4ee26ec2b289c2a4ef15b42b98c24a4e730bc2b48c368dbb15d4617402f805e096c36e8082a48300ac920527184420162936c02b00a9499610a90aaa4bf0754106525d804e01fa643cfa7190d495618b82ef00114946204849f079549360e985550419490610d8052a477009c02a5237815e02f421a52338cde1304289522f991234d2887c07100de38da0fcc53903f140d61429035221d48b680e8512a44f19ac289498181aa260290fc51f0afa150a8b6c0df22d900ce01981189f0b038c7c25215853212347c744fd87fa0fdc27e48dda42a178446e5215a63218820fcc04303f1483e300920394fe1292302c60508d147f61a2835ca3f30c141ae51f78086327a8f9c66b0c5147be4e391db8b4e265a0e3c045038d1ff603c807504e61ff28ecc55718ad475e0708d038356340a8e7c0eb031a05a28e5c4f70326365a8add15b0e61462625d9188a393033c02b51c5896649ca19ac28d06693f7e7ef9130a32b12d4356517382f20c928adc33306370b3418d4fab9f5645ea8a6c60305fd44d62af8acea22f130c8fb510f850a473a212c4c3084928662d28a18946f12fc51b4cbb899232ea4f8c66f214103260d589f0810703240415107874a472a87ac0c7239135a625c8d6891a312fc4684e8b8b663a2a570c63315c12bd63198af4a18b183c9264bd18c7a2f4285dc66b205d1f2e09c87caa16b0a448ad50ab8dce1a3c0298005040541be037906ea13700d47f85085a40644c2840c60b259541ce15e82bb0181417e25886a6a0b33f1453850518066018a825c041070140f611f832697432e845b24bcb89c62d2e9198b4b08ee2f2a816cc3d0b4e2eca3ebc7d72135405e13d827905760932804c08523f93f2601b80669f7b00f402081809f4b01dc8e24f7b825e40227bbc12f05fd3dd651492109e5f04ac66f8f1d8c0a0bf278dc2cd065a1a0a78cc07700f202d405b8c4526fd0c4e9ab8023021605d422483129e1b03640484eeda6ca4bfa42ec4af26591fc605b80228fd31fc423b847b0fd11fc63f8847d10b93b9683f868a9c8f12fc7234ecf887e1162766c4cd0a193b2e0d5834a888b110c222900e9d1f42046694e8b8a4207b42a14e75a46e093272ec189030a03cc6ae4e479f82299c0114e45804605d49b04e0185a23ffa6e1c10b06251d963b292149b770cb4917869c9ad708bc12e4d6989c632f25afc441230d2c361668c3495f7078c5af4af58c7218d45864ae18c6e18e457d4adf95be2bd42588ae095bf12b425a8ade9ab308ac4e54d3180ee01e41944d1b865a2d7a687c32d1259341678c90851d9533067228f1b1ca2096c7664cafa01e061264fc07b0045323e25989a0984718ec6114c8b98823c7472e82571db13106620825104b63952620ce4704a63b3a61ac32d0635028e31880090146165a4b6c96d096e25ba615c2fb24560c32611ca29187523460bb88d098370a4c124471b8cb21c6c0c2449785c6129a0e7c1cf092d3036095815c980b068c8074aeb8042323a56cc185031201dc5e880f30082008a56acad515b211c45754ad588da2b52600cbf91cf239d46da4bfda1d6002c3a24bf997ee36ec0a08e8e97ef04d409b8dc297af0a7412640a3a08a028a5e9c595046d2f46010863b201e41945e2c0bd177f410400446838d060b725d4cdf91e5208547824b999efa30d25c9c60f23dd2e460958fff05fa2e36150820c96f305f40af4b67881a0e425b2c32d06a52d7e4968d370d39299e25f844b02ee29fc25f8a67094a0f240bb8fae96b728a43034b5981d2063c6a845d3896a174a5a7c1e323f529de53b8dcd21ea3afa56ac47715a92c8e0f1869c948702c4057834a940328142368a0094530b4c59147cf807a1f3a504ca09148611ac5144b499fc60c3259cc12702ad175e05880b30bad2ac62238a6694ef2ac453b4b2385aa008a58ccf2f1c0208547864acf8546083247acacf11ea11ec5a44acf88ea11b447c4a6f8c2e29ba564c61722e529ae2648443095205f467d490196ca24045358bce958705dc2544ac18256055a55dc5a723292ac610d820f1bb52a9e6fd8f2b042a3c22552d08f132b11244ca4aa189923d7c011810f08c12a7e047906a952704ac1804a7d8c1e32ba18cc32d063129de77a90f51bd529c602081188fa3131491e40f581ea1f423a8c7511dea08646f54a67897e128a52fc69d065a3f72528ced505b528be80b84b31525265616a860691c303cc0c248d9810a0612469c0c1010a4322468c44b0949232e31082db14e11d4610b82211bb50fa68f9911c86830cfc5674247a57a4b52043c087145e091a043c0870c2a124c168937302ce131431e8ce9088242c408b8994810f021c52a8341010e) (ReplayFast.packedGroup 6 0x127e71683f701ae151413e80bf071a1e94708804703361e7470c829b1c36364436485c70b9616543308e231c52127c7dd479d8336011c00690b70e1a43f40078206801b002c00687aa893f4bac23384e31c2230542a2849f1c261e7470e8e2700e209f405883d124023e5c712479d84fa0a5470c81c50f3948060ca804701ae48048a4847920dd1e76103905d0f394bae71680b107ee0ff41fd8e251c52388c1c692e99f76138c7cb42b584fe094415a52b781c638941fa92b6a5c7207c89f43bb87ea0eea92cc321093a06ac2068d570186321464192591c3a037c1228da51c2e04ec971881d1c314b8e7cd82f325bf157430352db81be38741d492d51c56085c96cc9391c314b5670a805f1c4e04f44605259881a06ac6ab92d51c46127c92c52d59c4e011c09e836897fb1d2c3a3909d17f94b4e1d485571a8f351c1c852cb81be0302963c19105061d12962c071051242da961c2111c3e0bc470c524d84fa09fc14082851c3638649268e2ca5070d5c70f51f18396385c8eb801b074601928ebc1d303be02cc07080df1c3a09cc1d181d31c3609447138e251c2a13ec6428c83072239cc2ab850b1c5608744a75141876201a27fdc0d100ad3de606b84209bd3066c640ce1117970bc470f493985da387a374c3a322a9171603891408af7034c0c982488af3127c7dd42059c2a063c9414197812e151c10b90bf0dd61bcc1028595032e388a102c32b0a8e085c434828113ea17141f883f707fa0fec7128e291c4615e40e28e1b053a475c70a8da51bd208122bcce290a8e085c1408c811272080c37586e90af615e430b85ad0f2612ac7bc8da5074e118c713846117960f3a7bcc6eb0dd215ec7fd87e10e7243f438482b906a637a637590830dd21a242bd9271028e2502124c547042e37a4038806f001a386c709893906420a7412782489bd30a0402487971ef206fc0e2824f23e2386a370c5470dc237a295ac3df24c5065e7dd8197256a38820cbc19f032e38a424f8e12a56b4ad4709819503324af670892b788ce38a295ac49f1c520674708929785de387a370c001001a1b82942c07307e60042941c4671c2147d67088d6513d91e9614883f70722119c2a28e291c4e19840cf85cb09be1ae43d2490d8742460a480c92d1a6e4cc247ac90111ea4df423e84771219439e2d685ab14353a4e110821b1dd539ce23181d4828b04fc0a281471ce538ce06690e69c5f38bc12b82511c6538be71782531d25458651482fc9dc7427400a4ea78c260ed26f4c28f043200420e4c0d1072e10840e48054883b458420e4dcd861a0bf2553caa71dc63c241088dfa954f2a9c10c82131b992a9e75f821f1bb51d463a88aa69bcb084c10c8dd69b7b3a9c10c8dbc9b7f087c1098dbe9bb313c424b80c09b8f37946ec8de91b8e37946ec8de91b95260e4ae8947130537666f2821d043e084c6ec4dc7842e371a8adc0df22ab00dc0324cc181be01a2491c01b070922d621f88a58b4e248a434c869071a22d4407856d114921a643188691169220e31c8635108921ae1968cc0907f20fc117886a90d315dc4074865910621a42568864910712c425a8882916b455445a44978c7602e405a807b00ee125a8aac5630c52444e3288fa4a00f01d403c864f04f121f625b84b110f93dfe2da8f7e97430b345d04ebd816e02d4698834a9bd30864110821f1d7937262d8836d200d2106420822f110936ae03c807715ad36a68aa869c9b4f36a46e48da704a236aa6e4c25304ae372a660c07500f23302445c0b9016a01ec03b91f30c52194424b487d911621f26d4cda91b92096c6f4488ba056222a7bac5b1252d31766a18c6707dd2fbe8e68d6d0f1a17948fa4aa984f2322413d4a578ae24a1251dc265052e0ca40d180c093bb190c4d7c5731ee90f5698983d517dd10ee196843b16c91e06196915b16c9121e3c084869267295c5594925a22617bc296491b92c62aa40f289dc921f4c349718a3a91f717bc16e43dd87ba040456083dd026626bc47d890f1ade054480e8cd51b2600540c7909d0daa2602487c3a9089d23ee30986151a0e00dc3ea444f8c2618442c643dd889e0f72284c6130c220e342c2444f828a050c08086550312013462e43dd87ba184449e43dd8c2a245423888ff08da24ac28484e3099a114422788fb0202195432690710a260624941891f1212104c03e81610b560f74654849491f726bc08086550c261854487844f08a211c423688fb124a24cc16d87b90ec6142426684e3123621e424a45098caa19341cf8508a53716b494d52a589de433e098846896db2db40604bc980862f227fec5a51ff9406601b83849793184c30a838496db13a48674911979211ec488492788da11d44934b5d88da11d449549afa54a2d745b6847108da11d446086550c9a40642898613135d406608086550c2619344d7850d0312119c80c8156935f26244d6838d135d2db65ae861113992d765ae85730aea4abc5b652b1871a25a25b6c61116e92d7695286130c222d742388c2e96bb184c3088b5d255e2db25aed2a502021954309846d08ea2d7423392af11f6062433b815696bb2d74957c38d255d2d7632a86130c9a14345ae52af8c2618444b452a58c2618549528bd50c2218542b98be4a54b18544cf503581ae40d2951c2cd045e0c7a950c38d0b194a7e0f38a5098db))) (q (ReplayFast.packedGroup 6 0xa041b444db8906136a3fdc2990ff524ee066814700a91ed61458bd28f1f103470a8b6708ce389c708878f1c32157c2ab8e2d1c5621a43ec87b5203a38923dac3f70f691f66067827d050a1f623dac18f008e08c427d839517fa10823c7c4671c22118c5b38c8519064074712878f04621ed471585510aa638b4147906f1c2600dc03b8b5a8f6b1e3c80e8e25081a38540678869034e1ed413e82810fb34b2c70e47b596ce15142338e11031e0f8471082310b8a41bc70d92591c251e3e80e8e251c2a119c708818f16ce151405483f71c5a460c71581a70fb10f868c6927c834f084c10b8e170cf23872067c0cf1b4a069c1c980af22a9033e0d380cf1c4a06b61cb8e26834f389c0678e25034e0fd471481ab1c4206a47088e15034a355411884fb027a320449d41a7819e38940c58e15035a38840d381a3035638446aa8e290f6a43ac35e81ff8dae1e220d6c0cf1c4a08c40ff83e11c2a06b470c804903160a3433986b70f1e38440d48e2909f232044fa81bc990302bc05d834d069e0b1c70e478f835a38640678e2504621dc6146879c87c3033c7128231035a3864037809f1c2606840d18e110f3a3882118c0d51c2907fe2a281ff1b4a0e8c05e839083ff08c40d68e19051a07fc1f042318a8a06b470c80bd1c4e1e9c62b8e2b043236040009134819f033c80e8da482a3054403440cf819e38840d381a31c2a38446aa82311f6a1dc2118c2311c56033c71081ab1c52360c0d18e15019a0eac6408e1300de06b470c804903161a3c87f8e170f1e19ca640c3fd230638b23c7c1ad1c3202ec14382812149033e1188e2b035a38640c580bb051a033c70881a10352384c7148e1500de03343d3878f1c3a3e3c8c586d11901462e0d68e190092062c3a283fd1c5a45b61d291829f1f0d3462c478f8f4e033c7088e15019a06a471481ad1c32062c10a834f0f1e32060de84f71c4d1e3e0678e111c2a03340d08e1300de06a471481ad1c320a34024818b0da232043a240cf8f4e062c09181ad1c320a340c580bd01761aec7da81fb208e033c10882151c2e38746388c5904c60d3470a8e1b0672033403881c521a61e3c2a28f8f1c59033e0d68e19031602ec891918b0d4a033c70b90a59c3638741318c70846308c40668e1487c338846c183e1103e0162118c7a70461360e0d38d648463429471180730462389c6c0c1ad1c3208646c08e2907360164344868d012a360c1f08e20a14b0e7c85251358f4e06b470c8049031640cc0378e13034247d2877c219051e1b8285acd9f0499429605e80af1b1d08c60d68e19043202f4057809b1b0238a41fc8e2304620e4c6c7c3df086908c604d82310d121e9c02c4d81835a38640c581a9035638446c08e208463025404d81ad1c32062c1188e21190238a40d48e111b03467c70a4c81813602a40d68e19031602f426683f91c4647d40d08d8e8f4b034c70a43e18316069c0d187a51c210efe14282b88567033c9204231834e068c70a82311c2106b65e583e1056602ec8f8820d077e157470e8e1f1c5a0a1470a81ad0316321464182ed05d23884303834f0f0e1c1439283390cc2118c7144b298aae08321f0ce11035a062c05d8da50f4e38540668e271b023ed4347805900a60e6c0158e2b21b2385a159d135015e006c15983e100c10ace70a8da51c2204ec1598e268f4b355487543e18266384470a81ad031605641768e2123e244d471683bf05223874069834f05722ca438441ad99020f846d287a703590f863d280af0aae0f823dac13d1c4d0f8608d8e2b077e387410e8e1707460f823d2c0af0176407c1068e17003601849698e2b043a387c70e830522d906b605d8da5035a407c70b92c31c22387c17687a4835b06b42ab8e2a8f4b1e9470a4555852236420d6ce1f05e20bb470881ad1c290ace6d2818b0396385c01590a5056638840d381a31c2a38446aa80cd0f690ace70a81d31c360cac6d281cb214a385c01580cd00a61a3c34886b70cfa0acc70e90b50aaa38a471581a9035a384285ac18b09ee06f42af834d2429429670b821f0aaa38aa4face271c2a04f470881a103011e9e71381471c291e960d68e2b1b4a033471080bb190a320c2aa8e2d0522155c1068f9b1c3639cc0388e2907fa35022aac0bd017615542e841ad9b4a06b471687a5043e27d470b47a59b4a03340c587a51c2e00ac97180528f4b06b44fa8e2c84631e9c70941ad9b4a0334710818b0f4a06b470981a51c52198485282311c3942966d280cd035a384c0d280b5190a320c852821f1c2e387c0e58f9505d2157430380fd1a9d42967108e29019a062c85281fb216908c6066834f044208c419c49f58176157c80f469584c60b0a0d6c11b02c206b46428c831ce61e946d2869507ee0fec7128e2313ea21a46428c8300863e2464f8a290aba484234ac0ed00de062c34a47a59b4a02641458291050a386c7108e1d034e068c70a8e111c2604ec3d289f59c2e00ac10f87bc8f4b0d24122419790d203046ab827d05420a5c70d8e191c3a01c40e287a50406033c87786eb032e1bcc1cc89f51c4a3e5e2ca92b51c451356147821907e2103420084070b9638a47128e230732034494284d50841364649c8e2093cf0a0c1488e1d1c5a038c20291ac877f037c01b8061077e05623ecc9e702451eae1c983908f4b21a42a387d91c59) (q (ReplayFast.packedGroup 6 0x54438490fd040606fc0e084da82a3069c71689f51c3a0034715855f1c32085c2bd80e11c4a38541b48e111c4e13ec0a8457b834e38b4207800d1c5621a406780c11c2a069c71682a51c420a7c70d89f51c3a003471582a31c32085c3c387a90e11069e0068e2b034e15142a38e190746351a1ddce1d1c2e09261498694840b0b0c12787b4834f069c0598205034e10047128e15081a38a427c850b182508161c59154834f00347158869000a08140d38e1d042e087470c8e17006a072c01141a7840a003471588690fb2385406780df19124b2c8d68e1b052e386403881c51c4201240d38191074e3894103823121fa3e3a102c00d1c5621a406782051c32092470e80df235909261028e191c2a092471489391c4206441a7857b1c4a0fdc1dd457b81c20e9c03481330f1d0eee712880d101640d2124c00d1c5621a43ec8e151b220ff433087870b961cec3824205801a38ac43487d91c2a081471482491c420eec70e86f30f0d0eee1028e29049238843308e1503260ff40068e2b10d21f6406780df1912386c85f85c50dce08c435c8e25074e313c21c424987fa003471588691c2a033c2bd8e1d052e4b2a102c205001a38ac43487d91c2a0eec70e87a50de61e1c1b48e211c2209241fb8e251c4e0e9c92c46f3801a38ac43480050e1243f410190e3037e136e70b803500450eee06f86e886d338543c386f282a3054470a818f050201240068e2b0f4a0e541dd8e29074649620a8ce15031e0a0402487a5001a38ac0508e27072a04f45fe8f78801b003471683a92305003663e8e1d249a38540a88e11031e0ea49698e1906d201cc7118d430a8a00321b4c3a902a238441b48e2924b2389a1b4d01d1c4a08c41fb81511c22011c63e8e1d249a38540c786ab0dca4b4c70c84f922920f441b484db1c450da663e8e1d203a38940a88e111c2a0da47134151990a320c70f83a902a202cc23282eb1f61358e70e87a5081e101c7168e23041a072c0e98e171c3608746b14b29a40238a41fa82311f2a385c0159243081e19fc7158399043e015c34986d7084213d4713467f8cfe2ca2921d1c9019e42f2900c0cf081a480414a91c9217948067138397081a32146418e1d08ce39cc7088d6524021a2404a820d0542048c0cd8e20a3eb033c8d691c99c2a038c8b6ce2520df387c17882ed1c2241bc710505d85021a3487e91c898ef1e9421047fb9c22066c8fa47a18802315a2f9d16d1c550f8621a84c30871025e6d287a51c3a0a5470c8219053238b42a382931c3642fc37386b922760a5c710809702f7001406784671c5219842f984e102f60c3c2418120812f38446b287a51c3a0a5470c82971c42086414c8e2d0a8e025c1f04555819e08c471288690f4a152470e4121a01e384a07dc005003e005c4348e2b0aa60e9486f409b88023892002c12f1c221554073800507e2103420384011c52388c712819d00e608c438640058032026c0028e2501f6490c6d240fb81f638743d2809b0722151409785551c4e35940908fb50d1e499470c85571c560e6c93840fb800a389404d8391003a033c3d080e30a921fec975400581360e442a2812f1c22155411880fb1c52389c92c8da518ee04846b283971c3a1aec7da905d208e1a3c70c8055000a081a92cc78f027a385263bce27025e155409086bb1f6a359482383970d1e48048e48e1881f708c404d83910a8a11240978e110aaa039c6428c83033a0fd4386806f001a384c70c80fb25bd026e097839318ee3ed434783a31b4a026c70c905d1c3a3594900c7a524e2467e8ec8e2aa0bb008406787a1052a467a04dc3a31b4a31dc7da868f0d76411c1c985552392417470e809b0f4141761c9855520ba08648f8c3a11c55417682e8056a3930854640905d800a080263bc12f1c2231dc0c78e14824304bc70880e71aca048263bc12f1c22039c09247a1825e3844023855501ce472414c8295052e0a4c7168e191c42386c0cd80710f4242dc1188e2520ba0e94715854721a6411c1d386bb1b4a359463b505d87221514868905d21a547260978e110aaa039c00e80cf190a320c06085492596030c7128da51c2a04ec0c790eb1aa23ed403780010d1e384c02a80fb01fa0e4c1cc8fb11c55467e4268e2d0abe08328c6c40d080e38a42478e22a1df0e6c7134011802243bc2a28d4b98ae38aa2adc0cf042e086470e92cb1b4915566a5855b0aaa38b22adcd4b04fa00842ad824d1c360a246c8455b803a09f46a58019004232146419357089208342ad86069a9709f400e80cf1c320a3c716918d1a9603028c6ce19051e462e2078e2ca26b4a5c6b250ff833e2dce1778e2096c31b5c7bc4b55833a067c70886f3a52e3882375c4f507ea072233fcc85190639cc7148e2703a6006c8ec8e2d1c360a2c03882310166101c1c48e230b2a19fc0328da48cff13d41fb8045072e2d8463a8b7316aa108426c867e89ab151c147821904061bac36b86f309a921361fb83fb1c4a213471150a583361a340238231258a386c344800b0e8a0a3470c855f1f3541be0cd813b1f264b8c11881ad835a01527c9c19b008e08c40008003005643ac70b909d1f2a157c7168f8f87ee0a4485b4d839c4236060c88e149aab138c8074c81842a47225e9c41b07a2136e26d83c693eb103c06782992596005c4348f931c550da609e80490326) (ReplayFast.packedGroup 6 0xa042038e2300e6312483f8215081a38a46c3870505720d340908e1b019e058c7108cd3061e0c841008e13001e46340b641638112025c70c82810f4a00346d2804501f6101c71180730d561b942068e29002238942078e2d0cc2137c713412181f6022404b8e19001a369410a87a51655026e0068da50112025c70c839320b9004607d8089012e3864140800d1b4a08543d280cf080200442f9886901820a7c70d809b1676171204dc0110802033c2f9886901820a946c1401180221004565819f1c4638b420080cf0022026c6c18d571c36165404b8e19038a03ec0448281001a369410a8005217e1b8c86086ef04760c3c21a83d10782120c0b181208137067c711807303d6070404d41eb81f6022404b8e19050200346d282150f4a1e520e0c19f1c4601cc716840101f6022404b8e19050200346d282150f4a033c2a381971b061e52008c19f1c4601cc716840101f6022404b8e19050200346d282150f4a033c1c983a520ba004471587090f46151c0cb83bf0b960cc4710419f9c5a03ec04480971c320a040068da5042a1e940e08e2103d6350c1c983a51c561fec3708467033e38a20f5c545071a025c0448e2d0382388407d8e19050200346d282150f4a1e7470884671c4e38a40cf81eb1c560e6c37041eb8382388407d80890f4a025c70c82810f3a38442328401190a320c7d882eb1c3d070620080fb001a369404480971c3208540678197067238aa07dc1c11c4a03ec7c441c183d638a404480971c320a043d2800d1b4a08540e087fb1c420fdc1f98e2d1c4601ec56640fb819e03ec71683fb1c464bac82940fb83d638a404480971c320a043d2800d1b4a08540e087fb1c4203ec56641eb8112025c70c82810f4a00346d2821503821fec71080cf07ea0ff41fc8e251c5a388c1529052838300346d28089012e386410a8005019e3214641846508ce389c71483f507fa0fe47128e2d1c4617cc07d905307360a7c70d86a521061a2464080251452461c7c44097812e02fc8ec81c1011207ac712800d1b4a38ac11083991315070604b82a31c5a02240f58e250536386c03882a11c4209f405b87a5001a36941c982031c2e08141c983f70f4a00346d281c1039600140128022840b00346d28089044247c20f5c39f03d5080e015821b00ae1a4433e82b483d7025c14d8e1b054638b404487a5001a36940f58e2b0442080c70b8f970e0d080e0e58097016e00146a741eb8aae319a0e0cde9038d025e04b8e25019e1004060886922d638aa04bc0890552033c04b8e2b10d203046b1800d1b4a38ac1cc808904420e2c4c540978cfe155c067840f217902260068da51c3a022471581eb1c4a025c70c82950aae2ca204bc1eb1c4a38740678205012e0fdc1f98e2d1c460a6454140978492070470d828700e200346d281eb1c4a08c470e8097008a080c85b42499c3e38745698d82840b070470d81c5050e00346d28e1f03d638941188e1d008a02fc1f8840d080e103c7148e231c5a081487f819d1c21081603891370df608120e0c00d1b4a070410883ba838307ac71282311c3a025c0678e1f06d2322412483f1081a101c2078e171c52388c71681c100e6438c147904709aa1e5a1b4ce1f03d638941188e1d012e0224715800d1b4a01140678e1b00e20a1c85f90fd208e0f841b480c107e2103489b8e2909ab43fc86b8e1086d3386c03d880706d2388a1f0ce1b00e208c40068da5008a0a6414b8e2d1c42360c7c743698aa638b42ca88088493092470e41eb9c3a033c0448e2b08020da470c81eb1912386c0e285f31c5a025c16382c1052e093c71090d30dc61b9c86086b90f6a1c447118e131c5a3eec2bc848309c238a21b4c2950aae42f20f5c0891c5610041d283e1220e0f940f543398756363a101d0fd21a507ee8378e1483d73214641914b1c3d025e0448e2b012e151462b80bf058d069e05f8c56812f022471583a1012d05ee10881c100563fec0f586c70d21025e0448545012e386404d8e251a860e44206918b1c52388c1f9807304620d340068da5008a0a3c9418e210cc2067c89b81fb0671026e2a287a11c55025e2a280cf052a026c85e4089801a369443480970a8a022470c91f501370a540068da51652026a044c09710d2033c2a380891c59025e434800d1b4a001404b8219043e386470b81518396353a04bc1511c5a21a40068da5019e080c70c81a71912030470d8097052e42fc71086e7210644ec35c868902f600348778da48407080c43480cf071e46b2101c869001a369406782031c320a542a48b291c49080e0a88e2d10d2003406781a71912030470d8097052e42fc71086e7210644ec35c86890f5600346d2817b80b205ec6b241a7851e21a40068da5019e02fc2aa8549081a101c7128e291c460e6494284d50332067c0e28e131c42386c19082450382385a0a8c869019e022614c8088801b069c716857b02a20da470b800d1c32475c567400d801a38ac0d38e2d13ea38741b48e17043a080c3a590fd0502451a1b4c151001a38ac0d38e2d13ea38742bd80e11c4a02c43d28e15006a407c70c80490502085c101874d0cfa1e1c1b48e211c22063c96d8d4300ce388c09983f317f9080e0a881a71c5a15ec0708e25081e38541c8839325aa1e2495e4151801a38ac0d38e2d13ea387443480050a8a157c70c8281042e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x153e28d85bb0a9d172e0c981910fad17160f181e5156515ee14f85d48af301c43a0438b871638bc718457185fa0bfc150925e8acf3aac74a813b1bb5156e28b917a8aab183466c4549a5ce339a2a3c2d119c914b630491588a57079c26fc60f0d521914389871909bd13862d681e90f0a3fdc26fc8fb0a55136e307916689ab3b5466b449f8966183c8d84495824e0c0a23fc16125450fc60c781b887c3050c4c043c1859a28ca1dfc469025e008a1ddc04107090e2e03e8e2f1d22096c74b436980422e147ba8384867319bc85c4335860a0d82198d1cb21da24ea15cc1850072060a15ac6a70bce14a2151c4e90802142a14dc4d10ee90a0625684d11b2a125202bc057050215c44db42818ace30ba100c1e704020b92124c46d1955019e01a8066848b1e147fb90ad0a5508ee0f382cd21a908c63078f5c840f081c78b8ef10422383a103cde51bce087c7644205840a081c6de823109f23b02118cec50432374a103cdbf043e084c6f184f91bbd08161028ea91dde13e47744205840a081c1088ead09f23c52103cdc509f23832102ce051e21080e93c8d35067a03e47cd8302825304a416892228403416c29641fb8c4a052436187c083eb00fc01a815a83d70ba410582ed177e48446a741c7924e2442053c0a71cbe39241288e588383193c1af41bd85a2354a0d6c66f06c1067e7038e0b0cc237fa0cdc33b05b9065e2da816682db2fcc91f8bce82c718f463641218c6e183451e40fb8b6a2a7a067c60305f502a61f183c6814f029c78f82571db5029e12d82531da1025e32881888113035462a405796d235d45ba401181b609946bc400d87c63e2a002c097000a38646c8801101c638940028e19014e0224708800d1b4a385409d80570152029406182911f2638b40298689214a1ec2002ce1f011238440068da51c2a04ec00880c301f6385c0158057051a38841438e1b014e001406787bd1c260c84872900e81f7015c1468e21050238741ab828702c6386a053c057001a36940538e1905020a3414382111c3a388470d8e171c3e0d5c0b140a79c2a015c00880ad001a369406789391c420a0c4f3916d1c39025e70e80570506388414092d880af015c05380891c22004406180b3016202b40068da5012e386407d83f71c5a385409d89ed0ab6243471540fb81123844008800d1b4a38940718e150ede387204bc0a70112384400880c3001a369404b8e1701f638940718e151c3a04ec879924081f700346d283f507ee38a4716855f2401025e04b8089001a36946b281571181025e0e58011016200346d2820d012e387411090d91c55025e00880b1019e21342af8e2c80af025c70c893900ad025e044800d1b4a359404b80891c220044061800d1b4a38540c789ec812f02247088011018602cc05880ad001a369402282150ab6084470e8e2b1c2e038c7128e150276063c07d87450d12025c0018d50812f0044061800d035a369202bc0891c2238840cd8011018600346d28005012e38640cb807100e6002c70d8e2303a647dc70b80571c4a038c70a8e1d0276067a02bc00500e2386c0e980731c4647dc70b800b0002022470881211c3a015c344809521a1015e0068da50436004406180b302da015a0cfd0eb103e49020cbc0891c22066c00880c3001a369402287450da2065c0448e11033600440068da51c4a038c70a8e1d069e38ca0cbc0891c22066c0068da50022030c05980ad000a048470e81511c2e00ac10d81c702db0e648cf4121801a07ec6d2409781123844710819b0022030c059800d1b4a011404b9123103a086410a8e171c56387407d90b71aa243f400782070a8a315a07dc07103ea386a04bc00d0f4e3692044c00d1b4a385404481471c4d02265e58e19032e03ec00880891c2a030c0068da5008a025c1088e171c3e0bbc7108191051a1d140388e1b048a05b41a68120832f004495b808882db2f2c70c800d1b4a025c1088e170112058e13182c0812f2f2c70c812b01f6420c00880891c2a038c71280c3001a369402280970fc61a3494b8e21032249f47c785450bae38b2090cbcb1c3203ec3928e15061e0cf47108191066903ee008800d1b4a022407d91c91c3103ee3ae86890022022470a80e31c4a00346d28097043208447158e171c4e0e5c0a384fb127611fc012844d013714fc3ea40978022022470a80e31c4a030c0068da51c4e0e5c0a380588113389c70e8bcb1c320a040068da5042a00440618097072e0e6c7128e2b011238543d086b7028e15148554097801a369470e8bcb1c32417436a808988ce38a47138e1d001a369400880c31c2a051c0c984f7037a387c1a78b728023026c008840d16aa38a2008c0111c4a00346d28089012e386410a87a5019e04847108d571c3603ec2a290bf21061a24713913512a503ee0908e21013603ec0068da50112025c70c8215019e058c7088195033a384c7148077159a38b40cb8d4a82c7004471280fb012e3864044800d1b4a119c7138e29072e13d482e874b18ed04866c0809b8242386c03c80111c4a03ec04480971c320a040068da50f4a0114067809b216e01cc71184071aae0304710829f1c5a127c0398e23080e025c70c8c571146151c715409b8242386c03c80111c4a0224067809b02c60e446ab80c11c420a7c24f4163a1fa00346d2804501121e9407d80971c32) (q (ReplayFast.packedGroup 6 0x56c18b8dbe854b4e4c2368b268347068c15250ab945242c2837c60320dd42261829089214b180c0e78542a0df0bfc83782fca1132e44838ca191ffd41be50c8b8ca0bf04ac67281eb06053f367e680f4a0bb169c1db928099f73f344ca410d821a33ea82dc5ab23291c1e1688706a09f12e432c47078e0e48aa823c01901213c7678e925ea07f12dc5e35035888e4a92813c15902ba0444032498f895e12dc4c75015807a0622802c6150c0e192c2304aaf8c2a18ec221860695132a2425a8aae9ffb4a340114ffb8bea2c527f9c6151ebe2d6a1a4c347069203027f8c04d04f13f7e26486010e8211826d7c2751b5e09da7ebc61508c24a34684831716b53f5630b84ad09a21de27e3d28b07051f8e3f18e289f570e3436e4f97865644b45ab4f958fc615827c9cf670a25052608d81489a6f1a7469b85f49f1f04048338d2f232d3d5618286ee9e5f134465f8bfa8acb187436e838d0ac93c7e25991de9e33043c0114f17896a12cc5be4f158c664052788c6330c6a30b2777c34501813ba65b88519046a262a357c1350d5d2a6e257843f153644c23c9cecd0f25045626081149dcb130c2894ed5811e132c0c24e2788ea389a768c4cd02c24622764c66f06c51bbe7dc86ef12993b166cf824a9d83182c8114ebd89921522680cd010a253aee0808d2e9d6f367c7244b3396662afa1e9c3d304e93ab67d392049d531b746cc4e978d72021a748d237214139e62d28b709cbf0d4411582a9212139662da8d188dc31b848f54e498b6a023c13c4e3b8c3214b2719ca0b266229e2717c63316ed38b67f985029c57470466e82411ba538a6105856086cb19bc1b24e2782064182712c5a7209d369e31b852c8717369c645813f0715388e2c191f29c430cac8b94e1f890605a270ec5b318d9386e271909e9c3318dc82f4e17811e16d413d4e158b661f4239dc5ab0e75384e2d585171f5538460c981b89bc3086c6f04cff95b6105457447bd8f7a0b7c2f585f119fd383632191e89c0f184c31e93492425342e30a80f508be00fa50cc5210396150a48dcd0b1431243e487891a93b719bc28646dd8dba276c5b5857713751b765ba86dd1399381675d84fb1ea937fe60f9231179915761c283810b6237ca01ac03503963a9c1d1806500ce02b405880b3203e1574011812703d63b1c7c391609bd301b40398e3a9bcf06f4191900e9bcb29741568b3e9bc70ab452d4ddf8c76181c6e9c44b00453716236899e954b2efc552475796621d5c59e4aa58a722a92210c3f7084136fe07b8b4103ed36f601a81f69b5f00ec0fb4237838a0a1c11b4da5a39e3b940294d958cc222da6c8c60124c6128a6c7c5830c5d361e5118c189b0b01e48db4d83815e02f421c4d8196ce3e7a502c47108da28126bccd791d6e13d47ab4d7989ee3d5a1dcc3b912d607940f389e4830306040c484bf1809014e01480cd0282014a1dac043076935d607184389ad7195c6b2c64f0a2519f633e8c428f1712dc3c5917a9ac710248204d538b5a16ac50b4d4b83ce44442b4930e9a8f077c34e4d258c3613447f04cf588d639e266cc60b1ff933267eb8cda99872d9c66f4cab8c12449a652c57f1be532661968c54992f2f7c2d38b80841f3b84794820f1e093216274850c990713ac8674c81827a36ba152c2a5069531de1a58f2e98ab0d4c8b282da989f169c5424c49952a11cc53a4c3b9612169c5744bfd8c0648225fbce8b211d2f3e05b8a29179d026e021809a97e701bc24783f906cd2f3e802916097970314813470d87f61c32027c3d707e6013a5b9c0e1228115462a88c5696d30d4c39887331fee44e46644b5fa1ee40ea5aac4e31677111c2344b2b9ec235ea594c6030ae11f5e16681e70fad2bfe306860f12bd2b665f384b318412b4e16a908e95772d042b84a9f8742150a541cc3f0b4a30c2533cb310b4a2cda146c9310b4a24da144c28d05123bca51ec10d19cd28ce7ef91188ed3077c3b44941865a250208ac4e30a190436086811500451e3e0c6878e8dc316ac370454f8c36153a101c2d5040527d60c7913e93db16a46b549e78ae64a7a4dbc18f1c651ec601087b092a718f456c40878a4e021a1ccc2151b0900ae1cc802a8be7038c2f9494d8cde432a49cc42f0a15249e0718afe922319b475e41f983a207e243cc0c5247521360139276903f0c148fe481d8cd6445a404c4bb1985201e036910e8ff7068481f47e3881e18ec7dd90f1001108b680880f30c9601dc5df8189052e08b23ecc61516bd0b5e16b9376893318dc24c47cb81d21f2a3ebc5a5192d1f563078c988f7b183493447b18032299a3d5c5ad1fa91ea609c8bf6814718f405147a7802e3c623d2c63b18751e8e26190708f4312bc55d479d895e3f1a3cbc2d326051e5625f927a88670e7c219403f807e3fc23c7c0c70371094e129925c8f1300fc01147878ac20e421ffc3ff1b1d00ae015821f1ff51dd60d18d568edf0d6432c429f853e32923aec13d12991d0608b810f23091cee25a846d25311c9626691ae8e23059c384c5b5257d1c1e7cd83228e0b469495d86f88df706d4237910c8de7082c0ee46ef8cde131469281ac8dcf044c0af46e5820221e2371ce5d04f51b8625b8cf48d8f18248f646b98b6a42e2355c61322111a560b08d688d231604317467f8afa422233ecc370b7630f22f9c4050871) (ReplayFast.packedGroup 6 0x11d4081861702ad03fe02e857701621594304838d02562d345aa8b57087e03fc32786570b622dc45a18ecd1ef903fe28f861310d2158c6f98043138a3a2c2a0405d8162159430e815b0406267c02e88c108ea03fc2e68495065646d42fd8f47061a19bc764894d0b1e131435590ed1f21055e90b854281ff056c4b3899f00ba230408184750aca184c0ab8649132a173453880fe82af15940ad87e306ea0db410186130f4a259c4cf805d1182040c23a88690ac6150c2e689c7078e12541958009132a3b1c6ae81cd1ace3a0a07fd1b51d110176101815b00ba055c2b289c70bf618043f180b10c2621a40958f9f16aa13341b691db09aa2b0484d82e901fd1356434810b007d055e10185650c2601740ad87e30162259c434836d138e13543f1812b0746055a26ad1db0f4a301c0ef860902020b94151870f0e323d8432282470c2e13541958bbf245626540a844d5a36a199224ec3611a3e143202ec5650ac6056c3f1886900ba3a2c847820b87462ce202ec15b01621274327865700ba2b047c1851280bb056c4b38203093a192402e812b0aca184c434810109aa18047cf8ccb0ae2133407983051b3a082c4c244d58202056c4b3849d0cae193c324805d0fc602c42b2861310d23b1c7aa8d6b130a1434151842f099a13ac060820b04120b5a24ec05d01621f8c0958b550aca158c1b689c723b621a42a18f9f199613340858bfd05d305844cf8121135101763f1805d02222b02105c9cf146625ea101c15b0fc6159443481eb85a62b4a0adc38d05d2159428f80b10c261874434815b03d60c3433782030c92195c2d885b315d6397454689d11a1a00ec2878d35093a2d6a101c2e900860e04174856502b618740f5830d11821c740ef80b10c26130c19c820283d7056c17480670aca147c309886900860c5c5ad90d704163b1a0add3690aca056c2d185b103d5056e17480430702158c2b282e9138a3a2c0ad804310d228a401184d50ac615947458d2f1b7e054c32f49c58ac6147c02181cf03e2286471490d921e248aa0adc2e90aca158c4e28e8b008621a4514815b0045271602181cf20e10ba61c682e881ef03dc538471d88ea11f44c3455d9be6195c327839f0a2507ae26a81ea85d30ba426ac98b08e2267a174c5650ac637cc2d885a326d207ae4cb89cf133e12dc94940b183d61f8c1d181eb0fc61594058837105d20bce6e289b285d315b4609846d17b502c62b281eb0fc60dc4058420392ce273c26a897a816307ac1748f1f03d6271c3f1856506da476c05881eb21de077c2ae40b18ac602c40f5861d0e3a0ba4186820306560d5c6e3849484071c7430e82e9061a15940f587e305e6059c2b18e8b04064302179c5650ac607ac3f180b121de21a457a82f30a86180c2908303025e423a179c5a305e643da174c56503d61f8c1b690ef05d20cac24a856d18662e9c61c92a9157112564e791b514dd0ba62b281eb0fc60db405890ef10d20dd4514849502ce0ba224ac5631d161254860471d83d6158c2b287e30e3a27140b3471d816207ac3f1856521de158c553836d0e3a27162d98e8b1df64304097906e8e3b4c7c3048af50d5a1ee47ec871d138902c60f587e30aca184c43480b1039608345c680bf154929b6106829504e90ba657a931f05d10bce2b6871d18710ba638e90ca81630bcc17681eb05d215942b187e306da3e6c877861301623a2c50c8209263e192492f8323087a2bd47d18b1f0e3a29b2058c56503d63e6c1068295016216cc13a40b1816215940f587e306da43bc98f8f8b02ce2bd458f85e319150bce87285630aca07ac8798b8d05e600842908e8b1432195c0b3856514e2184c3d28c05030543ce87285650ac607ac3f1836d1f3621a41ba8a2921e60c8c7458af521de4c7c78f90f78e3a2c7c4e2c619138943ce43483751452423c09782fca1df42b42b68bdb0966304a876c29518e14396434856503d61f8c1ba8a2919ca0be40ae4f1f8ada24d455c8bdb1e3e304a856c9b30966267a7adcf5b12ad417e61985a9149d10de05880bf086d1f8e3f1898b0ada2dba3f1c5770ad6270a0f5c38d03d515763ea871d12d507ae0f585650ac6147c77d81ef1d16184c434855d08820ddc5ad8023184604bc1e390ad001115760f585650ac6147c77d81ef1d16184c30e88690aba3f2447a865f1d8d15760f585650ac6147c77d81ef1d16184c4348541871e008c514905f02b60bb4878856083d7159428f861310d2158c2ae8aeb03d611040218d4f0fc62d6a0f5c38f0a821574033861d11ea197c2b2851f0c2621a42b190e5008607ac0e78b5b0ac211948788302a1cb15042ae80670c3a23d432f8aeb0aca147c309886900862d6c0a890d788ca466a2aec5650a3e21a42b185430c92157485882d30fb115762b285630a3e150c2d88381007a150482c8657031115062b290d70a8215723ecc51f06fa3fca2aec56521ae158c324851f0c2621a44ca90e50aba28a43ec50e5808200dc5604c8b8e3a322c7d18a2aa1af15942b18df30086435c0f890d98a3e103c71450d78aca158c6f98aeb10d2159430985630a3e37cc0218a2920be008c8788e289bff11dc6ff5071a0e207c2869c441190542b68568468a1a306ac27850cb963e178c30c8fa317b94306434908ea17f04bc18150ad83562d1a59cc10b1671056e09382ff006a))) (q (ReplayFast.packedGroup 6 0x2d325a8c58b1a12124474f40a78a66029c6654aad9f362ab2481ce8316a211d44814f258cde413a6a9d34f06ae0c8a35dc47122ed17262e486ba92a3354c4a84f138c2e18cc16d852d0f72254484085ab129125464a885af1325004e7388e091d0e3c947898f31005a0854009403b8306062401d91048943316425080fa948329042598a269bc7378c4e641c7838e455a053c0b500f202b405b80b9217a018405341dd999607746ef5071a0e2271a71dc079014f21a403a80a6838f38ec0e350c3a186181a812c07900ea02b405b9024814f029c6e387fca2c3007c29250c383ba3d7a352c43718b108de35290c3046d099e1338ec89bc7378c59e425d84ba46ec4965159876e49ca637cfa718dd0b2601d82c8a27f44fc4dd514785763e4a8a0c5ab170144fe2d58996a277255c2d78996a26f23542d78908a21f062488781829f43076c7d05135987a169461751278ac64362891c0ad00c51f4e30587d2a22f0edc24c51118b5e2eca873cc110b562e6a761cec311fd2e968738ba4a21f00f48824fd195d212dc5784ac9960212cc57844fd9fa22fc42578bcc89a713f42698ac8a21316ac3224e2d836a38b25d2cba50b5e2932865d0cb14b5441e1d58512a137426c2864f4f91ea3d3a882c189012202bc80750ff97ca12bc60450fda1f212cc6c350f997ce43de90e8bdea1e718ec87c50f1985e43be2d58bb2a1cb24242d58930a09f18ec82750d98c16496a4c8c63313211c2e33e870aa1af19440c25039a0722352865c5ad185d40e62d689309b0706340c784dd2072152a657c4cb07ce360c65750c181c6426e2018434826f3a1c09b8e089e1f08447875089a422008a838c5a513753d964d98415132d060604b818106c53b0e761892a9df341c45b84ec3882a242209fcf05027e3a526f0cde1220a374410a8ed89bc33be46f08ec2993b031c64e42579d7e392c12b8ef284c7098c7b24d75880235d248dc91b224931ce0718c72a0eb41cc1395071a4422dda831c415176541865c682fe9f47454c1144dff8dda08a2362c6c502952e5e30686a90e2614a42f68fa2971748c45c54b5582562d525c5cdff1699241631d84bf0d5503fe07f890496bb332c85548cd96ba2e2c2568b969193233425888c8a09331d427192b50a152f7630c861717b940fe70b8e49052642d27efcfdf25d90ad631087b922721e1415a503380f2406e03a901aa01b17b422c4fd7897e05e490744198832418a7e1c07900ea09e27d4c6771bb52fae64b86ac978f2f1c7e184af17d5219681588649f2b16a44f04c7d8cee31f413d4f918b163a2a1edc3b707b529fe2218a7f23113e0e71488fe9efb24b452a4f698a3e42c27a3c7b102f22a3278fc279249609ea74bd0e11a12062264fc2151d5d274e64f80fa928f251c4c181e513a527ee2d489fa9c57169c4844d818a3e36025e4d0751c5510862658e9681af035c2104253818a094a1b4c01f06d1117e1c98bc8837703540dd40f788be03da086d02b021933be25f8cee92a7192c4a94de980de37a278bc64904f60cdc13c4cc589663312766c63520190ad630582b48ae70114819423b8ae608ea14dc4ad053509262598248947701d451d42d7803e0b5a1b4c01b06d132ee06992c68113064c0444a1f888a32ea445c63b111506ee0c981ba941318e47d44a0194022822502d35f26f128065008a0508ee287a5c4cb8925f13a7e303845f20953a2643291569d0711c423e89189bff18746ff4e2988e211f448a4137826e3a7a519c63b1f8228ca713caf522ad2f1e7e18bc69c0f195c324860701ea3da26e2cc89064536fe11583289ad712cc4d64d678c9e09d207fc4af01fd34ee1fe83669a3f22a467c889a9a1b05dc6b442c984da0b2266fd1e117bd322e12081dc983b2e3c5ddc5a718052df660c85a71735277e4ef8aaa95db4b245be84b117752b8e57684b715c5305e21f9048972b3c5c81f8b94932318d44c8846d18392f765ee846d182d2fb6380933c96bb12c425a8bec95fb16cc70b827b1407022c1c049ff93fe12c450147258e4a26a2569c51f08824a2c703447fa0c23f6408087b903060ccc23f4aa595fa12d45714a6f807a31fa536cb710b52281a519c447230d28660de8302938b3e6c53647e3933e15b45ed47d5989e2afa38ecc330b4e2e9a2c7c4491ef515de3cb87d88acb078c51345418c261e942908e468a1f131485744d585a24cf224ac5b3215d0ba69318c74840724dc2d488d482b718cc31a8c3e82af2d7469d8bcc81632a1455f83b715450176058805d0982159430988690ac60dc4220928b0fc60ddc28f8c2316b60f1c00481571fae0bb47ca415790d2158c51e8cdf082238a207fc4b7171d017605885650c1201742b680ff17b62ae461c86330c2e055c2d1864f0cae16c42d98ba7149e12dc0f187d51f5211d458389350e0e0cac3c941578c2e15b455c87e30aca158c0ad893508ea040c3118e2702ae2ffc5838601097205e41b6920282b718cc3f1856d15721594304856302562d545ff843f095e0db45d3815b040613347be8c32840721a42b1846908922fda0add089149e2cd40f185af055a3ea41188b0706561c1a07fc05d0aee159407f815b0b66080c2bb838d169a23fc5bb8a0708ea040c977415b80ba15dc0ad8203871a29d20adc5650ac6147c02e80ff0aee0e345a688ff16ee) (q (ReplayFast.packedGroup 6 0xd5c3778359120a0cf402e8452866f00c417c833d065616cc80480a700ba184c13d8275009a08ac7cd916b02ae01743128de10f720ccc4bd89cb157e18b44b542f9806216cc1ea80a702ae004c01885b300ba0cdc1ea8453097e125c17c44538c4a1ee43a98a2f15ea111660e915687ab184c2878f25026d0cde01880131b5634d41209006838f0904722403180620d1419e8343014e004c02e931f15ea071c7dc8f67122500c619b80a7002601740188a2f02ae070a018d1a105d2244c21790ed006216f43fd8a18866f3b240b38af5014e017498f81c7945e071a17cc37505f1070e98f818182ce389a053c013030216cc1828613025630340de80a68303004c0c08343060a184c0958c0d037a017c05382c322d106060c091f8837b18042fd8b2883030c14549900322f9029e1d78542806336ac69a82930cde46842628f92804b043c08f401380261874012818100620af48aa918b140a0df4053807504ca2a8401084448063004c012861d03020174309816718362e2c26480310fd2339c1be810f14522a84665853716a1060648990c11299057e2208f7b023f0df45ae402580ba184c30e8025023e16cc13a827b140a01e48f2808b154228a4290815f21c206f421887a5078e06041ea41bd8b664024309916a82bf132440f8113143e060a08fc4c900261874018811f0fd2339c1be810f1452332c5ae8aaf078e3f24051411f8cf646c2018c30502260cdc018815e804b004c02e861d023e16cc13d80252012022c032918a823f004c02e861d004a2d2c47a8a0102ce2b548c5830523f208bc01890451a090096764894d23360cac26691331205004e009805d0c3a009426481bd0b660af4502915506fa070c1e380a700ea09945148445025e114c08f8f6888a7184c2c58491229641ba222d16700463bec29b858a814f16cc15e9155057609e4053858b1ce9070e1be8a050c2618ec3d8902b0886459c5ad41bd838600940de8012866f132499941bd866e06f406d8f8a837b468485381671836184c2298c5f0ff611140de822d1575114e2648357030a06240878de6866f3edc1be82f99452150215bd0472191070e00980250cde1324309915b0de616cc8578905078e047e0048357062d009644185b3170a00945019016804b18740098883057a45545c28fc5023e017431e82d1067a34d493c8669002205841e38025168210f4027ca2f0c4a1ee43a9876308a62f7c5c08f6d1781009621885b3170a0af48aa824f0b9a27142c58efb0702033c01283051e9e38247388f591d723d447a98291008a03440c8804e823f16cc12786130cde13142878f251b36165c4a98337015218ac004865b023e070c83282b705f22a3426e86670a9604cc37b87b491074c7c02e86f302ce28bc71346f3802631cc48945bd898a425a22eca2f22ad029e2d9827900f2147c309837d0de628a480b91e5155e0f1c08f8d9f08ba4632009c05d0c26004c28f80a70b6609d4804827b2026022c33b8381140a47945148aaf078e45ac21881818a8a42c431885970cb6164c2de865d00e6360c1f9912e814f004c0c0867b02ce0174441867b02ce13240899087031200c405348838d4221967e480a68d434c7c35040a786fa147c3098a29155e0f1c05187d9014e14da33dc4c90a3e184c1b28fb91d920b9c19e834505da411455790c9006219ec32490c31682111415c418194de059c8d78fc520960602379c63d04823fca350d02b11063a2233dc66f0c26196479283c7014514de16986f2814f411433d824b1d8a07649c740138c3a004c05385b304ea09ec04583d488ff479477d8e8b17ae033a1eac079145228148f2858b1df63a2c8b38bd7217d07761ea8b1724162332053c47f0c3a004c8d881670992184c2c585370c9e191c2a1906f06fa18043018ec503ba029c08780f9030507761be8613022647e43508127210e0be40ee87fa8a6f1874009858b2362059c57a931f099201743048d9b0c4a1ee435688650a6d11fe30e80132362059c57a931f0992017430483050c4a162c3dc91390d5a21941be85370a86029c3d883d51dda2c5c56f8a0f0c2e11fa29bc64906fa14dc85551b1899219bc1b28fb91d920b9c19e82ed208a162c6cd86490c260df429b90c2a0b311040958b469b37184c2a185fb0cb104de1e3800880272bf430e80130b1601747a2401394de059c02e861d060a10c42c58f531d86162c0098b850496195c3098fc520b214dc7e4813703060bbc17581310f4a379a009c58b1b36184c8d7854319d63f2482c8d811d8a0bc400951af807a0e028d6c33d17ad41be8378542a33f04ac6c04e1b8972386a537cfc5233629c45378380a3370c141b25195825605628c6c76f22960bea8c5c8f5181b0c1460649638b5e29724afc9630492257a502c5b30992184c31e8a04a30b12d4363500786ea3912502cc6d200e0df4550824104ea1dbc5024a11a30647bc2964a0f942212d42568a0ea30726cc25a8996a2db0df45504a2da1662a8c70c8a84942328b470c8a10a2d71314337850f129a244c9168403086a0eac2484c1d992e45dc60e51678b661484665808b202d45962d38c3ea1030dd41894f8381be09ea798cee11bf2086c7944e83955611dc53a4487890e2f2a104cf9b04120f4a5f1c6250f721d4c3cc845b21f2325c2cd877b17c538a67c18e2908ea) (ReplayFast.packedGroup 6 0x2c14108897a848b13143379131020231fc0c1816106360cac764826f18da17f48c9411f85b61ee43c28633037a047c1228341066e0d621a0c99f13ce079c8928aee848b004c8cb8ba30d8e12dc5ea411f85b61ee43c281bd0026465c1a0811f0756265c0f39125048a241c0818b7e875706f408f84c51e8e0d04009919705b644e43dc86330755047e1a082db0f721e140de811f132e079c8928bac823f05bc08f83410026465c16d91390f7218cc0de83ab866e18244d78e1913310d060099197098a185c31983ab1e8e0d021d5c01302de465c30b8633023e0d06576852c823f3ee4262866f023e43ec0bc911d022223641378bc91d9213941a04337896e0cda1acc99713ce079c8928ae6866f16ac96842678cde058c19e82671a6906f656380130c3a34a40de42e98f721e148e641bd837a0b6c0eec7b90f0a473455f41c388263f520dec013156505be00981bd02de070c5d2805d253626bc4ad41c3958e05be0de805d0026185c0e181dd147e284c0b7894913ce08d44f4851525d905be00982e900ba28fc19b816f129d0cde0098a1300ba0b6c3dc878505f3079c29842e99426017451f895705b61ee4108c1e722de09120eec1bd12ce278402e82f88387017416d87b90c6606f400981dd147e070c4a882108387017451f8a13038507760ee805d05d20be616d87b90f0a41f20eec05d05b61ee43c2861713ae27642d586e105f211d47aa88c4837b004c618805d002618cc30b82db0f723fdc5248a13156614b40ee81bd16460eaa0eec01303ba017416d87b91fee44e433780130c120d644c98e19022a26920eec05d05b61ee47fb833703b90eae552866917110d660f1916f05c90cde50986c715da19a45718b23150212dc54742f98e76243c29842e992a218cc16d87b903ba084451f8966842325244a1894b096e4b420eec993133a12dc78941c3935e1b1c4ec84b713ad06f64d6899302df12d4789411f82f21e5487984cd0bf2338c89940e59a4234e41088c7a809f10bc02f80e480632afc0f389c0802718740098031023e013c28f837d0b6640945148ca51df63da463e8b49062d013e0278031023e16cc6528b85235e3c7a027c0310a3e047c2d98ca51df60174309863d05a22d0474f8c7d087a0e045608e29007a33bc7de8c7f02c2013a08fc11f06e2004c02e8031023e05bc30e830d263e06f49128181180e0b04432807900ea1fa46748101038607746828841096220fa0eec9ff08fa23220e1c6c7195620ea0dec0130c3a00c408f816f061a0b0428f92ed10ca3f247988f2900f201d462087fc8303184c31d902b088615da0b7cfe3023f00c41c6805d02de38a408f417b896e11c417c416f80620e340b7931f00ba05ec57a818109ba2e2a0c0c6090d8e1a9c2968fcf0bca2f9c2388e33131505ee0b384c50a820e020b7c05d023f047c26e8a2e823f4c7c0c0931f05d2301c8ab40f792c6286a018c11f06e200c2067c08b04f100c60188013023e409407b80cf0c3a19c4482815706ea28a40bd8449024e05bc6e1417ba11e0e847454127825e11245a340f78026049c01885b3023e0dd481286130c3a05ec29080f7199505ee08f803107423bea093c0cf0062004c30e8671120a198c6d582d1023e01742a5802102ea401c194832b0456049c0bd8efb0a2a2f8c0808bfc824f004c0188dab023e152c010908081ef180c30089c5066e049c6e183030a3a03da018c11f06e2033c0b3805d037a28bc01841bd95ea4c7c22e412d825e15c208fc0cf0026187433881bd0756111430e80cf037a132402e8613023e1fa4673837d021e04b208fc61d0026033c0de835900ba070c08f8adf03ba2c541968b16823f0174067861d002606f41ac87b10d4218ec08f44459fc606f21d5c4c90b66162c6cd435986b2059a0dec61d019e004c02e8671037a24143318b8b0c4a1ee43a98c07088906f698f816715ea2e2c22e40cf819e0dc40de43598f4e0df47c88aa0837b18740678fe300ba33a4945810f037a082e00f90de837b184c096ca2919962d42067c4c500261874229812d037a41b410583750742033a105c12d037a114c00984c520da13142a5802102ea401c1c488d9069106f6229820b025b04b457a931f08a6017417481bd099a0e7c28541bd8c1203fc363852d0bc618645d58b99143904b6229837500261e9c1688613025a180466581751b3904b6262812d0c7a184c4ca8a71030605c422980130f4e18741868b21068e3d9c6b28a9e825b114c009931f00ba1e9c262860905d204ac60382a30e0e0cac1a4893926aa13340809133048e0d6207bcbd704e9033e77d8ccb1df616cc309830d037a082423f80cf025a03da0bdc5b3049e0e4c29383af07560c347708df91e7a05ec782820984122712105cfb906ea0e8477d820b1995152e2d982d106ea423c665820919151506088901489bb0ba407f4453898a0e04825901487ab2ba42588af886b332ac35687b911950cde09781bd861a06f217cc60916a61ee45bd861e854b18e431a8aee81ef055413a40a7865a2c1a018cbdd054a26442964013802600c428f857f06ea329477d8657014e059c07b90450a6e3e943098a291c0e423a07bc6570c9e19241b8851f0c260cd48368b5b145203dc703818314664412053c57f0ab900c60098371014e0be419b83570dde055c01882f9066e)))) (q (q (ReplayFast.packedGroup 6 0x26745b1866b16262ddc4c58a07055a078c69b8adb0c7a2dbc30d860f12c62d0c5b88ef905f23e5c881499d860e2c4c4c58a0703c60c2447f81b5133a1cc47fb82e50202040c8a78b4c887716cc5b78a750c1e2ddc308843b16c619ac08a904f15b62d5c31e896316860be45b8443b8b662ddc5b7861b060e2c4c18488ff14ea183c30881b5143e189c5b88ef90a3610ec56d82d1217212ac51f8d8105de0c8c1158ecd0b4e1c245a14a3f85a22ddc30892ed0f4a2d345ab810308de236a50fc3091f922ddc5b7861b060e2c4c4c588630b9a3be421d8adb05a22ab41038a11025e0c0c1958353220235ea4a3cff70ea6287a289c103169913a62be91f284e7132408a8b6316ee3fd458981b504e3303c5d04115a38e04541838b12822b19ac308830f131629d413884c121a604545bb832d15f6281c86485130a1a251c04284e9086909c65bb8a75217623fc5a6810322623fdc398870f21ba0b344c591f30cd6184458683190bea343c0b0822b0552281c2629091151a06144cd85130a1a04bc668827104e528ee5bb861716d629d473c8ee8944716ec2d284189443077c08f4a1f85be17c4960433b855a0cea3ecc63d0fb20e0250ecd3d1ee10cee0f189ed06762c8a50dc94f1661286651a82ad135126764ce898a942b005c8914a138b4e49fa508c1ef03da008a02cc0cd00b1283e58c8a0f0442086477b4a0f9bda085c6ee4a0582660e8c7e449f78ac618ba4c1c56323e5238647081888ae315c44c18a6503c627da501c27904f60a4c8c849ff875e3f224fdc57d1df527a6510929d151d276e46e8b3293b318f46d5932293af01d403d83ee93a3017430b852c85f312c417c49638c26258a4e2c60f228927060898c7e936b138c25c89da935b118c7d3427193a209c428249a381ea35723d4c9a3135a231a0a2cc01028a26d43d481431b7126d60a28c811b6126b615688d4934b289c1568b1c93470ab4478425d855a09724cec6f9140d09ce2628273010a426a246c0bf0919266e5b99226932700641c24979809a3e0c034496b80d2038428949638b623dba4add0e111c32384019495580ba1dea0e2c04903892546434807b00f24664456403580c200d47c382fa84ef334c0aa8276929f26ec1568a48929709049a943ab84820eaa4a4c5cd0ccd15e61ba865b211d102620484f0838b07141438578928f16d404784cb0e35250e1698e8b03da16cc2be820926a60bfc17d8241047a04c41a549399f362e3419149298b1e2476745802303de3dd2096ca29025a008a32dc12f0cb62f3c106490389a23fac81d48e58c7612f472c48db99fa3fa481d48cd9c2e004a17ecc37188630245d982f91879046e08d82fc919718ec0c0815e8887110c46546f38de6330a465c63b0c2a010c94748c98b062ef2012d0010992339c3238024918b27ec59b48bb97a22a3245cc4cb0b621c6a245c4cb09152266306860f1529220e1bd8a2890cb25a42c28eda90830b0436e858d1db520fe305905a903f307c2598be48fd30dac9844281887e0a0226ec5ad09b91d9607d83b30ec9136e0f484da8f8342ec05c80b7016a01ec03b902f0c8e19441718dab18ed1e563ca899b095e268a3cac4ad12391de60f38b868e7728545554707965a12cc58e46f7855a278233dcabf03ce19ea379c4410f2e28f2372c1e520f2255a0f2c1e503d2259a370c2d3251a2a82367c5ad12ad1a8651189288cf72afc0f489548603184478e83008cc70d1409883008b37166c45c81e71189196e16a8f768c5b09dc13d81cd235918ae1b98aa086c30d141b0461f983e12d45d945ff8c7218d447245fd8c1612dc709437986f22a822f1c5ad03d243622e5c4cd23a116f660f906316e9137631984dc8b3707a445d44dd83d2182c26e4577991e26d22b8c527128d157690d8abe8a9701e403a82768a6f09049c644bb811e132c69784bb0309148e06389fc89ff05d419444dd8d4e4c1c86c44d387ca0f9c4a9850e897703cc538408d8222023224ed2a7152911fe89886e5063511764bc8e5c88a7069474842b78b7a0adc80744458b5a278220ccd1d16561e0a086c61508861e5c08642b58b56182415a85e10bbe408a108c21115650fa625d8a7e8757148c29b43598c763eec004840d21a2191c32585130c7a0a5c7658357093a21a42ff846705fe005c7c28491074a471c2ab858a868312bc46d42f98c6a41720ccc19917e509be2668d78848b036c51d4235845e39fa108c5ab150906f694d895683671e642cd416f83c6292208fc05d02de047c0de81b3135e273a0d9c5ab176905be08f80131861047e0de801305b61ee43c2811f02de465c10881b3230a0d62108d197182246145d141b39602279c4d9416f823e06f40099197042205bc30b86330366146411a8a1083670b6c3dc878505f2271a0b7c34d1fc62e8c18782db0f821d0c608889b113224c40b784b508f644cc1f484d309fe0a442e581b323390846009811f037a08448cb82db0f721e1412282f9132d09168cb82db0f72185c3198337048a1464367424585b61ee4319833717bd0846009821117462f546148c11246a2fec25f8f468423004c5d1813300262e541a68bd505b61f043a186171822226c44c816f08da44cc1f484ff0ef2134c1488191083105be2668f2f1821047e16d87b906663fdc0de816f0026047c8cb8267048a) (q (ReplayFast.packedGroup 6 0x290404785b5011a43cc45586010c0640fc7d390d702ee1b648c38524915712ac3c98a41145e18ec24b8669088e308c021903e8f2b2904517879311ca13f20c3c1870456329a24ec643093911465f791cd08a23f9a24ec49d135e1e52431cebb20d121866e98ac30045217e02e91328f27290427e8a2f0f261f860bc8ed48f271e4c51747bd9d16160c5c245618ac2103c12c479389561c1c56487930966308418d8aaa8f272a5418d8be68de32f542598c108d630dec61144a183e60b0476d42cfa6620b9416782ad0e721bc449686f9045205040c886b10966396a17dca2905f510e6309808f1a5e3b5407984390e123dfc48288b9180a2f1221ccd2f1daa03cc03b84391422392221ccd2f1daa03cc03b8a111a5e3b540798077011a385c250837b0046090421c44a19c2e0a4c76a8647011a184c0bc84a1216903be26580fb01de128a21cd0cd201d023604684391a5e3b540798a1083b3491c808408d8f2610e42658613011e16cc72483771a5e3b5407984bb011a0db44a980230a1e396412081d90b161ef48078caf248e41aa3dec4cb14651e4e3c9843980f602b405c8fb908711e4e48e8d2f01e63b5221cc0fb06da10e23b4cd2f020244c43878ff721ba1cc472f89ca86370cb404787690e623fdc199913124720c6a3b4c5f505523b5470b81610ed1108e30687bc86df108c1b789d28ef7108c07d42e185c249d438b852f0deb1cb480646839fee1d8c8ee45d78c1e22aa2a7c0cd11e511768d186d908ba22ec0fb44578206383422b445d88ba07ca2a3c5d700d1144e26486150c521104673864703aa0dcc78c44e980e22bda21dc95908762ad498089e2887726f455a8a4a84e706ac6ab4025804a2dd402e8b77004a2dd451d8273162629d40128b7505b61ee47fb91390c12184c21d81df0d3a2b6c31e84e91686144c28785a31c3219a45ab451396c613a45a18273162629d40128b7505b61ee47fb843b03be1a7456d8b710a8e144c5ab45478b4e0b6c3dc87990ec613441db9133212a336c19585ed02c223bc193451394ea077c34e866915b513a61398b1314ea00945ba82db0f723fdc21d81df0d3a2b6c3098617099616c419c8b6302ce0ddc0478b4d1716331492b843f020233c45ab443b94ea00945ba82db0f723fdc009843b15b6176c0808d2f140e2c8c4c5443b804a2dd41398b1305b61ee43a98613004a2dd400984cb0b620ce45b18377169a2e2c8ff9177020243ec5ab4273804a2dd4431843b04e613a4195832d15b60b448968323064a2d5c0ba81710a26004c2a38377169a29b425786c68a8f08fc120837b03b6274a289c4c506560cb456d82d106460734192817510c61b6401144e984e610ec26284f3004a2dd416d87c30e721ee41998ff710c2217c3bd913318aa0d4414283fd0326034c4798b71004a2dd41a882a910c648844c5892d140e29d423f8adb0c7a0b445a088cd03be07b40f782e51ebe144a21dc02516ea0b6c3e1873916c61ee41398a751316184c012834d0ce21edc7b08ff716ea10ec50385b3120a2d5c268911915b60b440b18341169910ee012834d0ce22dd430481e3055a24b4687933106562b6c1658711225a0c8c5a18b5704563dca139c02514762dd2138c645255a14b208acfdd2261009653a811516c6151c47f8273162606d42a7843b004a2dac431827109d22b6c0ef81e9140e3924120837884e710ec2a7854711fe00945b586110cda29d4210827315b510ee5a6811516c6151c47f8683162606d4259843b004a2dac3058e2f1cf21f1a341c11516c612cc2a7854711fe00945b586111c5e19b453a84211cf2040c7f28ada8a9f3fd45a1811516c6151c47f8b13036a12d40128b6b0b5610ec3058e2f0f8d151e53a802516d6262c184811516c638bc7f1862f169a158c2598e790a5513a65bb811516c610ec1a986830e5e17941668f6115b63f8426684d1143d0456308866b09d200945b58421022913a62748115822a2b6a274c02516d62d0c2d584c50cd610ec5bb8e2f0a9247cc4b0856301fe182c3c985e11d8110ee195802516d610ec56d84e911fe29d44c581e70a8e2d3408192e116e1151e0128b6b14ea262c0f392ed0a2a00945b58e2f16e239e48ea86510956449c31444e985a20c24672443b96ee0cb47fa8b12804b13a4195802511fe10ec5bb8ce506160b44589832d15b513a65bb802511fe10ec2a3902f06164cdc589898b16de13a430d8fe10fb61f847fb8739125a281c4a18a75171a4654700810122622b6a2a3c02511fe10ec2a7854715b5153e01288ff0876153c3878a75059a0b7c08091948a9f009447f843b16ee1bd4549862f266e07f42b18b6f0a9e2dc2274c4cd16ee19443358b6309a2427c5ab402594ea2ddc2748adb11ee2d8c7fa8b13036a00941958fed0e5e3d8451f851f16de3be46bd402591ee2d8c2748adb1fea2c4c0da82d108762ddc4318025169a040c23788db22e62d5a50fccbf16ad23de21d91c689d310ec8e382cd087618447178b6304e22c4c33684e9169a040c25988f71fb62d5c2d190f289d309c483d8b1284e32ddc166832d036a2fd40818b4d099209c221dcb7714ea0c1c1848b1311fe10ec56d832d04e60b3408a8b4d16c6040c5fa443b8876147c18488ff060e2c4c53a84e916c606d451f44e989d210ea4cec1e3251110ee53a83070876) (ReplayFast.packedGroup 6 0x3afc1e8804f1dea29dc159802f0d26392c36b83e70f763c0a096cf050056026c78491551bb60e6c0968751130e2624236862f131904b616180bf05321e1a01fcf05005603840208385070216c403b80f30232008c6958d2d099605f421c8c5d0cb2119499b8da3007e095c5004119808203cc813811881c3013c0708f031e0a04b40a681bb022623e20ddc0e11e063c140c7c4fb1d55053601583971bb60104032412d874204b209fc6a31d2904b61b8838d0c5e25a478440e181c200ac21940e1805610049a140df829a436a06cc6a31d41013e0278eaa81970f441bf40ab80a20092044c0cb083a020202ac6bf0295013e099802b060e376c0278e95026a424c73e404f860e376c0158f05028605ac73e402b80aa392c06d8ef5009e3c1c75580ab1e0613e41fa818f00562d8436d402b80aa392c04480db1dea013c7838eab01563c0c01581bb069e0bd477f408981563c0c0278f071d5613e406d8ef501b2063c06180b31d2a159c1f886d50db61a3436b808901ae315c2a98f0a8113376c0c7887900b2392c06d8750809f02ac781804f08ce3a5478283f71e162434784818f0112376c09f80df1d561af427d86df00ba1202027cf050112013c0158ddb01c20bd474a40e181563c0c75580df0d7a1b5c8b840df93ea3aaa027ceab1dfe09746ed80df06ba3c1412e8ddb01be3bd41a78283032204b4725818f01563c0c27d80e100da3274428884f009e1f9a12ec191025a392c0c780ab1e06009c78284fb039b24ec34786b71b2d04b60c780ab1e06030c06c80db1bb63bd4755834f03223c140e680010259073627d8147230224ea096c04519760972015cd710055015602a8eaa81070fcc78040558112376c0138f050056063c0558f0309f624ec0a3868b0d1e1a5c35b878f1d42020c1e883d700a9038609e80a588ce3a52044c18f07460092041c0c30101016e7508055a4a23c02015c0ab1e063c1c01584f51e0900ae783805500563c0402d8e4b01b63bd41428f0b07c6431a02dcf0701563c0c1fa80830d321a7c34686d701c23bd406f805b1bb5020e783805500563c0405680891bb6037c77a8eab050a09fc7858ef3218e0f447dd808322a212f475f8e7d250e07343c4408980563c0405280ab1e060fd40c780c300b61a24349876d0dae2f4a02dceab004e063c044402b81563c0c1fa818f00b61d2c3a4868d0d2e00ac77a80db01be392c7558ddb004e022649d8f048057063c0558f031a5634b4141828504fe3bfc7858ef30056392c1eb80831d7e073448680430112376c09682cf1d5504b605980ad0746008c1c8855901e902261cc884c80573bcc0558f0301b2376c0448f0900563afc1348fbe81132434785405b831e02ac78180c308360f5c72580db1ef23bd202ac0ab1e063c1c1fa805b1c96036406d8ef501c2376c75580ab1e06063c0618307008a1d2c3a3868d0112000402a40e1831e02ac7bc8f0280b702ac7818f0707ea063c061806d00b63a54023819d01c1016e7558f07032601b40558f0307ea063c061805b01c31d141b387470906106c1e883d701c1016e0c780ab015a34ac69680451bb6037c15e83a900b6142c4018f2b071a11947d3812c857b142c42d418f81563c0c0598d2b1a5a0e4c7828397072a376c78480df01b2243477a8e4b1d563c2c27d8285031e3c1c1af81931f620af423280471d29063e0558f031e0a0e5c6ed80df1dea0e54784890d1e160a141fb8eab09f60364725806d0186119c74a8047027a063c479435f81563c0c78283971bb600dc0568a28857b02ac78183f500da030c8a4836707a20f5c24180e1878e3c02055c0c301c603740708e4b1bb6009c15e8f0b06be02ac02a8bcb17520a7e1cd890d1e1102ae3458697057a3c2c0708ddb01ba392c01380e31dea030c03f80ab04a6093c75f829f1de50d7e0708ddb1d560c1e0a38f04859f454473e42bd873e038c77a828501c2376c06e8e4b004e01b47558d2b1a5a3c140a382bd08ce3a5416783fb1e020f7c7c084e308610b3e0c780c3015a15cc8b18a7701ce26b46a742bd81c2376c7558f05028e038c77a8285008a0374725806d01863c1c27b83fd032623ca12ec74722e1070665c8cb70cb105de95d91a481df078c68d408d8e760234127816702ee02343838ac901de0cec85641b3855a078c32187b90f861bf47fb82cf04c1066e1688179225a0ca4195822b04b905de51781b302ee0174046824f02ce190432181c1033615dc30b895f253629446b589e8838307040d9c4fd0366147c2558613092e1ac215dc613091506ce0d990ac838305dc37889dd0e7506ce046824f02ce2b2456c8177011a06cc609856d05b61ee47fb8b230e7506ce56c90fd011a05dc32184b30fc62f6c16d80ef0f7208bc28d81b282ef1cec0bb881f09fa18ec309866d091628ba0bbc6f109fa12ac31d81771a32207a0bbc81f011a07a4127816715920b34077822f02ee0cac4d5417782ee0aa418381c0833725cc259896e82ef0b3404681e9033627b20b6c9ed20ae1bfa077cbdf09663062046c79501de05b43c98a2f1482023424e8bc681df1e4c5178a41011a12ac24b81770bee19341af830501de424470b81cd240903be04785b5057a0aec76a8e5d02e603bc1e28aa886bf023c2da836106be1444839435f8c5a0d7a0bbc4ab092e1e4c334863b145e))) (q (ReplayFast.packedGroup 6 0x376c0238052806f003c0178e95000639f40748037072600fc78083f9032601cc0278d5122c6033477a915b1bb500be80e8ddb00963a8403b81a11e0a011401f8f01001e0fe40c98073009e00ac27b8401005e153a025cddb019a000c73e8045007e3c0400783f9032601cc027848f1b4a473c366811d0ce61b4413e81b7069a011e1558c591de900de782800f0326000c73e84f7009600b601481cc801f00fc78080031cfa3c1c782800f07e60fec7818f0b006e00b46ed802912761a2404a846701a500b6783803f1e02003c1f98f03000600b201bcf0500060a7c6ed802d81c2436a007cf051e0e00b4785800f053e376c01b80d10212392a01bc02d1e163c14007829f1bb63c1c03f8e4b08ce0362007c02d1e16003c77f81911e0a3c1c01f8f0100e6000c73e802b008e376c01480cd1276035c345868f05060a2434b86b71dea361401b805b1c9613ec13287cf1e05011e0168f0b001e3bfc78380030056020c0238059051236140d4815921b6000c78380d10192392a023cf07008e0292041c0d5203a3c0a02cc02d1e16003c77f8f05032200fc78080730e8a1b4402788f3010626042798ef51e060eb42f940378322000c73e804f01a243d404181b7049e3bd41a68926805b003c77f81911e0a00fc7808073000639f414880591c9600b406380d1006e012c06bc04501d500de0018e7d00b2392c063800f1dfe0a440c88f051e0e00fc7808073006e376c02290b70f96029201bc39300063c1c015803701c2018a02ccf051e0e035c02c81091bb50166015839700b23c0a06bc00f1dfe0a440c88f05007e3c0403980031cfa035c6ed804500520334075c9771275035e783800301930e8c075407f872619da007c0c900963c1c0d5802b0192100c6ab8ef31e0a00fc7808073000639f402780cd001e0a7c785846705162d6474a400f819a000c73e80291e0e06ac01580c90806355c7798f0512761a2c34b800f1c9601fc129824f1dea0a5c638400f8d160f34344910b0d1a03340018e7d005201140d5802b0806355c779832b007e3c0402780750f9e2b346818489049e3c2c846827d1dea1ed427482391a92003c0c6810681933c140018e7d009e3c0c27d80c91bb600a40e440c981a2392c7828f0309f63c1c084802b00ea2b3478581ab081a0324060827d052e3bd406b874d0d92171c1d18aca8213000c1c980eb81c24382064c03f005603240d58d57211902a624183ce807f00fc0548e4a807f000c015807d1d5604240688f07007e3a840d2905322f231fc21b403f9d56000c73e80d101d6063401f86d31f0241fc70f4109876604240018e7d005a3c14027802b018e064c27b89fd01a20f441d38407086904267828f01000639f46ed8029009e04243758f02821300ac1cf83fe81bf13041bf40d1800639f4016804f0212037c08c8ddb01a20f449314109809e000c73e802d1e063c1478083d70212376c08cc02b0dd104261cb80d081c3119c0ac40a98006453c01e83e3070e01ec07080a91a5623446658c2281c30f8c60a40df872600ac070915501bd03861c9802b01c20f1c24d810907fe3c0a084c4130726000c08c8ce7006e0e02070c39300560f7c8aa811881bf376c06f839301c20f7c08c40e19a8600ac1e38d69231232f4219838106fe195c7818043243e004c2de40df872600ac782839725d23c0a06cce95000639f4074802d009e005435a8697079a454408483d1089a00dc1d6838081a7005474a403f80063c1401f8ddb006e0eb48af403f800639f40c683e11e06034c8e5803e81a706340018e7d01d63a543e586cb02d2120c7c0408381a63282040c3d107ae0e0401e8e4a80b7013c0d480e11d29000e02d8e4b0056000c02cc3e7027d012e80e8dda800700ac00186e91bb5000e02d8e4b1d5605f4750818d000613cc0278f0301aa06e436d86d70daa1a34262802b1a5a012c040805924da3afc3e2923d01060b243a883a11899020e1e883e30106106a040c0df1e05016e00184f301b2376c75580811e06037c062804f10f2016c3478f070d6e3842040ceab01b2376c0018f050056020409fc39f1aed020601380c51a5634b41e883e50102141434d8f070d6e472a08ccf031bb6037e1cb8f0481b30364001802b00fa1314285818500820e8c23381190226018a06cc003027e00ac279804f075a037c86d8e9502263aac1f886d5213a046406c413f818e3aaa096c401227903861f88eaa81a321e40628c4a805f09f4060400380060e7c01740039e063c140c7802f0746376c7818eab00063c1c782802f0726013c02d8e4b02fa3a840c689810daa4274068813e80b70354027802710f21a2c34786970d6e02046b0878f07a2016a068c003007f119c78340039e0a3c0c017802b00063a540b58ddb1d560e4c8e581ff0db5000e7818f05005e0e4c027819d01a2376c01f809521d63aac001833081a30e8c017403f872603441fa84f5237100be070804107020e142658dc901c201041c28381087200bc575802b0216414401080e100820e141c08439009e00fc299851f154e059c1258d4310aa423445f403f9a5634b407a402f81c201041c28381007e3a8401580231996019421c812d06d224347858f05037e149c01783691d7e3c1401582c3017602fc149829705ae315c7798eff266e0c54500891715aa078c4be402f9bb6) (q (ReplayFast.packedGroup 6 0x8fc19f8326818b10e424940a580ba18943dc87990666298c55f86350162020454a8439012a278411780a50766167c2f085ef04920c7c34a8aaa814b2afc31a808118ea2b1c04689d081330cb4531408180ba03145598099150a020455584b5014a42cc0648a630c72031a064c0a50102059a052c099018a2acc00988350149031e8ab83711d05031602e808115563f8c471847b03ba1892040c08101632acc5638617015b2afc02e8d6c8103020404c88350026147c674853f1a1618ec02e80b1078e362a040cab901322a1441a808124ce2acc1b888ca81032ae430c80ad09820264304883515460204009837114ea11f42b588e30c4228f489c81ed1459020604c8a85096218dc30e8ab90c320844040852c815b02b455180c50302026454280ad15462b1c66b87b90f321edc7b08ab9018e20249ca8abe818f0ecc5098abe818b2acc02e80c514d218943dc8333158e01740568aa301322a1493785150bde2abc1688a6312823b4461a40c580ba2acc04c8211023e077c4ed40ad81322a1431b84b1158e185c0568211163d02b604c8013158e120c304883519ae44e451680a583da45b204ccac700ba185c55f83771ada2aca04acabf231e10e47ca40918dee259a041c4cb011e061c724408192662b1203fc4c3247901866fe82151e59016e033897880b3077c90f405383de008a027c32d12a900fe68e878d0e320b742f584de8077233c46f81e3117900b60f982c1005a286c52489bb1566078c029402d807600b4372803f13c2419c46e403f805a00ec01f86e503e60b040278a690dee014e432838d1081013e016803b253500fe0de896680770174016ca5b0582378c0f9843b1da60c340168d291a26432c8628757139a00ec6218d37161e3f8c0cd90fe807727347b892d7141208ac1958d33161d00b60f98de30876210401d8c2f14b6378c1608ed3061a3b642798393158a2cf44e684e118861bb43988d370452088c37c892d161e07f4195819105a20c0c0a7802d1cf500ee16081f31bc610ec769830d10823454432803f007630ba01fc08d021a1fa201dc2c103e6378c21d8d132196137c5624037a65e3062017c03707460c5c0178613007611947d3403b871a00ec2bc4037806e00ec0f582fe807700dc00183a300ee01e4035807500f621a47328dfb1e423cec75280c5050e00fc01d8e9b1e960654076870c80972164426403f82560e8c01b800300f221a479082871bf601d473280c500ee3a9403d8f3b0092005401d89512332119c3fa8f451e9211ec0cc403b817202dc1c685d0806f0e34017901f016e072c2bc402f86da004c00a89cd071a0db400983a3002a00bc01b8371062100be309863b088e19f42e6820722fe00ba01bc36d002600541b8889905f900be01780371c1e086c7784037844208746eb402f9e6a37d410f8edc805709bc7028f56802f01344704015805618a43288015167632f407c888b0c5e184c175803b0f49005601586290c9e19b401780150656005c23486051f3e11242a1803706ea19d4181401788ca18a4323864f0cda18bc3098bbd05e204bc17586070a4200ec03c8017015a02dc80d8061057e07c471d403b8a42423a017c02b1b5600bc232812f2692423a017c6290c9e19b48f98469089200dc0b340158c52193c01586510c8e0dc4336862f0c26005401782e712222ef401f89a3132a0db401b803a805f005401586290ca2191c3099113007e26540a8802e807f18047cf8521077e1fec88a402f802a00fc01586290c9e19b41d1802f141e11a41608449006d011e6018c1909a230fa01fc01503be0dc457f86290cda2b84327802b23e60234328836d005e11a421e8449006e443c89d81010d4e3f3c3aa82e508b22a5201bd03317ed00be31486470c9e19b4232802e802b00ac314864f002a2a7c1ba860122260efa015c6290cda193c3238463005600be30983750a72181c0e79033145100ae31486510c9e47cc00a836d06ea0e24723802909e202d40d2908a80530e8431486470c9e18442318467071a1034889802900560db41b88037002a2a7c01780230c06049c86883030176497a01bc6110a72268a017c0151c8d00ae01483a10c5219b488986470c9e1844231846707461034643802b06d62a842898d9f14520c0c93181ab21a228dc535827702aa371c4ab838b118100ae01483a10c52444c3238611071a10ac7e6802280530e84314866d22261944323864f0c22118c233839f07460abc0c181a50b9e2d1c4308fa71ce600541c380fb0582371c0a288c0802b148454f400380063aaa007c32117ad000e00780151e0613e406a80d11c9600ac01b83d1007a02440178075099a00fc78080031cfa02041c1844d099220240c180471d2a1abc0148fa8808f1fec07c9357154228444a54037802a0344725802f006e01147d44037801e005478184f901aa00fc78083f9032601cc02788f3002a03447258075001e1334015827d006e3a540258f0b050a011c77a404b881e030423290ce808f09f400a80d11c9600f40158d2b1a5a0a441458eff1de635fc13283ed07d61dbc1624037800639f400780151e0613e406a803f1e020fe420f8ee30e9500be1c98015001e3c0c27c8193000639f41d18f05005a376a00ac00f0326000c73e804f005e3a5400a909d1f6a1b54347803704fa02640db834d203a) (ReplayFast.packedGroup 6 0x3f3c99e82e500b2270a088c05f0216460c0b4810112ce18e416691ef1fb5042e4b3810b12f60b3431c84cb02d2040402f89b322621c3c7fb90dd0e6204444e681130cda26144e7831b16ca17d418c8957036a09544608fe3011a3f6a089c10b02222734817810b02222734308896702d204044bd82cd0c72017c46081130236267c0468b5f135218ec7bf8f5b1fb5046e4608113021604444e681690996203c087861108820ddc1b586291ffa27fc2c3865f0f2d044e02f89b308de11e40de899e822325ec0b4810112ce017c4d991c500ba267c834811308f62302085c05f036e046c4e689cf12ce26140cb8169020226cc16881bb133e02340df90a3021623040da88db037226a4195844710da3372085c1b702d2017c08d89cd101e042c088830905a23ffc01181d3039639240b341bf82d204044b3805f136611bc23588c1004a04ac1848111119218bc3488bcf1ffe26ec2b1901f09ba08244ab41bb80be06dc4e7898502d226cc08988c1037611e40dec36b004906ee02f89b302d2044c46081b512ce04040dc832b1fda2fd439787370bca3d843a18fe119fa1c920dcc2d102d204044b3805f136644b419289a902c212b42688cfd0d061dda08dc967130a05a4080805f136618748e2899f02262304186847b036a2da419582d100ba046c0fd41b780be065c31e84cb1a3227344e781b9133e0bcc66b87b90ea606da0dcc05f032e18f42658d19139a05a44d98113021e045c460847b0cd234d40b389a90482070c4e941b1848203341638d6682d305a42648ce702d3017c0468169139a267c179805d0c4a1ee43a981b921f606c20dcc9cd00ba18943dc8ff712ce25ec2eb869d03be06e4009913e8373259c4e6805d12f6218c7ad41b78cd206c68bb89a882d306c41858169036219b44e7861100be02344cf896713662304081846f002a18a434289bb1966158c4e185170f1613744cb8f7f12ad06c64b38985139e267c02f89b303622304081846f036a236c5d089a921f625ea0d8c1690362270c2c08bbc836305a40d88015137506c64b389cf0c66017c046899f136606dc69789570d9e1b9426d81b109bd06de293896700be26cc4cb913f0bfa127c0d8c563177a23020b4c19d133e017c4d9802508d6184404689671182040c0d881b5130a19b44e781691352240c5af8f650e2225ea0b4c63302d2259a0d8c1b1004905a687985a302d106c6460899f12ce040c02f8cf5136506a62588c16834318ec0ec419d861246520cdc3090f81065625b8458825312c40944193895e316a0c7c51f13f506362578ece82bf0254562415d880e41047d9415986b6451a0a8c37102bd04a62d383d880bf06340a88193133e017c4608159130a273c09484f3101a202c23a805d024e1ee41998d17135235a44b0816112f633cc64c8941009e0a2c0d881af1a7504a6081896680bf273c0c691c7139a185c0c7805d12ce065408081112286176c165897b0256057402f838d1ffe2f3c1518129217906560c69194831f06348e389cd032a00940c9899f139e185c0c74193831a064c0cd86e70cee27020cdc193004a066c4e6818d118211f402e819d06ee3d1429f8012833b066c4e68193004a230423e818d00ba29120c9c19b032627320cdc18d238d064e4b3805d19d20dc408089bb17de271a0c7c4711fb245d43dc418d82b226140c7899f0326255c0c689670336273433583091182040c4e789c7033a25ec1669131065a08d4387419d810e4ca44dd419b82b2064c0c7861d061a273c02e899f1eb61b1c257819596aa26a20c6c967031e267c4cb8193227606344e683091182265c89d819483330054012418d896e01740c64193831e267c0c989cd00ba066421c8997139e12dc8f786c68333064c4e6805d031e259c4dd89cd133e271c2288cd88327063c4cf84c502b22614308866b061223044b389c70206064c8388195132e1c244bd831b139d065608184b70845064e31a84c5087216cc48291db217203fc7f2897a831f13140c98309031e064c4b38441138e26ec83891f30ac618542629193251a04040878cf7239a1e6c3ee878d0e3244c416f897b059627644e1933d139d064e0ac8b48831f47cc2c1899b0afa203c0af91b51291061e19e8d3504ce3b249a7824318e248ca0acc80f139e253427589b51226100c2668ff5139a217c1958ec902b2038c839922f133e0adc30a84d282b305640c389c70cde12dc257899713521e8c31d89cf004a258c30b8a571375061e02e8187031b1b1c4e74187a0e2271c7ad843923b505a630786ad0f72049c0accff5139905468e389cc829f18f428f86130b663a2c06b9212829b194432386f2828b1824138413f9a624d6a093c05d05b5047628d8e248233169c81b410d9bca273a084c7a91181041e1a48dc481f3123486680e318b2322496e40ed83ce0ab42708dfe81d7310c1968b3c81d30c3483040e186ee004a00ac5830029036626186b881af010c2a1404b9e8237ec7a28e651e42000c1cb804a81a7186c88140d18b5e1a9a066c24325b903261dc89bf149a078c55b403b8b3600ea062c23f06dd029602e8620812b2afc0528095189d02960528aa301022a542578ac700ba185c6d340b18c261252052c0a50faa01740408a95150a12dc3638ac6814b020454a80a513be11d45aa88e2814b02c406280a4818f))))) (q (q (q (ReplayFast.packedGroup 6 0x4c44238cf30e421d0c00d8cbd09da40d443d84cd01821bec3fb830902562f3a098c05f011e022c03587b10051017e02f8131112605e442b8847116e05f4037807119e61c843a1801b156221ec26686fb033a1fda098c131112605ae037807300e2215c45b8847110e33246794131811e01cc09884cd0036224c43788b71152221c43d85a70f424b3c012838d114504c602f8893116e221c045806b00e601c42688f230642071a05ac5a70931017e047806f00e2224c43784b500be22a442385a714fa20ca02fc179078d0006000805f0cd6006c05a412fa48e4924807405f80e601b4038863d0c7642a402f8c8d025e325202fd0a917a218ec31e808f0466003c1268009017e0f2a000c66b00e601b403880012152446c6468d4520aa358c8504001898a489c3e8813100be10bc262866b09e6143484c816b02fa00041d8862880030e4c9288001013a01cc0368e6b1c8607346d6416b8f9e31fa098c42500bf20cc3e891f30a7647cc2b187d1194601b4038805f07a212dc75e88750f56206a02fc86f0cd6184444d8421104a211c037807123f6078c02f412fa492068205ac6110fa23dfc651887b096e21ba03ac71f237d01967fa88b280af187402e929b02bd012e1a18eee806b3f1c218402b8ce2387200fcfef04f5007600f801d04e100a601193572521006e22080b50052006c7f1802b06d6012c31d83c700120e3431d9021006a11a417f840d03563e242788913061900d6021806505de00d2025c01b0c2a018c2208eac80573f8c30a8441016a018c00d802b005231bc02b85890073019c248402b8036010c22086150056018c4bf801a80570e3c5df801b0c96010c3248fe300c60e0c0158a1513ae152c63483168057006c021806307062efc31d802b21a211042fd8fe3016a4014234825300c900ae22086471906289414b829d2121006e7f18063016a110430a80390036007c03a91611e2e181a00dc039003611041b9914f021e04bc0148615004600ac7cd81d5061a19247f883168057110400d8373229e043c0118039025e0dac0318029016a18540b58469219e0e841c4839f0746498c0988d9f061a30ac55388eb005605541228969009500ae13a91bd12d200ac8cc89b082d704bc01480b508ce28c2098c63d00ca0024521816a825f1104157803900c602d409790b122c2006c1b584410c2a13243158d9f026240d49078d9102fa13b483a413188821854097803900c602d48589161003618ac6cf8d3503ae132467d836b078e04c418184691f120d14602838912260b8a098c615025e006c05a84410072018c85891610c56367c69a81d7099204c43fd88d9071241cc060834304a904be00d836b016a110432486470bf618ec3258fc3200a0f1c0049009068a0d0c5b68b4702d6019201cc38d00371324220846100c6006c2da92e68037018c01480b5088218540978205003600e413c8f1f1e2e4bb429292df229a0c0c8d6830c840b04bc7e18063016a1104234840d16ce0e0c10286470c760d645df8275053a43440d58a24840b1d04858412f9f86018c2208615025e010413b806507063adc01140658c763eec92a4063840a0dc41be84390c7618f42d980b508820f1c004806300ca0bbc176838f08d20d6486881ab0a96234c8b6823d03da4d4a032c3171f0e0192031c00919860a0c18b8f8700c500a6014837706e209fc323863b200246ac1e38283a016002213fc029040b16cc05a844121622d0429c8fc302a100a67fa80b5088218542648029025640bc0cd830905fe191c0ea8a3c8053132401486470c520744047895283a30e842a440298992339c220928d1fea185464390251542367c72492e70052193c0d8c3a10c5100a6264861503a211046738c87251a02d47fa90251542367c724919725ce42c40eb8101247a196413a82790c4e0aa406d8c470d4a05f40d883e900522b841028aab160244c41668ff71fb61cc47fd8b16840b081402c41d1816a18548588ce708824a340878ff5200209c47d2864f03a2367c0eb82fb04ea09e48a6829702fa04c462240b585aa0b4c13e80b500ea008a05ac2d1088202d46419049219102d613e82d305aa008c631902b016a416213ec4c9251909de8708f8300c509c6631802284df1b9452440e9825e0b5401080e91b99099e7ca8abe83a7074c5554203a6f634fc101426585ba057a12ec53702cd095e89a902d08724ce212ac5cd054d094e2658d0906d6005a125cd5d15d610e48d14249872e0092121c069047302cc1c84235896e079c2d582e084633a5c32b805a8447192c74b865e8423468c6ae420783ce4a520ffc2df157d07ee6e3805883e344a46fb41eb8e3223ea0eec103084507662f585fc83a71a7458041cf8b4e18d425883b70b3a363465a41c98a2e178a0e1c5e5014906fe21c801282ef05dc49641bd83ce0b9410086f50e2d06ee0db88e28373183c1188a090c8a0aa40ef87231ab209d20a7c57d029d06de0f3805882d31e140f38924823711e42398bcc822729dc02c410b898a1aaa02cc10b139e016489f863300be04444bd9183132e05a408089670c1e203c1688fdb0d521f2435985f10e523d843968195133e271c99e8fdf1385016602f811112f6059c085811112f6271c8ed85b3139e18cc02f918302d204044b3860f1fb6274435487c90d4e0b2c4e687291ec2) (q (ReplayFast.packedGroup 6 0x7bc067822b034207bc00983c7031e18f42e690f9034638545c18be1039e2f0a0d1cc9726ea070a0d0c1bf1b56068c665851505a24dd43cc863d02ea0ca411581a11c2a02340e3860f17d5071e53d8abf02322a2a0e1c08d11321ab20dfcdab0346332c290818f0c3a0c4c07441a39b5618f430981a3002607b476341a3831e1e643b182d11b5618f430986070346183c0e18b8317c218d40df8bc3089605e401441c39b5618f430987bd1d8d06fe2d387ac8347184c31e8607087a2a5c53d8a91157e1ef428d8ddf15163db408c81611b7d063e6d5819d031e053c54b418f833a147c168863d0b66184c30781a303de063c6528c9717c23a7c01e86350d5a31fc04641a38c7a0b4407b851f1b56184c84441a197062f8408c8bc2833b03dc28f8dab0c7a184c0d08ec683033f6c2f8855481ef07b41d540a58b522c22040c0050f72017430486ad0d8e18dc6054039833a2a62002c05d014a186416d81a3003600144538a53157a4a6c613837101c20544661853f007100160d1801b00ba0b6c52e80050346017416d8081253630c2002c1a30036017416d837706e203840c081df181603dc5a28a0b14f212c400240f78346006c02e862505b611f40e181bf13ca03dc0a241bf83460204002c0a50bbe017416d8609000a06fa0e1c4b11fc6242a0dfc0d1176906ae3bc8c188347029430c805d05b630e402e862505b60e345f38471004906860f7837b002506762578c0a832f290c5df41958c860d541a882610322148a002cfcf227200120a2c1450bbe17ac86a418988ee2f32000c0010a9d05fe00088f282e700048a4416b800235020b2c53f1dbd04de67f8b00826315fc017412f8fe20832093c1e70b5608d42f785f10a5e17740ca4125887204da08dca191649045e0ef809e822306cc29640f3954628d494d8bfa816b040c4a340a1803e36f204fc36d00250276239802481071314337818508a64322039c08f18fd01c62b4926a80df0404041406d8c1a27e2035d1750eca1ddc663400583860b72000c8a9000a000402e8cf90f361d3c8e6400591520004002879b227201b2002c00100d60d3403888a300de01cc44d88b7024e1ee41998763000a18f41688b41088e221c6488f6910f501c603980710b4222da035c06b000201b609388b680d7215c3dc87991a3e02743dc86fd00d634d419e8833115201b44128241013e07bc722409f837e0002036c06d00e216a4049825e813b211c3dc8333237e0254000409383c6016203ac2ad00b101963059108801712e491e400580de01c44238cf310ad00064598065000200140b3800a80bf046c012400f82062f32005c00b000a01bc049800f102e204c3c080750202017a049c005103220f403780710125003e005800f108d024e41691fb03c62002007c32d001d017e4108819036a06743f2400f80de01c418e83330e62343c088400b800a20a4425806f00e220e45a78810800b03cc02f80b51bd201b403980711ca600140058e6714861dd2005c073016a01b402f80931cde045c0b980051bd21fec71a800f1cda324c00580a1013a027c037866100362234439887f087e049445285c8812703cc0b9800500be02d46f4807300da068c733807300da37a43fd8e3500e2394c2bd8093014201cc03685450abe1dc4726411780be01cc03680b5000a01c472984cb1d1e068473340f382e6001402f80b51bd201cc03680711ca602fc05e8164816b00140b980b5017e02f4205834b022e04ba05ac00502e6017c05a8807078e4244866900f01e634bc1e5412f80be201c0028173025e147484883c6825f01b402f8071000a068472840b5800a05cc91480b519a6045e097800f000a05cc02f806f00e601b471e8e3f1c72198400d8130816b05cc923400f82e6017c00781a51bd23b541e3400f82e64572002c17300be00140078117081202d208bc1711da902d60028ed500be024c005806d00e202d41908e571c9e0bbc7208e310eba395205ac53702ea017c0b980050c221c4405a89d30082025a05ac3df001f065c035807300da01c48358e531bd2090411f8171001e314c3bd8e671cde3e340bf400580be01cc036800503560c24730400582e60f1c02f806d022e00140b9806f00e601c47298de90642399c0e381891c8612ac264816b016a07343f787eb0fda1fcc2d38120816b01bc039806d00e2198473784051cd213e44338881016a22420e3c05f00da01cc6f480711ca60c84733817102e6071a0e6c07300da269a0e3c06d00e601c4729825909e239bc0bfcd951cd9045e0d581c700be37a40bf807300da05cc72180711ca60c847338171048201ac7228117011a328c37186a504b213c47348e6f1cda13e43308894838f017c6f4817f00e601b40388e53064209040358e45022e0234651848d0dc506ae1e3817380be12fc0b98179030905ce00d808d02e622a421c807300e2479a0d0c1a110ad05ce25f805f00de01b4038885702e638dc74781a11c7105ce42b805f00e601b4038817324c6394c6698e67034322dc196884682d746cc046806f00e62234439887f0c1a32443b087c90b4e22ba098c84b111a21fc648876b0e4646fc41c405f80be04c40378073112622dc443816b19b61d9c39f87290fbe0b448748329065609a468f8d25031e228a098c05f112612fc45b8857010a022c035806f00e2) (ReplayFast.packedGroup 6 0x302c0da81e91e36059c4b8411b80a22fc407984c501ca07a4293824f123e0d348f9856303e6046c16084e11db21cc41aa8147244e2dcc6e5416f889a040c0e140e581ca01445f8891f146a006c60586331782127c2d28c02827f11e401240e5946a302c319891f00a20394013802501e619ac26291f30036158c5e08473044619647bf813f0b4605bc5cb40e580a203cc605842d030e47cc2b1801b01c9061e04785b5103a10a4539416f931e26620b5cafb00b1047e19681b880a3014451a811f17f603cc70a8e230cd646ac2e683bd04b1047e5fd80f30332014451a8439171e2eec02880f3146a10e41c9843117e22e3c20a8c0b0c66183c2e9891f0612006c5e0846b1e7901460288c0b049e0d3408d805903c634dc0b38af880a3302c12780f3069a131485d8bfb123e388c08d82c100b200940f180511a6e2be41308e971b9614f48f9410583c60ab43078a1d1eb903fe0b38ade81e7300c0828c0901e610e400287b90c1218d45c785a70d5a006c07f4105981200143dc878500ba300c8e68bfa81e72a8c6038c090c124cec00287b90d5a3fdc02e80f3020a059c0468af91a8e0382082ca3501263024601933b000a1edc7b087b90f323fdc16e869d05962be40828bff267a302a082cc09023e00143dc8ff70d3a2be45928a3505ca13cc02e80f3180e182499d86ad11121f0c39c86fd15a62f040818105096e046c0ca411f9812047c02e8c0b0c2e35b4601411f97f605bc6048c0b0c12017416d87b91fee061c1878aa314a2077c08f80e102d6023411a418797f605bc0088af882df302421c801303be2a8c605805d14a22be444481ef03da0cf472240658b5618cc3e981eb00c9004619e8167035a19bc76482d11a6a49e419a8d53002205d40c389c882d7009c26185b1146a016419c8b2315f1036601380d882a702d43bb413f83ce115a072c633171e2ffc2fe8bc081c7169426a40c38a420df409f4027804e195430a801701c6009c1d4802701ca054c07186130c224ac406140e582d6038a061c0c30caa193432980e48187184c30880c31d52113c061c027075218446cc8613018625a20b5c509255e35ba071c0270c26185480c40cb927e00c60818be6804f016406580310c261844013816b18ca038c9508c7a82d7184c3088221042a4a8469c4027804e184c01880cb0c22349c07192a11abd032e01880270c2618442c2896918f6357c69c821500b100c601386130c22194c018858512d23e6c63d8d5f02d6032c69082750436255a065c0270c26194c0e580ca82d7184c12781f3004e357c69082511a99048e0af80590dca05ba018c16b0062155c63d80590436048c690416b8062009c2ab8d5e8063048c013803118d6344410f8058806300c402c821d18c2048e0218ea681cb0f740e040e3804e086410b8c6a819736bc0f9403184420162013c031004e184c30892a0806300c409580270caa19343088615071a119c28688f50187030c6cc4031819600c42fc87b305fd032e013855703fa00c41a682a90c22032c1ab830505e2038c6be8d0719aa0644072893d00b2048c002909d0f7e1b548a989b7044d039632a864d0ca604ec09a8c7b188e0702071c611004e184c7d540cb804e184c3088fab1add030e30986111f5500c62fc861100620a5c14a8c2a8063009c309861118b20b1c1e19191018600c41c6844f0dba341c6c98d6f0abe0c3417682f11b4204cc6be8cd507ee0a440b54031871a1844309802d049e1854012858d0dba35bc64d8c7b061a117c09980e50196121a013c6130c221614308861312d2009c30885cd0cfa3682013c61300ba17346d0802704c6348401880b9000a1ee43c291cd157e079c8da40b9985216ec61840318c26309402e82631a4200143dc8785239a00c2013c61500ba17346d090f90172009c6198613184a022602e82e90009009e02e8d4d0c26009c2dd859118622b1c00287b90f0a01c402c40278c3201746a68c510c262afc61480050f721d4c19b808901c6009c5d6851118061aec1c4802481c7017455f929b1a9a4b7414a8d39046e08ec58440278182009c06d8c9a811317e493090350449009e14580c12596030c0718c7b0f9a364c0138d2108be0fdc04442258c2630a460184af157e184c0408a831612279c02c40b98caa184c2fc86110c2a01e403d80b7017221a47e08d3118a235346c485d1113a36842ca88a1115a21dc55f8845110a225c30c82cd044909c6237806a84c31314130406b89a201aa134c2d117d909663258d7304b2199a132c63d0fa2059a130c63d2479097e321807103ce348a12cc3091d2d0956196847e84a719bc48281250215089621f8224849b0b0476941458d5a18fc31a8145157d06262388188848b00143dc808d26dd08f65918058814b02944f94203800a1ee43a9805d0406455c2f482a5258217fa11acae1270108ce3ea869d187508962579076840b006c0b341cf8c6e11520e6c03708da4dea0e3c2cb04c9070e04689c4837f327c6e041a39b5208920a2c05d0289068631b8b0a831f033c0c7863d05a22d0419490e90f7200142d981a10afa2f920d0c51f0ac233ac1768130831f0b44194822b21d20cac06787b9000a1f6c31e818f011a325c87c8be70cca35ec2ec85e11d9a2f620c7ce1521f230dc6bd8be8819f0b4430980cf1fae1e92067c5b30342))) (q (ReplayFast.packedGroup 6 0x1165148ccb038100be52a8b2316110006056861d0002004c02285b300e607b40f79033005e0094041863d033a086c011919f01d1020e056801303be017404a8a5105b61ee47fb86170c6608cc574817b0a5a2bc406283d4805f0114056800100261874041842f0b6601cc81981ef03da04b40174083808a02b400080130c3a16cc039903303de07b401785351422141c0e1402f805e0e8c1868b39004501160448001815a0db40568439012a011402883770b620f44262805d05b61ee43a986170c6613cc02c814f01a207f40ac80fd00024dec0888b1c80030b4402e82db0f861ce43df91530c2e188c0418341118a16a426c84d71efa0ab437c832f000208a207ec02500a210e41bb87b90ea603f20acc02500b2078c07e414f804a017416d87b90ea63fdc02c8b2301fb1aec51340d1814a020c5784089815a025402e82db227201643048013263e077c528808900a2034470c8a1681a3014498f805d05b644e430b86330c1214b470c81b307aa004458d4089812a0174056801303be294416d91390c661824062808915d23f4406889f2808b011421484e30a15011625c80ad01fa0dec02285331f8206e2022c0ad0b6237cc70d4001808a000207ec4470c3a02b40ef863b00ba0b6c3dc8ff71c36071c5a040c5815a018c22180e0815b017402c8057018a03f416d87b90ec6053c056815924f219a40b0805118221e7403f4159815a031407e805d00ae025458282db0f720ccc7fb8a5100de2882056c059018a03f40a7805d05b61ee47fb805702ce02b20a7c05d05b61ee47fb805700e60044056c0ad15662c8c52440fd80ae30c207cce2100a1031630e802d018a03f402885b5206600143dc83331fee015c30e8ab3186201bc056819905a201fc338834122ea13342388ed50a16009407c801e81fb00143dc83331fee015c559806f0fc202b2062c0571862465c0029139018a03f402880570c1238645d140fda32e00143dc83331fee017402b84bf15662e8c12a86c7015a12dc03f40c580ae2cc2056c0571609022625f8179222a230a02bc0fd00ae00143dc8785018a149c8cb805d011214a405680c50a4e465c00287b91fee179c2f7851915ce2ec44e8868121f604040ff40ad800a1ee43c2805d22f617842f380ac811318e402b80c5029e185c0568089175902b600287b9066e02b20a7c0c500ba015c0448bb1096e0ad202bc0c5170203148a080050f6e3d843dc87990f0a44e402e80570c12053c5ef8be7224a038c0ef8bdb075609641688dab097e05e47eb82b90439053e0629141000a1ee430482a50d5a2a544d7896d000a1ee47fb833300ae0a9441f8bcd00e62c7406291410c121ab454a89af095609544d040fd8036015a062c0571a5e025400287b9020206dc890401f82e205d404785b52122007c062405780ae00143dc878500ba1b948928a548163128c0284083890612bc0404073898a19bc7aa80730b6602c421c890503fa03f4041825321c2164c6c1815904da053c1b241599fea131403980b10b6610e400980fd1eaa07f4337890501064384129893d062e04961778cd081fb19bc03989050872131405885b31fea03f465280130e16049207ec07306e213140588f551cba0134136815880e703f4764818f00e63ee44898403085e012a0c7c07301fa3b247dc89f1085e109c025415986ca3b247aa85931b06053e318877d0822253207ec0731f721314377894d09d60562039c01b00e60dfa07bd0fb00a1035e398872f0ec63d84927875e819f183c3e4407f8016006c5ea400b84c6018c005807f17b6146c0678be500ba001430c87bf21f21c9c2a640cf80c601fc5ed8dab0b0622645f38439046e09e203fcdab05a218f45a080f7033a0db45f2908f0cfe03f40c7400b84c6018c2d9863d113209dc0a780d717b6002c5f280050f7210e4067400b80fe002c5f3827997020be402840d78b6636ac31e819d17ca01fc06b414f84c6018c13b86351b5609e40a78bcd163a00945ed825d17ce43e430d827f122a11e40da829b00a210e40bc818e84ff0b441848b9084f32f34046863d17ca0174002819d1716455c3db8be721f219c464b8f611e1a333c028427780c636ac1688ff517ca00140ce87b90f6e2f6c2c58be70f323d8499e8929192d09d696e83d284bb16cc168825c84c730a40318bde84bb07b412093531a6a08220c3c4cb011e470c31e81870646097406241878b6a130c0c342599c32014201ac52707a200d41bf4251a24a3474619423b8cae09ea06fc66b1dca037c91342378f622fda06bc5b30a3e15f474580d70fb108d6028863b03a901be34e913103be01ba0a6d12d00a1009e013814c82bb009c0ae4227804e1172112c0270a1d087e0138420843b009c6ef421b804e3b1a10cc0270e21085e013870883fb009c19c41f7804e2d6a0f5c02724bd07560138f7e8387009c4ca41c1804e1e920dcc027184506b6013871a81eb009c07a4199804e4afa0cac027217106460139186830f009c857411b804e0752079c0270cb10396013860681b34dec3564043804e010c4474073804e19bc2da80d900e63dfc0478ed500822f440fb8f1e80a301447fa80f280a32c9455180f301ca42ec028811b1fc6023466c8c028237483407940e580a2247c08d81b501ca061c0f485ad0df21c0c399418781ca093c08d84f3123e) (q (ReplayFast.packedGroup 6 0xcf40c3809f095a08cc035407b876e336c5dc801b179900be0bc8ed4805718f40408439038201ec056802b018a057c30780630222063c09b802f01c104460708063013e0edc1c681650326030626880d0815b01ec0e0815f0c1e018c31a8439010213cc05680c101c212c432286b30e721cac06285c10b7e044407f801b071a027c0dc866109b207740948353048e05fa060c15f0b66038425883b70c1e18d470c86b30f923f3c39f87010b3216742f685ef04563db416e816103be0c9c0f083d2815b01ec0af8063087202040c78137015a18d408e84b1235102b628d860f0c6a02b430d819d0456006c07e80c1087e12bc19592ab0f5d067676684af003603f2060c60f015a03f430d84af1e2901ee0e087a70c7a05e40f6807b0d5619c410182050572061404280c1047e067401441c180e607040bc81ed018f01ec06388d903fa07fc6ec4193832632a409441c19a6a49e421c806301020704070402f876e070c01792ce838308ac0b081c08393095c79c41b99ab6027a03dc1ed02f206e4027807b057200a20dcc17903da08720d2cff90149037625b809d08b5012e28b81b9039100664a681010cde012c1b18c7f122613140c181a50cde321411682250ff2006406e922f1aa9012e63f891301ba19bc2628c851f72012a12cce631e4e096c76f42579e7e123c75142538c161dca06cc4ad09620362058c1d3016100961ce8024848f105c01242458ade0092120c575004908de1cd8024846711ac0124051894a014210ec4a700a1086e2548050840b1394028420389ce01420ffc4ed00a107f6277805083df138c028417982f201420f6c4bf00a1074e2238050839b132c18d401f80ee007a083c2d1020d066e185819a820f34c408341c7895e240a0e1c51b0c3618cc08e83b7087e1e6c54e87592099070625891168373190c51c41b793de078c4ba41b391ce0164467833b11d906862ab8a76833b0b6427f4001800230ba0ccc001127903ae00080ea832f000430f418f800230da0c4c001125d05ee000911082cb00042de4159800243ba0abc001175d053e00090f0828b00046f14137800219f2098c00110f904be0009134825b00044384117800220da088c001116103fe0008b3c81fb00045c140e980022a1a070c001176503660008b9c81a3000460f40c58002310a056c001176d02960008b0e81430004424409f80022f9204ac1031ff102261829194810f00040439329185d020e81e80c08103000412b4063800230f202ec00114b5015e1909244809f2344028404781723092022c63d05a20392017c4d11799004e33b86790141001652782ad1669000600980c500a202b400980e103be00040178377000a1ee47fb81d32272182411981a0805f004c0008204802702540568001011a01140178305008e004c101801315ea013a029c8e70d3a238a009c16705a234d493c8d31087209040ba80530025011e022802f060a00040ab402f800200143dc80ad005e06244c880250262008402384bf092e015c21c8a110025015e0468609039a1ab2023c0ad000200bc0c48025026202044c880050f723fdc0468609008e0dec00981df03de015a023c0ad000200bc4c88189004a04c404080470312009400287b91fee0234304809f03be07b402bc1d308da0362023c02f015a00040c4802502620084022812f1f5e198c27880470256055a023c60505fd008601080190cb500be0008045069a02b402e802f00a2018c0408057022e011a027c0050f723fdc046804e8103011400080ad02ce0b4412e89391961018e00080ad0262015c0ce816680af014400287b90ea601141a68001015a017404a804703be004c21c8158808f025400287b91fee074c34e8b11008e2bc2017c045000200143dc8ff7011a02b402e80590cd200bc28f81310382015c009843103be025411985d7026e05947a04057897e000424b8883015900be334808d00ae2bd400287b71ec21ee47fb808d0c12025401786ad04064d1482f85cb2565015e3348af5000a1ee47fb804f8c1210e400981df04661ab2023c46d000a1edc7b087b90ec61d4c81d92071e1a12143ce4045800202b402280470b66187433880050f723fdc89c8609120a10e4028801303be013c0b181a103a5013e30e8671120a301c1224047808a00143dc8ff7000202b402384390026077c11940478c3a19c400287b71ec2015c0ce807f05a2011c2d38219120a1c745da8b9b260a0142023cc3f120a01440238340808b18740008059008a018c0af88c5009e059c052404f800a1f0c39c805d1a1e013c7e9859114a9018e30e815f015a017402280010d8e018c009808d03be294406280fe80c7000404683770159011600080050f723fdc05680590c124d1402280d10d5a0ddc0464045a68a00143dc86090026077c0a2801303be2a240418b16807302cc31e8196800302b4031836d00c602b41bd802500c602b41bb800101124d1426185b100ba016400287b91fee1d4c02280510d7628ac54c8039164607f457940459f8234340224039800a1ee43a983d100a2020435d8039145606cc58e40d18bd618d452c933123a5022603184390159018e0008063015a004c0ef861d02be020e00287b91fee1a74172810121f62c42031c0ad010600040318247176a00048b28080810700040029139268e01443048e191769) (ReplayFast.packedGroup 6 0x4ae2019c0331bee015475840339d6204cc79e813d02863a6474080f1003600ca02ac1471e79013e014810d0499010e8e380008047133426881ed0045003e0078aaa80533fd4000401982f20c92008c103016a0152006c0f514e1000600d804f001a029431c8011011a013c04f860d0102191438c8723000201bc0af40018022006400080a5011a02040af818914110066040809f0c1a013c0528011011a10e431c804302bd00460af80110032027c01480a5129a2a6c0f7404f80b2013c127809f01c212dc040815f00fa029404a8ff9033204040448010809f057c04f80e1096e183404080c50c66191438c801100ba078c59182e5014a00640b34045865a18cc32287190e4611fa008c01101890036041800c8023057c07f809f0022020402280a501d6013c070876902d60172027c63300da1c643918254808b18cc03e800d05a2020c07084b700f5010e3538fcf047a0172020c01b011900ee6d781cb1acd00b610d8c1500a100a6014815f0036027c016800d0c1e059c32b802700c618d42d8864f010212bc359873f0a1a13340d480e0804f074c0f7802382f2014200ec5a7166d006e0118027003a15f47b58027003a008c1b889ff0afa163c00d8ff505820df429f8d430146082c5ae401d8046009c00d8441177a18a432786470ca24294946801d16820542013c27d08820abc087802306ee008c00d8441004e01ac02240278036008c0ab80110202009c869804116ba045c050803b1ff1010632486471a0206b201dc1310259009e00d815702be065c0d240238992006c0118ff5009e009c418882310a6227c3d388050ffe346c4214027809e339c011802700823fd4080801b0882010c2b1807723e61d040fc852502ce0b0450d85cd008e075c76e8efd0076084c4b24043809e2acc0278ce70046009c7fa8101003601cc0b380430582286c01d81f31db5010e6738023004e006c0398167009e3fd4080804303e627fc01d8596808701cc220801b0086339c01180270082059c0278ff502020b0450d803b1da6189c0fb80f30e8201e201dca1b0ae2243c01d81b5210a06da039cce7004601cc2fd874123e6006c3e880798b0e0dac2db40738036008c33581f3238e48b40278ce7004e01047fa81010882011403981b303ee165c2b880c900f225141968125099d01e60f18975045e04541968571143605b2039cc2d148e2c0c59780ef1371013e220802319ce0104027851500ee14640398abe804f066c01340778ac621a4314864703ed01ce02785ef19ce040400d82df0e2a1c4c28c90670cf614c2027c01b03e6013c67380231fea11041608073004e01dc03c85fb0e82149408d80851a12161c0fd4085809e006c03b816714c211141b580850dca1f4a042caab096a2a1203cc023088201e437080e50c8e06c203cc023004e238c5558ce70882342409f865f01ca0b4c1bc8548804f40bc5de83a1004d01de673810100b2079c10092e1048215a41c68c3280e70b040808869106a08043678072809f008c8f981d10036008c33581f319ce42ec08791f313fe158c86980411fea0404220836b043e1d6c160804f00ee01e405b8c45010a22740394085902a20bc415886b107501ce1008a390ff9013e1b58a2903220574051402399ce040400d80630002057c09192e08017149c00540118022008c2d38062802307b431b84ab09922e4c3e487610022008c04f81a900c5008e26580e0802313140f680c101890036040804f013e183400684af0c6e0b440088325065600a493c80ff028a3d72008c17502e20584027809f001a00a4039802d0c7a021415d80110ce2020409084cd06f6008c06681db0a1502160b08063001a013c04f843f0c1a2294070404f82be013c049807c80d7180c061404f80fa013c042817a809f00a431e804f00d5021e31b860f0c8a131c0e7406b801a021403584b101c102161bb802c80d7058c338800d0c6e33a408089c502bd00b6035802d01060214062402d8c7a08940164085801a0214074807d0002021403186330b5a07a412984af01fa4b94674408580c612c4000807d03ca146431985ad0fa5020e3278029010d01f6014805c80f7041402c400d82f20032039c63d0f4e013e1128166801b07b400681d304350036035804f03da00a41e48fcb001a0612027c1ed040a013a035c02902cd00b6014802c805708cc42e402980c600ac000802900f601ac039805702f205c40b087a70c160d1c00d807d01c222d404f407d80e616d404790911f421234054407b80360b44191822b047e00ac000806b00e600a40bc812f00f6018c0b881610f4e182c452807d095e027a03ec5190c1633b41d980e103b603ea03dc43f013d00a600d8ed500d613140c28183020201f4015814f00520004168832900c608ac28c807b0f361e7c3aa872b031a03f425883da80f70464070404f83a60142014c06b098a061403580730f4e022c0428029040a013c1018082809f01ac03987a7011600a4042807a8053013c014407b80d60814139807a80d701ac0f68179018e01ac0f68671032a01ac0f6817900f609ac0c2407b82f22b5a035c02b0002018c28c807b02b20364035860b01c20edc16892f3065101ee76a806b81a200ac000806b00f6031431984ad0c164c5203dc06b02c2031403d806280d7006c168817500ee031407082190ce2)))) (q (q (ReplayFast.packedGroup 6 0x84042864f009e03ac02c8a7700ae008402c8a770036008c073805503be2ea409680630ac6010c0098633011e30445ea846f1261023e046806da1b214ac28b8ab880ab008c073802100b229dc5d480850c9e013c07586510086006c02b805521ce4394237914117a9015e7ff812b03ea28a202ac08f1cb9013e01180e70042037a011c0630046018c00d802100da044a010c0430036042c0108d75072203d44c9892306fe013c04580850ca215044e9404f8116042c00d8391097603d41bf402180c6158c021801b011a004c31980e700aa186c02c811d01ae0364064802114c614ac5824021825a022c08580850ca2193c00d8021009e469c0838a8d00ae036c72e811a81b3035c02c80e700c6158c021801b011a004c31980a30a5601aa06bc0e701b2047402a80130c36039c09682a9010a194400d80c902422c14010804f01ae2a32064c2a900c6004c187832d0bea038479b872f01921a1a090c5a5023a04b415480850ca2006c0098021009e2a3458480d782c2469c0bc832b09a2035c1a8411d80b2039c03185630086006c0468aab03563042064c4f500670e94019405580b2039c0968c25025a018c2b180430036023455c87791865013e5498e0101c1004e00983a100c5004e02c8137158e004c07a8c3103ce01547704013802600ee0858390802700ec0318093010a02cc00d864f01ea01640908013024900ee031804f00b200ec00183a9074a2ea40198043184213ec0df404f819202fc1c8403b81923e6c05f80850722193c044803b009d032608e812f203e010c03185cd021a3cb47948ed301920224610801b046643e208ec063023a0ebc02c8135041e04de00d8043024104d629f8586823b01645d48751026a04741d280330086308427d8eae823b319c08e41358006016410a8043026a3e240194135984213ec6e0404f83e603240274131975a2ed42dd8ba6825f3e6c80f8d67010904b604980628253018c07a8055034104965d483b51e61004e794867700263b8413d86e50221048e059850c824330841198be6823b00cc1248dea81bf07cc089400d877614cc00640178ca2005a014c295041a03045cf401d8052007201cc0290071000606f8000823700a413a40058052001208cc2610001045e132800080af00a402b41158d0a0002086c029021904260148108822300a450d410f80521282085c029091903fe01489a481fb00a43d440fb8052433207ad337000103ce4cd800081e30c0400040ef80522312075c029206503a670a800081cf363c00040e18052055206cc02914cd03460149214819b489c00040c7884a0002062c81d0001030e3ad800081830c2400040b78c4e0002059c66b000102b60148b1c815300a458d40a580520d2a051c0291661028601488e8813f00a4478409b80522cda04bc029166902562be800081271604000408b80520b02044c583000102167cc8000810700a4463408180522cb203fc029167d01f60148ad080e718a4000406d8a7e4ae2011c00118f202cc62b857d0036406200ac0150001007e00f8bcd00e6008c03680778b4a2f7a036c06d003e2f340398023800200a4019830917aa016448a8e230156008c4d282c1144e37bc0f180671dad008e000866b0046042a036c001003e2f34019807300b2079c18489150a4e01dc055806d2572373a03bc0010c660144295842d17b6352c038825f15e21e0c1658f610e024cf45ef405193060002011c2310cb9007e0148001163a01cc0198309003e0cac48a81b500463fb200fc00100660c2448a8029003e13cc0468073163a183c0da8e2d199a494c196877f0e72338402c8029134a2bc45ef85a500fd007e019807300020c2448a8029163a06d409f802316ca338402c80290552269457890e9003e0b441918bdf02c205e464b8b8104564562011c02909e6023458e87370e863e7428081d303da1334011805102c21e045784073952a0004019830911c601dc039846f1e9a00a4039807709e60234534800100660c24471846f065a33343bb876314c601e6168832502c21e740bc407780660bbc000802900fa01cc0198077163a0c2447181b500f101de00080330612238c237807900ee3a7203ec07300fa02042378a94810300a403e810100e602040e38b1d036a3ad2040c07d010207b403981331d6a06d475a8a8d002e039c0788e03223e3a72040c029026607b4019807302fa005c72e8e031dce3ad409d81b51d3a25741788f0e80fb0004019830911c501ee362850280f33a3475a8139027a39da03bc1351d0901ce0398aaa804b02740124073904e0002037d1f3000101b600084c50cd625aa035c02914d1018e3178000806700cc03183a11e81018e4fb800080bb00a41044033800200a402e93371f32193c01986770026280c000802900ba4cdc0198f990c9e004c76f8677238e3cf4160890f04b208cc01ec01b144d004e00981f28067006c000805d0c5e37dc2ab8003121a3d0c99b85450066026c1c28edf03e200f48718e6321061a245e5405d8002017400d8d4300c60e442068f990ca202c40e480011f3219443278b7907de412c04b40638472455202ec001003601746fb90e11f3219444ad809680bb000402e8f3d006608dc7a08391121a10348e38f431e7e3ac427b86a080bb000431793371f3201643288e970aae000c0f880558036) (q (ReplayFast.packedGroup 6 0x1e0038003158d001e00d80330a8a00045598a95000e010c01588e2806715140198ac70006010c47180558156014602880d11982382a028cf330a8e37c201bc587001500ce0058031003602240218c4911c500c65598001958e006c0188033088a022c29381f300d6024400580750ac618cc0098ed9006e04541198fad155612ac257837f00020f7c0f780b0806f006c00580330a4e004c319844500ea158c2c3806d0956441c04640338036002c03a8a95006e00cc25782348067002c2b180328093002c03a8216806f006c54a800b0ac62a1425b803399b22afa018c01b152900be049800a805b1344506402b801602242d980ab013a016c00ec5cd1c15005e5028032801f12bc0f781228017010c03780170016238c49f800f11aa016408481e31a6e059c473400f8036003c2d9800b127e18cc4958915011a238c00b8937087238ac08f88e7006e005401540178016027a007c01b0016238c49f8915126206ec0078909096e0192007c01b001624c4471893f037618cc00781092072043c028808d04a5003e00d800b1262238c49f81bb0c66027c2da81cd11ce04640468d2f02020a344e2400b80de006c0168633002e007408180ad0c1e023400781b500164dec02e400b8036007400b8103015a003c0da808d005a18cc0178bd50b6610e40058af1192e047a017c01b00b2023431980ad0c1e079c78d8af105a200bc3e3832b064a00640b084d1010d00be00d8076805b006c00b80310039005e0378aab0092006c54a8017005a2b1c04c806a805b01bc555846f002e0cac168832500c22b1a00bc01b003a01bc5558a9508de01ac0da813300e6005c759806317f1007600d801d00b22b1c54a806b005a298c01780ab013a01543608b64805f006c563806b065a18cc44c806f011a2aac0da87c7002a463a016c01b003a01ac54a8ac7005e01bc55581b508de236c0164055836a01bc555402f803601bc046801d1556006c563863300d622644f0805904ce275200ec06f003900b60f6802f0059013616880191ec601e201bc1ed005b074c0bc802c805f006c0468271005d007600d804d015a00dc237808d00b2007405181e723d1007600d804d015a00dc237808d0076015400e84390151015600d804d015a00dc237808d01de00ea026c01b009a18cc037808d00ce015402c801500d22f540f38cdf138901a60da846f014a236c05a84cd03a61afc0a4846880ab019c0da806f00b2008600d805f011a02ac008814b00f61b0c47e873700aa2e0421c802080cf01bc01bc04d0c6601a4033803680d3006c02c8bcd011a00ec0b7805f03ce00546084067803601bc02c8bcd011a019c0348c1100ff09040de406980de10e45be406780de00548f18c18809b006c03f806f011a04cc02c8be7184211bc0da80b500221cc40558ce1002a3a4c1108084807706042f485eb206100e61d48dca800f1bdc03540038086000c03a85630b76170c2a28633157e00e40448059013624dc02381e700962954003803b225602ca003c003007216ec3198563157e016404d8043126e15140448047009629540f38075000e013417287150e2609440ea9196809b16ec55f8043126e1514081801b21f1012e07687050282012a01cc04d0b762afc01c80030ac6151404d805914aa02ac15681e304521bb48a98ff70e6a0b9467081010206361c67490f8809b010c6564039808615148218545000600e402c80ab010100e6021807500d201340338cc1007208ec35580c2810302042a285b9015e2d9c0cf40af803602742a290f6810302042dd800300b20cac03a85630a8a18cc04d912b015e0224023817714aa02ce00d8bdf0bfa075409840af8036010c49b80ab157e026c1958bdf020602bc52a899d1ef902be081809d00ea151406180430b66016c0068db4810316ec001805906562afc02182cd013624dc4808a550ed22eb404080b90112006c5ef84b7013a2482040c5ab1a9500ee69b8a5f1e36068c15881af0389000e0408059015e091400d85bb0a8a010c5ef855d126e040c055800303be019c1728db70e2e092c39680dd1759000e02c893701562f7c08182450a8a090c01d8dd51b6e078c0018afd14a900ee121803b1b8d02be00a8080814b06d423781532219020600d8059010216ec2a2804717be010c2ae806f126e079c0818d87224206d423787310eee44343308fec8103016404780810a8a04cc121801b015a020404e80ab048a3822047c043013d0206035801b00de0204021809f015a11bc0818015014615a40f38eeb010b08447434029802a0272001c029000501d605b800280c70bbc00140338066000a02ec0ad00ba4caa030c161050205e202ec0ad00af01d4513401f803e246202ac0ad144e01d41aa404f815636d46d9809d01fd01260da806a80870304001403381820422011c0b30b4613140ca4021877634ba009c5c504dd001600280588007000c042864700c6155c00982f708ca07ac07280bf0aa1004e03180030aae004c04286470c9e00840d380f080430a8481080a500ba045a009c00300c602f48ec4003804203ec0c580bd0176018c2b180430036004c319805900060124011812d01ce17540278ba9037e0184147803301aa13ec1fb8bcd182630442fe8172809f016401183a900c5008e01080fb017a02bc8aa81290721008603180230752) (ReplayFast.packedGroup 5 0x30a458287db04d1006601f80118036005c00a80110032007421c8ec30862007c119892a803b16cc00a805b0a8a03a42e690430ccd006600d8011002e16cc00a8545013a017c02d80e921f22522008c0170b66005400c8059002a000400b8029015615140088003002a08c400e40118036023400a80ab184206d40088be6805324fc00d80330052023400a8915125610e411186ab1d8600b40f640298b66005400cc05b0cbe03a200bc01714ba0004003801700b2010c08681e30036002c2b180cb186200ac17280150e2a02ac7d1401780b200cc00c80030c661514000803100720054021801701a60cac196802911ce4ca4168814d226e12bc08288d48053027402a4017802a151407e8017005202ac00e40398062006400385450002010c01b8111007e040c01c403f800e24c201cc00b011607cc000801305ca3b647fb80390e62051c1aa4031806200640018001008600fc081809e807f006c04580150a8a000401f81df03c6020c04e80ab00a2005c0278e0b1bc22e7c567403f813e006c04580150a8a02740558051002e013c6e88b9f15d640a43c44031800e028a00cc059003600c400c8af10066006c0568003000e151499481f313d2022c02b92188063006c0568001065a2bec513401980020024018801900362c9a018c01b0aca000200cc01b015a000c30d8dbb0c66015c069832b15e2289c168810509620062004c01b1701001e00d80070012450400d8007015a00c400180010c3601640f38dbb0ad2002431980710a561e0c12f8f610e020b2c01f8b7f01c62b7201fc01b1fa216ac001803f083212c407c400980b200cc00d8007015a00c4001861b000215a40f38dbb0096087c0ea8aef1446246c19583b30011012e019801b000e02b401880030002186c0f38dbb0c66087c00d8569015a27ac021804b11cd00c6003801b17cd001e0008059000e0404081804300a6017446b80311a5e242a018c00100b2079c2b484b700610176019804303ce15a42d691a51a961e344738719043e0b740ec890a80a700cc0218001000e040c02c85690c66014c10f85fd1211014e02e80030c36010c0008007020601640f388e700a636ec38a92cd0105017600381011a5e000c30d80430002001c081805903ce15a402e88e700a636ec38a80a10e26156a02ec0030c660004003810300b2079c2b482d100ba04642d184191f5a0cac257801880bb006c0468633008617f45c38906806701d400540318b5600fa015c043127d001e00080590ad2079c89085170056449461f861b000d00ae000820700b1001e3c880030a99000602c8001001600c404a8ab88003000400380151565))) (q (ReplayFast.packedGroup 4 0x131411180f301d200140458df0801b002400580950006304c00480430016025400080590006025c00b8935020606d4010400982b60024000800d001e040c008400f801a003c0048007000230c400c894f0025006600d80191745006e02481cd160900661e891970845004e02c8009002607cc0458ed9013a0042007c0090956003c020400d80b20024000800b0ac605a439e81e70032190c2558041095e14c41e080cd0f1a104c38c800d05ca040407b804311cd0066005856300fe3e3c2954009803e000402c801900161314066800100b2079c2b180070086007407980ab01da00f400d80350b2e009400440198016158c02087790031006e019801b044d009601981d4803b006c48a401980362f7a00bc01b17b500460218930801b02ac01240078002028c0038059001600cc2b1821f00fa1f5c04d40078036028c0568001015201640938103011d000e00380030146006c00180ad00b2005400b800b0002010c0478231020602ac04e8db504460032001c0430002001c0088019003a30c400f800308de3042001c01b0206000c04680b50fb635ec195832d18220134582401d8022000400b80070a8a002c01b85cd008e00a400e8c30805300cc0ea83af0ccd00768cb801d003e12dc5d1401f80362f5200ecf11098a183c02286ad019e) (q (ReplayFast.packedGroup 3 0xc3068019001601642b180150c66004400080070206006c0a38ba1003a004c3988353001a3094011852a802700243568013232d006e00c80010206006a00ec005098a12bc25b81ef004e0314572401b800a002426280c70246465c0f784af0075006600180170006304c00480070032010400a8001020601a200cc003001d00560018c388023001401780031872001400480070002000c0178011001d004e063800480230024002800b00b2158c0178017184a040c0768127149e2e9c0e68049160d003e0218934801b029c61c4009802a00160218009001602540018935001a0024005809500b2000c0558017013a) (ReplayFast.packedGroup 0 0x5005e000c00b800f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40897 : (runProg 6 (evenMask 217) (s40897,get4 s40897 0) p40897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h78 h80 h84 h90 h91 h94 h98 h99 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u97 := (R u99 (R u98 (R u65 Z1689 65) 98) 99)
  have u34 := (R u98 Z1712 98)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s40897 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4139 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u27 27),Z5248,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5830,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2961 121),Z6854,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z269 u14 14),Z4623,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1135 7),(R Z5367 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2267 u43 43),Z6029,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3331,(R Z7132 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z440,Z4847,Z440,Z440⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5569 u56 56) u120 120),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2478 u64 64),(R Z6332 u80 80),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3531,(R Z7591 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R Z5119 u84 84),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R Z5714 u56 56) u120 120),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2700,Z6600,Z2700,Z2700⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4227,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,Z5271,Z989,Z989⟩,⟨(R Z2055 u56 56),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6892,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4696 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1172 71),(R (R Z5393 u90 90) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2339,Z6108,Z2339,Z2339⟩,⟨Z3382,(R Z7322 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4881,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1487,Z5626,Z1487,Z1487⟩,⟨(R u121 Z2542 121),Z6394,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3595,(R Z7650 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5156 u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 (R u98 Z1847 98) 99),(R Z5739 u117 117),(R u99 (R u98 Z1847 98) 99),(R u99 (R u98 Z1847 98) 99)⟩,⟨Z2745,Z6710,Z2745,Z2745⟩,Z3818⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4392,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1054,(R (R Z5295 u56 56) u120 120),Z1054,Z1054⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5871 u117 117) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 Z3182 62),(R Z6934 u80 80),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5413 u90 90) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u126 Z2386 126),Z6180,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3434,Z7496,Z3434,Z3434⟩⟩,⟨⟨Z557,(R Z4903 u127 127),Z557,Z557⟩,⟨Z1582,Z5653,Z1582,Z1582⟩,⟨(R u98 Z2605 98),(R Z6456 u28 28),(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3666,(R Z7761 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5183 u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1895,(R (R Z5765 u56 56) u120 120),Z1895,Z1895⟩,⟨Z2840,(R (R Z6783 u28 28) u80 80),Z2840,Z2840⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z4503 u56 56) u120 120),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R Z1102 u30 30),(R (R Z5336 u90 90) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2185 u108 108),Z5974,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3231,(R Z6995 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4795 u90 90) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1312 u28 28),Z5535,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2427 u43 43),Z6252,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3498,(R (R Z7527 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z599,(R (R Z5080 u84 84) u90 90),Z599,Z599⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5689 u117 117),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2661 u123 123),Z6528,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3733⟩,⟨⟨Z866,(R (R (R Z5205 u56 56) u90 90) u120 120),Z866,Z866⟩,⟨Z1954,(R Z5784 u117 117),Z1954,Z1954⟩,⟨(R u57 Z2939 57),(R Z6814 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4176 u84 84) u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z954 91),Z5256,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u71 Z2018 71),(R (R Z5835 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6879 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z289,(R (R Z4640 u56 56) u120 120),Z289,Z289⟩,⟨(R u7 Z1143 7),(R (R Z5372 u90 90) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2304,(R Z6044 u80 80),Z2304,Z2304⟩,⟨Z3351,(R Z7169 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4856 u56 56) u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1430 91),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2501 u108 108),(R Z6344 u80 80),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3547,(R Z7595 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R Z5131 u84 84),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u107 (R u99 Z1796 99) 107),Z5726,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R Z2716 u84 84),Z6666,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4251 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z996 u28 28),Z5275,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2067,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2067,Z2067⟩,⟨(R (R Z3118 u108 108) u123 123),Z6898,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R Z5397 u90 90),Z1182,Z1182⟩,⟨Z2346,Z6124,Z2346,Z2346⟩,⟨Z3388,(R Z7409 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u91 Z525 91),(R Z4885 u117 117),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1498 u94 94),(R Z5631 u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2581 u34 34),Z6408,(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3610,(R (R Z7693 u28 28) u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1854 99),Z5745,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u62 Z2781 62),Z6719,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4416,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z5300 u56 56) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5898,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3197 126),Z6957,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4773,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5417 u90 90) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6196 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3443,Z7500,Z3443,Z3443⟩⟩,⟨⟨(R Z569 u28 28),(R Z5062 u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u91 Z1591 91),Z5665,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2626,(R Z6480 u108 108),Z2626,Z2626⟩,⟨Z3690,(R Z7766 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5188 u84 84) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1920 u97 97) u117 117),Z5769,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R Z2849 u56 56),Z6794,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4528,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1108,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1108,Z1108⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z5984,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨(R Z3235 u64 64),Z7022,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4827,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1369 91),(R (R Z5539 u56 56) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u107 Z2432 107),Z6276,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3505,Z7559,Z3505,Z3505⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z5086 u84 84) u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u1 Z1678 1),Z5693,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2670,(R Z6552 u28 28),Z2670,Z2670⟩,Z3739⟩,⟨⟨Z882,Z5224,Z882,Z882⟩,⟨Z1966,(R Z5788 u127 127),Z1966,Z1966⟩,⟨(R u57 Z2943 57),Z6818,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4187 u84 84) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z973,Z5261,Z973,Z973⟩,⟨(R u71 Z2023 71),(R (R Z5840 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6884,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z296,(R Z4659 u117 117),Z296,Z296⟩,⟨(R u7 Z1149 7),(R Z5377 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2313,Z6068,Z2313,Z2313⟩,⟨Z3357,Z7203,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z477 78),Z4863,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1458,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1458,Z1458⟩,⟨(R (R Z2505 u80 80) u108 108),Z6358,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3564,Z7625,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z713 7),(R Z5141 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u99 (R (R Z1814 u67 67) u97 97) 99),Z5730,(R u99 (R (R Z1814 u67 67) u97 97) 99),(R u99 (R (R Z1814 u67 67) u97 97) 99)⟩,⟨Z2723,Z6680,Z2723,Z2723⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4292 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1038,Z5287,Z1038,Z1038⟩,⟨(R Z2077 u120 120),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3124,Z6905,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4721 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1199,(R (R Z5404 u90 90) u117 117),Z1199,Z1199⟩,⟨(R u62 Z2356 62),Z6148,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3415,(R (R Z7448 u28 28) u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R Z4891 u56 56) u120 120),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1563,(R (R Z5640 u56 56) u120 120),Z1563,Z1563⟩,⟨(R Z2586 u34 34),Z6428,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3615,(R Z7728 u108 108),Z3615,Z3615⟩⟩,⟨⟨Z775,(R (R Z5174 u84 84) u117 117),Z775,Z775⟩,⟨Z1863,(R (R Z5749 u117 117) u127 127),Z1863,Z1863⟩,⟨(R u126 Z2815 126),(R Z6733 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3837⟩⟩,⟨⟨⟨Z161,Z4441,Z161,Z161⟩,⟨Z1077,Z5305,Z1077,Z1077⟩,⟨Z2149,Z5947,Z2149,Z2149⟩,⟨(R u126 Z3202 126),Z6973,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4779,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5518 u56 56) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2404,(R Z6220 u108 108),Z2404,Z2404⟩,⟨Z3469,Z7510,Z3469,Z3469⟩⟩,⟨⟨Z580,(R Z5067 u84 84),Z580,Z580⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5671 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2642 99),Z6492,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3707,(R Z7838 u108 108),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z847 65),(R Z5194 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,(R Z5773 u127 127),Z1924,Z1924⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6802 u108 108),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4548,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R Z5356 u90 90),Z1121,Z1121⟩,⟨Z2256,Z5996,Z2256,Z2256⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7032 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4835 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1375 91),(R (R Z5548 u56 56) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2451 u127 127),Z6292,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3515,Z7566,Z3515,Z3515⟩⟩,⟨⟨(R u78 Z628 78),(R Z5107 u84 84),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u98 Z1752 98),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2680,(R Z6564 u28 28),Z2680,Z2680⟩,Z3756⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5231 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1977,(R (R Z5820 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z6835 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4203,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,Z5266,Z980,Z980⟩,⟨Z2045,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2045,Z2045⟩,⟨(R u57 Z3020 57),Z6888,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4681 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R (R Z5381 u90 90) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2320,Z6092,Z2320,Z2320⟩,⟨Z3375,(R Z7252 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z490 u90 90),(R Z4867 u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1469 u30 30),Z5602,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2512 57),Z6368,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,(R Z7633 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z720 7),(R Z5149 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1837,(R Z5734 u117 117),Z1837,Z1837⟩,⟨Z2740,(R Z6694 u108 108),Z2740,Z2740⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4311 u90 90) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1047,(R Z5291 u127 127),Z1047,Z1047⟩,⟨(R Z2081 u120 120),(R (R (R Z5867 u56 56) u120 120) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6923,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4751 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u126 Z2377 126),Z6164,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,(R (R Z7484 u80 80) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z550,(R Z4899 u117 117),Z550,Z550⟩,⟨(R Z1578 u27 27),(R Z5648 u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u98 Z2596 98),Z6442,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3619,(R Z7754 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z5179 u84 84) u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1885,Z5761,Z1885,Z1885⟩,⟨Z2825,(R Z6749 u80 80),Z2825,Z2825⟩,Z3859⟩⟩,⟨⟨⟨Z166,(R Z4467 u127 127),Z166,Z166⟩,⟨Z1083,(R (R Z5309 u117 117) u127 127),Z1083,Z1083⟩,⟨(R Z2161 u34 34),Z5964,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6980,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4787 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),Z5525,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2417,(R Z6236 u80 80),Z2417,Z2417⟩,⟨Z3473,(R Z7518 u108 108),Z3473,Z3473⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5071 u84 84),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1641,Z5685,Z1641,Z1641⟩,⟨(R u99 Z2651 99),Z6516,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3713,(R Z7851 u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z854 65),(R Z5198 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1945 u34 34),(R Z5779 u117 117),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u57 Z2933 57),Z6807,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4577 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5362 u90 90) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2260,Z6020,Z2260,Z2260⟩,⟨Z3324,(R (R Z7078 u80 80) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z424 65),Z4842,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1384 91),(R (R Z5563 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2463,(R Z6308 u80 80),Z2463,Z2463⟩,⟨Z3522,(R Z7584 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z5111 u84 84) u117 117),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u98 Z1756 98),Z5709,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R Z2689 u56 56),(R Z6588 u108 108),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3760⟩,⟨⟨(R Z915 u90 90),(R Z5243 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1992 7),(R Z5824 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4121 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4161 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,Z5250,Z940,Z940⟩,⟨(R u71 Z2012 71),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),(R Z6874 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z270,Z4624,Z270,Z270⟩,⟨(R u7 Z1137 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2295,Z6030,Z2295,Z2295⟩,⟨Z3333,(R Z7159 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z456,(R Z4848 u127 127),Z456,Z456⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5573 u117 117),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2480 u64 64),(R (R Z6336 u80 80) u108 108),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3534,(R Z7592 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R Z5121 u84 84),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5715,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2706,Z6656,Z2706,Z2706⟩,Z3775⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z4232,(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨(R Z992 u28 28),Z5272,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2057,(R Z5852 u127 127),Z2057,Z2057⟩,⟨(R (R Z3094 u28 28) u64 64),Z6895,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4699 u56 56) u120 120),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2342,(R Z6112 u80 80),Z2342,Z2342⟩,⟨Z3384,(R Z7357 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z4882 u127 127),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R Z1495 u94 94),(R Z5628 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 Z2548 121),Z6400,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,Z7675,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z745 71),(R Z5165 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 (R u98 Z1848 98) 99),(R (R Z5740 u56 56) u120 120),(R u99 (R u98 Z1848 98) 99),(R u99 (R u98 Z1848 98) 99)⟩,⟨Z2772,Z6712,Z2772,Z2772⟩,Z3821⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4400,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1060,Z5296,Z1060,Z1060⟩,⟨(R u121 Z2115 121),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3191 62),(R Z6940 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z334,(R (R Z4767 u84 84) u127 127),Z334,Z334⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 Z2388 126),Z6184,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3437,(R Z7497 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z559,(R (R Z5057 u84 84) u90 90),Z559,Z559⟩,⟨(R u91 Z1584 91),(R (R Z5660 u56 56) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2608,Z6460,Z2608,Z2608⟩,⟨Z3675,(R Z7762 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,Z5766,Z1897,Z1897⟩,⟨Z2842,(R (R Z6789 u80 80) u108 108),Z2842,Z2842⟩,Z3864⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4504 u56 56) u120 120),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1103,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1103,Z1103⟩,⟨(R u107 (R u99 Z2226 99) 107),Z5976,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R Z3232 u64 64),(R Z6996 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1313 u30 30),Z5536,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u107 Z2428 107),(R Z6256 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3500,(R Z7529 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z615,(R (R Z5081 u84 84) u90 90),Z615,Z615⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5690 u56 56) u120 120),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2666,Z6532,Z2666,Z2666⟩,Z3735⟩,⟨⟨Z875,(R Z5206 u90 90),Z875,Z875⟩,⟨(R u98 Z1957 98),(R (R Z5785 u117 117) u127 127),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z2940 57),Z6815,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z3979 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z958 91),(R Z5257 u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u71 Z2019 71),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6880 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u78 Z290 78),Z4644,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1145 7),(R Z5374 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2306,Z6052,Z2306,Z2306⟩,⟨Z3352,(R Z7196 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z467 78),(R Z4858 u127 127),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1439,(R Z5582 u117 117),Z1439,Z1439⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6348 u80 80),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3548,(R Z7596 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z705,(R (R (R Z5135 u56 56) u84 84) u120 120),Z705,Z705⟩,⟨(R u99 Z1797 99),Z5727,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6668,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4260 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R Z5276 u127 127),Z1023,Z1023⟩,⟨Z2069,(R Z5858 u117 117),Z2069,Z2069⟩,⟨(R Z3119 u123 123),Z6899,(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1187,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1187,Z1187⟩,⟨Z2348,Z6128,Z2348,Z2348⟩,⟨Z3390,(R (R Z7413 u28 28) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R (R Z4886 u56 56) u120 120),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1553,(R Z5634 u117 117),Z1553,Z1553⟩,⟨Z2582,(R Z6410 u28 28),Z2582,Z2582⟩,⟨Z3611,(R Z7695 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5171 u84 84) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1856 98),(R Z5746 u127 127),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u62 Z2789 62),Z6720,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3825⟩⟩,⟨⟨⟨Z141,(R Z4419 u127 127),Z141,Z141⟩,⟨(R Z1074 u117 117),Z5301,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2128 121),Z5910,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3198 126),(R Z6961 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4774,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,Z5513,Z1235,Z1235⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6200,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3445,(R Z7502 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z572 u28 28),(R Z5063 u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1603 u127 127),(R Z5668 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2631,Z6484,Z2631,Z2631⟩,⟨Z3691,(R Z7768 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1921 u117 117),(R Z5770 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2850 u56 56),Z6795,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3874⟩⟩,⟨⟨⟨Z194,(R Z4540 u117 117),Z194,Z194⟩,⟨Z1112,(R Z5352 u90 90),Z1112,Z1112⟩,⟨Z2253,Z5986,Z2253,Z2253⟩,⟨(R u126 Z3302 126),(R Z7023 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4830,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1370 91),Z5544,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u107 Z2434 107),(R Z6280 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3506,(R Z7562 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R Z623 u14 14),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u98 Z1749 98),(R (R Z5695 u56 56) u120 120),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2674,(R (R Z6556 u28 28) u108 108),Z2674,Z2674⟩,Z3741⟩,⟨⟨Z887,Z5225,Z887,Z887⟩,⟨(R u98 Z1968 98),Z5817,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u57 Z2944 57),(R Z6829 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4191 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z974,Z5262,Z974,Z974⟩,⟨Z2030,(R (R Z5844 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6885,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4663 u56 56) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),(R (R Z5378 u90 90) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2316,Z6077,Z2316,Z2316⟩,⟨Z3359,Z7204,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z479 78),(R Z4864 u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1459,(R (R Z5595 u56 56) u120 120),Z1459,Z1459⟩,⟨(R (R Z2506 u80 80) u108 108),Z6359,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3566,(R Z7628 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z714 7),(R Z5142 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1818,(R Z5731 u127 127),Z1818,Z1818⟩,⟨Z2729,Z6682,Z2729,Z2729⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1041,(R Z5288 u117 117),Z1041,Z1041⟩,⟨Z2078,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2078,Z2078⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6906,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4723 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1203,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1203,Z1203⟩,⟨(R u62 Z2360 62),(R Z6156 u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3422,(R (R Z7457 u80 80) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z546,(R Z4893 u127 127),Z546,Z546⟩,⟨Z1568,(R Z5642 u127 127),Z1568,Z1568⟩,⟨(R u98 Z2589 98),Z6432,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3616,(R Z7729 u108 108),Z3616,Z3616⟩⟩,⟨⟨Z776,(R (R (R Z5175 u56 56) u84 84) u120 120),Z776,Z776⟩,⟨Z1871,(R (R Z5750 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z6737,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3841⟩⟩,⟨⟨⟨Z162,Z4448,Z162,Z162⟩,⟨Z1079,(R Z5306 u127 127),Z1079,Z1079⟩,⟨(R Z2157 u34 34),Z5950,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u126 Z3204 126),Z6976,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4780 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5520 u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2409,Z6224,Z2409,Z2409⟩,⟨Z3470,(R Z7512 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z586,(R Z5068 u84 84),Z586,Z586⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5680,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2645 99),(R Z6496 u28 28),(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3708,(R Z7844 u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z849 65),(R Z5195 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1926,(R Z5775 u117 117),Z1926,Z1926⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6803,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4551 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z5359 u90 90) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2257,Z6008,Z2257,Z2257⟩,⟨Z3318,(R Z7038 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z418 65),(R Z4837 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1378 91),(R Z5550 u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2454,(R Z6296 u80 80),Z2454,Z2454⟩,⟨Z3517,(R Z7568 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z629 78),(R Z5108 u84 84),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u98 Z1753 98),(R (R Z5704 u117 117) u127 127),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2681,(R Z6568 u28 28),Z2681,Z2681⟩,Z3757⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5232 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),Z5821,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2948 57),Z6837,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4035 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4215,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,(R Z5267 u127 127),Z982,Z982⟩,⟨Z2052,(R Z5848 u117 117),Z2052,Z2052⟩,⟨(R u57 Z3029 57),Z6889,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4683 u56 56) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R Z5390 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2330,Z6094,Z2330,Z2330⟩,⟨Z3376,(R Z7255 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z493,Z4877,Z493,Z493⟩,⟨(R Z1470 u30 30),(R (R Z5605 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2518 57),Z6380,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,Z7634,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z722 7),(R Z5150 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1838,(R (R Z5735 u56 56) u120 120),Z1838,Z1838⟩,⟨Z2741,(R Z6696 u108 108),Z2741,Z2741⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4312 u90 90) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,Z5292,Z1049,Z1049⟩,⟨(R Z2082 u120 120),(R Z5868 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6926,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4752 u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,(R Z5410 u90 90),Z1210,Z1210⟩,⟨(R u126 Z2380 126),Z6168,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,(R Z7486 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z551,(R (R Z4900 u117 117) u127 127),Z551,Z551⟩,⟨(R Z1579 u27 27),(R (R Z5649 u117 117) u127 127),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u98 Z2598 98),Z6444,(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3620,(R Z7757 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z782 u14 14),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1888,Z5762,Z1888,Z1888⟩,⟨Z2836,(R Z6760 u108 108),Z2836,Z2836⟩,Z3860⟩⟩,⟨⟨⟨Z180,Z4485,Z180,Z180⟩,⟨Z1088,(R (R Z5310 u56 56) u120 120),Z1088,Z1088⟩,⟨(R Z2162 u34 34),Z5968,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3228,Z6983,Z3228,Z3228⟩⟩,⟨⟨(R u71 Z363 71),(R Z4788 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1296,(R (R Z5529 u56 56) u120 120),Z1296,Z1296⟩,⟨(R Z2423 u43 43),Z6240,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3475,Z7520,Z3475,Z3475⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z5072 u84 84) u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1650,(R Z5686 u127 127),Z1650,Z1650⟩,⟨Z2652,(R Z6520 u108 108),Z2652,Z2652⟩,Z3715⟩,⟨⟨(R u65 Z856 65),(R Z5200 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1949 u34 34),(R (R Z5780 u56 56) u120 120),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u57 Z2935 57),(R Z6808 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4579 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5363 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2261,Z6022,Z2261,Z2261⟩,⟨Z3325,Z7084,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z430 65),Z4843,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5565 u127 127),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2472,(R (R Z6312 u28 28) u80 80),Z2472,Z2472⟩,⟨Z3524,Z7586,Z3524,Z3524⟩⟩,⟨⟨Z651,(R (R (R Z5112 u56 56) u84 84) u120 120),Z651,Z651⟩,⟨(R u98 Z1757 98),Z5710,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R Z2691 u56 56),Z6592,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3762⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5244 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R (R Z5825 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),(R Z6846 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4168 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z942 u27 27),Z5251,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u71 Z2013 71),(R Z5833 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),Z6876,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4636 u117 117),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1139 7),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2297,Z6032,Z2297,Z2297⟩,⟨Z3337,(R Z7163 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z460,Z4853,Z460,Z460⟩,⟨(R u91 Z1426 91),(R (R Z5574 u56 56) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2482,(R Z6340 u80 80),Z2482,Z2482⟩,⟨Z3545,(R (R Z7593 u28 28) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5716 u127 127),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6660 u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3776⟩⟩,⟨⟨⟨Z35,(R (R Z4243 u56 56) u120 120),Z35,Z35⟩,⟨(R Z994 u28 28),(R Z5273 u117 117),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2058,(R (R Z5854 u56 56) u120 120),Z2058,Z2058⟩,⟨(R (R Z3097 u28 28) u64 64),Z6896,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4700 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R Z5395 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2344,Z6116,Z2344,Z2344⟩,⟨Z3385,(R Z7360 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4883,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R Z1496 u94 94),(R (R Z5629 u56 56) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2556 u97 97) u117 117),Z6404,(R (R Z2556 u97 97) u117 117),(R (R Z2556 u97 97) u117 117)⟩,⟨Z3606,(R Z7683 u108 108),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z746 71),(R Z5166 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 Z1850 99),(R Z5742 u127 127),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u62 Z2777 62),Z6713,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3822⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4408 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R Z5297 u127 127),Z1070,Z1070⟩,⟨(R u121 Z2119 121),Z5874,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6950,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4768 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1232 u120 120),(R (R (R Z5415 u56 56) u90 90) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6188,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3439,Z7498,Z3439,Z3439⟩⟩,⟨⟨Z561,(R Z5059 u84 84),Z561,Z561⟩,⟨(R u91 Z1585 91),(R Z5662 u127 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2613,Z6472,Z2613,Z2613⟩,⟨Z3677,(R (R Z7764 u28 28) u108 108),Z3677,Z3677⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5186 u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1899,(R Z5767 u127 127),Z1899,Z1899⟩,⟨(R Z2847 u56 56),(R Z6791 u80 80),(R Z2847 u56 56),(R Z2847 u56 56)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4524,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1105,(R Z5346 u90 90),Z1105,Z1105⟩,⟨(R u107 (R u99 Z2230 99) 107),Z5978,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨(R Z3233 u64 64),(R Z6999 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4822 u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5537,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2429,Z6260,Z2429,Z2429⟩,⟨Z3501,(R Z7553 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z618,(R (R Z5082 u84 84) u90 90),Z618,Z618⟩,⟨(R (R Z1658 u80 80) u94 94),Z5691,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2668,(R Z6536 u28 28),Z2668,Z2668⟩,Z3737⟩,⟨⟨Z877,(R (R Z5207 u90 90) u127 127),Z877,Z877⟩,⟨(R u98 Z1962 98),(R (R Z5786 u56 56) u120 120),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u57 Z2941 57),Z6816,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5258,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5837 u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6881,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4647 u127 127),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u7 Z1146 7),(R Z5375 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2308,Z6056,Z2308,Z2308⟩,⟨Z3353,(R Z7197 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z470,Z4861,Z470,Z470⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5583 u117 117) u127 127),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6352,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3550,Z7603,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z707 7),(R Z5136 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z5728 u117 117),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6669,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4263 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1027,Z5285,Z1027,Z1027⟩,⟨Z2071,(R (R Z5859 u117 117) u127 127),Z2071,Z2071⟩,⟨(R (R Z3120 u108 108) u123 123),Z6900,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4716 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1193,(R Z5401 u90 90),Z1193,Z1193⟩,⟨(R u62 Z2351 62),(R Z6132 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3412,(R Z7421 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u91 Z531 91),Z4887,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1557,(R (R Z5635 u56 56) u120 120),Z1557,Z1557⟩,⟨(R Z2584 u34 34),(R Z6412 u28 28),(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3613,(R Z7696 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z754 u80 80),(R Z5172 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u98 Z1857 98),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u62 Z2790 62),Z6725,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3830⟩⟩,⟨⟨⟨Z158,(R Z4420 u127 127),Z158,Z158⟩,⟨(R Z1075 u117 117),(R Z5302 u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2136,Z5918,Z2136,Z2136⟩,⟨(R u126 Z3200 126),Z6965,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4776,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),Z5514,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2401,Z6212,Z2401,Z2401⟩,⟨Z3446,Z7503,Z3446,Z3446⟩⟩,⟨⟨Z574,(R Z5065 u84 84),Z574,Z574⟩,⟨Z1606,(R (R Z5669 u56 56) u120 120),Z1606,Z1606⟩,⟨(R Z2634 u35 35),Z6486,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3694,(R Z7787 u108 108),Z3694,Z3694⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z5771 u56 56) u120 120),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6796 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4541 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R Z5353 u90 90),Z1114,Z1114⟩,⟨Z2254,Z5988,Z2254,Z2254⟩,⟨(R u126 Z3303 126),Z7024,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4832,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1372 91),Z5545,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u107 Z2438 107),Z6284,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3509,(R Z7563 u108 108),Z3509,Z3509⟩⟩,⟨⟨Z625,(R Z5104 u84 84),Z625,Z625⟩,⟨(R u98 Z1750 98),Z5696,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2675,(R Z6560 u28 28),Z2675,Z2675⟩,Z3750⟩,⟨⟨Z897,Z5227,Z897,Z897⟩,⟨(R u98 Z1969 98),Z5818,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u57 Z2945 57),Z6830,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4192 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z976,(R Z5264 u117 117),Z976,Z976⟩,⟨Z2041,Z5845,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6886 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4671 u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2318,Z6080,Z2318,Z2318⟩,⟨Z3372,(R Z7217 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z481,(R (R Z4865 u56 56) u120 120),Z481,Z481⟩,⟨Z1461,Z5600,Z1461,Z1461⟩,⟨Z2507,Z6360,Z2507,Z2507⟩,⟨Z3568,Z7630,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5144 u84 84) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1835,Z5732,Z1835,Z1835⟩,⟨Z2735,Z6688,Z2735,Z2735⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,(R (R Z5289 u56 56) u120 120),Z1044,Z1044⟩,⟨(R Z2079 u120 120),(R (R Z5865 u117 117) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6911,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4724 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1205 u56 56),(R Z5406 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u62 Z2362 62),Z6160,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3424,(R (R Z7479 u80 80) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z547,(R (R Z4895 u56 56) u120 120),Z547,Z547⟩,⟨(R Z1574 u27 27),(R (R Z5644 u56 56) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2590,(R Z6436 u108 108),Z2590,Z2590⟩,⟨Z3617,Z7732,Z3617,Z3617⟩⟩,⟨⟨Z777,(R (R Z5177 u84 84) u127 127),Z777,Z777⟩,⟨Z1876,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1876,Z1876⟩,⟨(R u126 Z2818 126),(R Z6744 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3854⟩⟩,⟨⟨⟨Z163,(R Z4453 u117 117),Z163,Z163⟩,⟨Z1080,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1080,Z1080⟩,⟨Z2159,Z5956,Z2159,Z2159⟩,⟨(R u126 Z3205 126),(R Z6978 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4781 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5522,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2411,Z6226,Z2411,Z2411⟩,⟨Z3471,Z7513,Z3471,Z3471⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z5069 u84 84) u117 117),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5683 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2646,Z6500,Z2646,Z2646⟩,⟨Z3710,Z7846,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z851 65),(R Z5196 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1927,(R (R Z5776 u56 56) u120 120),Z1927,Z1927⟩,⟨(R (R Z2876 u120 120) u127 127),Z6804,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4567,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u94 94),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2258,Z6012,Z2258,Z2258⟩,⟨Z3320,(R Z7049 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z421 65),Z4839,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1379 91),Z5559,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2459,(R Z6300 u80 80),Z2459,Z2459⟩,⟨Z3519,(R Z7578 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z631 78),(R Z5109 u84 84),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u98 Z1754 98),(R (R Z5705 u56 56) u120 120),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2682,Z6580,Z2682,Z2682⟩,Z3758⟩,⟨⟨(R Z913 u84 84),Z5239,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1986 7),(R Z5822 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2950 121),Z6838,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4036 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4221,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z983,Z5269,Z983,Z983⟩,⟨(R Z2053 u56 56),(R (R Z5849 u117 117) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3071,Z6890,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4684 u56 56) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),(R Z5391 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2334,Z6100,Z2334,Z2334⟩,⟨Z3378,(R Z7283 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z514 u27 27),(R Z4879 u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1471 u30 30),(R (R Z5614 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2530,Z6384,Z2530,Z2530⟩,⟨Z3591,(R Z7639 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z723 7),(R Z5151 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1844 u34 34),Z5736,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2743,(R Z6700 u108 108),Z2743,Z2743⟩,Z3806⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4371,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1050,Z5293,Z1050,Z1050⟩,⟨Z2083,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6929,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4762 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,(R (R Z5411 u90 90) u127 127),Z1222,Z1222⟩,⟨(R u126 Z2382 126),Z6172,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3430,Z7490,Z3430,Z3430⟩⟩,⟨⟨Z553,(R (R Z4901 u56 56) u120 120),Z553,Z553⟩,⟨(R u91 Z1580 91),(R (R Z5650 u56 56) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2599,Z6448,Z2599,Z2599⟩,⟨Z3653,(R (R Z7759 u28 28) u108 108),Z3653,Z3653⟩⟩,⟨⟨Z783,(R Z5181 u84 84),Z783,Z783⟩,⟨Z1893,Z5763,Z1893,Z1893⟩,⟨Z2837,(R Z6779 u80 80),Z2837,Z2837⟩,Z3861⟩⟩,⟨⟨⟨Z182,Z4488,Z182,Z182⟩,⟨(R Z1098 u30 30),(R (R (R Z5311 u56 56) u120 120) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u98 Z2167 98),(R Z5970 u80 80),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3229,(R Z6988 u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u71 Z364 71),(R Z4791 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5532,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2425,Z6244,Z2425,Z2425⟩,⟨Z3491,Z7521,Z3491,Z3491⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z5075 u84 84) u90 90),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5687,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u99 Z2655 99),Z6524,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3725⟩,⟨⟨Z859,(R Z5201 u90 90),Z859,Z859⟩,⟨(R Z1950 u34 34),(R Z5782 u127 127),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u57 Z2936 57),Z6809,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3883⟩⟩,⟨⟨⟨Z247,Z4584,Z247,Z247⟩,⟨Z1129,(R Z5365 u90 90),Z1129,Z1129⟩,⟨Z2262,Z6024,Z2262,Z2262⟩,⟨Z3326,(R Z7097 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),(R Z4845 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5566,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2475 u64 64),(R Z6316 u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3528,Z7587,Z3528,Z3528⟩⟩,⟨⟨(R u78 Z683 78),(R Z5113 u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u98 Z1758 98),Z5711,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2694,Z6594,Z2694,Z2694⟩,Z3763⟩,⟨⟨Z917,(R Z5246 u127 127),Z917,Z917⟩,⟨(R u7 Z1997 7),(R Z5827 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2959 121),(R Z6847 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4172 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z943 u27 27),(R (R Z5255 u56 56) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5834 u117 117) u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z6878 u108 108),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4639 u56 56) u120 120),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u7 Z1141 7),(R Z5371 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2299,Z6040,Z2299,Z2299⟩,⟨Z3341,(R Z7168 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R Z461 u14 14),(R Z4855 u117 117),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1427 91),(R (R Z5578 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2488,(R Z6342 u80 80),Z2488,Z2488⟩,⟨Z3546,(R Z7594 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5128 u84 84),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5725,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6664,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4248,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z995 u28 28),(R (R Z5274 u56 56) u120 120),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2061,(R Z5856 u127 127),Z2061,Z2061⟩,⟨Z3115,(R Z6897 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z315 7),(R Z4708 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1177,(R (R Z5396 u90 90) u127 127),Z1177,Z1177⟩,⟨Z2345,Z6120,Z2345,Z2345⟩,⟨Z3386,(R Z7398 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u91 Z522 91),Z4884,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1497 u94 94),Z5630,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2560,Z6406,Z2560,Z2560⟩,⟨Z3609,(R Z7692 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5168 u84 84) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1851 99),(R (R Z5744 u56 56) u120 120),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u62 Z2780 62),Z6717,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4411 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5299 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5890,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3195 126),(R Z6955 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4771,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u126 Z2391 126),Z6192,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3441,Z7499,Z3441,Z3441⟩⟩,⟨⟨Z564,(R Z5060 u84 84),Z564,Z564⟩,⟨(R u91 Z1590 91),Z5664,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2620,Z6476,Z2620,Z2620⟩,⟨Z3689,(R (R Z7765 u28 28) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1919 u97 97),Z5768,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z2848 u56 56),Z6793,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4527,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1106,(R (R Z5348 u90 90) u117 117),Z1106,Z1106⟩,⟨(R u107 (R u99 Z2233 99) 107),Z5980,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨(R Z3234 u64 64),Z7003,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4823 u56 56) u120 120),Z387,Z387⟩,⟨(R u91 Z1368 91),(R Z5538 u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2431,Z6272,Z2431,Z2431⟩,⟨Z3503,(R Z7557 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u1 Z1677 1),(R Z5692 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2669,(R Z6548 u28 28),Z2669,Z2669⟩,Z3738⟩,⟨⟨Z879,Z5222,Z879,Z879⟩,⟨(R u98 Z1963 98),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u57 Z2942 57),Z6817,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z971,Z5260,Z971,Z971⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5839 u117 117),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6883,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4648 u127 127),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u7 Z1148 7),(R Z5376 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2310,Z6060,Z2310,Z2310⟩,⟨Z3355,(R (R Z7198 u80 80) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z473 78),Z4862,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1447,(R (R Z5584 u56 56) u120 120),Z1447,Z1447⟩,⟨(R Z2504 u80 80),Z6356,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3563,(R Z7623 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z710 7),(R Z5140 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R (R Z5729 u56 56) u120 120),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2722,Z6672,Z2722,Z2722⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4264 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,Z5286,Z1032,Z1032⟩,⟨Z2074,(R (R Z5860 u56 56) u120 120),Z2074,Z2074⟩,⟨(R (R Z3121 u108 108) u123 123),Z6903,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4719 u117 117) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1196,(R (R Z5402 u90 90) u127 127),Z1196,Z1196⟩,⟨(R u62 Z2354 62),Z6136,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3413,(R (R Z7434 u28 28) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z4890 u117 117),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1562,(R Z5639 u117 117),Z1562,Z1562⟩,⟨(R Z2585 u34 34),Z6416,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3614,Z7703,Z3614,Z3614⟩⟩,⟨⟨Z764,(R Z5173 u84 84),Z764,Z764⟩,⟨(R u98 Z1860 98),(R Z5748 u117 117),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u62 Z2792 62),Z6731,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3833⟩⟩,⟨⟨⟨Z160,Z4421,Z160,Z160⟩,⟨Z1076,(R (R Z5304 u56 56) u120 120),Z1076,Z1076⟩,⟨Z2140,Z5930,Z2140,Z2140⟩,⟨(R u126 Z3201 126),(R Z6972 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4778,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),(R Z5517 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2403,Z6216,Z2403,Z2403⟩,⟨Z3447,(R Z7508 u108 108),Z3447,Z3447⟩⟩,⟨⟨Z575,(R Z5066 u84 84),Z575,Z575⟩,⟨Z1614,Z5670,Z1614,Z1614⟩,⟨Z2635,Z6488,Z2635,Z2635⟩,⟨Z3696,(R Z7792 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5772,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6801,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4543 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R Z5355 u90 90),Z1118,Z1118⟩,⟨Z2255,(R Z5992 u28 28),Z2255,Z2255⟩,⟨(R u126 Z3306 126),Z7026,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4834 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1373 91),(R Z5547 u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u107 Z2440 107),Z6288,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3512,Z7564,Z3512,Z3512⟩⟩,⟨⟨(R u78 Z626 78),(R Z5105 u84 84),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u98 Z1751 98),(R (R Z5699 u56 56) u120 120),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2676,(R Z6562 u28 28),Z2676,Z2676⟩,Z3754⟩,⟨⟨Z909,Z5229,Z909,Z909⟩,⟨Z1974,(R Z5819 u117 117),Z1974,Z1974⟩,⟨(R u57 Z2946 57),Z6834,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4199,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z977,(R (R Z5265 u56 56) u120 120),Z977,Z977⟩,⟨Z2043,(R Z5846 u127 127),Z2043,Z2043⟩,⟨(R u57 Z3019 57),Z6887,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4680 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R Z5380 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2319,Z6084,Z2319,Z2319⟩,⟨Z3373,Z7227,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z484 78),Z4866,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1464,Z5601,Z1464,Z1464⟩,⟨(R u57 Z2509 57),(R Z6364 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,Z7632,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1836,Z5733,Z1836,Z1836⟩,⟨Z2738,(R Z6692 u108 108),Z2738,Z2738⟩,Z3801⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4308 u90 90),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1046,Z5290,Z1046,Z1046⟩,⟨(R Z2080 u120 120),(R (R Z5866 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6920,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1206 u56 56),(R (R Z5407 u90 90) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 Z2365 62),Z6162,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3425,(R Z7481 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z548,(R (R (R Z4898 u56 56) u117 117) u120 120),Z548,Z548⟩,⟨Z1577,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1577,Z1577⟩,⟨(R u98 Z2592 98),Z6440,(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3618,(R (R Z7737 u28 28) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R Z779 u14 14),(R Z5178 u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1879,(R Z5752 u127 127),Z1879,Z1879⟩,⟨(R (R Z2821 u117 117) u120 120),Z6746,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3858⟩⟩,⟨⟨⟨Z164,(R (R Z4459 u56 56) u120 120),Z164,Z164⟩,⟨Z1082,(R Z5308 u117 117),Z1082,Z1082⟩,⟨(R Z2160 u34 34),Z5960,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u126 Z3207 126),Z6979,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4783 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),Z5524,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2415,Z6232,Z2415,Z2415⟩,⟨Z3472,Z7517,Z3472,Z3472⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1637,(R (R Z5684 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u99 Z2649 99),Z6512,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3712,(R Z7849 u108 108),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z853 65),(R Z5197 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,(R Z5778 u127 127),Z1928,Z1928⟩,⟨(R (R Z2877 u117 117) u127 127),Z6805,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4576 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5361 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2259,(R Z6016 u108 108),Z2259,Z2259⟩,⟨Z3322,(R Z7077 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),Z4841,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1381 91),(R Z5562 u117 117),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2461,(R Z6304 u80 80),Z2461,Z2461⟩,⟨Z3521,Z7579,Z3521,Z3521⟩⟩,⟨⟨(R u78 Z632 78),(R Z5110 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u98 Z1755 98),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2686,Z6584,Z2686,Z2686⟩,Z3759⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5241,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z5823,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),(R Z6843 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4039 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4224,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z986,Z5270,Z986,Z986⟩,⟨(R Z2054 u56 56),(R (R Z5850 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3092 u64 64),(R Z6891 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4692 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),(R Z5392 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2336,Z6104,Z2336,Z2336⟩,⟨Z3380,(R Z7288 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4880 u56 56) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1472 u30 30),Z5625,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2535 121),Z6392,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,Z7641,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 (R u98 Z1845 98) 99),(R Z5737 u127 127),(R u99 (R u98 Z1845 98) 99),(R u99 (R u98 Z1845 98) 99)⟩,⟨Z2744,Z6708,Z2744,Z2744⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4380,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,(R Z5294 u117 117),Z1051,Z1051⟩,⟨(R u57 Z2089 57),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3181 62),Z6931,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4764 u84 84) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6176 u80 80),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3433,(R Z7491 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z555,(R (R (R Z4902 u56 56) u120 120) u127 127),Z555,Z555⟩,⟨Z1581,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1581,Z1581⟩,⟨(R u98 Z2602 98),Z6452,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3663,(R Z7760 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z811,(R (R Z5182 u84 84) u127 127),Z811,Z811⟩,⟨Z1894,(R Z5764 u117 117),Z1894,Z1894⟩,⟨Z2839,(R Z6780 u80 80),Z2839,Z2839⟩,Z3862⟩⟩,⟨⟨⟨Z185,(R (R Z4501 u56 56) u120 120),Z185,Z185⟩,⟨(R Z1101 u30 30),(R Z5312 u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u98 Z2171 98),(R Z5972 u80 80),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3230,Z6990,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z366 71),(R Z4793 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5534,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2426 u43 43),Z6248,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3495,(R Z7526 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5078 u84 84) u90 90),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1654 u94 94),Z5688,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u99 Z2658 99),Z6526,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3732⟩,⟨⟨Z864,(R (R Z5204 u90 90) u117 117),Z864,Z864⟩,⟨(R u98 Z1951 98),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z2938 57),Z6813,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3885⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4587 u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1132 7),(R Z5366 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2264 u43 43),Z6028,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3328,(R Z7114 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z436,(R (R Z4846 u56 56) u120 120),Z436,Z436⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5568 u117 117),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2477 u64 64),(R Z6328 u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3530,(R Z7588 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z5114 u84 84) u127 127),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z5713 u117 117),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2695,Z6596,Z2695,Z2695⟩,Z3764⟩,⟨⟨Z924,Z5247,Z924,Z924⟩,⟨(R u71 Z2007 71),(R (R Z5829 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2960 121),(R Z6852 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40897 ok40897)
