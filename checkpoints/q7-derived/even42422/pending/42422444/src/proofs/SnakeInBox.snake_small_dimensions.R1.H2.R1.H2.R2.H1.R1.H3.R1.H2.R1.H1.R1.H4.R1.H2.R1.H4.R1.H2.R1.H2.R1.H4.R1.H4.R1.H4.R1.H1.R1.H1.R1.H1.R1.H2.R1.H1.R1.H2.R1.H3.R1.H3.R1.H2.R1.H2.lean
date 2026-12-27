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
private def s21566 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 837764095804915756) (lf 90117) (lf 90117)) (node (lf 102816082649251) (lf 909804095509102604) (lf 102816082649251) (lf 102816082649251)) (lf 12691792317210304249880) (lf 3211569)) (node (node (lf 253969) (lf 125351439925300) (lf 253969) (lf 253969)) (node (lf 3959857203) (lf 101166210547750) (lf 3959857203) (lf 3959857203)) (lf 140752589668560) (lf 3359091)) (node (node (lf 10256524826167014998022) (lf 8412697194487219961932) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 141300197695665) (lf 15906676941) (lf 954875276826345483)) (node (node (lf 999903581552459926) (lf 792723702625468452) (lf 999903581552459926) (lf 999903581552459926)) (lf 6375989323) (lf 17181687998) (lf 9150485864056349065240))) (node (node (node (lf 2483101701) (lf 116559775957036) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 828753600833699860) (lf 97318390292621) (lf 97318390292621)) (lf 990912328639266970) (lf 3350935)) (node (node (lf 1695883) (lf 116560715481146) (lf 1695883) (lf 1695883)) (node (lf 12819259559) (lf 1044936280431722544) (lf 12819259559) (lf 12819259559)) (lf 15638241507) (lf 3539325)) (node (node (lf 18143619751945) (lf 119860995244116) (lf 18143619751945) (lf 18143619751945)) (lf 125358554317000) (lf 974899) (lf 1026940568519524363)) (node (node (lf 15235080355) (lf 666607513789169672) (lf 15235080355) (lf 15235080355)) (lf 12396576851988690042896) (lf 3227913) (lf 125354526933016))) (node (node (node (lf 1122313) (lf 981886979388424244) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 6494019610548032061466) (lf 7449485359) (lf 7449485359)) (lf 14832804045) (lf 3539285)) (node (node (lf 9731940489) (lf 116561118134336) (lf 9731940489) (lf 9731940489)) (lf 11585104749883086422042) (lf 15504007335) (lf 9329000488)) (node (node (lf 85232590957989897410068490) (lf 1026940568922259546) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1908937) (lf 958517) (lf 868363)) (node (node (lf 1026915284114751620) (lf 828753600028393480) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6107603027) (lf 3211543) (lf 102261695397928))) (node (node (node (lf 352267) (lf 13690830900) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 8560054952304818077732) (lf 16040583343) (lf 16040583343)) (lf 1827023) (lf 3391845)) (node (node (lf 12013756563) (lf 8412724213885960978504) (lf 12013756563) (lf 12013756563)) (lf 12953575599) (lf 136355080093924) (lf 918836583665713163)) (node (node (lf 2214846491) (lf 136354743648356) (lf 2214846491) (lf 2214846491)) (lf 119860593516682) (lf 1007707) (lf 94568200896536)) (node (node (lf 57727649128487) (lf 666609712812425228) (lf 57727649128487) (lf 57727649128487)) (lf 1098999269653364884) (lf 3227941) (lf 1035951066443415592)))) (node (node (node (node (lf 286731) (lf 8265042159511796252716) (lf 286731) (lf 286731)) (node (lf 837764100167843978) (lf 7453250294686092181516) (lf 837764100167843978) (lf 837764100167843978)) (lf 104576584825608357357961290) (lf 3391797)) (node (node (lf 385035) (lf 868404) (lf 385035) (lf 385035)) (node (lf 12550824099) (lf 936839987864404006) (lf 12550824099) (lf 12550824099)) (lf 7181475939) (lf 3449251)) (node (node (lf 1252017190627065862) (lf 8412724216084984234060) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 140750441922736) (lf 1957999) (lf 1008918476045942860)) (node (node (lf 10625756967207516225552) (lf 1103509463195516966) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1712335) (lf 2105537) (lf 8412670144302153367576))) (node (node (node (lf 10000343173) (lf 9150566939844758159404) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 7453178242589612261398) (lf 97318390243469) (lf 97318390243469)) (lf 6241869909) (lf 3547567)) (node (node (lf 927837191354318986) (lf 119859250413626) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 101167016493206) (lf 909831590682116158) (lf 101167016493206) (lf 101167016493206)) (lf 15638241445) (lf 918817891967762443)) (node (node (lf 10330573015638421454868) (lf 9150593983432754987092) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 125358554316932) (lf 811091) (lf 14630871130)) (node (node (lf 1351717) (lf 828744803935240200) (lf 1351717) (lf 1351717)) (lf 123709085573321) (lf 3195149) (lf 136349643374616))) (node (node (node (lf 79791760605864921497911300) (lf 981890277923356724) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243495) (lf 7453277323980437848090) (lf 4228243495) (lf 4228243495)) (lf 12913153249393756454942) (lf 3391835)) (node (node (lf 14026940553) (lf 123158187999296) (lf 14026940553) (lf 14026940553)) (lf 104466155454618) (lf 66527500755045) (lf 1026915282369413164)) (node (node (lf 14698111123) (lf 1117012562409242714) (lf 14698111123) (lf 14698111123)) (lf 15638012041) (lf 8121147495) (lf 16644137080)) (node (node (lf 10846892702916925472774) (lf 828755799051681800) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1794259) (lf 3326231) (lf 12885426216))) (node (node (node (lf 1400971) (lf 1035944469373550644) (lf 1400971) (lf 1400971)) (node (lf 35737416605737) (lf 8781442902787499622436) (lf 35737416605737) (lf 35737416605737)) (lf 53332690018337) (lf 3539301)) (node (node (lf 46732801155093) (lf 9150593976835685220424) (lf 46732801155093) (lf 46732801155093)) (lf 1564859) (lf 61030076604459) (lf 1026922976333217803)) (node (node (lf 2080595991) (lf 134705744666728) (lf 2080595991) (lf 2080595991)) (lf 12249124504285802504204) (lf 1711434936395595868) (lf 1026904284635496472)) (node (node (lf 57727112224777) (lf 6493920523659648335884) (lf 57727112224777) (lf 57727112224777)) (lf 1826967) (lf 3227943) (lf 1117018059967332392)))) (node (node (node (node (lf 1335429) (lf 8043699245025388494892) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 1044936278015803404) (lf 26941055131661) (lf 26941055131661)) (lf 104576584825607806998102042) (lf 3359035)) (node (node (lf 647215) (lf 8265042167208377647162) (lf 647215) (lf 647215)) (node (lf 11363716796102272647188) (lf 101166478983210) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 15504007331) (lf 3187075)) (node (node (lf 1302679) (lf 125358016593996) (lf 1302679) (lf 1302679)) (lf 13758963845) (lf 16040911055) (lf 1117004867103031372)) (node (node (lf 2885984291) (lf 134705745166440) (lf 2885984291) (lf 2885984291)) (lf 14966972619) (lf 3187075) (lf 8265123213309972791320))) (node (node (node (lf 11074117765) (lf 123156845821996) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693907620) (lf 7453250300183650320406) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 6241820749) (lf 3211601)) (node (node (lf 3288473613) (lf 1026922976736215098) (lf 3288473613) (lf 3288473613)) (node (lf 16711688377) (lf 114361558040656) (lf 16711688377) (lf 16711688377)) (lf 61029942616103) (lf 83569997447179)) (node (node (lf 101715094462601) (lf 126458065109076) (lf 101715094462601) (lf 101715094462601)) (lf 1892559) (lf 2007219) (lf 1035951068926492768)) (node (node (lf 55528894341157) (lf 74772696530952) (lf 55528894341157) (lf 55528894341157)) (lf 123709085524113) (lf 3326221) (lf 11543085096))) (node (node (node (lf 83572548509828) (lf 1008916274136809524) (lf 83572548509828) (lf 83572548509828)) (node (lf 11879702695) (lf 101166478606368) (lf 11879702695) (lf 11879702695)) (lf 15101321435) (lf 3162463)) (node (node (lf 1543675923) (lf 7822338331533634011208) (lf 1543675923) (lf 1543675923)) (lf 11732417495893935505438) (lf 66527500738633) (lf 116553870114827)) (node (node (lf 14832328853) (lf 125359358771296) (lf 14832328853) (lf 14832328853)) (lf 1663051) (lf 1693419988264583272) (lf 1026904284635398168)) (node (node (lf 11745419427) (lf 8781442887394336833544) (lf 11745419427) (lf 11745419427)) (lf 48933972369429) (lf 3244315) (lf 1117002666804314152))) (node (node (node (lf 9887797105876965343236) (lf 1008926169741606964) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 106114751783085) (lf 828755801064947750) (lf 106114751783085) (lf 106114751783085)) (lf 12986944728738600517664) (lf 3457387)) (node (node (lf 117108257235091) (lf 13422641224) (lf 117108257235091) (lf 117108257235091)) (lf 1564831) (lf 109412288167125515646877738) (lf 1116994971498381370)) (node (node (lf 6375596055) (lf 1103478674856214536) (lf 6375596055) (lf 6375596055)) (lf 14027432077) (lf 2007277) (lf 837753100688637976)) (node (node (lf 1400875) (lf 7674512144379207122956) (lf 1400875) (lf 1400875)) (lf 53332287332377) (lf 3424553) (lf 864785690750517292)))) (node (node (node (node (lf 89070240874628) (lf 8265096202707324796972) (lf 89070240874628) (lf 89070240874628)) (node (lf 59926403915789) (lf 828744804740546580) (lf 59926403915789) (lf 59926403915789)) (lf 120410684874907) (lf 3162431)) (node (node (lf 1433745) (lf 112162668904506) (lf 1433745) (lf 1433745)) (node (lf 12416606359) (lf 999892582073565226) (lf 12416606359) (lf 12416606359)) (lf 107598678076773038304280612) (lf 3416479)) (node (node (lf 48929945346069) (lf 136353133035596) (lf 48929945346069) (lf 48929945346069)) (lf 15369674957) (lf 958547) (lf 14227767307)) (node (node (lf 12013838499) (lf 134705744511064) (lf 12013838499) (lf 12013838499)) (lf 16040845519) (lf 3449251) (lf 1008889886529028120))) (node (node (node (lf 1351813) (lf 11543593004) (lf 1351813) (lf 1351813)) (node (lf 1433647) (lf 7453223280784909303834) (lf 1433647) (lf 1433647)) (lf 1810651) (lf 3391829)) (node (node (lf 5435957257) (lf 136351925076026) (lf 5435957257) (lf 5435957257)) (node (lf 34638576050203) (lf 1071984267011932264) (lf 34638576050203) (lf 34638576050203)) (lf 131407277777063) (lf 123151745089543)) (node (node (lf 101165338640520) (lf 8412724223781565628506) (lf 101165338640520) (lf 101165338640520)) (lf 48933703852041) (lf 134155586912434) (lf 15301959780)) (node (node (lf 94569074278532) (lf 738665111585325064) (lf 94569074278532) (lf 94569074278532)) (lf 1008921229322190992) (lf 3293455) (lf 426024))) (node (node (node (lf 109961364504713) (lf 954875276826345524) (lf 109961364504713) (lf 109961364504713)) (node (lf 12819226795) (lf 828753601907441700) (lf 12819226795) (lf 12819226795)) (lf 14967070927) (lf 3408225)) (node (node (lf 12013707411) (lf 8412670170690432434248) (lf 12013707411) (lf 12013707411)) (lf 12953575611) (lf 136904835916005) (lf 126453166161972)) (node (node (lf 14765211788) (lf 1117015860944126048) (lf 14765211788) (lf 14765211788)) (lf 120410416455883) (lf 140754200461544) (lf 7822194189957278826520)) (node (node (lf 26940786663461) (lf 1044909887320686600) (lf 26940786663461) (lf 26940786663461)) (lf 12544308436063486623764) (lf 3244321) (lf 14227767336))) (node (node (node (lf 11610988677) (lf 1035951066443415604) (lf 11610988677) (lf 11610988677)) (node (lf 97318457409680) (lf 8560081975002093977638) (lf 97318457409680) (lf 97318457409680)) (lf 1153045214564942032) (lf 3285391)) (node (node (lf 117108257235077) (lf 954875278302806092) (lf 117108257235077) (lf 117108257235077)) (lf 175926223028256) (lf 7315742765) (lf 12885426187)) (node (node (lf 14966579355) (lf 1103509461987557396) (lf 14966579355) (lf 14966579355)) (lf 1695823) (lf 17248805055) (lf 7822320290746845429784)) (node (node (lf 90068884532267570048622602) (lf 8781316788803793485836) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 66526963769417) (lf 3309867) (lf 94565113954348))))) (node (node (node (node (node (lf 155653) (lf 8412580083304722071596) (lf 155653) (lf 155653)) (node (lf 6862972516324592599178) (lf 8560027917512914272268) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 12691900407449987383320) (lf 3244337)) (node (node (lf 385041) (lf 15301640244) (lf 385041) (lf 385041)) (node (lf 1532083) (lf 999900283486847014) (lf 1532083) (lf 1532083)) (lf 140752589652176) (lf 3252619)) (node (node (lf 10256524826167014998022) (lf 981896876067078220) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 106115624272048) (lf 15906676909) (lf 981896874993221643)) (node (node (lf 53330676293657) (lf 1103509463061299236) (lf 53330676293657) (lf 53330676293657)) (lf 7449731147) (lf 15973728446) (lf 112160387203096))) (node (node (node (lf 1409392645) (lf 9150539918246993887276) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577771) (lf 828755799856988180) (lf 130304007577771) (lf 130304007577771)) (lf 999919527894007962) (lf 3408193)) (node (node (lf 1433759) (lf 9150539925943575281722) (lf 1433759) (lf 1433759)) (node (lf 12819259543) (lf 936845485422542896) (lf 12819259543) (lf 12819259543)) (lf 128108474425509) (lf 3383707)) (node (node (lf 48930482233365) (lf 9150566961834990714964) (lf 48930482233365) (lf 48930482233365)) (lf 116561924391044) (lf 1007715) (lf 1035947770391609434)) (node (node (lf 12013887651) (lf 828743704423596040) (lf 12013887651) (lf 12013887651)) (lf 12396644407632502292496) (lf 3260681) (lf 126454038577176))) (node (node (node (lf 40134926082057) (lf 1008908577555300404) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154468903) (lf 828755800259641370) (lf 3154468903) (lf 3154468903)) (lf 1810645) (lf 3178841)) (node (node (lf 11879456909) (lf 981890278997311552) (lf 11879456909) (lf 11879456909)) (lf 105015911276715) (lf 16040911015) (lf 327687)) (node (node (lf 12550660251) (lf 125358956118106) (lf 12550660251) (lf 12550660251)) (lf 1646729) (lf 2040053) (lf 1138794)) (node (node (lf 125355869642884) (lf 747672310840082440) (lf 125355869642884) (lf 125355869642884)) (lf 1745107) (lf 3227927) (lf 12482723880))) (node (node (node (lf 614411) (lf 981901273039798324) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 828759099465662500) (lf 1450033) (lf 1450033)) (lf 1826975) (lf 3424613)) (node (node (lf 14161240211) (lf 8486511190180933402696) (lf 14161240211) (lf 14161240211)) (lf 12953575583) (lf 128108541542600) (lf 954865381221548043)) (node (node (lf 2214846487) (lf 15435907174) (lf 2214846487) (lf 2214846487)) (lf 1679437) (lf 1007675) (lf 9150359763266782461976)) (node (node (lf 57727112241161) (lf 6051198665889813790732) (lf 57727112241161) (lf 57727112241161)) (lf 1827027) (lf 3309861) (lf 15033172008)))) (node (node (node (node (lf 286739) (lf 109962706092076) (lf 286739) (lf 286739)) (node (lf 837765199679471754) (lf 8560054939110678544396) (lf 837765199679471754) (lf 837765199679471754)) (lf 104576584825608357357961242) (lf 3424565)) (node (node (lf 647179) (lf 16643981364) (lf 647179) (lf 647179)) (node (lf 12550824083) (lf 1044926379995103270) (lf 12550824083) (lf 12550824083)) (lf 7181492323) (lf 3473785)) (node (node (lf 10268893331) (lf 1008918473831350348) (lf 10268893331) (lf 10268893331)) (lf 140750441873584) (lf 1648378493627318318) (lf 1035940073810214988)) (node (node (lf 87046201075363972919787536) (lf 1103492970789290026) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 14966989007) (lf 17249018081) (lf 954846691000483864))) (node (node (node (lf 11074084997) (lf 8412724198492798189612) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 101165136347158) (lf 130304007577741) (lf 130304007577741)) (lf 6241869901) (lf 3195211)) (node (node (lf 1187857) (lf 9150566947541339553850) (lf 1187857) (lf 1187857)) (node (lf 104465954029718) (lf 104465953390654) (lf 104465954029718) (lf 104465954029718)) (lf 15906676901) (lf 981868287690473483)) (node (node (lf 10330573015638421454856) (lf 1026937270387376212) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1695945) (lf 811059) (lf 1117012563684425818)) (node (node (lf 29140078370853) (lf 675614716802023432) (lf 29140078370853) (lf 29140078370853)) (lf 123709085556937) (lf 3244301) (lf 864785690750451752))) (node (node (node (lf 79791760605869320014209030) (lf 1026926274868150324) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7449468967) (lf 101165405241370) (lf 7449468967) (lf 7449468967)) (lf 1576312652513787934) (lf 3473755)) (node (node (lf 14027202705) (lf 125357211287616) (lf 14027202705) (lf 14027202705)) (lf 104466155389082) (lf 57731273498665) (lf 11543085067)) (node (node (lf 14698373275) (lf 136354072559706) (lf 14698373275) (lf 14698373275)) (lf 15638077641) (lf 2039929) (lf 774702701744554008)) (node (node (lf 88859811084653856798556166) (lf 828759097586614280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1728659) (lf 3490073) (lf 954873077803057192))) (node (node (node (lf 1663115) (lf 116555346772020) (lf 1663115) (lf 1663115)) (node (lf 35737416605713) (lf 101166076330020) (lf 35737416605713) (lf 35737416605713)) (lf 53332689952801) (lf 3359083)) (node (node (lf 10182836929063844724740) (lf 125357748158536) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12819325103) (lf 109412288176133265261609034) (lf 1035930178205564986)) (node (node (lf 4228112411) (lf 134699301470216) (lf 4228112411) (lf 4228112411)) (lf 14027432139) (lf 2105589) (lf 10200973336)) (node (node (lf 57727649128457) (lf 828743704692031500) (lf 57727649128457) (lf 57727649128457)) (lf 14899888278) (lf 3260711) (lf 15435874344)))) (node (node (node (node (lf 1204363) (lf 8265060173910305767468) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 909804096448970764) (lf 24741897609229) (lf 24741897609229)) (lf 121510733373595) (lf 3391803)) (node (node (lf 81605370723245044590002182) (lf 109963645616186) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461588500) (lf 1044936280029069354) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 126459139874978) (lf 3219847)) (node (node (lf 1253401) (lf 126457528238156) (lf 1253401) (lf 1253401)) (lf 15369674953) (lf 16040911023) (lf 1026937269984591879)) (node (node (lf 2886000675) (lf 1103509464806129726) (lf 2886000675) (lf 2886000675)) (lf 16040714443) (lf 3252619) (lf 981868288764755992))) (node (node (node (lf 1155205) (lf 9150593961442522431532) (lf 1155205) (lf 1155205)) (node (lf 1062946280693907596) (lf 1044936278686892054) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 15101305051) (lf 3244369)) (node (node (lf 5435957261) (lf 125356808634426) (lf 5435957261) (lf 5435957261)) (node (lf 16711622809) (lf 1044949475108126800) (lf 16711622809) (lf 16711622809)) (lf 131407277777123) (lf 83572212711448)) (node (node (lf 101715094446217) (lf 14227947604) (lf 101715094446217) (lf 101715094446217)) (lf 15436726472) (lf 1859795) (lf 15033171979)) (node (node (lf 88255274378863047984037892) (lf 6125057697579801018376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1008921229322191048) (lf 3162383) (lf 1116987273641295912))) (node (node (node (lf 900803498022609028) (lf 1035937872303685684) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12819243183) (lf 909820588183601184) (lf 12819243183) (lf 12819243183)) (lf 1843423) (lf 3277151)) (node (node (lf 1812111379) (lf 8265060189303468556360) (lf 1812111379) (lf 1812111379)) (lf 1432179870104141854) (lf 66527500738601) (lf 119852807651339)) (node (node (lf 14832328845) (lf 9150612004428334268512) (lf 14832328845) (lf 14832328845)) (lf 58829979623499) (lf 1693419988264583256) (lf 83569997578264)) (node (node (lf 15503515811) (lf 101164197281800) (lf 15503515811) (lf 15503515811)) (lf 51133264076821) (lf 3277083) (lf 981896874993221672))) (node (node (node (lf 81000834017446539126980612) (lf 119853881704500) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 7453250308979743342630) (lf 106114751766673) (lf 106114751766673)) (lf 12986944727638820388896) (lf 3162479)) (node (node (lf 14295408787) (lf 136352864600136) (lf 14295408787) (lf 14295408787)) (lf 1581121) (lf 1941613) (lf 900825483422728199)) (node (node (lf 6375858207) (lf 1103509461182251016) (lf 6375858207) (lf 6375858207)) (lf 14832738445) (lf 2007261) (lf 102264782405656)) (node (node (lf 58827831877675) (lf 666609716570521612) (lf 58827831877675) (lf 58827831877675)) (lf 66526426865737) (lf 3457321) (lf 918828887084269612)))) (node (node (node (node (lf 1089541) (lf 8412670155297269645356) (lf 1089541) (lf 1089541)) (node (lf 11068532859376786292772) (lf 675621313871790100) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 999920078253867210) (lf 3244351)) (node (node (lf 1695889) (lf 9150503897146556252218) (lf 1695889) (lf 1695889)) (node (lf 12819308711) (lf 1044928579018358826) (lf 12819308711) (lf 12819308711)) (lf 13134604255219359170596) (lf 3441021)) (node (node (lf 18143619768329) (lf 8265123246295321624660) (lf 18143619768329) (lf 18143619768329)) (lf 14295867525) (lf 1007735) (lf 1117009265149542484)) (node (node (lf 15235063971) (lf 1103512766159634536) (lf 15235063971) (lf 15235063971)) (lf 1712209) (lf 3514795) (lf 123155503644696))) (node (node (node (lf 73735) (lf 1116987273641803820) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 6272640667264605274138) (lf 3288719403) (lf 3288719403)) (lf 15101305045) (lf 3424597)) (node (node (lf 3288604689) (lf 109964048269376) (lf 3288604689) (lf 3288604689)) (node (lf 32439015923739) (lf 1044949469739286608) (lf 32439015923739) (lf 32439015923739)) (lf 15638257831) (lf 125351036780555)) (node (node (lf 1269787) (lf 1008926170412744794) (lf 1269787) (lf 1269787)) (lf 57729796874249) (lf 991349) (lf 126453166194790)) (node (node (lf 125355869642914) (lf 8560027915313891016712) (lf 125355869642914) (lf 125355869642914)) (lf 1008921229322158224) (lf 3326223) (lf 136347495333928))) (node (node (node (lf 1138699) (lf 981896874993221684) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 747687704002871332) (lf 16040452267) (lf 16040452267)) (lf 1827035) (lf 3490145)) (node (node (lf 14161191059) (lf 116561655005256) (lf 14161191059) (lf 14161191059)) (lf 12953575599) (lf 128108608659657) (lf 425995)) (node (node (lf 120956615032972) (lf 136354475212896) (lf 120956615032972) (lf 120956615032972)) (lf 981897982156300426) (lf 140754200461496) (lf 8043555118842196099096)) (node (node (lf 22542605918217) (lf 8781695088973470040072) (lf 22542605918217) (lf 22542605918217)) (lf 12544308438262509879316) (lf 3277089) (lf 1008926169741606952))) (node (node (node (lf 13758472325) (lf 123152416636980) (lf 13758472325) (lf 13758472325)) (node (lf 864788446912544912) (lf 855785095410728998) (lf 864788446912544912) (lf 864788446912544912)) (lf 123709958095056) (lf 3309935)) (node (node (lf 14295408773) (lf 116561923440716) (lf 14295408773) (lf 14295408773)) (lf 175926222913568) (lf 7315693645) (lf 1008916274136809479)) (node (node (lf 12819095703) (lf 1103509462121775126) (lf 12819095703) (lf 12819095703)) (lf 5436465227) (lf 16040845503) (lf 8265042148516679974936)) (node (node (lf 90068884532267569981440010) (lf 6272586616372495335436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 53332287234073) (lf 3391789) (lf 11543150636))))) (node (node (node (node (node (lf 286725) (lf 9150449846254446313516) (lf 286725) (lf 286725)) (node (lf 783720904639398026) (lf 828753600296828940) (lf 783720904639398026) (lf 783720904639398026)) (lf 1794139) (lf 3309873)) (node (node (lf 647185) (lf 1117018059967332404) (lf 647185) (lf 647185)) (node (lf 1466531) (lf 1044936279760633894) (lf 1466531) (lf 1466531)) (lf 1859683) (lf 3408249)) (node (node (lf 1252013892092182534) (lf 119860458373196) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 1153027620231119024) (lf 15906480301) (lf 981896878281670732)) (node (node (lf 10625612834976808763408) (lf 1103478676869480486) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 7449862223) (lf 2105593) (lf 9150503878454858579992))) (node (node (node (lf 2483134469) (lf 8265123224305089069100) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 1044916484390453268) (lf 95119232770189) (lf 95119232770189)) (lf 1810525) (lf 3440961)) (node (node (lf 1695903) (lf 8265123232001670463546) (lf 1695903) (lf 1695903)) (node (lf 104465954128038) (lf 1044931877553242160) (lf 104465954128038) (lf 104465954128038)) (lf 15906676963) (lf 864774695634010119)) (node (node (lf 48929945329673) (lf 8412724220483030745172) (lf 48929945329673) (lf 48929945329673)) (lf 125358017413252) (lf 1007699) (lf 119856096428122)) (node (node (lf 15235113123) (lf 666607517547266056) (lf 15235113123) (lf 15235113123)) (lf 12396644407632502259728) (lf 3293449) (lf 10201415704))) (node (node (node (lf 79790579942186610048679940) (lf 102261695397940) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228243499) (lf 7453250302382673575962) (lf 4228243499) (lf 4228243499)) (lf 1810637) (lf 3342681)) (node (node (lf 14026940557) (lf 119859653066816) (lf 14026940557) (lf 14026940557)) (lf 105015911211163) (lf 1071984270166999206) (lf 327691)) (node (node (lf 14698143899) (lf 126458467762266) (lf 14698143899) (lf 14698143899)) (lf 15638077641) (lf 2007269) (lf 136348770959466)) (node (node (lf 1368103) (lf 8560036922513145774088) (lf 1368103) (lf 1368103)) (lf 14698586323) (lf 3277079) (lf 1116994970222805032))) (node (node (node (lf 1155211) (lf 1008922871206674484) (lf 1155211) (lf 1155211)) (node (lf 35737416622125) (lf 792723700276658212) (lf 35737416622125) (lf 35737416622125)) (lf 1843297) (lf 3457381)) (node (node (lf 7748434236364146507923) (lf 1008916274808094792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819325103) (lf 136355080093896) (lf 981886979388424203)) (node (node (lf 4228128799) (lf 136354877866086) (lf 4228128799) (lf 4228128799)) (lf 44535388921869) (lf 1007725) (lf 954846689523826712)) (node (node (lf 26940786647049) (lf 6124985642184786214924) (lf 26940786647049) (lf 26940786647049)) (lf 14967005335) (lf 3162407) (lf 1117015860944044072)))) (node (node (node (node (lf 1138821) (lf 9150485875051465343020) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 8560081960708442816524) (lf 1417261) (lf 1417261)) (lf 104576584825608357357895706) (lf 3473717)) (node (node (lf 385055) (lf 9150449853951027707962) (lf 385055) (lf 385055)) (node (lf 1387172460461703204) (lf 8781695105466144456742) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 15504023779) (lf 3506553)) (node (node (lf 1253527) (lf 123158993305676) (lf 1253527) (lf 1253527)) (lf 14295867593) (lf 13503516619794991923246) (lf 13690830859)) (node (node (lf 1335331) (lf 1103509463463952426) (lf 1335331) (lf 1335331)) (lf 16040730831) (lf 17249018049) (lf 116558433779736))) (node (node (node (lf 1122437) (lf 8486511174787770613804) (lf 1122437) (lf 1122437)) (node (lf 130303739076749) (lf 82469277925398) (lf 130303739076749) (lf 130303739076749)) (lf 6510321749) (lf 3457357)) (node (node (lf 1140957193) (lf 123157785346106) (lf 1140957193) (lf 1140957193)) (node (lf 104465551376534) (lf 1044939579503476798) (lf 104465551376534) (lf 104465551376534)) (lf 9003074085041039229092) (lf 1008889888743620632)) (node (node (lf 84122774184073) (lf 125358553464916) (lf 84122774184073) (lf 84122774184073)) (lf 15503843529) (lf 679987) (lf 1026943867054456843)) (node (node (lf 55528357437477) (lf 6272586614173472079880) (lf 55528357437477) (lf 55528357437477)) (lf 114912724066449) (lf 3260685) (lf 1008900880973791272))) (node (node (node (lf 110510650499205) (lf 12885426228) (lf 110510650499205) (lf 110510650499205)) (node (lf 7449600047) (lf 1044936278955327514) (lf 7449600047) (lf 7449600047)) (lf 1576312102422429726) (lf 3490139)) (node (node (lf 936845489248239752) (lf 1116998268758081600) (lf 936845489248239752) (lf 936845489248239752)) (lf 102816283967642) (lf 66527500755017) (lf 1116987274916986924)) (node (node (lf 8043618172539877081226) (lf 8486529217773582450784) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 14027399305) (lf 66528440295513) (lf 83566373699608)) (node (node (lf 10847144907794660253702) (lf 792708307113869320) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 14698569875) (lf 3162395) (lf 1008916274136809512))) (node (node (node (lf 1155085) (lf 14227767348) (lf 1155085) (lf 1155085)) (node (lf 11215841098488869093392) (lf 1044936279626416164) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 53332555800609) (lf 3391851)) (node (node (lf 10182981044251920580612) (lf 9150611991234194735176) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12819325087) (lf 109412288176133265261609002) (lf 102263910383674)) (node (node (lf 6375596059) (lf 1103472077786349576) (lf 6375596059) (lf 6375596059)) (lf 13758980237) (lf 2105581) (lf 7822257240352062128152)) (node (node (lf 10920940892388331929608) (lf 7010429357724455305228) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 53332287332425) (lf 3309863) (lf 868392)))) (node (node (node (node (lf 1335435) (lf 112161729380396) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 1044912086343942156) (lf 26941055082509) (lf 26941055082509)) (lf 122610245066907) (lf 3506491)) (node (node (lf 1187979) (lf 8043699252721969889338) (lf 1187979) (lf 1187979)) (node (lf 12819308723) (lf 909820589123387434) (lf 12819308723) (lf 12819308723)) (lf 1876069) (lf 3375485)) (node (node (lf 18143619768341) (lf 13691076684) (lf 18143619768341) (lf 18143619768341)) (lf 14295834757) (lf 131407076245678) (lf 1026937269984591883)) (node (node (lf 11208532131) (lf 1103509465611436106) (lf 11208532131) (lf 11208532131)) (lf 1827023) (lf 3318163) (lf 119856968712216))) (node (node (node (lf 11074183301) (lf 125355869110316) (lf 11074183301) (lf 11074183301)) (node (lf 1062944631225090188) (lf 1044917583902081046) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14832853205) (lf 3293521)) (node (node (lf 2214731785) (lf 12483117114) (lf 2214731785) (lf 2214731785)) (node (lf 136352328261784) (lf 127555697705048) (lf 136352328261784) (lf 136352328261784)) (lf 15638257891) (lf 94567328481320)) (node (node (lf 84122707067016) (lf 1117009263874359380) (lf 84122707067016) (lf 84122707067016)) (lf 1646665) (lf 1859763) (lf 125353654567012)) (node (node (lf 125905692565667) (lf 6493992579054663139336) (lf 125905692565667) (lf 125905692565667)) (lf 8265082710607389065360) (lf 3244303) (lf 105557411659816))) (node (node (node (lf 109960827576452) (lf 13422362676) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040468655) (lf 111063023042592) (lf 16040468655) (lf 16040468655)) (lf 15101321423) (lf 3318163)) (node (node (lf 1812127763) (lf 112163608428616) (lf 1812127763) (lf 1812127763)) (lf 1432179320012783646) (lf 57731139051561) (lf 125351036878859)) (node (node (lf 10335977612) (lf 126458870415456) (lf 10335977612) (lf 10335977612)) (lf 58829979639883) (lf 1693419988130267224) (lf 10200875032)) (node (node (lf 15503581351) (lf 1044936277747367944) (lf 15503581351) (lf 15503581351)) (lf 12544308438262711230546) (lf 3178785) (lf 1008918473160097832))) (node (node (node (lf 11611021453) (lf 14630469684) (lf 11611021453) (lf 11611021453)) (node (lf 864788446912544912) (lf 828759099599880230) (lf 864788446912544912) (lf 864788446912544912)) (lf 123710025212113) (lf 3244399)) (node (node (lf 10268876933) (lf 8043735291414593568844) (lf 10268876933) (lf 10268876933)) (lf 35738356162593) (lf 7315742821) (lf 1008911876090232839)) (node (node (lf 10671579287) (lf 1103463281961631756) (lf 10671579287) (lf 10671579287)) (lf 15906480269) (lf 1941725) (lf 8043645190834743672856)) (node (node (lf 90067113590792198824411146) (lf 8191020978444014092300) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 48933972287513) (lf 3162411) (lf 1008900880973856812)))) (node (node (node (node (lf 872488965) (lf 8486457131592242069548) (lf 872488965) (lf 872488965)) (node (lf 11068532857727317475340) (lf 101165002129428) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 999920078253867162) (lf 3277119)) (node (node (lf 1302667) (lf 8265096210403906191418) (lf 1302667) (lf 1302667)) (node (lf 12819308695) (lf 909828291610361904) (lf 12819308695) (lf 12819308695)) (lf 13134604257418382426148) (lf 3473789)) (node (node (lf 48930482233367) (lf 8412697198885266473044) (lf 48930482233367) (lf 48930482233367)) (lf 15369609349) (lf 974947) (lf 1008926169741606923)) (node (node (lf 11476983971) (lf 5460866824533992112136) (lf 11476983971) (lf 11476983971)) (lf 53331750395977) (lf 3178761) (lf 9150593950447406153752))) (node (node (node (lf 188423) (lf 136350985551916) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 828753601236353050) (lf 3288719399) (lf 3288719399)) (lf 15101305037) (lf 3473749)) (node (node (lf 5436088337) (lf 9150503900445091135552) (lf 5436088337) (lf 5436088337)) (lf 11585104751532957909034) (lf 16040911075) (lf 125353654517800)) (node (node (lf 50031738740763) (lf 123159932829786) (lf 50031738740763) (lf 50031738740763)) (lf 57730333745161) (lf 958565) (lf 15435874315)) (node (node (lf 1026915284114751620) (lf 8781388844198808289288) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1008921229187940496) (lf 3195157) (lf 1008908577555300392))) (node (node (node (lf 106507) (lf 1008918473160097844) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 8560036937906308562980) (lf 12819226791) (lf 12819226791)) (lf 14967070927) (lf 3514795)) (node (node (lf 10403111059) (lf 9150539933640156676168) (lf 10403111059) (lf 10403111059)) (lf 12953575583) (lf 136904835915977) (lf 1138740)) (node (node (lf 14765162636) (lf 126459138850916) (lf 14765162636) (lf 14765162636)) (lf 113263389532298) (lf 136905574121656) (lf 8264916047727113371672)) (node (node (lf 57727112241189) (lf 5534689831825006821388) (lf 57727112241189) (lf 57727112241189)) (lf 12544308438262711230484) (lf 3326241) (lf 14630469672))) (node (node (node (lf 13758734477) (lf 15033172020) (lf 13758734477) (lf 13758734477)) (node (lf 105564995960976) (lf 909828290939273254) (lf 105564995960976) (lf 105564995960976)) (lf 140752589668572) (lf 3342703)) (node (node (lf 954846693886673028) (lf 9150539935839179931724) (lf 954846693886673028) (lf 954846693886673028)) (lf 106115691389105) (lf 7315693613) (lf 1008916277022687304)) (node (node (lf 14966579351) (lf 134705744511008) (lf 14966579351) (lf 14966579351)) (lf 6376005711) (lf 17181819102) (lf 8412616101106624823320)) (node (node (lf 102816082665643) (lf 7453178237092054122508) (lf 102816082665643) (lf 102816082665643)) (lf 66526963769369) (lf 3457325) (lf 1116987273641361452))))) (node (node (node (node (node (lf 155659) (lf 7822320301741961707564) (lf 155659) (lf 155659)) (node (lf 837765199746654346) (lf 828755799320117260) (lf 837765199746654346) (lf 837765199746654346)) (lf 52232909840411) (lf 3375413)) (node (node (lf 253963) (lf 15435874356) (lf 253963) (lf 253963)) (node (lf 1466515) (lf 1071957877524906022) (lf 1466515) (lf 1466515)) (lf 6913040483) (lf 3424633)) (node (node (lf 1252017190694215686) (lf 9150566957436944203852) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 140750441922744) (lf 130307430383788) (lf 1008918473160097803)) (node (node (lf 10625756950164884619280) (lf 134702523793446) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 14027448523) (lf 2105569) (lf 8265096191712208519192))) (node (node (node (lf 9463472261) (lf 119858310889516) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125901) (lf 6272586621870053474326) (lf 130303739125901) (lf 130303739125901)) (lf 6510321755) (lf 3522881)) (node (node (lf 1695919) (lf 981886980462428218) (lf 1695919) (lf 1695919)) (node (lf 104465954128022) (lf 8781695110963702595632) (lf 104465954128022) (lf 104465954128022)) (lf 15369789605) (lf 900803497686532120)) (node (node (lf 48930482233353) (lf 123159530176596) (lf 48930482233353) (lf 48930482233353)) (lf 125358554284164) (lf 1007667) (lf 14630469643)) (node (node (lf 8338730055520019054755) (lf 675614713043927048) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 114912858317001) (lf 3326217) (lf 1116976278525526040))) (node (node (node (lf 79791760533807327459983364) (lf 12482723892) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449468971) (lf 765696604954247194) (lf 7449468971) (lf 7449468971)) (lf 1826911) (lf 3359067)) (node (node (lf 11879456905) (lf 9150566950839874437184) (lf 11879456905) (lf 11879456905)) (lf 104466155454634) (lf 1908841) (lf 1138728)) (node (node (lf 12550627475) (lf 14630600794) (lf 12550627475) (lf 12550627475)) (lf 14027399305) (lf 2007253) (lf 16643981323)) (node (node (lf 56628003282983) (lf 8781397851398063046664) (lf 56628003282983) (lf 56628003282983)) (lf 14295916691) (lf 3293463) (lf 1026926274868150312))) (node (node (node (lf 1269899) (lf 1026937269984591924) (lf 1269899) (lf 1269899)) (node (lf 35737416622121) (lf 8560081973902582349860) (lf 35737416622121) (lf 35737416622121)) (lf 53332690018385) (lf 3506533)) (node (node (lf 1220629) (lf 123158724870216) (lf 1220629) (lf 1220629)) (lf 12819325087) (lf 136355080077512) (lf 981886982677020730)) (node (node (lf 6375612447) (lf 16643981418) (lf 6375612447) (lf 6375612447)) (lf 12249124504285601153036) (lf 893021) (lf 1008889885857579032)) (node (node (lf 57727649128485) (lf 6272559594774731063308) (lf 57727649128485) (lf 57727649128485)) (lf 1728663) (lf 3211559) (lf 15301640232)))) (node (node (node (node (lf 1204357) (lf 7822338316140471222316) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 909828289194442764) (lf 26941055131685) (lf 26941055131685)) (lf 104576584816600607743361050) (lf 3522869)) (node (node (lf 647199) (lf 7822320309438543102010) (lf 647199) (lf 647199)) (node (lf 1387172460461703188) (lf 8560081977201117233194) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 15369789603) (lf 3539321)) (node (node (lf 1237139) (lf 9150593979034708475980) (lf 1237139) (lf 1237139)) (lf 15369609417) (lf 1648378493358686254) (lf 13691347020)) (node (node (lf 2617548835) (lf 1103509463866605616) (lf 2617548835) (lf 2617548835)) (lf 1695947) (lf 17248821441) (lf 9150539907251877609496))) (node (node (node (lf 10000375941) (lf 1008900881645305900) (lf 10000375941) (lf 10000375941)) (node (lf 792728653582860428) (lf 828753600967917590) (lf 792728653582860428) (lf 792728653582860428)) (lf 6510321741) (lf 3178833)) (node (node (lf 2214731789) (lf 9150593969139103825978) (lf 2214731789) (lf 2214731789)) (node (lf 12953526425) (lf 1044946176573243466) (lf 12953526425) (lf 12953526425)) (lf 1892455) (lf 1026904287253135384)) (node (node (lf 101715094462613) (lf 9150611997831264501844) (lf 101715094462613) (lf 101715094462613)) (lf 1892553) (lf 111830139851395718072385586) (lf 1026943869671735392)) (node (node (lf 55528894308389) (lf 101164196823048) (lf 55528894308389) (lf 55528894308389)) (lf 123709085556881) (lf 3293453) (lf 94565113888808))) (node (node (node (lf 110511187435657) (lf 954873077803057204) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702699) (lf 101166210138144) (lf 11879702699) (lf 11879702699)) (lf 15101321435) (lf 3539291)) (node (node (lf 1204243) (lf 136352327729216) (lf 1204243) (lf 1204243)) (lf 1564735) (lf 66527500754985) (lf 112155286732811)) (node (node (lf 10403094669) (lf 1026943867457142880) (lf 10403094669) (lf 10403094669)) (lf 15638012041) (lf 13872496543863466164312) (lf 1008889885857480728)) (node (node (lf 10847144907794593103878) (lf 8560081958509419560968) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1744981) (lf 3195163) (lf 13422362664))) (node (node (node (lf 9887652990688889487364) (lf 1117009263874179124) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11215908654132681310224) (lf 8781695104366632828964) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 53332287299617) (lf 3441003)) (node (node (lf 10268876947) (lf 126457259802696) (lf 10268876947) (lf 10268876947)) (lf 1564847) (lf 109412288176133265261412394) (lf 12482723851)) (node (node (lf 4228112407) (lf 1103473177297993736) (lf 4228112407) (lf 4228112407)) (lf 15906513101) (lf 2105565) (lf 8264979098121896673304)) (node (node (lf 10920940892388331913224) (lf 7453151215494289850380) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 66526963769429) (lf 3326247) (lf 16643981352)))) (node (node (node (node (lf 1335443) (lf 9150503889449974857772) (lf 1335443) (lf 1335443)) (node (lf 59926672416781) (lf 675621310113693716) (lf 59926672416781) (lf 59926672416781)) (lf 122610245001371) (lf 3522875)) (node (node (lf 1302673) (lf 8265060181606887161914) (lf 1302673) (lf 1302673)) (node (lf 12416606375) (lf 8560199070791429079082) (lf 12416606375) (lf 12416606375)) (lf 13134604257418583777378) (lf 3391869)) (node (node (lf 13745439023113) (lf 1117004865827848268) (lf 13745439023113) (lf 13745439023113)) (lf 15369576581) (lf 958563) (lf 116557561544788)) (node (node (lf 11476967587) (lf 1103509466014089296) (lf 11476967587) (lf 11476967587)) (lf 1958095) (lf 3350935) (lf 8412724187497681911832))) (node (node (node (lf 1220741) (lf 9150611975841031946284) (lf 1220741) (lf 1220741)) (node (lf 1062946280693858444) (lf 765696601867157530) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14832853197) (lf 3342673)) (node (node (lf 3288473609) (lf 1116994970223198266) (lf 3288473609) (lf 3288473609)) (node (lf 1531963) (lf 1044957171689521246) (lf 1531963) (lf 1531963)) (lf 16040927463) (lf 9328558120)) (node (node (lf 101165338640532) (lf 136353669906516) (lf 101165338640532) (lf 101165338640532)) (lf 57730333810761) (lf 1728691) (lf 15301640203)) (node (node (lf 125905692565637) (lf 828752500516749320) (lf 125905692565637) (lf 125905692565637)) (lf 941365585509941392) (lf 3260687) (lf 123151745187880))) (node (node (node (lf 109961364447364) (lf 1117002666804314164) (lf 109961364447364) (lf 109961364447364)) (node (lf 11745452199) (lf 6494001601647080685604) (lf 11745452199) (lf 11745452199)) (lf 15101321375) (lf 3342687)) (node (node (lf 10403094675) (lf 8265096218100487585864) (lf 10403094675) (lf 10403094675)) (lf 12953575611) (lf 66527500509225) (lf 125353654517812)) (node (node (lf 14765211796) (lf 15033253984) (lf 14765211796) (lf 14765211796)) (lf 99740291233317385855918090) (lf 141303956185273) (lf 774702702281457688)) (node (node (lf 126455515504802) (lf 936823495189987336) (lf 126455515504802) (lf 126455515504802)) (lf 102762974726248130400632852) (lf 3211553) (lf 13690830888))) (node (node (node (lf 13758505101) (lf 1026943867054456884) (lf 13758505101) (lf 13758505101)) (node (lf 105564995961004) (lf 792724799788285990) (lf 105564995961004) (lf 105564995961004)) (lf 141302345490641) (lf 3260783)) (node (node (lf 14295441557) (lf 8265096220299510841420) (lf 14295441557) (lf 14295441557)) (lf 175926223028272) (lf 7315742797) (lf 1026926277485690944)) (node (node (lf 12819095707) (lf 1103509461450686476) (lf 12819095707) (lf 12819095707)) (lf 8707854109071898132620) (lf 140753864851676) (lf 105563317338136)) (node (node (lf 90068884478223274941366282) (lf 8559955859918876213260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 66526426865689) (lf 3195179) (lf 1026915279751774252)))) (node (node (node (node (lf 1409359877) (lf 954857686116761644) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292645) (lf 81369766297620) (lf 97318390292645) (lf 97318390292645)) (lf 999920078253801626) (lf 3309887)) (node (node (lf 1433739) (lf 954865382698156090) (lf 1433739) (lf 1433739)) (node (lf 12416508055) (lf 101166881636400) (lf 12416508055) (lf 12416508055)) (lf 13134604257418583777316) (lf 3506557)) (node (node (lf 48929945346057) (lf 981901274113589332) (lf 48929945346057) (lf 48929945346057)) (lf 15369674885) (lf 974931) (lf 1008926172627337306)) (node (node (lf 12013854883) (lf 5534689829625983565832) (lf 12013854883) (lf 12013854883)) (lf 101553310987325458780586000) (lf 3211529) (lf 1026904285038542872))) (node (node (node (lf 319495) (lf 954865381221548084) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 7453232287984164061210) (lf 4228259887) (lf 4228259887)) (lf 1843421) (lf 3490133)) (node (node (lf 5436219409) (lf 8412670166292385923136) (lf 5436219409) (lf 5436219409)) (lf 11585104751532957909018) (lf 131407143526567) (lf 126453166161960)) (node (node (lf 10404368998033136959498) (lf 9150593986731289870426) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 1712329) (lf 958549) (lf 15436177510)) (node (node (lf 125355399856260) (lf 6494001586253917896712) (lf 125355399856260) (lf 125355399856260)) (lf 1728595) (lf 3162391) (lf 1026922976333217832))) (node (node (node (lf 221195) (lf 112157300195380) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 8781397866791225835556) (lf 16040452263) (lf 16040452263)) (lf 14967070879) (lf 3375461)) (node (node (lf 14161207443) (lf 119860189937736) (lf 14161207443) (lf 14161207443)) (lf 1581247) (lf 136904835899593) (lf 136348770959412)) (node (node (lf 1302559) (lf 15301689444) (lf 1302559) (lf 1302559)) (lf 981897982156300426) (lf 1007723) (lf 8412490000317058220056)) (node (node (lf 26940786663433) (lf 5682263784414951669772) (lf 26940786663433) (lf 26940786663433)) (lf 14295916693) (lf 3195173) (lf 1026943867054456872))) (node (node (node (lf 7527046280383705464964) (lf 1117015860944044084) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564995944592) (lf 936849888703545382) (lf 105564995944592) (lf 105564995944592)) (lf 1153045214564942032) (lf 3482023)) (node (node (lf 1237015) (lf 8265123241897275113548) (lf 1237015) (lf 1237015)) (lf 141300197744817) (lf 7315497005) (lf 13422911560)) (node (node (lf 14966841503) (lf 1103478676735262756) (lf 14966841503) (lf 14966841503)) (lf 7449747535) (lf 17181819070) (lf 109961363914776)) (node (node (lf 102815948431523) (lf 738667307118886924) (lf 102815948431523) (lf 102815948431523)) (lf 66526426767385) (lf 3178801) (lf 8412553061706957799468))))))
set_option maxRecDepth 524288 in
private def p21566 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18b2332c67f0cc919ae351866a8c43188433e46578c42195a322c6210c8918de31086368cab195433d45e38caa178a329c6790ca5176e33c85da8bbf1a4c2ef45698d4215a234fc69f0ad11a5e34b85688d3b1a742b4469b8d3615a25e3c03f178d2d3e06a803d169d2dee2a08b7a960f01a458343bd80d20ef203fc06500fd12b62a284ac86bb01ac1ae420b80d2082a101c069040508160348204840f01a4103420980d208222acc5430ab10f862a383e08abb150c2ae4ae180562b825e7c5870aed2e7e30685fd8cfe17f2595cb5b0c3f195430f45e9849200fc0b58b9f0bd22caa30dc24902d60ae459582d50bd317a4341861a96cb00a45e745cd8d2217322d7c23d01622cac10885ae8b6701740588215004a01ba2c8c0bb00c62d9423785910b650406068811502012f66063805104a22f625eec23517b7030c13e4bd9855e09f25ebc06702f22f422dbc195037d039608580e48127024c2db86790ca61122568c06915a12f56015805497a716dc0494b6586f62d9259bc0cb166d2f460658bbe979f04b40284b73804e2dca59fc03b012600ec59f4bcd85ea06125e5c0c502b92f261cb80a8978f090c5954bc5824e061a315c6930c552f0e034824f01510d7e035835e978300ec04985b30d22167402480050bd92efe1c580a8977b02a45ddc06502b10d860358360977318bc1d24bb784a202a25dacb6b03152ece04d80a704f12ec60358387019602a25d7c01d00e52eb6232844a975712bc56e4ba9813609f22dac5b501252e9e31783a08b6b16d42d080488b7716ec04941038076046c0814ba5812e028c13c447788d611da5d1c5a10c652cb62d980928bdb2cb40e545af80de16bc2f64ba18076076c0108044973f0ae41684b9d823602d40ef823d16752e6e17a826e973311ac1d24b9782be025c05182d305e609f259dc03b16b619542f681c90016001459d4b5b807616942e38b5a972b00ec08d81068c3b19e430e4b4581262d140c54b93812e028c13e45f98caa17e25a4c069169111de04983a508ee16ca5c8c2fd05592e3e2d085aa83eb0ae40fa4b8d81ae05722f8c26905f516662cc85f08c271a643094b8b8b8617625c4c5f90b5f19542d74b8784a209f25c2c4bb15b92e0e34386248b2f165c31b4b818aa22dfe2b486850d321a5a2f9c67f0be5154e29d83c107ee10a42a946498d321922343c6890d0d16e62dc80928c731a6431c4b7d8a820a041474b7b85020a325bcc4c915992dde1c680a895a715045694b7580620562569c28115a517d634885f496e703040284b7181920d1c02c4b6f868e2c8e0138b2296db1a0c2f44b6b8bb2168634185a096d300f40814b6782360612302c03d0c092d9605f809295a70a342cd82be8c231a8c30846018a820a3458e85508bef17dc300826c8b531a4c2d44681965209b2297c52f0ad22b4c3404593812616d42c985e903992d8e34985f696bf00fc5af45978126165c2dd4b618b6a024a5afc19303952d763f681f30f852d6e022800302011806349860096b300a40284b5780d60e1c0544b5596aa024a2e1c6830b852d562e186830b69181604985b50b26170c08445958b2a18122dfc6910b7d2d4e0d787fa968700f45a14b51808a2c9e0498b270b39174e33c85d2966f0e240544b33807e2ccc04945e5966e17925a7c16902012d3612e82a896971a442f245cf8d26173a5a4c197041516462c88b478baa061a599cb330b712d1659385d4968703545a0c093167f16d42c985c302052cf609980508b8b171433c85ea967704040228b398b7e2cde348859c966b175c2dec6930b79070e03481c296670724598c5950bd919b634c866c965f030c13c4b2d8bda024c2ca85b88387096410341bb837600440e1414d80ce0532595c1930391053606e814c9653024c2ff8b278d2216ca592c19503ad2b6e0168ada9647030402a46958d2a15a2590c06702992c7e199839507d52c56157810d050a0a9a2cdcb150c21067e0cf81a10a7113762a184dd0ab1154e1eb863f0aa6166c3464b1d8d0a182634c86088ab7150c2c682b10ab52c6e0cd80189633060c17c4b178a8e0f0c22180f707c116662cc8624962b1a8c3034aeb851e182e2b48aeb0c152c4e29d85528c771a2431d45cb8b36172a588c0350379191e3518646961f0b24165828904092c36344860a9617005c2494b09888a2c12583c1a504b60812582c07702b10ef612b820487670ecc04d83bc9607003c1914b0185920b3457fc069032e09641024afd80d60e3c1b04afb92222464264891295f309b42f286910bfd1866348861895ef16242bb4af58cf21712579c333096a14e2578c0a100312bbe29e849f15db15a43318aeb8d121a6a0cdc199033614e2574c39901512b9e29983ea8ca31a443284ae58a86156a571c38b07752b86063805495bf0d3c02a44778d2218ba1adc06b071e0d6a23ac47708ea15da56cc06b15b12b761c4833f06652b6e064834d00a92b661b5838706b50bde2b482f70d2e1a643114ad7888a15da56ac42b0ac20d4c27b84090ad2191c569c6a30d292b4612d8206959f158427b835309dd2b3629d855109322b2e34286618d321982564c21b0ad217f433f869c958f15842158353081d2b16213840a9587038c0ab43a987520ec40544ac18a76135c1fc8554957f0f1c00c4abd89f21fb22a7c53b0a9d) (q (ReplayFast.packedGroup 6 0x10cc65b4cfd87260d7265bc587196d33ae2298ad31812161c675847905460f0c2a38c1d15b911fe23f83af015119c634e867109d5192e338864a99f7075c00a80a88c830f0c29c463d8b1e15da24ec02900ad0f66271855885230a441ec85290a5a127466d828e852318f432086650c1e0a4267cc489092d334628f852119a111fe21f847e99ef0b7c6634cf58a0a01f41194cf3862e006235ec5410d7933c65388a7d09d22a1a677c69b161a0a322f2c5e5009114be243853d0a5d33b6641847099d70f0c22983ea87570eac2414ce98c7e0f52673c0650026003403380fd02b53396222837699c71a143048b7c97172e2c0c54ce1851e183c3478b1299bf01940348233045e140c65e4cdd8932336e332860c8d7b182c5bd46b78d6e06ac0d886bc8d6f1adc0d686d699b3122424c440986a6102266bc3f107820f5a277c1f309dd33360358067086a333266ac42f0d35334e1a984f099a30f5c1478ccf8c1e190260ac065002600340338c1502a933361e284209997003400a81b8999300740224cc78b121602662c27d045d12ce259853899871a743328496998319c42764cbf891a14e265ec00d002a06fa65dcc3d09d9108e03580670792116c2114cb98ac619ca39cc73909ea1d0a65bc45308f932d61dd837699670a045754cb180d6019c1e48420995f0194033843f02b132b604f809504f1317662e83d49957095c0ce81d69953094459242198a82182433982190525329e2b58ca58346069429c4ca380c208ec2dc4ca186ba0d8421b8c40993f07ac5424c9d849205cc5b04c9b823e041a64cc4670895325e061822100fd3256127827899270e241db4203849e087c0cb820299232b2c2a84c8f89121272646c9f3023e2772645c3970af9322627485f6990f00741b28070990b00d407e4ad587822b52641c65b0d3d32060348259015131fe06880d513bd31f60708b20968300f45a04c7b8072006263cc23b0322083c0fb4c77814e026c0eb801100a931d61c7833296ab058c5aa810698e708ac13fc0c300fd09de13f809904ed31c6586862498df0b5c636c283058d31ae222807d02b931a64458c678f72134c4414c65890e1262631c58d0aed3186331866e85230a44295849c98bf00cc1b6832298bb18fc34f4c5b886a0f141f04c5989ea30b262bc6390cc2125c29483d498ab052c0ad4c538d3a19c42784c518a6612b401c8322989f0f0c1f04c4d821a0a9a625c10d07d5311e623828e9893123c00c4c478a422c4a622c3c50835310e0a58c4187921072615c42918552e0e5c182f8987f03dc1f04c3d8ce21a7261dc5690a362c4a61cc695050218441604c3796fe153a61ac62d0c9530ce14082c09863065c1024c2d80c601846164c2f96fe2c4a616c48909e130ae1e0840e977b003c0dc4b09888a2c245de4c29806a06fa613c43f02b9309622c84818792106a23dc4810ade11ea611c0c7005a2b7a610c16f16d117de10785f6983f032c13c4c1d897a14e260dc4430aed306622984788bcb17940e54c1787120cca60ac0fd088605625f2c18f17ca2e82609c0cb04f930461a08332981f0df432e4c0d84aa15fa605c4a909cd30262c384530b01301e5c78070967b031c0148b3c9667090c0c98061166530162e181069807109c34d427584aa09d2600c24716c12ffe2c4857e97fb11042bb4bfb85060b325fcc2fd04a609f25fbc25302fe2f425fac17f15d12fce257833297e3061c03885a90bad2fbe151853895d309845744bed8b8a073215ec2810579166e5bd859b0579284e0918a1297d711bc0c34be9833606fa1dac389076919ee19c804a81d719ec0754b8b97162da257cc23d09622be40e54b478cba2d1a5d3c65d174d0aee15d852e8383066c0e04be7872e0cca1d0c0b706720e825f2c59d169607225e4c26117912f8e1a0832697c32bb424e4bdf8c8e10225d7c0db0a712e76062837100fd2e6e2e18b688bef08ec0c885f703ed08b6018822d06ea01fa5ccc04516722d3a1d0c37f07412cb62c28ae495a7161c229857c958b01142ce86a38b7e2da2350c42b0ce51a662f58af502111a5e5b68bc68d27046c5a746918b8604222d7c05d0b5d17b601f85ec8b2700fc2c9461b807e186a0fac06103e91a261be8b988d0708fc5cd444d870a1132080c1630201040e0b181028cff058c5ce467d80ba2eba33dc56315a5012601d8048808b00ec02240478076011a025c03b009513be2af84ee89e3157c27844ed8abe13b2275c55f09d510462b08410881b158420644098ac2102224dc53d0935127629e849c839300fc0e4407380ba01ca0fbc06103ed04fe02f813e8283017c0a0406f80ba01ba0e7c03f039d072e01f81ca839b00fc0e64109807a0422082c03d0209041e01e810686af018c1ab407180ba01c2148c54105210a3e2a0828e8527150414943d98a7e0f621eec53f07b90f6e29f83da87af14fc1eb428d8a820a320fdc06103f5154629d8550857b158c15e440f8ac2103a205c561081519e62b08ac48583158c16042bf8ac60afa2aac53b0aa90f5629f83d483f301840fc449f8a7a127a24bc53d092d126629e84988cc71a2433146738d321a5a2fdc6990bf5178634185e08cbb1a4459646298d2219ca313c6290c4d185e31486168c1f18a4307465b8cba196a326c65d0c9918fe32e863e8ce319fc338462d8cfe) (ReplayFast.packedGroup 6 0xb2e16482cb00d20a2a711c06700d20b2a710c28b1c3f00640a38dea85170a24145801882b7019c032815a9c3b123c0d34b0f859601a45874aeb8a822baa4a4c5610abe2522461c5610abe230a61dc68f18752c3e2c482d9161e0b2c70dc25b0afd386614182e91bda0ab259ac0ed166a061a70bc6950c8e2b1a70ac5450512123c29c4e13861a0eea41cc83909ee13e440a4e11928e13e4413491792ce13e441e4817922e13dc27c8816922f20ec27f89169c1f13642ae4e0d907213dc4824e0b83560a32704c4f91061381e051817f161d38162a28e038a022b5a700c19b037137e62a08df89bff04ec6fec28305d20b226fdc28305d20b1a6eac5611ba937e63398d9b8c460bea577c1b115dd245610a82929073245427f88389a5b16142be495f92be13f441c4ce19b36146c2938ce0959b2b34342852b1a5937de2908a1c9beb13ec34f4903885e109c4814c6599b63192480c42f084e24026f9c1b1035e1eb2483c9070856109c4874907927e10bc4834df1892214e26f7c1b1035e1eca438c85d085621c26f6c3bd058d37ae16682c91bd309641024d9b8a76366a6f3c53b185d2426484842b127130de29d8c369bcb0a0c3204dc1806e0c926cdcdc10d3614846cd4de383561f7a6e5cdcb191d37860d687b699bb337414942e585060b941634ddf84d20bda67cc543050614e2648c4f5192233e2674cce90ccd1eae0d881af0f552bb65768cf887af03a41eb4dd38c1e374a6eec429085a24ea6edc3ed07a9376601c83269baf13e434f4dd5878231726e9c52105193746214842d10e123fe2148431085a23fa6e7c0e9162533be2a08cee96f3121c2a48b7890f30fbc43c4dcd895a0c746244dcb99b60a4a641c1831905317629f8c5c87b70f6c1474dc989a236126e2c5491b8934de69b85688fe713e427b87f29b8f0a0c16b82c899a30fbc589ccd116250f6e29683da9b8b13242a84dc385d216026e0c541185d36fe1c7835c9b7b13d43394dbb95da1262338c55f091213d43384db981360d826dbc4d110a936d66da88e107fe1e5a6dac3f907fa1df26d9c66f0cc633e26d8c53b0a7a22126d7c5850b0136b6127820a9b57005c10580a706c136a605283609b4f032402a43ad875a02a26bcc5430b1615da2a9c0e90aa532ce174858298a716242be45198ac61504659451798a6145c28c84f1081f192c2074c538d2a314c3238d789b230fbc1f988e696272c4c34286090c7236426d2c52d07ad34be6978554998f0b646634d338ce61a6c3428b0d1a6615426d1c39306c1368600c828b1b3f0f2c29c4c7198e20bea631c54318c53676307828e9b372c341474d998a7614fc4374b55807a2d52629c55f18a5365e1f683ef11d9333e342854e87bb0f7466782929b1f14f46c74d95833a095c1054d9389ea24b26c7c55f09ea363a6c8c3d70a5a0a3a61cc5631871363e2448c5296ff2dfc2aa48458ac6157c4224d8d87da0fbc42b4d8b910613d44444d01887e34025c1c3fd170516be01f85ae9ac302e46b04d898792312a6c3c0bf04dd327601f8c9c978b02d45e24c9986fa326257cc1e115f12ba60328ae880e700940394cd78852335a0a0c16d0281361627a8cf88c83151c3204d838196324a6c0c02300dd07d612281f48d1302f4344468381761a0a226c173089906f601c81bc9a83008c6a04c8f89ea323a621c4391885040601e810095bf031c56f467d815a19f26bac5891ae9344e0bc8d129aff16142ac4d7d8b0a15fa6bdc427085e1c0a6bcc529081d30ce02f8061186530b63a08c2d0db530f61cc825b015130b62a08c2d0abe13cc365869d00ba01842fe821d03561b12616c55f09e6140c39b8c3d185935de14182a49aeb0b7c2bf4d73802e003c0df4d71823634c26b7c25b0a2934360c98d0c9adb116c6204d6b8b0e16026b4caaf157213a454949119222257c27d8914922313dc27a89109acf031c13e4d65859a087c5804d6387d20aa2689c0e31a252ba60608ae89ac30ce423783a49abf17140834d5d831e09240e441bd843e12a40cb81bc9ab70f1420e4d598a72355e24880189aab12dc5f343bd833a0ef26a9c0e308322c826a8c589060d353e12881d69a9b13ec24b4d4b888a05722f0c5ab0bc206ca6a4c42907820f526a3c4290782351a641cc8308e535160b18d449717058c5c54d478c720f526a2c0bb1681350e1b58ad918b60c8a6a0c0af00e134fe2218c4e80e708540394d3d8d16155269dc3010aed165e2cb83a29a73063c0e44d378c1e0a4a58ec551163a0a3a69ac1930bd92d7e1218b5e97cb076c5f24d1d82963472699c521051d273e24684ac938b273c4e24d3184922cea50dc11b14352d0e0b48b429a5f1a14696c609051934ae0d78b7a99c7338c2aa4a2b8a0615da4e6c1d903b6273250eccdb051926a608a89a89433287408d81211431287650e811714551a6634c81ce939f07644e74d298872052c0ab4d2785b20c22692c4390aed348e0ef81db14c5348659c81069a3f08f42f64d1d85060b2268dc43902b934660c7824b0395009e01380c100a5345e57883329a2b12ec5924d13882a2c820a0c407028134460b9824d05a9343e01e81710b71343612181ce9a1705bc0844c25886e0d646124b8383062e0c2aa4d0985d23022683c3a908f1341621f847c9a0710fc65b4d0182b2309c06b8b2099ff))) (q (ReplayFast.packedGroup 6 0xbae1758e1b058d154e22183e082570a0c095440d89d6192c20644ed8856242a1edc55f0856385a1aacdf7093109ae1f7886c834b1e2c24c412b825619047178dfb1a7e069407d8e2084cb0ba46f642059c5e052c16482cd1bd606941de8b0108722c141738c25040104ae1ed8785025620ac31d892510ee253c27c855f0a76310c49c842907820ba46fe8dfb1c1a04ec0f887970cf214742a9412b840a18ec1ed8785025610b41f782650fee2c4c0748e0d0ebd099631d878507b604ac1f7842d188609944408b1301d238343cf42659cc60fbc216853b09f21a5433582e91c3237ec0f88c2f0a3a13b428483e90b0504ae0958c431ccd04ae40d892b09f2157c45f87150e2614ec46e869b0ce6172c32d86870c46310c48e8dfd1c3237ec09d80ff03e2145c1a983551c1a1e246fc818307fa320c58c826b04ca11c4095855502e60cec5d3463b87b61e14702896087b71d8c621863b1c8a14f43ad882f0fea209427a84290d3e1a6c31f8b0d07b603a4706875c8eb713f431d87630eb6310c722853d0eee21ec6ee81b118760fdc70687988eef214427e8c8e8ec718ec493475b988618ec7228e05125224fc3ce884f05d238144ac8833091213d429e8dfd1bf604ec0f8867991ba1a54326866b08163784276463b98861e1433c87630c760fbc21687fb162603a43ad895f0ee91d6e706875a8eeb0fbc2168dd48c7719e43b183ef085a14f427e82e9040a18ec4148c431bfa37ec09d81f1103e222231dc4fd07de10b4621853d11861dd4426869b0c761e4470687768eeb13f44248e0d0eea03a46704829836230ea3b1c679085a310c29e8e05129221ac3fe883b105213d434d863b0f2238343b1486b9c0a310c4a48679085a14f427e886b0d3618ec44587911c1a1ea2435ce051886252a40fc4fd07de10b429e855f11ba1a54326866b1cda14242c1844719da394c0c18e0d0f291e2e3328d3c8cf3310c33c8cd8840b331c16c85890afe2c3c0a38c6f0506383470c8e51160e0f941028539002215cc07e8b2f02b919e617488211c2a247c40f853d1c1a37f46fd813b03e21a5433586790a1239b4435878b03620ff461d46798a7a1a7c3268583088e19e44904db39b6639b233cc6790a3e30bc73ac3fd0f192b2e56585549bc3111c284858299b3381449b47e18992134c3f04bdf83e21424276481f89fa13d440f4acb9596336232fcbdf0cbd323e29e869d0cca323c0d88de09bdb0a0c6f68d768fb71f5421587da80f701ec6a54e7380d602a2738c4c70ab139be216886c9bf3219c3c481831bf136961f880e90d362bac31d8da492bf257c27c84f5106939b624484ec9cd70acc5724aed8abe2bb2702c5431c0939a62168e149ccf10b4213891c8e9b06b43a64e6587da352250eca1d19b1398e2b0855f1281398612d8d7c99831a742448cc09cbf15842af89469cbb16146be8e5b873216021d6c011002e03f21d3c3a7075939662638d7e9caf00bc07e41b9807206e222cc45906ba10826ebc4df1afd23762af8dd687f70fec46e4e558a12111c6964e5184b62ffa720c39106bd38f6323840a8f0b1e142a28e049c4b0acc2ae4e15884e2482702c58505060ba470c8dfb1b8635f458383e50a71243648689269bff10bc216885899af15b41854b0f85b22c3a486c43112191e163c2814b050637ac1e48e1492370f2429c48ff87220d7247ac42f11f51e163c288750f0a222c702878510fa389447f886c8f4f14242be479181d2335a3c2ce050f22252c4a488170a82389442f869f0c9a23d41e0891b0f4e37fc1f88dfd02762b1c70687849bff389442f89490a82205c34f864d1bfe39423d3c95907e21e9c706c10d1c31246e47a8e2510be205c6ea48f59c4a24da3c8ce0511ea389442f879112360fbc70685411c4a217c4a3855f1c81246e71289208f23389448d8e19021a1e4447cc3f71b9d23d670288f511f223fe712885f07de20e46ea48f992ae38f41e085610a82389442f869f0c9a24346ff8ac691ef111c2c048f591ea38943fc856110be37f46fd813b03e223dc49948f59c4a23ea42fc8ff11e9203e1fc88da8ff31fe427f84f7103d1fe647c84f9101d1fce3f9885f0ff1394e1e086789ca3243c3ce893f158e2562727c10d0559393600883229c97146c71f4e498c7219cc723c52507a939162b0855f127523de1a9851691eb23dc217842711e923de47b842b1235390e6a38e0c9c8330bc71fc51f18b932fe2a28cbe91a3234421788d6987730ec307828d0a4e14846174e3d9c7a13dc27c88129c7b242c27f882e9887116c6214e05861e3812474c8e90f0138ee1f783f307ee1dea71ac93309f22082702ce050b1214042228cb5063a38d248fc5610abe247a71ace191c6a043415a4e398fc6135c47348e987e20fd44744e3787ce0ab26c6c289058d2146214893c909f10b4214893e8f3b24fc1e089288f1f1e3c42b887f07da21ba3c7c78f1b1a0fe4427478f90a20fcc43247818f3a1e041f6878e9c0f02747034cb580ca01ac04a80a1196938d61748d77077a38ce14582c68403069c10080a89c63109c4914e2f80ce00546f54e2d8a7619ca715c35f07270e441c98d2c90e715842af8872965f0b1c184824f165d38a63dc84d710a9389e267888696ff14ec5bf485f89fe217a42dc42f084e216a712c31f162e0f0c70a8c151c41) (q (ReplayFast.packedGroup 6 0x25f40168be287a315142a184e686d30f441b443d38a8a150c19784e087a3049409180e70ae605745b9896a86d30da42a187a886d3151c1b4878c875733b4184436987e61dfc1f7879b08f2113c22383d307a21e2407385730ad60eac241815d1c7a1e543c1839b00da04ec27d8369186a102a3c4c5450a8e1e241f78b6f0f2d11e62b9856b067e11e2667c4fd199d2dbe2b98cb6965304441f547e180721f82576c4871985254e27a8aec925f24bc6cb8952924b0fcc49248e191c2365c46c492587f22492476c02d064d1f862a28547064d1f7e1f783f70f351df6594877d11da0fcc1f783f70eaa15cc2b587e1090615143ef47e181ce15cc2a2856b0fbe11f40ae83e916de04d23efc7cd0fbe0cbc3f048ed8efa150c3f7477d8efa134c26a8e6711d939b619787ba91db150c479477d965215142a1877d07e625823bec5450a861df473388ec8efb2ca407385730a8a0fbc1fb8e6d07d2399c3be815d164604d2736ce6d1ccf0cbc7334e6d8ae615142b5847d11c1399e2a285430f752ca62a28547165224b42a1854709a624da594c5470fb12b3e05f8b28881f10341a98acf0a52103a206c4f706a610ac2064e5b865e139a60dc5471835333e0d8835498af315c6674e5383fe0b32728c037189d29e60d7835494bb140c256485b90b600624e2c4630b0126ee52e89c51375297652e81df03b6299a52eca5d03ca29e20c4c46b031139162ba8158966b03440b18b349c870f0c625465f88520f042448d4d06a6197a20ec0d701b6107271ec57302ad073612481cc9c5f02b40244e219cb6145270dc25b041525764ae8a6d15420764542495d92ba079c0ee8a7492bb298c0f08a588f77132470d87ee8f671fa43dd81b10f6522160d581ad110913264ae87e709921faa4aec4cf09a6257270dc9610996259270cc4d512c1178601282150bc201ca6fcc0211bf1385e0f5804a9c2b00840234e0d83be2d0a703c19f03ad30a600e806e8723066c614435f8722105c1af4e05833a12e40eb4df983ca01126fbc01d008d34f65e18c6e93f7018402f89fa965309045948d3c97d702f45f54b87891a13642564acd818e2e1a014c02901f90d56566851d06a92b3656685508ebb14cc22c841c8eb337dc3ae83ef0eb137de1fe83f7103137b615783029bd700e458948dd88b62372660c53d198137863f684f70fad37760fe812a8b6b00ec2da46b580d2019411786b49bab12ec6084bbf82fe2efa6d8c0d302c204fa6cdc46902ce2f126adc4351ab523de16788f69b3302dc0244d87885a3342168c24905a1360e14082be9b03130c46b4d3d8482361a275c4f509d530fe2218c3e95d313d473640b182fe2ba2039c0b100e5348e1a28d8299bb02bc6c048a58b0a3372219c43311491e7621c879c9353140c4d44c718a8236c22c5c58b1cd52e6e08c8b9a972f09345cb4b438bd6168c02280050395245602f8b42842f085c48a421998e22df210bc565042e08646cd49158ce61a6c3118b0d122a0bea676c27304e202a2675c42b0d3510ee21d8cea99bb15f4130858099b32c0c4244c8f8052014a641c5130afd0d6601b832285c70d6420d42e185c60b840544c3989ae1fb2617c96709ee2462612c237046a09c41054c19805a015a5dec033006e05525ddc06717752c7e0878b1e90e3043c154485b91d2367a072c28b003203bc0a383cb01c91bf642d88708d5b10a46ea46a78d5a0fe41fe86a68d5b1ab41ff86fc975f173c2cf49a38872268a469c6851c861fe2468c8d1085a10c44694a19878a0f1c59049af8886056c07b8c149353123c0da84ac934732c44148018859700640a382ca843707cc10d48a5889e310244bca19135e26a44d14895912a22942158896912b109c2178894974f07c415e4b9d80ce01a41664b2f96420562589c06b00310a961528e4f0569287e474891a8f3b05243ce41b9832e08220ccc1990371286e0868138935705dc5904891802e2ef2447c88f11220fcc44e488f87de223a4d2c9ab143e286c4d24a2d96d2001c32e476d87de1db24d5c9b11356048451649b1822a045c4d84b0f84b2082a0fbc4e903ed2c164e98a9f03be2a02580c5411b312bc612e81d6929f0e54199482988720f340a48459087220a420e835d02922bc20a2c145083925264748538927f03440b18b409273060c2f8485190a226dc6918a58911f0fe4447491d83562dea403c80907de201a474c28511d120ce0198b9c9047203441983ed1045243658b82b49217042c09a48dd879220a2428c8dd10a123a6143801891af097c0eb477991d21de41fe88d691d30fdc1f7877a8f032a0453581db13a50fee474878107f624a247ac10d026923760f281d91381230e4ea8aa103be2a1240dc3cb103522fe2218abf003203cc1f0488180fa3392155c10d055521ee29b82a490d7150461c485194ea348c4e54849806e03f241dc43f1af1036606c8bae8f331e6453a81e3139520be0bc8158905310e420d481f921a10b447a481b850e14e23fbc0d702b11e7e05480751a011e761e6841c8f3307840f589c08f2306c466e420585060812325c3c10852192a3c2c4c9110d13ae24484ea89a3134426987ce8eef248421588fa8ec7134c3e4475b8b0e3062389c58f087e120a34fcd09025519e62298dc28cd7050c703464b9c7a1a5231dc58b09b90bb617681430591) (ReplayFast.packedGroup 6 0x2744f2815f030227b459589f502fa27745adcd7113c12cae0428091013a27940af80a5088e0e044f78b8f02ea3282173c0bb13c10a5e0af817b02ee0b9c4ee426f816e37e20c0c17b02ee27840c089dc813b367414b826f17b227a44f589f90482278404e815f053627b417a86830bfe18641694ac58976075a14bc9dd013a057c051899d0982278405a89f319362bd42d1804b008a0cf401089f71a2a278a137cd81012e004414b826f00a10a5e4f0899d13ba046c4f98135052d0b9e63f8b6884df044c4ee89e1013a057c09b829b13da38ec6c089f917b209344f480bb05ea09bc6028602813b3734173899d09820272173c2e7012e12ec5624acd823a27ca562c0ff13ee2f644f481e713c60d0c5ea42e7812e028c59281d713c600440288e7f13ee079c4f589e9055e2b3204ec0a3133a027459289e31cee27744f5829b05cd027604e84bb13ed0b9e17389e08e9f0934748409d93d60a7c14d89dd013a278214bc99d02be06544f1802116560a5c4f6817b02ee27844ee8c7f016a2b1214bc9e1059e26740ca8b2b0e9e0a5c4fa89f702fa02744ee474f88d230243a74b2b93c607a414b89f68d2727cc4f0811d13ba05d40aa44c193e6049c4f042e7813a27dc4ce80b513da028c4ba829713f2093425d81d71956279c50b806113ea0e145aa4297814a028c25c8514813b267404e89f9052e07a45e489e2852f267405a815f052e278c0108db900890a5e04e8bc913f1060634989de813b26744f6815f05ce027459589e8813b267405a818113be02744ba8b5b03d2278c4f5819519520a5c260853901c631ea5adc9ed016a057c5ad861f172d2cae05a82f503d62cac1694bc98146130c5924b3f843e09e20c0c0ff027606044ba8a1705ce267459f837f070627c44f78bc90e3e25d401c8add162623a42608d9e967f035402f815f167d0b9e4ce8083048e093412089e713da27a40bd817713c227744ef811b05ce2f264f1802103d22e62173c2e7040505ae38f80a91902097412989e713ca27a40308193179202dc0b58d1e986b13a461a89ee9d27092c1bc850e9d23365c4f64e8f847e09344f489f901960e345db4bd9818e00b40288bd9026d3a3612f83970a292fb65f6810699470cd41994bc98e3e12c45e489f88cef27e41bf80bf095e08e4053832f0cee277401e816f1d16279412b89e7194619542874e8b82de00f434c8b610c0a2db400581ce8d33001c00486989d1327e404c837f070a0e0c4f889f513de0cbc571cafd089e2b8a136c23b041e09b2648c0cb13e20df46484db996722e5223bc37d08ed0a861628d1302fe0e5464080ab12ea36e44f480c7040626744f1811b05422f944f242a199560a84743c4c10a713a1606389e906923a044fb81e11d07365c4f24e8193c2013c4f9811d0ea936e61ca817f19023a044f784171b713a064f9803d023a1642516c6330c5e170c5164e7f869212ec63bcc77066539f606380a89cf7059411f865c9cf301841228b609cef076c4f5829f13c9381611c823b047a09044f389e51c0a27e271ec2fd13d538ee0ca89e30f5a00441a180548f5b06740d4809b0192031c4f4822f068606744f3820f13e627c44f0846f12ea0ccc50b84bb08f627dc0f387ac9be702e40244de9817e0e926f1c16f1b9b27746cec29f13d5365e14d89ea9a6b0d0c39f4ba380c234d257cc0bb02ce1a024dbc41715f9142e4f08163174505ae25881e116be17bc310850b09d205ac4f7450b896208f4285468189620784340806100be00244f389df15f20b1412c820d040d1a0611e803f0bda1a040c68193041a37a44f345e5896217944db4c3586d636fa0b5cafd02d630d44f6416b82e605ac4fa841713bd30d661a89df02d205b465ac9dd19230fa44fa4c35882e27d40b889dd17f70a744f545e5800200242f24bc180c60dec5e04ba387d227725c7c9dd191a2cea33bc24d06fe0ccc1f484af13ea27cc0b9850f1932194c33b4b6f86823552453c07502b91e1e2af88a687f70fec3bcc7791c760ffc1fc8786903b20b41f7881c942f0f8c0cf4125823e04940938a1696cf02d45b349bf91d20a9a0a2c4390289229e2b08563114d26ee2e181008b6f15142db49b78496078c5e049b581720ce41d28ba3008d1f960d787e493670ad415348c3918629b454281db13a9230e46181e303ba26da461ca5903d227023ccc799118521de0ee81e313791f1e4dd89bf10ee26cc4dd89bf10ee26d23dac7b50f561f1a4dfc9bb03ce07a40ee89be936707844d94ad7818e1cfe016805487b713dc1ed471f8e3e0cbc39f4a5785be354239fca570d8e133c39f471f8dfe1c7c52b4a798ac6157c376471f89ae1b1a384c43f179d1b9e2b085630dcd1c1638f8709084e1c1238fc42b085e1c7a52bc749098e15642b78bba92d70194034856d04691c6e218842b0e3524ee16f8c088ce314f433849038a0a2b5a43bc1e303d607a452b472b8a020c3c65a471b8e561c6a415c06900ce2fea395cccd0e551fd62808dcc8f6f31d460b83768cd3361464886690a4236723cbc56709a7134c53c44ed920613b449d478988b615f233ecb8f0cf91e163c288828efb1edc43b81ad0fe911e66f98de31055102e295828c86d30da407388f506d2044c3be840b08f226440988adb12f6265c08081630b8617645f5447986920f42205c5450a8e)))) (q (q (ReplayFast.packedGroup 6 0x2c844ef40df800a0054006871f13ee12dc1a28d16810b0e244f84005821e277406f80cf000a0de41ca838f071227d44f789f102e2018c0c08604800b003c042800513e204146d3899c820b04244f482e7010a0ccc257810f01be27cc646810515ea168c70689e5097627dc19e8e16821300144f880850666004c04e85c501962cdc1508e88800b021419984af021e277406f8181021227d44f98d81133a35940828c8d067227a42e38af503922cc42d189e5008e00140e74d81838e04744f04d6593e6043c06f81050b8e2bd46468b310672168c6af869113c904260c08085066612bc1e5810f13ba037c067897502e20df4302805f0d32277c4f280e11d0d0216087833502122bd42d18343133a02144f281c913d232346afc2e71c2e30766ea89f68393005c04e85c504a23072042c343133a042457a85a30b8e2cc419a80df0d2207244f480850b89072619a80df0392078c610c34113ed07260e480488d23077c56681c9800a0722084c10f13ba04240b189e0820b043c4ee80cf191a0412084c10f13ba033c08445c5821e277401e80df019e357c12a825104a6093c4fc89e513da279c0b780610d222d840c089f10b8a0d144fb84b11a1a2cc41a385c7133a323461045c5866612bc68585c51a19357e08789dd01be033c009809d12ea02a459b8e7d015627c44ce89e10236058c5b48b4115ea017c00085a313be011c07080e3066a0cec57989f6983b2ec44fc84c303ad2e8619e89f28e9f30444fb44bf813a07840f189e91cfa267206fc0df097e1d3c4fc44bf81be08e400b84bf0416279c1228e90897f004c11c80df001e005c4ba828b0796075c0a0c4bf0a71037e0418239019e003c009809d13ca092c124823d048627e44f689e913ce357c73e89e1133a360415b828b058a277c6b289e30af614544fa8c1d01be0f344ee8361023627bc5d08baf028130764ba8c1c9b03279411c824313ce35c600b820a9abf27941258d1f872e27e264ecbfb1919326e0b98c7f853a27b2602c6371bd12fb60b8817313ba2f665fd89ec91cb119c1be89b48c4325d450b89f513e606740088dd513f2279c04d838f065627bc274862100aa2672310c46706722b4c47245ef8962092c0f181cb0bde18847494bb186fe0e0c4f88bb113dd2f2612a80a904fa0e6467b4b8b82de168401e81811cf2279c2ce80070cba09244f284c319552dde0b7811b16b636e40c0815f82be011a5adc16f007a0604000800300422da44f185c31952130c4fc8b2b86fe09345b04ae193da2b7e0b289e0959b077c6cc4915873e0d8c224c44906b51a4e1cb809d04aa39f4006871f15be27da2c8c11d007e059c11e85908893101422442a184aa2dda14bc0b5024e011a0fbc24703ed073612a8514838f0e544f0894f07d227cc4ee81c713ca130c25d89f913ee1c7c0ee81cd15b627c20e6c37f0399077604e8239048207720e6c163007a06042378337145a0e920e3c3e913ba0f8c4a7897515b627c40e38181039a27dc25a84b713f2092c48a89df005a019c4a441cd838e2b6c4f8839513c2027438f80b7039a08e411e81dd9cfa27a20e6c94f095e0fa44ee816302f627b40c08ba3122a279c15089de838f2b6c4f889e107d227740b1894f095e02441bf89f91aaa27dc05b8bec82f7357c0e640b783ba07844f18ae113d1027605b899d013a0cd404b873e816f027405b89f102bf0ce44f9409d93e602dc4f8809d06fa27d40bf89ed02fa27744f0817918fe0604237811d16562e2a04ec0b713e2057c4f0809d13da05ec0bb817f13ba31fc4fa8acd16d21724098c6370d11027605b89f1030204c40e389e1013a279401f815f04922f4c2ed829713ba05f44fa846b16561a4c0c54b2b812e028c17982f504fa27a214bc09d13ca02dc4f8818104923a2a0e3c0b713e2060404e89e500be02244ef817502ee277474589ec830302f44f04131895e04c44ce8343014a0cca098c131013a279412481c7052d04c6257809d13ca02944f984c1182227dc0f18b5b00022f6205bc0b715b62672081c13100b102de05b89ed02f605dc4f089dd18fe060457a8102830306044fb80b713da05fc4fa8bc902ee278405a834b180a277c02f809d13ca00fc0af85a31742278c5958bd2980b0e146aa89f8965702744f280a3048608f460240b7830227dc04e89e502be028c12480b713ba05d40be89df13ea278402f80b509822cac4f48c9d1a3e175464d4d1f813a279401f815f0cba0e144fc8ca1868a355264ec2f318252cae26080b713ba278405a817d13ea02744f2815f03be0bd45958c9b831611a44f94b2b816e27744f080b502ea277c02f817d13ea02744f28249007e057c2ea8b2b0cb902de260815f020e02744f2824902be028c2e3861f166202dc0ef89e918260bcc16940b7813a27940af80a31a6235745e380b713c630164f389e9043e307a0c0c181016a278214bc9ed17920a5c59c804a830313040c04bc982f632320c0cbc913de018c0c089f316b702744f281e316b627d419e804b0b3a16842df8c9d052e27b25e4c33f17912f66260809d13ca00fc0af8b5100be277c0ba8b8e97ab32941054bc9814a025c5cb4181813a27940f180a5012e02145ad89f5070227bc0c08335172f0dac1db4181810a06042ce84c100952d6e04e89e502be05f40bf89dd16b627b20c0c5bf010a) (q (ReplayFast.packedGroup 6 0x279412884bb1951020608189f113d2027405b808106fe0dec4fc89ef04aa39ca040c1c7031e279c12180610056267408189f1030227a4040803b02f62d820e3c9eb13d22fe457040b7831e279c0c98243005626744f5810313e206044f4803b014e0de41ca838f072e27d44f789f9016e326c0b889dc816f01842dc85f9016d063e015899d031e076c0ee418f820627c40c089e9010202744f581c91786071c1bc8395071e0e5c4f189f513de27e40c780631a32092c59884490bd907264f5810313e206044f4808100ae27dc015899d007602744f3806104862d7c5b68b3105a607240548379072a16e44fa84499936343c4ee41c993ce01ac35f81c913dd0b4e4f38061030200ac4ce803b04aa094c4fc89ed15c22caa0e4c4b713f213a436041c7838e27a2081c9e9013a015c4fb8389039227940818bc313ce064c15089f9010209f413b8253041a27b468685e70bd62d8c32981f703ea27bc4ef89f915fa26dc202844d13e9072612884bb19f5040e02b89f707120d140e48d2306de040a0e5c34b172d05ee5b68d0c82132ddc4f0410392ea34ec4f5408180ae27dc04084af1822029c13e408180ae27dc1a080808117076c0c780211be606cc2f185a48103015c257808113ca02144f88c7506660e5468f89f513de0dec031818105e600ac4ce803b049638f44f681730b72187c1694085895e17144fb4081895e0274128808519f5015e015899d0e3e015c257808113ca3444042c2510056267465480848103015c38f809d09622f244fc40578e3e00ac4ce800500ae078c0f489e513c601660ca8c7a80af015c4fc871f0056267404e810313ca01645e180a913ce02041298b5f13da17ac5a5861d0ca61674045802b17422672081c1030e3e02741988bb682071c7c015899d013a040c4f28251166e32a44f8410380ae27e438f802b013a01645e180a913ce02041298b5f13da17ac5a5861d0ca61674651802b133a022e025817b19190166125871f0056267404e80a702122cdc1ca838f13e227d44f7833b178217bc0b681730326277c4f689e7058a080c0c789e280af1c7c04e8bc8805701644fc8477011600ac4f1805713ca1eb446b4057820627dc02c89f90d2627a401589e303ce072c3198b6d047a34e2015c08b020627dc02c89f90d2627a423b80c913e2026417389e100562c944f2803f047a07840e586350b2a1a0c22489ed13ba058c7428c7500ae27bc089837b1459072e045805913f211dc06489f1072e278419983351d021a2465a408b820627dc02c89f90d2627a438f8005095e130c4f2823d03c2022c3018b6d039606340c78590811701644fc869313d2040c4fb84c313ca078423b80c913e2278422489dd13e611bc045447780b227e41cb810313ee1c7c04e80a913c201644fc826113da096c4f3869313d2040c4fb825f13ca078434186970c05016608189f700b212bc25889e5068631da0eec9e913c6071e1278b3e816f09e410681f680b3016404d80b700b20e244f889e1072a27d4235847b12a902de196873e80b3040c4fb871f000a016405b89e903c2079c4f289e30056065400c40b780b2040c4fb871f03ba278404e80c7178639f45db89e704a62794030819313da00fc05b8165068e27c40e7818116da2caa02cc10313ee1c7c04e847713ca01644f480c7176d016623b89e513c2142c4fa8d9713da059417a805913e20dfc2ff405981920d1c02c8113038d17fe4f886c50d862b3a285c10313ee1c7c0ee89e11d220e14341850f0c5217fa23bc10313ee1c7c0ee89e108ee27d428589ed0d0227a45ec86828d0311dc4fa89e102ce0e1408189f70e3e077404e80c71786279c5af8ba30bd6060432989f1068e2eb41dd450b870a040c4fb871f13c2027457c89e904a639f223bc50b020627dc38f81dd13c211dc4f482e717b21a0c22489ed13ba1a041bf89f113e60d1c6c04bd9820627dc38f80050c062db40e58d19031a16464f1802b003111de0638d34889327843418bd88117022c4f08163047a00fc08189f705ce0cdc23b89f506863602045c9e102c608f401f82e7020627dc04589f3066e04745168de88207040c4fc83491aa9040e61189e91c0a278408189dd02c60d2473f89e50892018c4f78c75095e1a62224c3490206277422489f51b0227ca224cadb13e206041bf810313ba00f461189e91c0a27840b185bb0cae39fc4f2846b0b2e0d8c2c8844913dd164661189e915b627c408189dd13c216444f9410392ea27ac1a4810301360f9c14c8af2991327a41738397071e27e44f781d7032a06744f189e703ce3222654ca1713ea0df40c08ca913c600846af83970c4227dc19d81e90092169c31b83a508ce27ca310c6211589357e650809d19f5285e04e8395142e09446508cfa942f27cc19c839512ea27a41f48a1713ba32346af859d0b7e075c12e810702de27b2688c09d176e32864f080cb171f27c45bbc9eb053e0a6c4ee8b7713d91a4611e85a116da1a4230dc2e70749171e4ee816f171d17161c48c10854332844fb41c9876e10f41dd4081933a0b9c4f4825113ca078c12a89f90962093c4f38b5f0bd6194c30e825313da02040bdc005013a0fa44fa8d11089a186c15b8405020902064ee8c8d05ce27a412889e504a627b40f1825513f212c4040817a821302740c089f10e3e0b9c59b89e8820b) (ReplayFast.packedGroup 6 0xdfc4fa89f90986285a024c049003600ac4ce8c8d026a1d52024c19500ae0264015899d03ae01244f481eb1a2a27da024c057013202745d884c313f1001e02489e51b2e001a024c01b0056267464680490036277402b80ab005626744f081631675012600d89dd00ae02ac04d8099012a00ac4ce803b03be12fc0ed89e913ee278c06589f113c2046c0b180850cba167402480031681012602b80ab0056057c4ce4007803627744f6816f00ae02ac015899d000a02044f2810900c2018c00389e713de06746f589e3009227c406589e113d2046c09e4049800a01844f3819d00c627bc6f589e3000e000400d89dd01be27a4024859d0b7e342a024c02b133a079402b80ab01360414024413d96d22ce46fc4109803627740b78057015600ac4ce803b0cba1754084801b13ba05bc02b802b133a27c406589e113d20bd45b34109803627740b7802b133a015c055809b012a001406f89e900b2278c01081e50b6a041619d8c1c81bf00ac084899c8103006c4ee89ed02de015c055809b0056267401d80811a622f940f181df13c627dc4f4808516c22d045b6800b039e12bc608408580c206f44f34081805613044ce401b805626744f0801b024e27ca00dcd9d13ca04f400d805701022784055802b133a00ec06f81db13c627ac14e89ed02ca092432e806113ce080c08282f3010904f602b8c91010104166ce89e50056267406f81db13c60204081c21f04ed037e6ce89e5003618644f080df056e2fec4f6816504920b5206fcd9d13ca006c5a58bc713ce194402b808113c2032c4f880ab0056267410189e317ca3574648808d049627b44fc857b13ea11ac22540859b3a279400d861913c20adc16b89ed02ca0b4200dc05700562674040801b1942279200dc6430b3a015c04089e1019627c4015899d010a078c0ed89f713c627cc19c812708de0a5c200801b079e02de2548be2810b015c04089e1019627c4055802b133a27cc19c8127009502064f989e91b3a279411e802b133a077c02b80ab010a0ce419e89f113ee02044f085c50bb6049c2578b42810b00ac4ce89e91b3a279434885d901030fa44fa89f313d200ac4ce805701562784093816708d2062c4f582f518fd015e06f8057072a2fb44fa4057810a27c4015899d00ae02044f281df05ce027408189ed1902279c05b84af16be2d2c2ce89f3193a19ea05bc10313da037c05b802b133a015c04089e503be027408289dd02d205c44ef89f500ce2fd44fc816b0e9d041604289f1016e02044f28057005626741f489f313ea0ce423386910c66186a081cadf01bf040c4f38069010a27c405b80570102279411e802b133a0b9c01d809d01be2d8403189ef071e320405489ed04b627e433b806313de0e3c04089e518221cf425889f681bf040c4f38069010a27c402b809d01be04141998c81015227b412d8676820b015c04089e5047a0b9c015899d007602dc1c789ef00c616ec32b839513ea02144f88c9913e5040e05b805701022794015899d03be0b9c59940df8056267402b808113ca0cd43484085816e015c04089e5047a00ac4ce81df05ce02741c4808505421c7c054825b13ce037c5d58ba281bf02141c4809d05421c7c054826115c10216081838917e6037c4f789f907120274081808515c232044f384e9010227940c980b700ae08f4015899d03be00145af85e716c618ac0fd82b7076e0d8c1ab8405027a0412042c0df13de018c0bd8173010905ee05b80570102279411e802b133a077c173859282e7037c4f7806313f20e2405b80570102279411e802b133a077c173809d096205ac5708592820727e405b80570102279411e802b133a0cd41a2869113ee19d4258850e81bf27e405b80570102279411e802b133a077c17380df13da040c63a8335068a27dc2e385e507d205cc4fa4103895e0cbc040805713f2037c4f680b713ca08f4015899d03be0b9c74589dd07d227cc4fa8173020627dc19e85e48207037c4f680b700ae0b9c04089e5047a3a2c4ee83e7071225d4579829913d5037e1c480b70056267402b808113ca077c04e816b039627da05bc0b713e2037c56e40b7820627d402b808113ca08f4173802b133a077c05b85c713da0dfc1bd89f913de01ac5fa40df813a037c4fc838313de3a245ab40df820627d402b808113ca08f4173802b133a077c05b85c713da037c5fa410380ae02044f2823d05ce00ac4ce81df016e171c4f6809d06fa0e141c089f113f227bc1308b56816f00ac4ce8057010227940ef8005013a25d41f383e913e627d41be8385070227c44fc89ef0542037c5ab833d04b6279c5e38b4b0b3a2b3400d88e91ab22b72040c081014e375405b8057020627c4015899d13ee07ac19d87ce816f020412f89f900ae040c4f8825713ce018412e89ed0472027c173802b133a0cd40bd89e303020cd41bf82e70056267405b8195000a006c00c41818056267402b81eb1841040e19f810282f700840f280490b4a165413641038102095c4f3825f13f2015c173802b133a040c4fb81eb02f6278c61a85f682f70654040809f000a31ea081c4bb182d02de6f185b4810302044f8809d071202a438f8b8513ed020602b8263013a02044fb871f01523224015899d13ee0cec02b81eb065a1f3a040c621097602741cb8cfa80af00ac4ce89e900ae27dc08189f10102))) (q (ReplayFast.packedGroup 6 0x224c11e85850a86240c47588e7101613f421681f50d12215215dc23d0b0a0aec0fa88db11aa1a0c67f88e71cd61dfc0fd8854847b23cc15d845b1126236c15d89c7086e23ac16981f513ba239c21689e10a420f246b6841b11e204ec1a884f50ce21a5428486110479278626888db057623ac4e389dd11ce10b46c881f5186e277e27a88f093bb10dc65b49c791b607d44df88d111aa23cc6c886831387317428f8de6937f33fc15d495388b633da226c50518c50f6e218844d0a3a147c6748d4c84b3082c70d82590afd0aee46d83db0b0a39c41ed82bb0cbe237c21488eb1016215427e81b103ea080a32fc5850a86240a2a6ce6b0efd0f6e46d88df09a20f6c47944eb8a0a01f411a43db91d610a40fa88f109ea2dfc6818d90857f0d4c27542bb91aa237c47582bb11e2236c72c83530cbe395427542bb91aa0aec46d423d847a0afa15dc91105a607d444988eb11be23c4479848906a60f042188c5d12a60f6c6c7854d057526c663e85388d0713ec47541f58d06310c0fa46838ac2237a32bc45b1b5d131607483f10cae0a3a0fac563112506460a38682804b0094109819100de2e240fa41d383a61312185c58f061526b6202813e933f140c60d499d8ac233aa4bac07d1253141411b483b8a0620ea226c4fb089923de0b3818691b307944e1488184b2178a43bccab1aed0f762b383dc8efb123c0ca84ac89d7361463084ea88f311e43be44d190ee134447584d70fcd21de4798e190fdd21ae4ad8d91124d213e0aa812b1641210602e806313f920a606f82c716412026134883c8f5b018402e806314111d8e2c38c828e9f14e41e680188d8b0fbc3ec46c391961d8c46743a586fe0e92279c56d09e60ba46fd8bdf0afd06fe01881be8d8313ec43546bf9b622ebc02246a380d230f2052c097014a0eea34bc54717f91a4e4a78ae68d230fcc1f788088d1306c435e468381de055233fc67f02a91a060aa815d087226aa022c01f016a0484022467f9a36053233dc5891a4d19de0d78d2b0996319233ac1a916f519662288d6a8caf182430f46538ac2158c420464b81f20cca321c94f1c8518ae29d8d32801b003419246298a92133c2a8462589b6273a310c93309ee23ea30fc6590c46060c58c88f708e1187608e899e8c3713dc4304619916a13dc44c4605813e23a430240b7807202da307c05f080e0e040494605969a26fa301c0ad199117fe1c1860485f30be431186250c121a1c62345f9889e0f241f545f78a6a09722f7c28719e517b65208a371476289c33f89ac8bd70d0425642498f4213d43d242458492091453845e581e2313a2f1c5310a6e2f5207cc461191503c607880f9003112c60b084b08b97058c5ca45c7885a376a10dc4f9043517160b18b66801f005c007433b83be327a010c33b00410b9e06582e68b77163c68245b988ca04f22dac4c31d1909d606582748b4b02b46fb4595803a38ba0e4c5870391164e21a8c44851301744fd414d82ea0532100c2890401145e2b085168b2303445cd450f89ea2872285c5411875003e0078828823304644d844c189ea36ca25fc2851be10ed619f83b4806b00d458d44b1815e061a108c211185112be01a8018893713141994387870e2e5a010c02103d237ca17fc2ff0aed126612d8c3088ef03ec0798d56889b10bc1f78c56889710b471f818a8893116c21a8dbf1889102e481812a8803065c70d438d83a6069a1bcc43d179d0d5e2828c1a868b14142bb432d8a8a28aa183c13b08650c16177857e85cf0e341dd42d5835606b444142d38a7a14fc46c42d18b0a39aa12ec2a70552097470342b7949e28bc08d89c08543370462742938a121e22136c53b1701095e16c8d50847b0b3c2c1421f835e080a10ac45b1b11080e2a0869d0ad21994307840b093107ee21685411b4907760b181868397048c5f541c988aa071e288857c837b005c72687f5064d067615783068327366c5b58296805f05640178156831f1a6c291849682df06bc0b7829283170fbc61b418189ea33020bdc54105ed05ce0b98a8d14de076c4ed417390ee271c0f48a5e82df336c24d41298aaa04a42e5868c82d7367c63d415f98120bc42298587087e341a09ecd03127901260248a0d1406083c50541098ada0c12082c90509f6250a081c1791641037e1418c7c813b2e7c14640918a0a04aa047c84f1c6224a2042c5610a7e192a040c5051101015e1b6835a80930124547821314cd012610a821114c100ae2b7815c803702f460740078186088464a4005809200144f28e9100ae032c4f8800513ca020400d89dd005626744f0811b000e024404680ab049a2d6c4fc80450b3a2e2c351400593d6006c4ee802b133a278408d8057015602144f18021000e09244f6824313ce0204002809d1732277c1628d1b16410216003824913da08f44f482fd0486040c4f34081800e00ac4ce808113ca08f4124824303b627a44f689e713c627ac17e8102810327840038057012a00ac4ce809d1b2e27b411f8e8f171e27a2024c9e9000e08fc4f6823d1d05001e003808f0036277402b80ab0136026404a802b133a01244f2808106fe27e44f0811b167612fc5b789f68103006c4ee8057005626744f880cb13c219fc4f44049811e006c4ee8057015600ac4ce804913c602044f880cb13c227a408d8d211bf10206015899d06fa) (q (ReplayFast.packedGroup 6 0x17e608685f890d721ac46d477791aa1dda338cc4913cd0f1e1e38670940725d4275824f17a927f64ba8cf50102065c03480391bd60b2c3ce8daa831f154434286870cc2063a3aec43902961d724fdc06900ca08d24fccb23138127de310867293eb36fc46e4705999a1c124f9c4f90ff5210e5918c23046d20fe41f842d108511661e284591ab51d9e1ff877e8ecb1d941f78766834b122427a81af0349237e2468640910308d46d682368fe32c4c04047e18abe2dfa3d5c7ab0f6a06b43f846938a92062a2efc46311bd13fe27f84cd886213320d9c5df03650f6e2468692874b0fbc1ed42d3888a0b4a05fc0bf0749084605682108023005400840878112021a1efc3350fc1062605e818881b70f7c06d40f1999a03c242bc43918a921062c388569047017c42042c38586220210bc541042d1a662af8cba88970fbc225418f8a7a063a100c03b16a1062e216818a837b005410041818abe0602008c0110379021e0438698903302ec73d401b82ce006a207c42b081d06260b381888d7b158c35e46918d22208a403ce231c651a46403869107f22062484c4ed1b0a240448449f180b227be3c3885f16fd278601b8328938714e41ef835892ab1c145bf486b8a9621aa1ffc3f307fe1e3208bc1171469132665884c888c32ffc23082e085b30b6415049138aea14e406c8ac291e307c416648d5885227c213fc74118b21cda114c22904fd234628f867290f3364c499426b84d621f23e0c5630abe1f02204c3c10811217643c8868901f37fc432843110b920062818975046e01e419147a387fe0fe43cd457b8a8a14041bc451f8ac6157c45a44d783561f3a267c033184d133672389c289930f246ac447f8ac6157c40040df81be0ab2195ccab13dd04d630d888880b3016409a8e270f7104d61978e2900b3132402c831300b21c7c28f84d700b2133419584cf0992016426688d512aa0c3c23f8ce101ce04d228fcc0905de057a26bc4cd11aa25543d187d91b9e1d52267cc0915a60bbc28a447f88fe133c6f044cd865e016223fc96309ee244a0fac3cb163d016626684c90a8a1c7c02c83c303a712fc4df405983a601640748d871a0638e20e9c7d909ae236a02cc1f503a638e4407805883a70434264871f098e161c22981c90ec6215c0e983eb196e15d462841f58eaa135c3bf41d388a6161c23f40598992016424684c703a629740db832283a7074c46888391bce147c62e850b0fb206ac41041d38abe30e40fa40598e3e132471c8545091a206c263831d13c2287c4748949003206a402c8e6906620f9c4d481d3032e0d84156857b05d226ac28588f11c22291c54a84071531203e6c8880e8903116c24049a38a8a246c24789a28c7b10fc31e47a58f4a13e43b047df8fbe39d449349f188622412478c9f109ae23c444981f3101527c65ae87b0826b04341a18134939f393c40d80588bdf0a142f740db81b62122241c9cf0aea15b419f848292ab2554362c6c50fc52556267893192aa0fbc49849ef83ae094411848d593d6133c498842d12a91e8e26787a3110e24c446a895493d71f8c21687d891df2af43d840998132029c1dc44cd899a1f3c26788ee899b135c26687ea91a327ac46849ed8aea05724f5c4d70fab1f543ec49bf891a0c7c4df486b87f221aa4f4c10f0559242e077890a93cf23a432049e5863e31224f1c5350331278638f84c70fe906660cc84ac93bf2c2c06c485785e2215a078c0f118b522c62b188b0827304dc09c80f500a91f5621684310fa927762a383c50a71271e7288018937f151c55f894891d70bbc05441bf846206fc1194455865e13421d4c763075110f667b83991ae90ea62c3843d08aa0ea2264c54b09a20cbc26448d5885a373a288c5130a2202a21a2c2df068922c62af88b090a7045459a467b80fa11140ac466b8b1e0c2222bcca50411115622b847c875f07cc5744345855e3542150ce210afd08f61a28853047a19ec2c484430a8e2354150840b0b76120c3358455075e34f246ac4430a8e162446a857691bf118405448d58cf6088c6fd46719a2619c2429c8d5047a110c1a281590542214c079858912a61a22338c6710b01235611e83450542110c2a3858906ea15da42bc4570b01071e23081c690a7110c2a385890aee0dd40ae42a1847a110c150480d85be0c22344c9ab138a2c82338c59313550d1611e84430a8e1a241a285850ce2102c15046718d1219c41a2415b82b602a45e5843c8f17039c6354689868a161473588bb0d1223ac1a28585047a110c2a3889310aa1dfc47381830f16240c40581b116f6182431185f10f9d1e2e150823c8ec70bbc3b14345847a26bc268823d162e08f41e188f30d120d1433cc8e707fa1dfa1a2c23d11d6154c07d80f30a8e0c9433c803500320d14341cca509d519e61e180fb01e6151c4748035117e14e46ac8ca5090a1a0c27584970f1619e23bacacb11111a0e341835511e519e633c88568eb72f741184689887608f2341c85716f2214a33cc1b1101911462688998887b10fc3ad423d847a236a20fc43d196d08f622885850a8608f40fa867908162344475841f10aa1564263821f0f9d19e611e84510ce3161433c445191e623ac228823d1886239c46f89df0ee91146684823c883f13ec46a434589fa202a169c3450d3d0aee228835d083d08f646d89bf0576) (ReplayFast.packedGroup 6 0x3c2a28317118e0b740458a5d05b6312216ec00f062e00bc185834b0a06231c47481d105ba123c624810b82160ab41778b0f0eb50b760078317005e0c2c1a580591a06155446388e90d0a18e42a28539077e0b7442f83d50c4227c216ec2dd001d0c2e1a5800f10560ba41858dfa877b0ad4138434b801e0c4c68180590a7604ac41c834b13ea217c3c3869b04da2c34290854910ba207470586928697340c02c85550d0e04ac1a5883908fe207c5bf850b03561f0216ec4230779003e017854b001e0b744d7831f0a8a139452e8c49162e0b6a16ec00f1a06393416e850313b220046d6823485bb0ba46fd83231bba0d6403c802b0541003e2418d030256152c27282dd001e0d6c2d7844301ee30fc29984ad0ada0f1c0ab400f863e3334474800e85bb120c681812b107201642aa82dd0d0a1a1c304831f11d2003c3c3854e801f003c62489dc8907340c435802f04ee152c2728d030256393410480590aaa120c343847f0092317c46e45af8d4e118a12ec10f04b9153e29d8b7f112a1bf4408891d0fa5120e2aa88d313e10d2e40787f3108a2dfa163c0151a2d022e281820d066a12541a7834b056a29ac4e98ab101162a040e8c1d10655096e14182e90afe0a8412d82c685b7043c15a85e884e30ba443b8dfa846f14ec72486851c96153a04bc5630abe227a017c02f046e123426d83170c4a29742ba82710256025c0e182991776036e2a288e9122633ca04bc5750ada0c4c2468545033a339c4a488e901b6244c0ab84c9012d09c626d8482846f00bc18982df05b608dc138858905410c2e0ff8812846f00bc16d85030462337c11b807919560c2c28185eb0a6a27a44d8430b83fe0b2a16dc2df06160b6a06fc14d01bd0b6e33582db00b2254c3ef8839025627ba1dec31707790b6e01782db0a060abc2a2810d12d617a42d742db805e16ec16d82af0a8a04344b585e9009e16bc13c8cd68b7716ec6f645e98a6617da2ddc2af05562c546a745af869e12b2017c54b005e0b7c1a285af07f61a9c2218c4f01e6045a2d7c66b0e2627342dd446387862c7c08bc31f0ce100be2a2802f0b120b7c6ba825508c6267c13c8ba50b1e045c0618d5112a61292231c02f1aea33dc12a84630a0609cc7268143184a01942ef4143887a371c0a18d3c88c700bc6ba82550b1e15141a28cf705be16247108279091a030c4a98463103621240aa458f927604aa267c44301f60572252c44305fa05640ae80f310510ef647489a2871b207c2aa86850c7219241ea893311f62b1c490430b8b120b7c6ba82551c410446540878114962a442f48aaa805f0444246802f0a0608dc66f807913ce0c8a017c111077a00bc0958059034e0b7641c838c834f12342a289bf022e0a62017c443091a15141858caf0cd60a5416b82dd0536070c0d38cbf143200ba22bc58910190ef6267812b07790f6e45587d4877b276458183590d010e366668a7912a90a66142838c822f070c1de820908ae068c71b41118a96044408b8503046208dc03c806911d2201c6ca84e514ba26a44d88b0f13d1045e08884430a8a045c095858905be35d41508577146a027c12f831f11d20a6208bc4430b1e0c2c657866b052a0b5c14d81c3022e0a662a2831f094a069a08bc5450aed0446400854b0222139402c8ab48223133c09580590a960abc1d984e515760e7427283db1c9a08242ba8545160633642528c19022e055c14e82990222246c41443db89ca15144ec84ad18a2306466c83db08ae0a7c2d749d980660c8a4cec2df0541133e581899d1092133c191499d855e0c2a4b5c2af1435201e28184430a8a201a418c5891835204e18b82ca900f306c4b5831f117e07fc11882ff100d2046409842f084e20423ebc7e3085e1f5a412c31f117d13363f98861099a21b240acb170efd11fe095847f107214ec4188cd51029204e412899d102526c6281848f189201e461248ab94d6274c0f28a9e8ff3140c11b46798f4619e23b3c87d07f2215233ec67d0c0513fe29d84ff0ff223ec4ce892089ff352448284ff104d074665581d10eb50ffe3b383ff07ee236a44dc3f31a9116be50a89d9144a2a6c5458aa50046077c2d74419982610640404821906210b4410480990121fba0d0c1a11892027c0eb43e590f60f94156435391360d4c45541a7834e14e20c0c5090301231e0348065012a027c66248bd802a124a0d3c1a7157d202640488ce8fb722f44668353118d08a601882288edb0ff43b647d38fa61f6a231c4631a2626c2520ca410fcd1dbe1fb876e8fd70bf415046938fd61f8c34987d8948313ec3eb47d3884e10bc3e94a3b92ce13d44b04a378a7a2f8228bc3530a2d28d656881c30afd28b64d58d130b050f961f2829d0b01051622f8144873b0e743bf4899913210c44504a2b915a10b44504a1d9cd224f42148926925f14f45764925943a20f204bc15d00fe025c59048e191c2249449747838f0613ec3d04a278a7a36ea50bc5610ac622aa3b0ca170ec1287627e8960942f13f43d040a5888a0dc40528b2e939b032c1c583b6822f289408b89d89373367c00c468180561a04184439d8f360e743c1411f9502047c51748d991b227344dc81df14c9236653b88d914b528360578b4484272964502821314e1282e1ce891891ab2bc4154453f8a7e1a7433284970a523172435cd9110d5))))) (q (q (q (ReplayFast.packedGroup 6 0x171c635867b01ae019c03d8975014a0c7400c81ff010102964ba824f0cf601ec2a2814b08322f52040cb93164101ee03d808118d619ec06b85c680f70eec04084450a8a01f428184eb063231ac33d80d703b601ec18780190c7a11340ff81a309ca125c59080a51b52339224bc44509910eee1dd808180d602540508caf01010eee24b8c6b01ae19ea040c081061e0eea1d3c56f114d0c461d383110fe1188e2a0855f0d3214ac575461f8a8232e21eec0b5168d0a4607483dd052118766aa8d7e8c1f2a2455181df13ad18160308c008af706ec4c184d789ae1eca1bbc7c70fdd001e00380cb06ed135e26b88851bde1ff226bc7e9110a20da175c5450b12380a12bc25711e6016412b88f310aa0bac449828109ae06a46978d0311ce21ac1fe881489af0bac449825710aa08f4479800f0c0a135c18c857b11b6239c3c58d868c0b003c1408d2f0632340c43544d79016135c42a42eb847a095c47986ff05d6003c2bd82e91bf60c7416581ff02550bae11e85451bf60a0c30287090b0e140c1758c308c0b37ec0cb8dfd028e08f437f8019036e04aa2a7c5691ba609b22a6c4eb03fe0b6a12bc25710a913162a781cc84af13144498257117634242a642578562095a2a6c5850a9a239c2c284c511260ba42bf823d0bee236c6fd899f160e37922fbc42d01d20fc430f852d8c1218e429644c58b0a21541408d0311ce0b443bf855b0bee22ec46d842d098917de42a85f710160a0468188e70f9e382c30486230ab624e445d45f7847a17ae2c2899e8a5b0a3c29683d68bd309a40d5821b173e247226dc4db1195179641382690fb9171e0db81b50031012e05a804a8947128c6b9450b8a160572130c2610f6a212c0d58802869f0d3c60c45bb89b229722d7c3550ee90f8e1f18af28b1f150469b412587c6066a08cc9a5024a163c08c8123134d163e092861d1341153e0538ba88a43094c6be450b8fee00a227fc71f00d601a46b4874489fb1c3c27b874289b71f9c1348834899f07fc70e44cd83fe02ca1a5c317069633ca24bc9a9003206dc3fa425d91d2097400c434b821e0d2c30281d6854f0c7c55f40ff81fe0a9a155c48b0d3106661558b15189a235c29a84b9033112461e28490878f0f1c32144918a8e00e4700416b82d612b2241c88d0436233223fc7bb09c2299a22fc27709a2139c533445d92b61166216893688a70c3448343ff9cde21f21edc8c9085a23021eac2690ff50e3644481af07190f1e1e184bf0bc906b60d68b530f6106b60d681b10f710ee61428e51117d0ec627e87b0871b22240d887ae85330a643a581af0ead0d2e143887086170c5445f42e392b610bc48c42dd8ac6157c3b842db863622fa15fc87f085a21ba11bc4970a4a08dc33342bb92b6282c479429983621d32139c4fd15dd098624a87aa846701a40328232846f18fc2e3422b83fe36320edc07d088a31ac0ed81588447117417141db81ae212203dc0f500f507463b283f707fa21920d3cdd110d906763b6876f1139063e0dd802482db13f43fd40f18a8e0f1425f80f0828714ec0c7851d0a36330a0a0c62b0a36149c58e4111886a1162059c491053101460b6860e804b003c2c48cf708ae076c0a082610886306c115882f001e016422b81db028216241308c1b0456088c21e82731aea09540a18cf705be06740e8823707722f24252806700a22ab45368ab31526293450880b30049014600780591aea115c12a81db028209cc0a18cf70b120b7c0ce81d1046e2f240338261183608ac11184a5099e014417984b9022235d428481a70e521d0c15f870e84c3115c00781db028209cc6ba8255028633dc2c482df033a177c00a806519ce15d44404237887a32bc420879e83a310e422f81d1179105066ba825505be09e42838ba50b1e030c41889531a0227840ae884f02aa19fc2b9828701c6050415641db9aea115c21e81cc83a3333467341a792a20d141fe87a082bf333c3d840db835620d2066c6850cc23614444408b930626240ed8972809f0ec402780cc805f0984184400f805e003c04580db063e231c47488de81b7036c007808b0a06189472689d91101036e007848d0116140c3128a5d00b215141418cbf1386210c1df832311ea0ffc0198857177a309c09d838c8117003c0458313091a036c6f2815f034e072621d86a682bf003c0458059091a379441c81c90f0e057a0e4c00f02b6022a0afc5550d0a1824343843b0a9d056e2a28ccd078a074a06dcb170117003c0af86250aea15b426d808b091a00bc02c85450a9609dc15a8a6d1542099451a8a93041e036c3ac881b038e1d8c420884902b5036e2a5808b005e0ad402c800f01b6057e04583ff0a96022c01782b5001e09dc02c8c1902be0f6c13281c882bf022c02c854b005e0ad441c8265046d036e26d8ab48117003c197808b03a2003a045c00f091a022c18b86250ada057c51a829901b6019c0328e4482bf0a0c095882b05d6057a0e4c5550d0a18e434384ff039210942aa86850c72184c32c82bb059e04ec44c8d830999022e0078839011604ac10a89f0846f08dc04b8b7e83a321ac045c45315a632dc6258575096e3142007c00f0626022a085c0790469022e0458d030fbe0d2c281802f03a2003c18b830b118e23a416d801702150b6e1a5802f001e231c67983411351022e2a5802f0696) (q (ReplayFast.packedGroup 6 0x1f12064c9c114b20d8c0108a7510a209bc2f085a7140a18dc1b883a114fd02de540801b016e2a1439f89c1067a03243cc87cb0f9a0fbc2ae87d0819309e40538255093500d6540801b013600dc19383230a02019c06b80c50032261c222814f00f61edc2bb83e71c1e329c01a82130d21031601b80d7027203f204dc021013629fc54080c50192047407b877a823b026c53f8a81019711bc52740c980360ce44e0803700a903161a080c4818f2d3c51740c586260cbc2ae87bb1509026e04d801b0769026e00d83891c25024e0968b7080e72d3c51e40218042293a027c36306410086089801b034e27040108a2f022a2d645104021834e270400d8a8102462d94510401b804228140618a75009e2a0c52780c514fe11ac1be80cb003630142ee401b8042281403980c314ea013c5418a4f018a29fc00d818905ea0a8c53d4073818a29fc0278a83149e11ac0618a750182032c055809b145e0adc0ee85d90bba168431b8073017e304425b8a8680e7270406585a5009628140618798809f031453f804f07d228bc540837f150e2dbc54280cb00e6270408f8093149e1724237864500b2100a027ca8100e6013c00d89c1018e0a8c51740c7818a29fc52780930b9218dc6b040938b96293a027ca4f14f604744e080c706062a0408e89c1018e29d417a823f02ca032450280cb018a29fc237809300ba283437a86f3009e1a9208ec1650192281406580c514fe0074540846f019f0a5c2d185db1789032606580c514fe02ac06080c3138229d452782f502ca2a0406780010191033e2378127176a0a5a064c03b1032068a00dcd63003500860108a4e809b0dec53e402180e6270400e8a810036032c0628a7f08de0a5c093859f0b4616a42ed84b1147a01341b183650041024e08e808d87d228ba039c0cb0686095a026c0ab00e1011e51e802186be29f200dc0c514fe2a0c00d84671501006e541801b004229f40238a05018629d41208a8706da33f2023ca83018a29fc1be804d0b5616c42d08637012629d4063804713810136541801b004229f404a804d1382031c53a8a4f048208ec5438a7119fa0d8c57e80731a8210dc52c8a21083a065c257404d804229f404680c514fe0df406580ab008e16742d386510c6e2452023ca4f003a032c0264021818a29fc1be80cb008e18cc31885a10b52008453a80c3018e281452789c1003a013614b8a808043032c0628a7f130e08fc120823b14f62a1c5388021140a0d940398a59032e2dbc01c804d138203240928a4e8193026c04a834300320ccc25e80d8809b0cec2ca402194e2031453f80c113820134542802114b2089457f404d96de2a1a023c0cb018a29fc055839f06ca28140618de914e9006e0628a7f15060df40268a050182030c53a80931382293c0628a7f019602ac0d3803b0c6618bc2d0801b0002011a049c0cb018a37a453f404d818a29fc541837d019602ac02e804d145e00f40b88092809b293c541816700ba031453f837d019602ac02680938cba024c3178405073e0d8c1b280c8809b032c0628095130e00ec4e080c7019e0d24026847b0d72257419783e703360972067c47b0df5032e0628a7f0136261c19a8a8106720cdc4e08a85018e03045b78a75140a293c543846f048206c454180cf02ce2bcc06583e7007a28ba0d8c0c514fe2a0419c89c1018e29d419b8a8516de2a1c120837f149e11bc0608a0500ba02ac1f48a2f007a04740b18b46819f031453f8a8106722704016809511d1032e0628a7f06fa0174055859701260d8c1b2840501930d6c53e40c58156032c06280c9140a270400e80cf150e06c410080470c062c1410dc33d16de2a12100c59f0b52033c54380c913820314502801d019629d4055806f0b6608441068a59093229c20d8c0c91382293c0d3c127150104966a08a20819f0cfc0658a75048203244e080c5140a007402e8a4f130e2a0409381a707d228bc067838314fa0dac56c844f0765033e0b180ab012a08046a28851019e049463d41a7819227045278a81024e032c53a824100760314502805d01562a0c234838502ce2d1a0d1c62f1ac104264bc8576813b150c2c2840a800f0ffc003820d0256027400383db1456069c2f489ea813b207c4f582eb013a068c3cb83fe813b0ffc04e845d0a8a1634701881e813b068c212809d18c6117204ec45d000e06c4106812b14560a040d381f3013a0b3c2cd409d813a098c1588108813b0a0400381b1013a086a0d3c933085a255a003c007103d023e10a832f07f5001e1dd808f08b2001a047c00710421324216856710da134c4f540078776208426484c5000e25640478c4308320afc14087e50a1d001e410800708022872003c8210992159c003883f09a61ef2003c3bb104213242628567000e069c1aa81458352125a003c3bb1042132426284250ace0f242268007035216bc10a81d0800f088c0a2850509d625d40f88bc3000e280c444867b0ad613044db87a6889b13941aa81a909d625d4226824f06d22f52272c78b19c5132603d81a2898b016422e44978f1611365be86070c220a0427581f1058204ec33d4419914610b445743bb87762082200c14b0cf50eee32f881e83b726a426f8e4c834724b42168950814b25d42008cf4810305cc26287c680f731ac33d80d700ce01ec2e384ea80f731ac33d80d700ce) (ReplayFast.packedGroup 6 0x28840108011145e04042e18af50bb2168c0118239010606141798adb1382009c0224023801600445178003144203440118335006a29f41c0816700c600845a08d45016a29d456b89c080232b6c4e0802d147a019c0ba8a81007600d453e800b0702059c0318021003611a41c4801107b900b64e080b50006288401d803514fa002c1c0816700c6008420386bf1b62174c2e68bd30baa08e40c282f3004f099c6098a7480472a040058167000628842348041003b007c067400b806a29f40018a2115062a04005837b070629fc5438023003a270400f82970b3a16fc1f48070803b2a0c01a8a7d00160dec53f80030039008e54080030436270400ec09b16e1002e5408a8300462a1c005821b1382007402a8093140900760118a871502002c10d89c11506015c50283e900e5002e0118a87001629ec0b28a81150600d453e80630006288400d80271382007c05a829700a6167c2d1823f048a16a42ed8a750d4600b400e8a0508de08844198a7e804f008c543800b14f62a0c001801b009a00f402382450d4605f409b8b7100062a0c02a8027140900f6541803d0119013605e8adb14fd011e0118a87001629ec5408165006a29f4031865d0baa00845a3804d17d6119453a8a7f069a0b9a016c16500062884010805519ba01340c2820d14ea0bcc13a4023801629ec0b28a81006a29f40318003144209340238a05004602bc02a802d0082014e01d8098805b000c5108047140a02bc0058a7b049a05945408a83006a29f4031802d138200ec5b08591011900b619a80031506006c016809b00a5011e5408a8300de011c04989c0808f006c19c804714fd01be0058a7b049a0594540803514fa018c0018a2100de270401d801f016a0266593829680df2a0c00180278686009a02bc3351645002e02b8041150605fc00d8057071632045388a81006a29f403180031442008405a800b04362a1c1f48247127e28ba005c0b50006288400f8a8302fe006c02b838b190229c454082970b3e16a40058a0500de08441068a7504a6307a005c59f0b7a16742fa85a1016a000c510801f007605fc00d838b190229c4167803514fa0084032883317ea2efc5fb820d150e33c411c8a7503ee18140fc8c790016058407540579502000c510802114fe11bc02b89c1003e26d202bc055140a2a0453f846f1506024c00d806517ea2a1c0bf839500ae02a411c825314ea02fc31a86550a1a0d0c5f9409380060cd4013c09b004d015e01a801b016205fc6408cf0806b00d402b8a04806b000c00d806d149e024c02a8a83006a28f40bc8b571a96309c04c4035949e000c510805501a6058401a85d715b2173c4d6409386a2024c0018a2100462a04010801b015e059c2348bf100aa0d8c1a3838f076d024e5408a7d000628844e0801f0042024c4728a7e8127006c19f838680ab000c51080230042029c04980b7138201541b18dbe814f00840018a21004629fc5408a7d06ca029c4e080b7803634d2053c33900a9026e1f4813680af000c69f803306da0ca4035809b00ae261c3ce8c49143d026e1b688fe81270cd400d809b0e7e024a04dc3350036026c1ad8413014e0e1c53f40a787360cd400180a7189e00b4191409b866a006c1b5873f014d024e4e08093066a026c1b580a6813731d400d835b0866356c62083b506460c842ba8a7f00722e1c00782ba81270cd400d8a8106722b8c53f4073945e000c51080d10046008408085c10b5216f46a080ed06c60f3c016834d064501c60808a2e806b000c5408035138200b41a68d42806b000c5108161039629fc0388d9b006901c60b080031442034c51785910ba204fc2028ad8809b02ec5e6404b86c60d94191803314090076010817d013628ba001c01d140a006c001804786e201c2020cadb1381000e00d80031a6a2702001c01d140a293c0a78a3d02c2000c232802114fe02f40c385dd0c6e17642d0843f00360104023804b1c2a29641168d79009a08a43cc8341181501361b1836d009a0e7a023c09314fd0076001846500e62704527801d14fe024c05680210b4a011c2d18a830bb623da00eca4f00e627040018a8100360074038c33f1925007600e80ad130e0d8c1b7807108ea16b454185db1b35029e53f89c101270ce4540407380e6000c00d806d087e11ec0ac803706860fa406280f700a501ce00180a700361194010834d01262dc451780f7149e07742ec85c3018a01ca053c0af149d026e0ee8a4e80ab16940568c06802308e4054400380060cfc008400394fe2a0406580110686270453f8a4f00062a0c5408011066a00840238a05029e28f40b08beb0bb2170c02a80c6808f02f4010801d0b4a167c2d185a90bb601c464384b106c6011a02ac003006b0fa45414003950229fc008801b000628bc5b289c1149e0cd46cd81310bb9000e53f8a8100220cd4010817100aa270401a85bf16d2293c001819280ab0d0c0084035866a02e41be84671771004604d803706460c9c222872b013600dc193832300f60044448801b01de323c00b809b006e0c9c191807b004200d4250848d118604ac1048c7517ce33c43a94035930e0362008c09b006e0c9c1918035147a006c00c8c4900aa01ec05b801116de2a1c540818d092a03240088a591502006c13c80a3014e093c12981bd182229c453d8e0f05721a443c7888f0356))) (q (ReplayFast.packedGroup 6 0x37845754091812202643f78585012202643f785430f72024c07387c30502158c681809b000e240c4778aea8137024404c87ef0126111436380f30a860f0c18c830d0ab2271c25f84e281331f0c04980e70f72340c3f18d8700b21f6467180f707fa1d52048c09301ce1ee468187e30122026420586970a861f640038cd10fdd02666818589013202743f740998f721f2404980e71a061f8c2a58d870fb203dc3aa82b507fa060c17c82cf0506016407f81288127024c2218c4f0127340c00380930fde1f6436280590aaa1a1431c809b1a52026204dc7ef00b2155434286090f721f0c30f8b7b0352026c0078a4081371ee43f780590f86139447740999a921f72049c7d90f72340c3f185850ab61f242fb82d10ea902362158408810712342dd4081804e222a03fc705000d01ce189846280e314dc1f2406f81c628b202bc48d0a8a140c4d480411b4101562b783c680a714ec2a74051973a387a026c4f719a5012e2c2825a80930ad446a40478632003a022c58519f20ba414183e4808300e4256403f8e461b6438586eb08561af201ec353116d008614c8020807727141d5403580b21542013c889004e340c135805910da00b443a84290ac214ec2aa86850ce600ec30d402d9a0622242af802d026a0164013886d10c210c41358b7e805b009c436802d04d60fdc2fc876a805b00b401a807b040900d602c85550d0a19b430988471112157c21b802d004e21b403d803b0ff607cc240835109e21474295818b05820c1c43e402d9106319c01a8257065e221c6e28883005a21f4633803504ae0cbc44384870d0a19846a6841f10c100d6013886d07e6155434286611b922222016c02710da10b41f780591112362c3f0402780b200d4441802710c210ec43e842f005a1fcc01f88470ac600f201fc02d087604aa016c027006a220c00786dd005900f65bf83130ecd00d602c843b10fa2c5c3b583fd019a1552016c1b51049009e01a887519fe00d443a83191106222402c8547005a240c3fd82d3108e21f401385550d0a19b414983ae806b0c6444480590abe362c21d887d004e109c5bf402d8b0e21f401e80270b1201642aa868f0c4e1a14336884d0ade00fc01a8875078a2c5c22d876b03062e0c17d82cf04c600b201fc03d188600d443a403d8b0e09ac01e868500b2155201ec03f10ea15842c380070a7600f201fc58704d6001c29d80591886155442386850ac600f6339803b9112362c03d89f2806b1614445830d006a36dc18c8882806b1614445858710fa009c2c4884d162e1dac0c184270aaa1a3432d8471088e11cc1cd868f0c4e1a1c2b0853b0d362e0c17d82cf04c622244fe89f2805b211c2c1841b0a1202941a888890ff627cc277402788ca0c343b3401b9766006a011c785111500863af876903561d4200fc1bb04ee007c26d88350fce220c0d5802c803f008400f81ad00461fec4af83548047007c0108023035a06ec13b8027109a0f54016c47f065e117a013c01f0042333a011c15f0f71008602c801f907a09dc40481bb09ae11fc22f8a63056a007c38f8c691302249463886c3004210941d4802280431fbc5648ddf0d7a07c41678c6d1171007e13b81bb1012135c4c0845f08fe24940108961003e10943a483a8804309dc0dd880909ae298c15a845f08fe008c01089608047001c0788452804309dc0dd880909ae2604492801f8406222a00ece0912ad006e2c4827905c23032001c01b0022151400183e70335000e19780030695006e00d80030bde0aa2001c01b00060d0c033806900b60194035871f142227545498aaf149a02b4121801f003a28cc55c816901aa17fa00fc10d0686006c00180690e3e2a4c12189d500ca28440568067149a01ac557803f1afe007427f8d6907d21acc55a8ab707fa014200ec0a1013e0cbc28a401b865e0044592809f032a0d2a008c30f001e35fc3f7832f0022007c284801d1afe0c3c007801f0a1200441a187c7003615fc14d82df1012272c55081e914c5006e6bf830f001e006c1a1856d0b1212b43be831703420d2c48582b4803f0d0c01087c70b6a007a010c01104ee2ecc0e68d74803f007c01089db03ca29ba010c1eb03ce26f200fcaa713a207a4534401d9aea09da008cd7f061e003c00d8343135229742818cf30a6a1234195801d003e08c406187ef11860084284801104fa0ad41298e4e8043230c0b9808104aa0c043f5401f84420dda00ec50313522974246832b001e1fe411a8881049e1fbc461801d0a12007c2c481910569007e174857e803b230c040830105b1006e03480650036140c11a401b8e3e01940348cad00921b32008c46118a5002e5b9850a8007293c005801114fe11ac05e8055140a006c0108363006601fc00e8065088e00d453e80031442012c19283cf0886164c0ab8023145e214c00f89f88047053406e828b117e171c267402180220154502801d004200ec4fc40218016004453f846b017a00d453e838102ce018c0108b470022015450280650016111c00d8239004628bc0168a870482009c53a402d872e02a41f38b28804f08e40088055140a00cc00d8987049a091c53d8a71192e08841ba837305fe09ea011c0031442002c0088a7f08d602f401a8a7d07020e8c4dd8632803b0cd4008800b14fe11ac0b3800314420d0c540801d1381004600581670006) (q (ReplayFast.packedGroup 6 0xc600280350a921cf402c805b00c60184066856b01b22bf454b87ad096a12dc018806f1291036602f806300c2035657e8a44819b001401a85490e7a017c0318061038e03341b08a44819b001402c80350a921cf40e3806300c21a2407083cb15fa0cbc4c58af3152d009e6818091004e00143998ac10c520332013c6f90d0a19b4013827e81a71b5461986e8815f1924309805f00c6034c0578c3301a902be32486130dc630cc0694027804e1a142fd805b18de0b5c36d874101ae1b2c0ff80af036e0b2a057c0af0009035e02e806109f2030410e40278dde1a143098c33004e001206acc2b0dc9034e02f80630da230ac36940c98ed630cc3b940c18356024204ecc2b0e3100163a38d03000a04ac04e40b19552295417a8a9c813b00142c2809d072602c40648daf114a28d4178805b0152017c030828914860304061829d053617b2064c0c9013a195c57e40c98162001404e80c905120e4c02d817f08b638ac03b88ea8193161451a40b18b0a001451a809d01620e4c2c285431a4a0d82058c09d019215d461680070162105c08180d7189d02c61c9854300b601740308daf1a5a22940bb8d5306c20524503829501620c6c6ac8514813b00142c2805f00c6018404e8a3514890276002809d019316142a18153029e15dc6168c4f000d02762c2806300ba018451a8a08800b018c02e806101920354002809d01a628244118daf114a35c44d540d3813a03546d18d2c813b0354064809d02f2208c33d835a813b035400280c90cbe3904031805d00c228244118b21002e161412c4005813a0324031805d000a03641598a0e800b03541ad80c900ba034c00280d500c601845048823058a017c031805d00c236bc6be84470a12280407586ab0d52103c35840eb80c6017450940d381b20324411815100c601740308a09058a07fc2a1805b059603ec0038c2d01a503661ad80d58a8600340038585185a3492064c54300fa03242c280d51a4a30b4088800681ab03542c280c900fa017c031806101b203ac60d82271c562912075c00700be018407680eb0e061b9436086d281d7017c031856101d630aa076c05f00c21c0437186c10da103ae29e864d01d637d436740eb8c9e185c326853d186637d437040d981aa161403e805f00c60364374872d0e421b546bd8c33185a185460d864d18561c5206cc0d5019201f42f581db0b0a017c03180611c56096452240d59bfa03262c280c8819b095c197873c8193053c0a9807d0a8615dc11380c9019a001c61640cd98b60d6a064c06300c2294c54a8c2d000e11b462d870708561c72036c54b003d00f62a58059199e0202011c0150026033200cc0190516394a006c00d00720f0c2a380dd17d2003658b80dd01aa00341e1854701d60c3469f80e7088603cc18a80ed01de006421d8449194a24446fd878701e201b401180d9007a032427686fd0cd2240201ec78712222594483892f12c1008e3c3891118e2016457d8023120e1a74575862d050200f41b340d98f0e244406c40f19bf608d42b6868902b103be45e853881db0cbc075c44307860f8406e80eb0a0a3702075c0eb13f600341e183eb129e11dc32040eb93f603741e18547021e00dc19286830031035606a80dd8a0600341e18641197e129c4fd807281ab110c62783c31ca2156c2a38391118e22fc65284eb1b8203542b683410ab1036643e88ad16fa0a043068aeb0cca242206ac4430a8e034e2c28576801b0a1c14280d1001a019400c400d81a20a14143801901aa0a0c142828701a6003404f8095065e337c13e85891339035614389af022d034e2208505138e0c6465e888081a3110c72840cf85e22712066cc150031032e0d688348093043c1438017009226ca016cb7f0a4e00b203fc8dd135500fe1878dd70006108c415874909fa0cbc03f86e70e3e003c0d4826d0a9200fa05ac0b510f9032602c814116fe1dac1fe887c80e338d447c87a4805b0a340164011887a16241d540039bae151418b88e900e2004425389cf000500461a08010817b08ac095407181920ba42a28071062e216c50f82cf1bae0c4c5808007061e1e1c05e8503036a08c400781f1185e1a54308888b057a22e205ec2e90a8a0c5c0388a1f0f0e0c3c1ad80c911d2216c16f82cf1bae0c4c5808007038602f40078e1d102e202414d82f70fb62a7205ec2df05d2151418b8071143e1e1c1678dd706262c04003830f03520cbc05e88171012032a05ec313000e0c3c02c80bd00b2001c43e87f3089609b42a4886881930ba42a2807110360c5c50f82df059e375c06485c704ed032e34e82f70bfa120c40240c984c60c4c5808007061e003c50b8c2f05ee233a038c4a709420042001c31711d2151425584a9094e05ac29c819500060ad42c482df00e1031e51d8c2f00f6245a062c321064e00cc49440bf9ae6321205ec83900a502ee27987088173095429040b78f8e024205acb7b1159010e1348043030607bc2cc85f081630e4c1ae40af80f6003a056c0a50ed5029e2a0817b0d7a15a413181a90c2e2e9c118405789b2015a052c1af0121026e27d842f043d026621f832c8127008435e4091813602643e18d0301221f5c04980e70f720ba46fd8d7d1bc207c428486230fd9026e68180910fae024c07387b90fde01646f081408133340c04887d70126039c3dc85630502) (ReplayFast.packedGroup 6 0x6c4a980430d3e1e1c16f8d75127600fc280831900960abc0cc404b800e01642a5877916fe01c4040401d803a0fbc71a40499c22352471a404392a6006c007869f1996224467b8345020600ec2218b750ce100ee00d800f190a115c1148154805f16041cc857e8037254c2c4843d05be33dc6ba803b195e19ac6848841005e33b400d818e8077010c1a282df087a162460a803a8087010c67b83451aea0b7c21e89530b12063c095844519ce0c24017801b888a2e9400d8b0900ee2e3408140439aea254c52b800d02562b441a28d7505be162460a8309174a2f2406184a4807b3764062402f84aa00ba019c56118050066141854500321d7448d40198a0600640db810b003206dc00780330c9200f42948dfd009604ec47e8935158e248a01ec1f1003206dc007891f0cda010a00cc03d1056006462484850506247c3368147059a07c4021c0431076001c024854113ed012642c8889009a218a01ec82b0032312424780330a96039402440199056151400c800f036a216a00cc0330cda1924141882b0a8a14e401e854100ae23f449a855f00a6248c1e6814b0031015e415854503b6216a029c4f70d4100f62a28539077e21bc42c88691112076c245874f10c62b1c026813b11e100ce41580270066015c4374033804e123414185030a8a150401e81b7010618943108935138600cc2af8673184e001a01ec283007a123441585451371010e47e8935009a248a013c03d091a20ac2a2802710b50106153803d836a133201ac0410876010400680590aaa00d42a4804300a60d143d1805f11c620b401f803d1299017e02180410a8e017c02c8555068a1e8c1e184bf00c20c2c11e40618786151c0e9405f806a152402c85550082010c02983450e620cbc0e440538086010400680590aaa0fe412b803f061a063a021c0590aaa010c01f8679162e0102021c041001a01b2020cd03008201642aa832f10d5010668180350a9201644988554804f06dc18e800e804b014c28d85270c0100060008b548013161432540038ab6231443a85850fba002441381ab05a21e540018335004a24f47388042804b1874569400990ea0b443ca80091286161400689210bee026449e4009801200942128cb7000d009643a800300122484012893d0b161e541fa80a505210096001802509aa0242012c8750012248400183ed092a0094139853f104e197c08240258a46159411b40098b0a39ac2ad88c5087624f443a8d7f098e000c3ca87dd035e010c00688268007000c4a58257001221d431d89451bae250c3ee8d09115219dc20f8104801300246eb89428013156c49e8025124223142c2800910e900966bf84c710ea1f740d788c5092a0c34006890504ee06ec2f289810135002657285f705661e52001c00904ae000c43a80591a120d1449e89470fba1e5401f83fd034a250a001c00310ea1624175834512861e543ee803d0f2e23e441383571241000e4548d03004a241449e842f0e5221d40d486bd00060412004c0270082095c2dc88a910ea017c004810480bf241449e842f0d7a06a4007894309a60242020c027008221d4454806100b2003449084e507de04f2020c30f04ad009e02f804100f6017c020823d0e520a0c6fe8dfb03fe07f4013405f80be018602c805c80bf01042a2850106f204aa020c04104ae0024036405d90ea209c66789428083095c0208d0900b2250c49e8905074a003449040419a1200fa018c2ad025e0572013c2ed028e0c42004c5b9007d0016074852c80031d04000800500b2316433786631b09000639b80090e7a0004342866d0bf6018c03087410db6035c24586cb09e213dc03d870c8013000434280090e6e184c02080271bfa0a0c65f83bf0c92017c0318031088e1054208872680b707fc1534031850632fc02d86490c2635ac05e82a70061009e002802705e6152c064806f197e0ad443d8d9500b901be002802705e6152c031828500de178c70d824f0b060ad4058845b15f901be002802705e6152c15a805d80be01740308a43140e053c5288a2316e604844e44041891a1514309805f00ba018417482ef0192010465f8bd517de0a545038a43029e2dcc44b404185de0bc41748041079202ba020c005004e0bcc2a5805f00c2011c50c8b49056a290a018c05f00c61c6436d8c2b18661c9c68e86ee80130004342800905060ba472780310082116c2da8cb28083192402f8063013a1c9a018c54707863a1a004c0010d0a184c0698b170a8a1234004803f00b6017403080af000e0f2422d891b185a23a402084b70f12160c2b782950586106c62f8a06801333fc684843b015d00060028059006a15542a4873d1a0600240008283065e00c446f886a8063001412b872d15821aea004c54b065e0854047815b1b69000600280350a921cf4018800101660024037800500b2018c0308afd158a2a5a037c005006a1524031806101b2053457e8a31010e29ca004c005006a152439e805f00c6018405182ef03aa037c06a40019b2a000400480a305de037a004c14d1b2a082c2f1801713560ab2000cd950062001401a854900de081c57e820d00120004044805f00c6208c51c8a3f0442073c52485e703b206ca037c005006a152439e805f00c60bbc289858315fa28fc04383e9145100c601881971b2a06e45a48b0f044a028c06f8afd1045)))) (q (q (ReplayFast.packedGroup 6 0x28621a800280d30f24001405180d2014204ec42b0a2d026e3ff81ab0f7d026622d8002800b00144b04097800a1ea2047c00505c5022e00289648113001440b4087800a1c6a041c0050e2101de00286de80e30014467406f800a23f2036c0051231018e002890e80c300144ad405f800a22e202ec0050de1016e0028936808f00146174035800a031a019c00512cd004e002883c80230f14001400f85060072002c005001e152c008800d003d003e00780050022152c0098033008d004e14182e910560b240a389e50026243413240338352001401a86850c1210ec05a400f800a0034008854b003e00d434380050a76016c0078839092200ca02dc3190009016607a87f080af051c42440338066000a014c001005101560a286bc80a720ac16d404190560a0c0208cbe80a302a46408e60809f33fc00140018002277a026c00100a9012e00083e28093000438440438002216a01dc001096500e6000894880630004481402f8002067a013c00115ed00960008576803b000429c401b800200e40e040038006251c00e894b003601ec01a86850a76157c48284f70ce600343bb401d929600d4342866100b2251c6c28942803721d472f894b0a76384401a86850ce6182402c805d003604ac00388a90cea011a00dc827018200044a58947006a1a143368609051a2dec29580bb1151004e00082831bf6016c29c400b891e0c7c0284001800215cc2a3800b002600041a48001003a04cc00985450a8639b400d401d803a004a00dc01b0ae615ac2b88026803715142a1801b08a20f4400dc0010692150c4cc854500361eea00ec3d31cce2642009c0010a8a151c47640018122007400985450a860004017896f004a396c4b9402f8a8a150c0f581df1cb62622000c0010a8a004c00e8543130a009472d898e803b004c00085450a8613843dd8973131e26240ef8090802700042a285430ae2004c27087bb195625cc4c7802f003a260c11881e50f61007600085450ae2065400e402f8a8a08340dd8001131e260c107898c805b020404881ad01b5004e0178013097625cc04881e5005a260a017c013000212ec4c74013805a0004009897112fe07a40484013802602440f3896d005b00e42db402786d20422012c00103c607844b8401d837e06ea009c1eb0121000600080130a8a150c72d40018002043400985730ad6150c2a3832f07d211f41fd801b80362662000c01d000214c45c882a8803b004c25d81c500020bcc1318543003a0bf4157829f004a264c4be897b02ca009c3d48091020e00d42e1868b0bb217cc2e281ec804f15cc2b58571023604544b98b3d021100962a180130a8a115200ec0130a8a150c22a8990803715142a18454800314c42a1800104a609441524001802615142a18c1304fa2f6c6b380ab00360cbc1e884d112fa265c4c884c3056a0a6c14f899b0226264c4bd837f049a000200dc32f0a86151400f820d0a8e095c27384d1132225dc4b982b507be044c045804f0cf9004e2a2854309c215142a187bb003a264417e856b138a007400d802513220bf4009856b005e33b2012c5450a8615ea00ec0130a8a150c3dd8b9313220ad4089810d12f625f40b1810715ea168c00e82551ace2f6c5f3897312ee0cd42d2401d8ad6266c2bf857d060a0a6c5e885df1312265c055824b06fe000200dc5470009004e2b985450a62150c2a3806900d6027c050871f19622e744b4898d132a145439c899b09d21cec3a2871711121bb439287350a920a041e0801280330ba41524005806a1a146818007002214ec00e803b00f6001400c809713ed001601d801d00f6003c0d480350d0a182402c8d03000e001462180b500360fbc01640058076007403d800f035200d4342860900b2340c003802505d200ec00e807b001e06d40028d031bf60a0c01382711bba089412d81d70ade00c201dc01d1a0600ec62180431222340c00380350d0a14ec72f86728087340c00e803b1bf607fc6ee8c431bfa051c14182ed105600d43428639000e14ec188823d0086397c024804b1b7a24ca025c6390cc239946e489468093249c44d893c8087340c00e803b105637ec6ee828305da37f40a381ff0622310c01a8685000e152c29d8e6311c2010c3398d931a8e250a021c92b1a8e250201dc54b0076010c0408059125a22cc0248950808700ec02c854b0a3e010c04084f51266255c45a804987de1392021c0350d0a001c716403b806a1a1402c80070a7624440a188b10ce50076681812b0a3e340c29d8007006a1a143398d03006a1a1400e80050c72085402440059a06001409580350d0a001c2a5803b010200d4342863900b201c45bf8525012e0f5c16e403b800e074400e861f0339001668187df0022152c002803b004e0ef201dcd03000e00d43428639000a310c021805900762dfa021c5610a4a157c48f887307ae1e4a01dc54b0102092447c8878800b340c003803b008615940024043806a1a1429d88d0807700ec68180350d0a182402c800700f6003c0d4801b005900ee68180350d0a182402c8007007601ec00781a9004b006c012403b8f0e340c0038005806a1a1402c854b0a7619cc04089110492001427288a0804b14ec33980250ca5006e09a8b7b0c31004e214852e8023162400d804300960b7c06e89c500220d1403380130075012e175801a8087) (q (ReplayFast.packedGroup 5 0x32fc039400b81a20f0c2a980f300060c64001800d07860054005800e802b0034001808901ce19c403b805d0a32021c0414003888600341e18c4f01ce009c168802b0036019c00a806b0d92000c588843b0ac21abc2ad86f70dae01943978183084e085c35b89fe8037009c72c802b110600ac627802705a2156c073800d087604ac00d827709b600bc0dd8a66803710ec1e1800d0036313c01382d1006e04ac015855b01ce09dc26d802f14c6155c01c802508ee00b2017c4db04c211e401081830432026a016c4e3061a141a015c3c3189e00dc0158485005e12240168888805f1c7c01c402d805614ac62780e7001a0a3c30686650912257c1c6849e805700340dd8c4f004e156c1e18277005600cc01e8477092600bc016849d09c602da016c43b001a00b4095884502da0c3402081ad146d010643e842f10c100f61e183b9003900ce7358e2506820132016cc4f01ce02440d7816f1b9602c4265832f12c500ae13b80e70e3e1b740b783b102de1e4435a4027989e039c0068033000a02040168dca803f007c01384f70065007e0518561084a110c58086950c8e007c013805b011a00ca013c44500d9007e2228047088e007c0138443014600ac356805a804f10fc030401f887e007c01f8004803f109405185610ade16041678575004e1254038801f0102029c02f400b8a6a002a00cc0190d3d00ae057805a804f0064024812a8033006400280331bfa37ec09d80a903e200ac013856f0886370c223803c804f006400280331bfa04ec0548dfb03e200ac0138025008214246598447001a00f2013c02b1bfa02a409d82e90032001401984890ada009c6e1403d89ea010a015cdfb03fe07f40f88dfd028e0a0c176882b05d20064282807d00a60c4463d802b0079015e05786ac8087021404e806e805701247118019000a00cc2a68007005606042c1402b806219ec015814717ae016402b40418b0e0064002803309ea122429e80a900c61a62013c57f088e142405040198a06006401380a3016a331a00cc5030092020403d8035016602d404a80190506370c6fd8cb305da07c4021808b0a2218940208359074d010e28480630a820aac01940198a06012400c8ddd05c900660db81b5016602d404a8019091a010a00cc1b503ae0a0c00c40958a06025404f8233198e09f205ac0810a8200cc03d8447016a26bc05e8082816b02ec22380810a8200cc05a80bd95aa016a05dc5030092306c18f8579017a22fa05ac07b00d902ce0548dfc814310340364011802202841f04063884e10ac03140b189aa095a057c3ed04ad02ae2028b208007108400140a98296000a051c4390005) (ReplayFast.packedGroup 4 0xa416e800a8053003c00480110006007c00d80350052006402380bf012223644af83ad092600cc681800701ce0094263851f008200f42c7803e8013003c012802b001101260068e44808f003c14d80250042097c25c801b0541011600d80ce808700dc006815480830b54065403f90fa0fc4433403d944e087c2438886803b038c070801c807302bc3c6402b896e00ac0108331052a012a002c051000900de05c800480130024002403589ba0012019c045000900360068bda8063197c002402f801a2e4a016ce5d000900ae6968004804f36bc00240259afe0012011c3d9000900866be8004803f0acc002401b8b0a001200cc00d04ed005626f8004802700c40ae802500f231ca008cdd70009003e5968004801b156c002400b8ed600842c74005800600d402d80050016020400c805f00aa020402d800b006a1af404080c10025002e0038429009d0016006800b0ac6011c0408005001e016c0fd8097013201a4625400f800a003423280810016023c023856305022bac0738010800b003423280810016023c0238563050233bc001805b00ae003c0528004801f0034232803e801b0184006801f196d003649d80608017006402f400380160034001831309b207d418f82c70ce10036001800b001a0f0c71285590ada15bc4f18e510046))) (q (ReplayFast.packedGroup 3 0x3c6818003000e007c013876b00161dcc2a0802d00620014008802116f602b43d04005805a006c0118503008a1fe4118807501f20012016c025003600b400a864a805b003c6818003000e002c00f80270ee61dac3b08092801306ec00a80088053003c00f834f0049009e0078025003e0d3c007800102320a741f480268043003c005801f0ee6158c3c1860a8017011c012828305d200cc01680210a6600ec6b78dfa8003003c001801f0012004405f801b006a0eb40238493000200cc72b8259001600c41178dbf046a00dc024807f0541002e007801f008e0024008801b006a000c1d684930066340c00380e712be) (q (ReplayFast.packedGroup 2 0x401a802b004900060008029000500060058001004a006c00c802f006e003402189ed0026028c0558017003a128c4404003804a0014004800f003e009c3b5800b0ee600140d48b7b1a06000c0488047004a00c4003801507660e7430780391a061e6a003c00f1a06000c003801f004e1dac2a08020800b) (ReplayFast.packedGroup 0 0xf0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21566 : (runProg 6 (evenMask 217) (s21566,get4 s21566 0) p21566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u97 := (R u99 (R u98 (R u65 Z1689 65) 98) 99)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s21566 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5231 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1060,(R Z6940 u80 80),Z1060,Z1060⟩,(R Z2264 u43 43),Z3546⟩,⟨⟨(R u7 Z304 7),(R (R Z5404 u90 90) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),(R (R Z7593 u28 28) u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2505 u80 80) u108 108),Z3833⟩,⟨⟨(R Z514 u27 27),Z5726,(R Z514 u27 27),(R Z514 u27 27)⟩,Z1650,(R u126 Z2815 126),Z4515⟩,⟨⟨(R Z754 u80 80),Z6359,(R Z754 u80 80),(R Z754 u80 80)⟩,(R u7 Z1992 7),(R u127 (R (R Z3260 u123 123) u125 125) 127),Z4847⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5274 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R Z7097 u28 28),Z1105,Z1105⟩,(R Z2346 u125 125),Z3613⟩,⟨⟨(R u71 Z326 71),(R (R Z5548 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1378 91),(R Z7695 u28 28),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u98 Z2589 98),Z3879⟩,⟨⟨Z557,(R (R Z5765 u56 56) u120 120),Z557,Z557⟩,(R u98 (R Z1759 u97 97) 98),(R u57 Z2941 57),Z4627⟩,⟨⟨(R u65 Z853 65),(R Z6733 u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2053 u56 56),Z3353,(R (R Z4891 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5332 u90 90),Z141,Z141⟩,⟨(R u7 Z1139 7),Z7332,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2391 126),Z3715⟩,⟨⟨(R u71 Z361 71),(R (R Z5614 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1472 u30 30),(R u99 Z2655 99),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z625,(R Z5824 u117 117),Z625,Z625⟩,(R u99 (R u98 Z1847 98) 99),(R u62 (R u57 Z2972 57) 62),(R (R (R Z4711 u56 56) u117 117) u120 120)⟩,⟨⟨(R Z915 u90 90),(R Z6808 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u57 Z2089 57),Z3424,(R (R Z5111 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),Z7510,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u127 (R u107 Z2444 107) 127),Z3776⟩,⟨⟨(R u65 Z430 65),Z5687,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u127 Z1588 127),(R (R Z2714 u84 84) u120 120),Z4379⟩,⟨⟨(R u7 Z707 7),(R (R Z5860 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1923 u97 97) u117 117),(R u62 (R u57 Z3130 57) 62),(R (R Z4781 u56 56) u120 120)⟩,⟨⟨Z977,(R Z6886 u80 80),Z977,Z977⟩,(R Z2185 u108 108),Z3491,(R Z5173 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5251,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1074 u117 117),Z6976,(R Z1074 u117 117),(R Z1074 u117 117)⟩,Z2316,Z3564⟩,⟨⟨(R u7 Z309 7),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1279 121),(R Z7623 u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u57 Z2512 57),Z3861⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z5732,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,(R (R Z1656 u80 80) u94 94),Z2825,Z4528⟩,⟨⟨(R Z782 u14 14),Z6442,(R Z782 u14 14),(R Z782 u14 14)⟩,(R u99 (R u71 Z2010 71) 99),(R u127 (R u126 Z3294 126) 127),Z4862⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5290,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,Z7182,Z1114,Z1114⟩,(R u62 Z2354 62),Z3620⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5563 u56 56) u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z7735 u28 28),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R u98 Z2602 98),Z4007⟩,⟨⟨(R Z569 u28 28),Z5772,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u98 (R Z1763 u97 97) 98),(R u57 Z2945 57),(R (R Z4640 u56 56) u120 120)⟩,⟨⟨Z864,(R Z6754 u28 28),Z864,Z864⟩,Z2061,Z3373,(R (R Z4901 u56 56) u120 120)⟩⟩,⟨⟨⟨Z164,(R Z5344 u90 90),Z164,Z164⟩,⟨(R u7 Z1146 7),Z7347,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2423 u43 43),Z3735⟩,⟨⟨(R u71 Z367 71),(R (R Z5635 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1496 u94 94) u125 125),Z2668,Z4232⟩,⟨⟨(R u78 Z632 78),(R Z5833 u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,(R u99 Z1854 99),(R u57 Z3020 57),(R (R Z4724 u56 56) u120 120)⟩,⟨⟨(R Z938 u27 27),(R Z6819 u28 28),(R Z938 u27 27),(R Z938 u27 27)⟩,(R u121 (R u107 Z2121 107) 121),Z3430,(R (R (R Z5124 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5377 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1193,Z7521,Z1193,Z1193⟩,Z2461,Z3783⟩,⟨⟨Z456,Z5691,Z456,Z456⟩,(R u127 (R u91 Z1592 91) 127),Z2735,Z4399⟩,⟨⟨(R u7 Z716 7),Z5947,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1950 u34 34),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4793 u90 90)⟩,⟨⟨Z986,Z6890,Z986,Z986⟩,(R u107 (R u99 Z2233 99) 107),Z3501,(R Z5181 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5260,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R Z6999 u28 28),Z1079,Z1079⟩,Z2321,Z3589⟩,⟨⟨(R u7 Z316 7),Z5525,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1312 u28 28),(R (R Z7648 u28 28) u108 108),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u121 Z2548 121),Z3866⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R Z5740 u56 56) u120 120),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,(R u98 Z1751 98),(R u127 Z2868 127),Z4548⟩,⟨⟨(R u1 Z817 1),(R Z6562 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2018 71),Z3318,Z4876⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5295 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1124 u94 94),Z7232,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u62 Z2365 62),Z3690⟩,⟨⟨(R u7 Z337 7),(R Z5573 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1427 91),(R (R Z7759 u28 28) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2620,(R Z4035 u117 117)⟩,⟨⟨Z580,(R (R Z5780 u56 56) u120 120),Z580,Z580⟩,(R u107 (R u99 Z1808 99) 107),(R u121 Z2953 121),Z4656⟩,⟨⟨Z882,(R (R Z6789 u80 80) u108 108),Z882,Z882⟩,Z2074,Z3380,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z5356 u90 90),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z7424 u28 28) u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u127 Z2430 127),Z3750⟩,⟨⟨(R u1 Z389 1),Z5653,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1574 u27 27),Z2680,(R Z4275 u90 90)⟩,⟨⟨(R u78 Z685 78),(R (R Z5840 u56 56) u120 120),(R u78 Z685 78),(R u78 Z685 78)⟩,Z1871,(R (R Z3093 u28 28) u64 64),(R Z4762 u84 84)⟩,⟨⟨(R u91 Z954 91),Z6838,(R u91 Z954 91),(R u91 Z954 91)⟩,Z2140,Z3445,(R Z5136 u84 84)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z5390 u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1210,(R Z7568 u28 28),Z1210,Z1210⟩,(R Z2477 u64 64),Z3806⟩,⟨⟨Z470,(R (R (R Z5702 u56 56) u117 117) u120 120),Z470,Z470⟩,(R u127 (R u91 Z1598 91) 127),Z2744,Z4416⟩,⟨⟨(R u7 Z723 7),Z5986,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u98 Z1963 98),(R u126 Z3204 126),(R Z4822 u117 117)⟩,⟨⟨Z1023,Z6896,Z1023,Z1023⟩,Z2255,Z3510,(R Z5195 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z5270,(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨Z1095,(R Z7043 u28 28),Z1095,Z1095⟩,Z2339,Z3606⟩,⟨⟨(R u71 Z321 71),(R (R Z5539 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1370 91),(R Z7682 u108 108),(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2582,Z3875⟩,⟨⟨Z550,(R (R Z5750 u56 56) u120 120),Z550,Z550⟩,(R u98 Z1755 98),(R u57 Z2936 57),(R (R Z4579 u56 56) u120 120)⟩,⟨⟨(R u65 Z845 65),(R Z6694 u108 108),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2023 71),Z3333,(R Z4885 u117 117)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1129,Z7314,Z1129,Z1129⟩,(R u126 (R u78 Z2384 78) 126),Z3708⟩,⟨⟨(R u7 Z341 7),(R (R Z5584 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1461,(R Z7768 u28 28),Z1461,Z1461⟩,Z2646,(R Z4161 u84 84)⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z5817,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,Z1836,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z4684 u56 56) u120 120)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6802 u108 108),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z2080 u120 120),Z3388,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z5363 u90 90),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u71 Z1169 71),(R Z7491 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u107 Z2438 107),Z3759⟩,⟨⟨(R u65 Z421 65),Z5666,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u127 Z1583 127),Z2694,(R Z4296 u90 90)⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R Z5848 u117 117),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,Z1899,(R (R Z3118 u108 108) u123 123),Z4774⟩,⟨⟨Z971,(R Z6879 u108 108),Z971,Z971⟩,(R Z2160 u34 34),Z3471,(R (R (R Z5154 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z5398 u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1231 u84 84) u120 120),Z7586,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R Z2501 u108 108),Z3823⟩,⟨⟨Z481,(R Z5713 u117 117),Z481,Z481⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u62 Z2781 62),(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R u71 Z746 71),Z6162,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1977,(R u127 Z3247 127),Z4839⟩,⟨⟨Z1047,Z6900,Z1047,Z1047⟩,Z2259,Z3524,(R (R Z5204 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5241,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1070,Z6957,Z1070,Z1070⟩,(R Z2267 u43 43),Z3547⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z7594 u28 28),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R (R Z2506 u80 80) u108 108),Z3854⟩,⟨⟨(R Z515 u43 43),(R Z5728 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,(R (R Z1653 u80 80) u94 94),(R u126 Z2816 126),Z4523⟩,⟨⟨Z777,Z6394,Z777,Z777⟩,(R u7 Z1993 7),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R Z4856 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5275,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1106,(R Z7108 u28 28),Z1106,Z1106⟩,(R Z2347 u125 125),Z3615⟩,⟨⟨(R u71 Z330 71),Z5549,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1379 91),(R Z7723 u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2590,Z3881⟩,⟨⟨Z559,Z5766,Z559,Z559⟩,(R u98 (R Z1760 u97 97) 98),(R u57 Z2942 57),Z4632⟩,⟨⟨(R u65 Z854 65),(R Z6738 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2054 u56 56),Z3355,(R (R Z4895 u56 56) u120 120)⟩⟩,⟨⟨⟨Z161,(R Z5333 u90 90),Z161,Z161⟩,⟨(R u7 Z1141 7),(R Z7333 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 (R u78 Z2393 78) 126),Z3725⟩,⟨⟨(R u71 Z363 71),(R Z5628 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1484,(R u99 Z2658 99),(R (R (R Z4177 u56 56) u84 84) u120 120)⟩,⟨⟨(R u78 Z628 78),(R (R Z5825 u56 56) u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,(R u99 (R u98 Z1848 98) 99),(R u126 (R u121 Z2992 121) 126),(R (R (R Z4712 u56 56) u117 117) u120 120)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6814 u108 108),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u121 (R u107 Z2112 107) 121),Z3425,(R (R (R Z5112 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5374 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z7512 u28 28),Z1182,Z1182⟩,(R u127 (R u107 Z2446 107) 127),Z3778⟩,⟨⟨(R u65 Z431 65),Z5688,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u127 Z1589 127),(R (R Z2715 u84 84) u120 120),Z4383⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1924,(R u62 (R u57 Z3131 57) 62),Z4782⟩,⟨⟨Z980,Z6887,Z980,Z980⟩,(R u107 (R u99 Z2226 99) 107),Z3495,(R (R (R Z5175 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5255 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1075 u117 117),Z6980,(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2318,Z3566⟩,⟨⟨(R u7 Z310 7),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1280 121),(R Z7628 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 Z2518 57),Z3862⟩,⟨⟨(R u91 Z522 91),(R Z5734 u117 117),(R u91 Z522 91),(R u91 Z522 91)⟩,(R (R Z1658 u80 80) u94 94),(R (R Z2847 u56 56) u63 63),Z4536⟩,⟨⟨Z783,Z6470,Z783,Z783⟩,(R u71 Z2012 71),(R u126 Z3302 126),(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5292,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1118,(R (R Z7192 u28 28) u80 80),Z1118,Z1118⟩,(R u62 Z2356 62),Z3663⟩,⟨⟨Z334,Z5564,Z334,Z334⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z7737 u28 28) u108 108),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,(R u98 Z2605 98),Z4019⟩,⟨⟨(R Z571 u28 28),(R Z5775 u117 117),(R Z571 u28 28),(R Z571 u28 28)⟩,(R u107 (R u99 Z1796 99) 107),(R u57 Z2946 57),Z4644⟩,⟨⟨Z875,(R Z6760 u108 108),Z875,Z875⟩,Z2067,Z3375,(R Z5060 u84 84)⟩⟩,⟨⟨⟨Z166,(R Z5346 u90 90),Z166,Z166⟩,⟨(R u7 Z1148 7),(R (R Z7358 u28 28) u108 108),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2426 u43 43) u63 63),Z3738⟩,⟨⟨(R u71 Z370 71),(R (R Z5640 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1497 u94 94) u125 125),Z2670,(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R u78 Z635 78),(R (R Z5835 u56 56) u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,(R u98 Z1856 98),Z3071,(R Z4751 u84 84)⟩,⟨⟨Z940,(R Z6829 u28 28),Z940,Z940⟩,(R u121 (R u107 Z2125 107) 121),Z3437,(R Z5128 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5378 u90 90) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1196,(R (R Z7527 u28 28) u108 108),Z1196,Z1196⟩,Z2463,Z3801⟩,⟨⟨(R Z461 u14 14),(R (R Z5695 u56 56) u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,(R u127 Z1594 127),Z2740,Z4404⟩,⟨⟨(R u7 Z719 7),(R Z5970 u80 80),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u98 Z1951 98),(R u126 Z3200 126),(R (R (R Z4796 u56 56) u90 90) u120 120)⟩,⟨⟨Z989,(R Z6891 u28 28),Z989,Z989⟩,(R (R (R u107 Z2238 107) u108 108) u123 123),Z3503,(R (R (R Z5184 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5261,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,(R Z7023 u108 108),Z1082,Z1082⟩,Z2330,Z3591⟩,⟨⟨(R u7 Z317 7),(R (R Z5529 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z7650 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R (R Z2556 u97 97) u117 117),Z3868⟩,⟨⟨Z546,(R (R Z5744 u56 56) u120 120),Z546,Z546⟩,(R u98 Z1752 98),(R u127 Z2869 127),Z4565⟩,⟨⟨(R u1 Z823 1),Z6594,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2019 71),Z3322,(R Z4879 u117 117)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5296,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1126 u94 94),(R Z7255 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u126 Z2377 126),Z3691⟩,⟨⟨(R u7 Z338 7),(R (R Z5574 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1430 91),(R Z7761 u28 28),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2640,(R Z4036 u117 117)⟩,⟨⟨Z586,(R (R (R Z5783 u56 56) u117 117) u120 120),Z586,Z586⟩,(R u99 (R (R Z1814 u67 67) u97 97) 99),(R u121 Z2961 121),(R (R Z4663 u56 56) u120 120)⟩,⟨⟨Z887,Z6793,Z887,Z887⟩,(R Z2077 u120 120),Z3382,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z5358 u90 90),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u71 Z1163 71),(R Z7428 u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u127 (R u107 Z2433 107) 127),Z3754⟩,⟨⟨(R u1 Z392 1),Z5656,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1578 u27 27) u63 63),Z2681,(R Z4283 u90 90)⟩,⟨⟨(R u78 Z687 78),Z5841,(R u78 Z687 78),(R u78 Z687 78)⟩,Z1879,(R (R Z3094 u28 28) u64 64),(R (R Z4764 u84 84) u117 117)⟩,⟨⟨(R u91 Z958 91),(R (R Z6844 u28 28) u108 108),(R u91 Z958 91),(R u91 Z958 91)⟩,Z2149,Z3446,(R Z5140 u84 84)⟩⟩,⟨⟨⟨Z270,(R (R Z5393 u90 90) u117 117),Z270,Z270⟩,⟨Z1222,Z7572,Z1222,Z1222⟩,(R Z2480 u64 64),Z3818⟩,⟨⟨(R u78 Z473 78),(R (R Z5705 u56 56) u120 120),(R u78 Z473 78),(R u78 Z473 78)⟩,Z1606,Z2772,Z4421⟩,⟨⟨(R u7 Z725 7),Z6022,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u98 Z1968 98),(R u126 Z3205 126),(R (R Z4823 u56 56) u120 120)⟩,⟨⟨Z1032,(R Z6897 u108 108),Z1032,Z1032⟩,Z2256,Z3512,(R Z5197 u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5271,Z35,Z35⟩,⟨(R Z1098 u30 30),(R Z7049 u108 108),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R Z2342 u125 125),Z3609⟩,⟨⟨(R u71 Z322 71),Z5540,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1372 91),(R Z7683 u108 108),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R Z2584 u34 34),Z3876⟩,⟨⟨Z551,Z5761,Z551,Z551⟩,(R u98 Z1756 98),(R u57 Z2938 57),Z4584⟩,⟨⟨(R u65 Z847 65),Z6710,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2030,Z3337,(R (R Z4886 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5308 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z7320,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2386 126),Z3710⟩,⟨⟨(R u7 Z342 7),(R (R Z5595 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1464,(R Z7844 u108 108),Z1464,Z1464⟩,(R u99 Z2649 99),(R Z4167 u84 84)⟩,⟨⟨Z599,(R Z5819 u117 117),Z599,Z599⟩,Z1837,(R u62 (R u57 Z2966 57) 62),(R Z4696 u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6804,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R Z2081 u120 120),Z3390,(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨Z194,(R Z5365 u90 90),Z194,Z194⟩,⟨(R u71 Z1171 71),(R Z7497 u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u127 (R u107 Z2439 107) 127),Z3762⟩,⟨⟨(R u65 Z422 65),(R (R Z5669 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u91 Z1584 91),Z2695,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5850 u56 56) u120 120),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,(R Z1919 u97 97),(R (R Z3120 u108 108) u123 123),Z4776⟩,⟨⟨Z973,Z6883,Z973,Z973⟩,(R Z2161 u34 34),Z3472,(R Z5165 u84 84)⟩⟩,⟨⟨⟨(R u78 Z291 78),(R (R Z5399 u90 90) u117 117),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1232 u120 120),(R Z7588 u28 28),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R (R Z2502 u80 80) u108 108),Z3824⟩,⟨⟨(R u78 Z484 78),(R (R Z5714 u56 56) u120 120),(R u78 Z484 78),(R u78 Z484 78)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u62 Z2789 62),Z4485⟩,⟨⟨(R u71 Z748 71),Z6226,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1981 7),(R u127 Z3257 127),Z4842⟩,⟨⟨Z1049,Z6920,Z1049,Z1049⟩,Z2260,Z3528,(R (R (R Z5205 u56 56) u90 90) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5245,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1072 u117 117),(R Z6961 u28 28),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2295,Z3550⟩,⟨⟨(R u7 Z306 7),(R Z5406 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z7595 u28 28),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2507,Z3859⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R Z5729 u56 56) u120 120),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,(R Z1654 u94 94),(R u126 Z2818 126),Z4524⟩,⟨⟨(R Z779 u14 14),Z6406,(R Z779 u14 14),(R Z779 u14 14)⟩,(R u7 Z1997 7),(R u127 (R u126 Z3291 126) 127),Z4857⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5285,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R Z7168 u108 108),Z1108,Z1108⟩,Z2348,Z3616⟩,⟨⟨(R u71 Z331 71),Z5559,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z7728 u108 108),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,(R u98 Z2592 98),Z3997⟩,⟨⟨Z561,Z5768,Z561,Z561⟩,(R u98 (R Z1761 u97 97) 98),(R u57 Z2943 57),(R Z4636 u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z6744 u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2055 u56 56),Z3357,(R (R (R Z4898 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨Z162,(R (R Z5336 u90 90) u117 117),Z162,Z162⟩,⟨(R u7 Z1143 7),Z7337,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 (R u78 Z2394 78) 126),Z3732⟩,⟨⟨(R u71 Z364 71),(R (R Z5629 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1487,(R Z2661 u123 123),(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨(R u78 Z629 78),(R (R Z5829 u56 56) u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,(R u99 Z1850 99),(R u126 (R u121 Z2996 121) 126),(R Z4716 u117 117)⟩,⟨⟨Z917,Z6816,Z917,Z917⟩,(R u121 Z2115 121),Z3427,(R Z5113 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5375 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1184,(R Z7518 u108 108),Z1184,Z1184⟩,Z2454,Z3780⟩,⟨⟨Z436,(R Z5689 u117 117),Z436,Z436⟩,(R u91 Z1590 91),(R (R Z2717 u84 84) u120 120),Z4391⟩,⟨⟨(R u7 Z713 7),(R (R Z5866 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1928,(R u62 Z3181 62),(R Z4789 u90 90)⟩,⟨⟨Z982,Z6888,Z982,Z982⟩,(R u107 Z2228 107),Z3498,(R Z5176 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5256,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,Z6990,Z1076,Z1076⟩,Z2319,Z3568⟩,⟨⟨(R u7 Z314 7),Z5519,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z7632,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u121 Z2535 121),Z3863⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R (R Z5735 u56 56) u120 120),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,(R u98 Z1749 98),(R Z2848 u56 56),(R (R Z4543 u56 56) u120 120)⟩,⟨⟨Z811,Z6486,Z811,Z811⟩,(R u71 Z2013 71),(R u126 Z3303 126),(R (R Z4865 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5293,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1121,(R (R Z7198 u80 80) u108 108),Z1121,Z1121⟩,(R u62 Z2360 62),Z3675⟩,⟨⟨(R u7 Z335 7),(R (R Z5569 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z7739 u28 28),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,Z2608,Z4024⟩,⟨⟨Z574,(R (R Z5776 u56 56) u120 120),Z574,Z574⟩,(R u99 Z1797 99),(R u57 Z2947 57),Z4651⟩,⟨⟨Z877,Z6767,Z877,Z877⟩,Z2069,Z3376,(R Z5066 u84 84)⟩⟩,⟨⟨⟨Z180,(R (R (R Z5349 u56 56) u90 90) u120 120),Z180,Z180⟩,⟨(R u7 Z1149 7),(R Z7360 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2427 u43 43) u63 63),Z3739⟩,⟨⟨(R Z386 u80 80),(R Z5648 u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,(R (R Z1498 u94 94) u125 125),Z2674,Z4248⟩,⟨⟨Z651,Z5838,Z651,Z651⟩,(R u98 Z1857 98),Z3079,(R (R Z4752 u84 84) u90 90)⟩,⟨⟨(R Z942 u27 27),(R Z6835 u108 108),(R Z942 u27 27),(R Z942 u27 27)⟩,(R u121 Z2128 121),Z3441,(R Z5131 u84 84)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5379 u56 56) u90 90) u120 120),Z247,Z247⟩,⟨(R Z1205 u56 56),(R Z7529 u28 28),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2467,Z3803⟩,⟨⟨(R Z462 u14 14),Z5696,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u127 Z1595 127),Z2741,(R Z4408 u117 117)⟩,⟨⟨(R u7 Z720 7),Z5974,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u98 Z1957 98),(R u126 Z3201 126),Z4816⟩,⟨⟨(R Z995 u28 28),Z6892,(R Z995 u28 28),(R Z995 u28 28)⟩,Z2253,Z3505,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5265 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,(R Z7032 u108 108),Z1088,Z1088⟩,Z2334,Z3595⟩,⟨⟨(R u71 Z318 71),Z5534,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1368 91),(R Z7674 u108 108),(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2560,Z3873⟩,⟨⟨Z547,(R (R (R Z5747 u56 56) u117 117) u120 120),Z547,Z547⟩,(R u98 Z1753 98),(R (R Z2874 u117 117) u120 120),Z4567⟩,⟨⟨(R u65 Z840 65),Z6666,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u99 (R u71 Z2021 71) 99),Z3326,(R (R Z4880 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5300 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1127 u94 94),(R Z7288 u108 108),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u126 Z2380 126),Z3694⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z7764 u28 28) u108 108),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u99 Z2642 99),(R Z4124 u84 84)⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5784 u117 117),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,Z1818,(R u121 Z2962 121),(R Z4680 u117 117)⟩,⟨⟨Z897,Z6795,Z897,Z897⟩,Z2078,Z3385,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R Z5360 u56 56) u90 90) u120 120),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1165 71),(R (R Z7447 u28 28) u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u127 Z2435 127),Z3756⟩,⟨⟨(R u1 Z398 1),(R (R Z5660 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1579 u27 27) u63 63),Z2682,(R Z4291 u90 90)⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R (R Z5844 u56 56) u120 120),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,Z1885,(R (R Z3097 u28 28) u64 64),(R (R (R Z4765 u56 56) u84 84) u120 120)⟩,⟨⟨(R u91 Z961 91),(R Z6846 u28 28),(R u91 Z961 91),(R u91 Z961 91)⟩,(R Z2157 u34 34),Z3469,(R Z5141 u84 84)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1229 u84 84),(R Z7578 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2482,Z3821⟩,⟨⟨(R u78 Z477 78),Z5709,(R u78 Z477 78),(R u78 Z477 78)⟩,Z1614,(R u62 Z2777 62),Z4441⟩,⟨⟨(R u71 Z742 71),Z6030,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u98 Z1969 98),(R u126 Z3207 126),Z4830⟩,⟨⟨Z1044,Z6898,Z1044,Z1044⟩,Z2257,Z3517,(R Z5201 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5272,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1101 u30 30),(R (R Z7072 u28 28) u80 80),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R Z2344 u125 125),Z3610⟩,⟨⟨(R u71 Z324 71),Z5544,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1373 91),(R Z7691 u28 28),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R Z2585 u34 34),Z3877⟩,⟨⟨Z553,Z5762,Z553,Z553⟩,(R u98 Z1757 98),(R u57 Z2939 57),Z4623⟩,⟨⟨(R u65 Z849 65),Z6713,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2041,Z3351,Z4887⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5310 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z7322 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2388 126),Z3712⟩,⟨⟨(R u7 Z343 7),Z5606,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1469 u30 30),(R u99 Z2651 99),(R Z4168 u84 84)⟩,⟨⟨Z615,(R (R Z5820 u56 56) u120 120),Z615,Z615⟩,Z1838,(R u62 (R u57 Z2970 57) 62),(R (R Z4699 u56 56) u120 120)⟩,⟨⟨(R Z913 u84 84),Z6805,(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z2082 u120 120),Z3413,(R Z5108 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5366 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),Z7499,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u127 Z2441 127),Z3763⟩,⟨⟨(R u65 Z424 65),Z5670,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u91 Z1585 91),Z2700,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R (R Z5854 u56 56) u120 120),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,(R (R Z1920 u97 97) u117 117),(R (R Z3121 u108 108) u123 123),Z4777⟩,⟨⟨Z974,Z6884,Z974,Z974⟩,(R Z2162 u34 34),Z3475,(R (R (R Z5169 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u78 Z293 78),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z7591 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R (R Z2503 u80 80) u108 108),Z3825⟩,⟨⟨(R Z490 u90 90),Z5715,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1637,(R u62 Z2790 62),Z4488⟩,⟨⟨(R u71 Z749 71),(R Z6342 u80 80),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1986 7),(R u127 (R (R Z3258 u123 123) u125 125) 127),Z4843⟩,⟨⟨Z1051,Z6926,Z1051,Z1051⟩,Z2261,Z3531,(R Z5206 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5248,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1073 u117 117),(R Z6972 u28 28),(R Z1073 u117 117),(R Z1073 u117 117)⟩,Z2310,Z3563⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z7596 u28 28),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u57 Z2509 57),Z3860⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z5730,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,(R (R Z1655 u80 80) u94 94),(R (R Z2821 u117 117) u120 120),Z4527⟩,⟨⟨(R Z780 u14 14),(R Z6410 u28 28),(R Z780 u14 14),(R Z780 u14 14)⟩,(R u71 Z2007 71),(R u127 (R u126 Z3293 126) 127),Z4861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5289 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1112,Z7176,Z1112,Z1112⟩,(R u62 Z2351 62),Z3619⟩,⟨⟨(R u71 Z332 71),(R Z5562 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u91 Z1390 91) u123 123),Z7732,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,(R u98 Z2596 98),Z4004⟩,⟨⟨Z564,(R (R Z5771 u56 56) u120 120),Z564,Z564⟩,(R u98 (R Z1762 u97 97) 98),(R u57 Z2944 57),(R (R Z4639 u56 56) u120 120)⟩,⟨⟨Z859,(R Z6749 u80 80),Z859,Z859⟩,Z2057,Z3359,(R Z4899 u117 117)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5337 u56 56) u90 90) u120 120),Z163,Z163⟩,⟨(R u7 Z1145 7),(R Z7339 u108 108),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2401,Z3733⟩,⟨⟨(R u71 Z366 71),Z5630,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1495 u94 94) u125 125),Z2666,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,(R u99 Z1851 99),(R u126 (R u121 Z2997 121) 126),(R (R Z4723 u56 56) u120 120)⟩,⟨⟨Z924,Z6817,Z924,Z924⟩,(R u121 Z2119 121),Z3428,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5376 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1187,Z7520,Z1187,Z1187⟩,Z2459,Z3782⟩,⟨⟨Z440,(R (R Z5690 u56 56) u120 120),Z440,Z440⟩,(R u91 Z1591 91),(R (R Z2718 u84 84) u120 120),Z4392⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1949 u34 34),(R u62 Z3191 62),(R Z4792 u90 90)⟩,⟨⟨Z983,Z6889,Z983,Z983⟩,(R u107 (R u99 Z2230 99) 107),Z3500,(R (R (R Z5180 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5258,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R Z6995 u28 28),Z1077,Z1077⟩,Z2320,Z3570⟩,⟨⟨(R u7 Z315 7),Z5522,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z7641,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u121 Z2542 121),Z3864⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z5736,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,(R u98 Z1750 98),(R (R Z2850 u56 56) u63 63),(R (R Z4544 u56 56) u120 120)⟩,⟨⟨(R u1 Z814 1),Z6526,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u99 (R u71 Z2016 71) 99),(R u126 Z3306 126),Z4866⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5294 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1123 u94 94),(R Z7217 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u62 Z2362 62),Z3689⟩,⟨⟨(R u7 Z336 7),Z5570,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1426 91),(R Z7757 u28 28),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2613,Z4028⟩,⟨⟨Z575,Z5777,Z575,Z575⟩,(R u107 (R u99 Z1799 99) 107),(R u57 Z2948 57),Z4652⟩,⟨⟨Z879,(R (R Z6783 u28 28) u80 80),Z879,Z879⟩,Z2071,Z3378,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨Z185,(R Z5353 u90 90),Z185,Z185⟩,⟨(R u71 Z1158 71),(R (R Z7413 u28 28) u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u107 Z2428 107),Z3741⟩,⟨⟨Z387,(R (R Z5650 u56 56) u120 120),Z387,Z387⟩,Z1553,Z2675,(R Z4271 u90 90)⟩,⟨⟨(R u78 Z683 78),(R Z5839 u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,(R u98 Z1860 98),(R Z3092 u64 64),(R Z4761 u84 84)⟩,⟨⟨(R Z943 u27 27),Z6837,(R Z943 u27 27),(R Z943 u27 27)⟩,Z2136,Z3443,(R (R (R Z5135 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z5380 u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1207 u56 56),Z7566,(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2472,Z3805⟩,⟨⟨(R u78 Z467 78),(R (R Z5699 u56 56) u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,(R u127 (R u91 Z1597 91) 127),Z2743,(R (R Z4411 u56 56) u120 120)⟩,⟨⟨(R u7 Z722 7),Z5978,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u98 Z1962 98),(R u126 Z3202 126),Z4819⟩,⟨⟨(R Z996 u28 28),Z6895,(R Z996 u28 28),(R Z996 u28 28)⟩,Z2254,Z3506,(R (R (R Z5190 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5266,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1092,(R Z7038 u80 80),Z1092,Z1092⟩,Z2336,Z3596⟩,⟨⟨(R u71 Z320 71),Z5535,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1369 91),Z7676,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R Z2581 u34 34),Z3874⟩,⟨⟨Z548,(R Z5748 u117 117),Z548,Z548⟩,(R u98 Z1754 98),(R u57 Z2935 57),(R Z4576 u117 117)⟩,⟨⟨(R u65 Z843 65),Z6682,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u99 (R u71 Z2022 71) 99),Z3328,Z4883⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5301,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1128 u94 94),(R Z7295 u80 80),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u126 Z2382 126),Z3696⟩,⟨⟨(R u7 Z340 7),(R Z5582 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1447,(R Z7766 u28 28),Z1447,Z1447⟩,(R u99 Z2645 99),(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z5786 u56 56) u120 120),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,Z1835,(R u121 Z2963 121),(R (R Z4683 u56 56) u120 120)⟩,⟨⟨Z909,(R Z6796 u28 28),Z909,Z909⟩,(R Z2079 u120 120),Z3386,(R (R Z5081 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z5361 u90 90),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u71 Z1167 71),Z7490,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u127 Z2437 127),Z3757⟩,⟨⟨(R u65 Z418 65),Z5665,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u91 Z1580 91),Z2686,(R Z4292 u90 90)⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,Z1895,Z3115,(R Z4768 u90 90)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6874 u108 108),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2159,Z3470,(R (R (R Z5145 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u78 Z288 78),(R Z5397 u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z7584 u108 108),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2488,Z3822⟩,⟨⟨(R u78 Z479 78),Z5710,(R u78 Z479 78),(R u78 Z479 78)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u62 Z2780 62),Z4448⟩,⟨⟨(R u71 Z745 71),Z6094,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1974,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R (R Z4835 u56 56) u120 120)⟩,⟨⟨Z1046,Z6899,Z1046,Z1046⟩,Z2258,Z3519,(R Z5202 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5273 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1103,(R (R Z7078 u80 80) u108 108),Z1103,Z1103⟩,(R Z2345 u125 125),Z3611⟩,⟨⟨(R u71 Z325 71),(R Z5547 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1375 91),(R (R Z7693 u28 28) u108 108),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R Z2586 u34 34),Z3878⟩,⟨⟨Z555,(R Z5764 u117 117),Z555,Z555⟩,(R u98 Z1758 98),(R u57 Z2940 57),Z4624⟩,⟨⟨(R u65 Z851 65),Z6731,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2052,Z3352,(R Z4890 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5330 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),Z7326,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 (R u78 Z2390 78) 126),Z3713⟩,⟨⟨(R u7 Z344 7),Z5611,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1470 u30 30),Z2652,(R Z4172 u84 84)⟩,⟨⟨(R Z621 u14 14),Z5821,(R Z621 u14 14),(R Z621 u14 14)⟩,(R u99 (R u98 Z1845 98) 99),(R u62 (R u57 Z2971 57) 62),(R (R Z4700 u56 56) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6807,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2083,Z3422,(R Z5109 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5369 u90 90) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),Z7500,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u127 Z2443 127),Z3775⟩,⟨⟨(R u65 Z428 65),(R (R Z5684 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u127 (R u91 Z1586 91) 127),Z2706,(R Z4308 u90 90)⟩,⟨⟨Z705,(R (R (R Z5857 u56 56) u117 117) u120 120),Z705,Z705⟩,(R Z1921 u117 117),(R u62 (R u57 Z3129 57) 62),Z4778⟩,⟨⟨Z976,Z6885,Z976,Z976⟩,(R u98 Z2171 98),Z3489,(R Z5172 u84 84)⟩⟩,⟨⟨⟨Z296,(R Z5401 u90 90),Z296,Z296⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z7592 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R Z2504 u80 80),Z3830⟩,⟨⟨Z493,Z5725,Z493,Z493⟩,Z1641,(R u62 Z2792 62),(R (R Z4504 u56 56) u120 120)⟩,⟨⟨(R u71 Z751 71),Z6358,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1987 7),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R (R Z4846 u56 56) u120 120)⟩,⟨⟨Z1054,(R Z6932 u80 80),Z1054,Z1054⟩,Z2262,Z3545,Z5229⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21566 ok21566)
