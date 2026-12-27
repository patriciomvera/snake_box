import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s28876 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116557561364520) (lf 57349) (lf 57349)) (node (lf 126455045701766) (lf 918828887084269612) (lf 126455045701766) (lf 126455045701766)) (node (lf 130306155323533) (lf 9150621013826612281444) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449747505) (lf 828753600833699860) (lf 7449747505) (lf 7449747505))) (node (node (lf 614411) (lf 13422911560) (lf 614411) (lf 614411)) (node (lf 12886352016) (lf 1026932871938015284) (lf 12886352016) (lf 12886352016)) (node (lf 14564352199) (lf 16845832214) (lf 14564352199) (lf 14564352199)) (node (lf 2056413) (lf 999890383049932838) (lf 2056413) (lf 2056413))) (node (node (lf 12013756563) (lf 8412535038512355262492) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148511) (lf 9150449853951027707962) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690034767) (lf 936853183950094398) (lf 53332690034767) (lf 53332690034767)) (lf 3490077)) (node (node (lf 1302559) (lf 900819985864507432) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 8634031099575349706824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720617126) (lf 855785093397463048) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359067))) (node (node (node (lf 1335429) (lf 11543863340) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 8486403088396713525292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 1130494775062216712) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 12348375062) (lf 2007267) (lf 2007267))) (node (node (lf 112711552868493) (lf 1008926172627337306) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 15033172020) (lf 1499191) (lf 1499191)) (node (lf 1549291054346960968) (lf 1130517866014703642) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3187075) (lf 8781541983078813581350) (lf 3187075) (lf 3187075))) (node (node (lf 1252030385236402182) (lf 8486403079600620503068) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12953575613) (lf 8412670162993851039802) (lf 12953575613) (lf 12953575613)) (node (lf 193520556769360) (lf 1130534362313244752) (lf 193520556769360) (lf 193520556769360)) (lf 3391797)) (node (node (lf 1581215) (lf 900825483422728232) (lf 1581215) (lf 1581215)) (node (lf 48933166964745) (lf 8412670172889455689804) (lf 48933166964745) (lf 48933166964745)) (node (lf 991305) (lf 666609712141336588) (lf 991305) (lf 991305)) (lf 3506533))) (node (node (node (lf 1409392645) (lf 954863185889493046) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 9150611975841031946284) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 137998104707084) (lf 123709085573325) (lf 123709085573325)) (node (lf 958549) (lf 7969741122048971030554) (lf 958549) (lf 958549))) (node (node (lf 1302673) (lf 1053968765970890854) (lf 1302673) (lf 1302673)) (node (lf 1107986675685277862) (lf 7379562420672666271798) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101272265) (lf 1130514568285077542) (lf 15101272265) (lf 15101272265)) (node (lf 3326217) (lf 7969903263730184568880) (lf 3326217) (lf 3326217))) (node (node (lf 85231410240267290920763402) (lf 8634103132980131954716) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570617411) (lf 126456320278586) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 855758700152012808) (lf 15504023779) (lf 15504023779)) (lf 3408193)) (node (node (lf 6644097059) (lf 1008918473160097832) (lf 6644097059) (lf 6644097059)) (node (lf 58829979623499) (lf 128656551526476) (lf 58829979623499) (lf 58829979623499)) (node (lf 1126030764565946570) (lf 972854491231731724) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 3539321))) (node (node (node (lf 581639) (lf 1053944576715079738) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 954865381221548084) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 1130488178797658132) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583256) (lf 792723697592254500) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187981) (lf 1008892084880736284) (lf 1187981) (lf 1187981)) (node (lf 9224227824150620029082) (lf 8634058111277509328950) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 1130507971886301232) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326229) (lf 8781587032269226901566) (lf 3326229) (lf 3326229))) (node (node (lf 8043618172539877081226) (lf 1116987273641295912) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15369609417) (lf 8412697187890150195264) (lf 15369609417) (lf 15369609417)) (node (lf 1099008066820260004) (lf 747672307753074696) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3457357)) (node (node (lf 94569074278532) (lf 1026943867054456872) (lf 94569074278532) (lf 94569074278532)) (node (lf 8634058124478226456714) (lf 8634085152666482901082) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906726061) (lf 7969741114352389636108) (lf 15906726061) (lf 15906726061)) (lf 900805696709787676)))) (node (node (node (node (lf 548869) (lf 126453166161960) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 8412535047308448284716) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 136354743648356) (lf 1695823) (lf 1695823)) (node (lf 1657385143260282928) (lf 7969849205141493235732) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1155085) (lf 1035940073810214988) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 1008922871206674484) (lf 3959873587) (lf 3959873587)) (node (lf 16577716423) (lf 138002668584982) (lf 16577716423) (lf 16577716423)) (node (lf 2105533) (lf 7305703377987562766374) (lf 2105533) (lf 2105533))) (node (node (lf 29139004465157) (lf 8264979100320919928860) (lf 29139004465157) (lf 29139004465157)) (node (lf 11732412989545260630046) (lf 8412616119798322495546) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321435) (lf 1130525565012131902) (lf 15101321435) (lf 15101321435)) (lf 3260711)) (node (node (lf 4228112407) (lf 1026920777309929512) (lf 4228112407) (lf 4228112407)) (node (lf 13490512067) (lf 8634085142770878251080) (lf 13490512067) (lf 13490512067)) (node (lf 6913040457) (lf 7305766411889671651336) (lf 6913040457) (lf 6913040457)) (lf 3162463))) (node (node (node (lf 1597575) (lf 123154631229492) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 8265060173910305767468) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 1130507969201946632) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 972881979022753814) (lf 2023651) (lf 2023651))) (node (node (lf 112711552966797) (lf 14630838362) (lf 112711552966797) (lf 112711552966797)) (node (lf 65425170161703) (lf 1117021358502264884) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711885013) (lf 137999715483684) (lf 16711885013) (lf 16711885013)) (node (lf 3260675) (lf 8191327237512327004198) (lf 3260675) (lf 3260675))) (node (node (lf 1777813) (lf 8412634117704157593628) (lf 1777813) (lf 1777813)) (node (lf 141300197744817) (lf 8265123232001670463546) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490641) (lf 6124949611188743929864) (lf 141302345490641) (lf 141302345490641)) (lf 3522869)) (node (node (lf 1581213) (lf 1026926274868150312) (lf 1581213) (lf 1581213)) (node (lf 5436416009) (lf 119860458373196) (lf 5436416009) (lf 5436416009)) (node (lf 1925227) (lf 666609713483513868) (lf 1925227) (lf 1925227)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 1116992772475125814) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 128654404042796) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085524113) (lf 137998104870924) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007253) (lf 855768595756826650) (lf 2007253) (lf 2007253))) (node (node (lf 1302663) (lf 15436177510) (lf 1302663) (lf 1302663)) (node (lf 136902151184567) (lf 8265042165009354391606) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909905947) (lf 1130534359494672422) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260685) (lf 936853188446388286) (lf 3260685) (lf 3260685))) (node (node (lf 102815008792731) (lf 126454307012636) (lf 102815008792731) (lf 102815008792731)) (node (lf 1859779) (lf 7527172407557188288576) (lf 1859779) (lf 1859779)) (node (lf 15772475619) (lf 6125012661583527231496) (lf 15772475619) (lf 15772475619)) (lf 3547567)) (node (node (lf 12013838499) (lf 13690830888) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 119860995244116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 893035) (lf 6493947545257412608012) (lf 893035) (lf 893035)) (lf 3391869))) (node (node (node (lf 40134926016521) (lf 900825487650652224) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449600047) (lf 900825483422728244) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 101165002874900) (lf 14698569923) (lf 14698569923)) (node (lf 1121531563521802424) (lf 7010555471708161441828) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11879456905) (lf 10469310492) (lf 11879456905) (lf 11879456905)) (node (lf 12953559227) (lf 123157516910646) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956382669815962) (lf 1130525564072607792) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277079) (lf 8781560015069509140550) (lf 3277079) (lf 3277079))) (node (node (lf 156132597514260) (lf 105557411659816) (lf 156132597514260) (lf 156132597514260)) (node (lf 15369674957) (lf 9150593972437638709312) (lf 15369674957) (lf 15369674957)) (node (lf 6912794663) (lf 7305658325498614562824) (lf 6912794663) (lf 6912794663)) (lf 3244369)) (node (node (lf 1026915284114751620) (lf 15033172008) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 8634112174264247173210) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 828759097855049740) (lf 1957999) (lf 1957999)) (lf 1008892087766876188)))) (node (node (node (node (lf 286731) (lf 1138728) (lf 286731) (lf 286731)) (node (lf 2751782921) (lf 8633913990591875072044) (lf 2751782921) (lf 2751782921)) (node (lf 7449747535) (lf 137999850315814) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 84665214124054) (lf 1007715) (lf 1007715))) (node (node (lf 42333143932933) (lf 1008922873824018516) (lf 42333143932933) (lf 42333143932933)) (node (lf 12550824099) (lf 1008926169741606964) (lf 12550824099) (lf 12550824099)) (node (lf 135254427451590) (lf 1130494776270176282) (lf 135254427451590) (lf 135254427451590)) (node (lf 1941725) (lf 936849888703545382) (lf 1941725) (lf 1941725))) (node (node (lf 14295408787) (lf 7379562406379015110684) (lf 14295408787) (lf 14295408787)) (node (lf 105565935583390) (lf 8043699252721969889338) (lf 105565935583390) (lf 105565935583390)) (node (lf 14967070927) (lf 1130525565549002822) (lf 14967070927) (lf 14967070927)) (lf 3244331)) (node (node (lf 1564831) (lf 12214255656) (lf 1564831) (lf 1564831)) (node (lf 15503777987) (lf 8634103157169387765832) (lf 15503777987) (lf 15503777987)) (node (lf 843817) (lf 7674737322161552801800) (lf 843817) (lf 843817)) (lf 3342687))) (node (node (node (lf 1335443) (lf 1105972) (lf 1335443) (lf 1335443)) (node (lf 59926403964965) (lf 8634031084182186917932) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040845519) (lf 1130514566271811592) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 999917870841004054) (lf 2056403) (lf 2056403))) (node (node (lf 7527046286980976582794) (lf 1117015861950873696) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11437512780695877238806) (lf 7379535399074901999670) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843417) (lf 1130507971080994852) (lf 1843417) (lf 1843417)) (node (lf 3449251) (lf 118759604551722) (lf 3449251) (lf 3449251))) (node (node (lf 1515657) (lf 8486457122796149047324) (lf 1515657) (lf 1515657)) (node (lf 12953559217) (lf 9150566947541339553850) (lf 12953559217) (lf 12953559217)) (node (lf 15101272273) (lf 7453115184498247565320) (lf 15101272273) (lf 15101272273)) (lf 3359035)) (node (node (lf 15101075613) (lf 954873077803057192) (lf 15101075613) (lf 15101075613)) (node (lf 13490512009) (lf 8486529206778466173004) (lf 13490512009) (lf 13490512009)) (node (lf 61030076801067) (lf 7305577262904345001996) (lf 61030076801067) (lf 61030076801067)) (lf 3359091))) (node (node (node (lf 1155205) (lf 864793392365174842) (lf 1155205) (lf 1155205)) (node (lf 1062952877965025420) (lf 954863182198259764) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1008921229322190992) (lf 1130507969470382092) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798647) (lf 7969849208440028119066) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 16644104312) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 109963377180726) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002650) (lf 138001997414442) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211535) (lf 999907981276201030) (lf 3211535) (lf 3211535))) (node (node (lf 120409073885339) (lf 94561490010152) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161633475) (lf 9150485886046581620800) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 7969687068957837836296) (lf 15772442787) (lf 15772442787)) (lf 3260743)) (node (node (lf 1017911383462019235) (lf 1035944469373550632) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 120410282221763) (lf 123159530176596) (lf 120410282221763) (lf 120410282221763)) (node (lf 893029) (lf 6493992581253686394892) (lf 893029) (lf 893029)) (lf 3506557))) (node (node (node (lf 9740205152082650513412) (lf 1116998270033264704) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362477613) (lf 1116998268757737524) (lf 4362477613) (lf 4362477613)) (node (lf 1531287650886656082) (lf 936830094608564244) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 1007675) (lf 7969849213937586257956) (lf 1007675) (lf 1007675))) (node (node (lf 14027202705) (lf 1035913683047710748) (lf 14027202705) (lf 14027202705)) (node (lf 12953559197) (lf 136351656640566) (lf 12953559197) (lf 12953559197)) (node (lf 14832853149) (lf 138001998348358) (lf 14832853149) (lf 14832853149)) (node (lf 3195163) (lf 8191327257303536304202) (lf 3195163) (lf 3195163))) (node (node (lf 10537361557) (lf 119852807651368) (lf 10537361557) (lf 10537361557)) (node (lf 1026937276964864194) (lf 125357211287616) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 127008828350631) (lf 792708304429465608) (lf 127008828350631) (lf 127008828350631)) (lf 3424597)) (node (node (lf 56628540137507) (lf 15301640232) (lf 56628540137507) (lf 56628540137507)) (node (lf 1495254455284244492) (lf 128657491050586) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 131407344877774) (lf 972878683977744396) (lf 131407344877774) (lf 131407344877774)) (lf 1116978478823964700)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026915282369413164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670217) (lf 9150449846254446313516) (lf 3288670217) (lf 3288670217)) (node (lf 6375989319) (lf 137997836271624) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 90162772344854) (lf 679987) (lf 679987))) (node (node (lf 81000834017446539126980612) (lf 1117009264881107028) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387172460461703204) (lf 14630469684) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332287332425) (lf 138001058578458) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018081) (lf 8191210143922015158310) (lf 17249018081) (lf 17249018081))) (node (node (lf 14295408773) (lf 9150449837458353291292) (lf 14295408773) (lf 14295408773)) (node (lf 175926223028272) (lf 9150503897146556252218) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018385) (lf 1130525565817438282) (lf 53332690018385) (lf 53332690018385)) (lf 3457325)) (node (node (lf 14966841503) (lf 1008908577555300392) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852103) (lf 126457259802696) (lf 48933703852103) (lf 48933703852103)) (node (lf 827465) (lf 7969903241739952013320) (lf 827465) (lf 827465)) (lf 3514795))) (node (node (node (lf 1089541) (lf 864791188308672523) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 8634058105779951190060) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448841) (lf 1130534357481406472) (lf 5436448841) (lf 5436448841)) (node (lf 1728691) (lf 828753601236353050) (lf 1728691) (lf 1728691))) (node (node (lf 385055) (lf 1053967666459263076) (lf 385055) (lf 385055)) (node (lf 105015642841255) (lf 8412553067204515938358) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930389) (lf 134702523793446) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211529) (lf 891813893100847152) (lf 3211529) (lf 3211529))) (node (node (lf 118759605043336) (lf 119857237147676) (lf 118759605043336) (lf 118759605043336)) (node (lf 17248559281) (lf 8486529196882861523002) (lf 17248559281) (lf 17248559281)) (node (lf 6913040483) (lf 7674512142180183867400) (lf 6913040483) (lf 6913040483)) (lf 3277119)) (node (node (lf 1335331) (lf 1053952271081603112) (lf 1335331) (lf 1335331)) (node (lf 14564270217) (lf 8634112166567665778764) (lf 14564270217) (lf 14564270217)) (node (lf 109412288176133265261412394) (lf 8191020978444014092300) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3408249))) (node (node (node (lf 1105927) (lf 981886982408585274) (lf 1105927) (lf 1105927)) (node (lf 3288719399) (lf 1053942375476805684) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 936825696562053132) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 747687700915863588) (lf 2023655) (lf 2023655))) (node (node (lf 3288473609) (lf 819740897712603164) (lf 3288473609) (lf 3288473609)) (node (lf 11585104749883086422042) (lf 8265096208204882935862) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610379350171) (lf 138003608223786) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326223) (lf 1071971072872398928) (lf 3326223) (lf 3326223))) (node (node (lf 6862900449933387776138) (lf 954857684640038952) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14295867587) (lf 8265096213702441074752) (lf 14295867587) (lf 14295867587)) (node (lf 13134604257418382426148) (lf 828752500516749320) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3195211)) (node (node (lf 55528894308389) (lf 1026940568519524392) (lf 55528894308389) (lf 55528894308389)) (node (lf 129207314768067) (lf 8634112170965712289876) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315693613) (lf 747674506776330252) (lf 7315693613) (lf 7315693613)) (lf 85771235426332))) (node (node (node (lf 1138699) (lf 1035937874786959432) (lf 1138699) (lf 1138699)) (node (lf 106114751766673) (lf 1008916274136809524) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916693) (lf 137999044263958) (lf 14295916693) (lf 14295916693)) (node (lf 1007725) (lf 101166210170918) (lf 1007725) (lf 1007725))) (node (node (lf 1812127763) (lf 7379517370382741323804) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244535) (lf 8043645209526441345082) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 138004682702958) (lf 14832804045) (lf 14832804045)) (lf 3375389)) (node (node (lf 10537312397) (lf 136347495333928) (lf 10537312397) (lf 10537312397)) (node (lf 1026937276964814980) (lf 136352327729216) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 1108016365720846534) (lf 7010555456314998652936) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3178841)) (node (node (lf 88859811120685952419553286) (lf 15704342568) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758980237) (lf 9150621011627589025888) (lf 13758980237) (lf 13758980237)) (node (lf 16040902862) (lf 7969903243938975268876) (lf 16040902862) (lf 16040902862)) (lf 9328558120))))) (node (node (node (node (node (lf 90117) (lf 119856096297000) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 1053936877918650412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832738445) (lf 126459138850916) (lf 14832738445) (lf 14832738445)) (node (lf 892977) (lf 855765297221943316) (lf 892977) (lf 892977))) (node (node (lf 1155211) (lf 954875280517398604) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 1053954470104891444) (lf 1466419) (lf 1466419)) (node (lf 14967054535) (lf 138001460477974) (lf 14967054535) (lf 14967054535)) (node (lf 2056381) (lf 1071947978161602598) (lf 2056381) (lf 2056381))) (node (node (lf 14161240211) (lf 9150404801462079504412) (lf 14161240211) (lf 14161240211)) (node (lf 96111964126363120197550110) (lf 105565599039546) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913153249393756454942) (lf 1130517868430622782) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522845)) (node (node (lf 2080595991) (lf 918834384642424872) (lf 2080595991) (lf 2080595991)) (node (lf 12027736542807803314182) (lf 116561655005256) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870067985174806694) (lf 891813890416492552) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391835))) (node (node (node (lf 1597573) (lf 100064886702132) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 8633977040986658373676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 137997836435464) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 118753161723926) (lf 2007251) (lf 2007251))) (node (node (lf 95118293049477) (lf 1026940571136852058) (lf 95118293049477) (lf 95118293049477)) (node (lf 34638307680295) (lf 1117018059967332404) (lf 34638307680295) (lf 34638307680295)) (node (lf 1549304248956297288) (lf 1130525562596212762) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3195139) (lf 7969903258232626429990) (lf 3195139) (lf 3195139))) (node (node (lf 10256632915856606773254) (lf 8633977032190565351452) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691389105) (lf 8486457139288823463994) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212113) (lf 1130534362850115672) (lf 123710025212113) (lf 123710025212113)) (lf 3424565)) (node (node (lf 1843359) (lf 918839882200645672) (lf 1843359) (lf 1843359)) (node (lf 4899528713) (lf 8634031101774372962380) (lf 4899528713) (lf 4899528713)) (node (lf 991273) (lf 5682263784414951669772) (lf 991273) (lf 991273)) (lf 3359083))) (node (node (node (lf 2483200005) (lf 981884783653765174) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511117) (lf 125355869110316) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573321) (lf 1130488178260787212) (lf 123709085573321) (lf 123709085573321)) (node (lf 958517) (lf 8191102050933888303130) (lf 958517) (lf 958517))) (node (node (lf 1695889) (lf 1117019160485757030) (lf 1695889) (lf 1695889)) (node (lf 1107989974287311014) (lf 105565330604086) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711950553) (lf 1130517866820010022) (lf 16711950553) (lf 16711950553)) (node (lf 3178765) (lf 7969930285327948841008) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 9150611967044938924060) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1630403) (lf 9150639005135377612858) (lf 1630403) (lf 1630403)) (node (lf 15772459235) (lf 891787497707847688) (lf 15772459235) (lf 15772459235)) (lf 3440961)) (node (node (lf 3422904355) (lf 1026932871938015272) (lf 3422904355) (lf 3422904355)) (node (lf 58829979639883) (lf 136353133035596) (lf 58829979639883) (lf 58829979639883)) (node (lf 1126029664987136202) (lf 6051225687487578062860) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 3187075))) (node (node (node (lf 1122439) (lf 1116994971498381370) (lf 1122439) (lf 1122439)) (node (lf 7449468971) (lf 1008908577555300404) (lf 7449468971) (lf 7449468971)) (node (lf 1794259) (lf 137998641741844) (lf 1794259) (lf 1794259)) (node (lf 1153058410315284696) (lf 855774093314965540) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 11879456909) (lf 1026906483658653724) (lf 11879456909) (lf 11879456909)) (node (lf 1126004373065261210) (lf 9150566945342316298294) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224371956933029675162) (lf 1130512369932877872) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162391) (lf 8191327250706466537534) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 11543085096) (lf 1286173) (lf 1286173)) (node (lf 15369674953) (lf 8634058116775067467840) (lf 15369674953) (lf 15369674953)) (node (lf 1892455) (lf 6494001586253917896712) (lf 1892455) (lf 1892455)) (lf 3490125)) (node (node (lf 125355869642914) (lf 1035951066443415592) (lf 125355869642914) (lf 125355869642914)) (node (lf 8634058123378647646346) (lf 9150593986731289870426) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906676941) (lf 101164465340428) (lf 15906676941) (lf 15906676941)) (lf 918820095219302428)))) (node (node (node (node (lf 286727) (lf 128652189450280) (lf 286727) (lf 286727)) (node (lf 2751782949) (lf 100067101294636) (lf 2751782949) (lf 2751782949)) (node (lf 5436465227) (lf 128658296356966) (lf 5436465227) (lf 5436465227)) (node (lf 1007735) (lf 7674737328758622568468) (lf 1007735) (lf 1007735))) (node (node (lf 24740152582149) (lf 1053954472319729740) (lf 24740152582149) (lf 24740152582149)) (node (lf 12550856883) (lf 1035944469373550644) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568621060294) (lf 138003608223766) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2007277) (lf 855785095410728998) (lf 2007277) (lf 2007277))) (node (node (lf 46732801187861) (lf 8412553052910864777244) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691405495) (lf 8486403096093294919738) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025195727) (lf 1130534361105285182) (lf 123710025195727) (lf 123710025195727)) (lf 3309863)) (node (node (lf 6375596055) (lf 1035927976698888232) (lf 6375596055) (lf 6375596055)) (node (lf 13893181639) (lf 9150593976835685220424) (lf 13893181639) (lf 13893181639)) (node (lf 6913040425) (lf 7453340364479616499720) (lf 6913040425) (lf 6913040425)) (lf 3244383))) (node (node (node (lf 1204363) (lf 125353654517812) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 8412634126500250615852) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 891787500862357512) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 999903577189629974) (lf 2023635) (lf 2023635))) (node (node (lf 6346382602072256233604) (lf 14630871130) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65425170161687) (lf 15704342580) (lf 65425170161687) (lf 65425170161687)) (node (lf 1777877) (lf 792723702625468452) (lf 1777877) (lf 1777877)) (node (lf 3318163) (lf 855780690384781354) (lf 3318163) (lf 3318163))) (node (node (lf 12416360585) (lf 9150503880653881835548) (lf 12416360585) (lf 12416360585)) (node (lf 17248559295) (lf 8412697184591615311930) (lf 17248559295) (lf 17248559295)) (node (lf 15101321425) (lf 6493884492663606050824) (lf 15101321425) (lf 15101321425)) (lf 3359031)) (node (node (lf 1843357) (lf 1035933474257109032) (lf 1843357) (lf 1843357)) (node (lf 5973286921) (lf 8634085144969901506636) (lf 5973286921) (lf 5973286921)) (node (lf 61030211084331) (lf 6493920523659648335884) (lf 61030211084331) (lf 61030211084331)) (lf 3408241))) (node (node (node (lf 1122437) (lf 12214255627) (lf 1122437) (lf 1122437)) (node (lf 846773498580074636) (lf 136350985551916) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1008921229322191048) (lf 792710508485935116) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023543) (lf 972862187813290010) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 1117021359777448042) (lf 1695879) (lf 1695879)) (node (lf 16711622839) (lf 8486403093894271664182) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 138000520839210) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 972881985465417790) (lf 3293453) (lf 3293453))) (node (node (lf 120407194837147) (lf 9150638988642703196188) (lf 120407194837147) (lf 120407194837147)) (node (lf 13624729795) (lf 7822320312737077985344) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 693629112224530440) (lf 15504007363) (lf 15504007363)) (lf 3162439)) (node (node (lf 15235063971) (lf 981901273039798312) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 8486511196778003169364) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742821) (lf 828747003226963980) (lf 7315742821) (lf 7315742821)) (lf 3416479))) (node (node (node (lf 9740061023700435124228) (lf 954868683179196480) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1450033) (lf 981890277923356724) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 138001058529300) (lf 14698569875) (lf 14698569875)) (node (lf 2056315) (lf 7305703376888051138596) (lf 2056315) (lf 2056315))) (node (node (lf 14026940553) (lf 9150359765465805717532) (lf 14026940553) (lf 14026940553)) (node (lf 12685107373) (lf 125356540198966) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 1130534360165761072) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 7969930297422576746566) (lf 3293463) (lf 3293463))) (node (node (lf 156132597514252) (lf 109955995041832) (lf 156132597514252) (lf 156132597514252)) (node (lf 14295867525) (lf 123158187999296) (lf 14295867525) (lf 14295867525)) (node (lf 65428391780423) (lf 7453232278088559411208) (lf 65428391780423) (lf 65428391780423)) (lf 3342673)) (node (node (lf 125355869642884) (lf 1035953265466703912) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928551710733) (lf 9150621008329054142554) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960551) (lf 7010555458514021908492) (lf 7449960551) (lf 7449960551)) (lf 1026906486276390940)))) (node (node (node (node (lf 286739) (lf 94567328546860) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 9150422824656682041388) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214727) (lf 138002266234954) (lf 5302214727) (lf 5302214727)) (node (lf 1007699) (lf 855768595756695574) (lf 1007699) (lf 1007699))) (node (node (lf 42334217805837) (lf 1008922874092453972) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824083) (lf 1035947767908483124) (lf 12550824083) (lf 12550824083)) (node (lf 135254830153926) (lf 84670247419930) (lf 135254830153926) (lf 135254830153926)) (node (lf 1941693) (lf 972878685722574886) (lf 1941693) (lf 1941693))) (node (node (lf 117108525670547) (lf 8043645193033766928412) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565935550622) (lf 8265060181606887161914) (lf 105565935550622) (lf 105565935550622)) (node (lf 14967070879) (lf 1130534361642156102) (lf 14967070879) (lf 14967070879)) (lf 3260715)) (node (node (lf 1826975) (lf 864793387331960872) (lf 1826975) (lf 1826975)) (node (lf 15503843527) (lf 9150611991234194735176) (lf 15503843527) (lf 15503843527)) (node (lf 8121016393) (lf 7969885227341442498568) (lf 8121016393) (lf 8121016393)) (lf 3408225))) (node (node (node (lf 1597587) (lf 1138740) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 9150539918246993887276) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 1130517864806744072) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056371) (lf 738675004102967322) (lf 2056371) (lf 2056371))) (node (node (lf 7527046286980775231620) (lf 15033171975) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015777091763) (lf 7822257256844736544822) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711885001) (lf 1130517866685792292) (lf 16711885001) (lf 16711885001)) (node (lf 3482023) (lf 1071965570347876394) (lf 3482023) (lf 3482023))) (node (node (lf 1777801) (lf 9150539909450900865052) (lf 1777801) (lf 1777801)) (node (lf 12953526449) (lf 119859250413626) (lf 12953526449) (lf 12953526449)) (node (lf 17248821457) (lf 7969624018563054534664) (lf 17248821457) (lf 17248821457)) (lf 3391803)) (node (node (lf 1843345) (lf 1008916274136809512) (lf 1843345) (lf 1843345)) (node (lf 119311039013063) (lf 8634103159368411021388) (lf 119311039013063) (lf 119311039013063)) (node (lf 61030076604459) (lf 7453151215494289850380) (lf 61030076604459) (lf 61030076604459)) (lf 3391859))) (node (node (node (lf 11074183301) (lf 918836587893719098) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763625100) (lf 981884780365135924) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1008921229322158224) (lf 1130512367516958732) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130791) (lf 8191210137324945391642) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 16644137080) (lf 1140957193) (lf 1140957193)) (node (lf 34638576050203) (lf 8265060179407863906358) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844702937114) (lf 138002265882666) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244303) (lf 1071965575314260038) (lf 3244303) (lf 3244303))) (node (node (lf 120407194820755) (lf 819749693805658152) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235375299) (lf 109964048269376) (lf 15235375299) (lf 15235375299)) (node (lf 8634112179769926238370) (lf 6125057697579801018376) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293511)) (node (node (lf 1351717) (lf 1053958868151468072) (lf 1351717) (lf 1351717)) (node (lf 129206375243971) (lf 8486529211176512684116) (lf 129206375243971) (lf 129206375243971)) (node (lf 893005) (lf 828752500785184780) (lf 893005) (lf 893005)) (lf 3539325))) (node (node (node (lf 9740205152083120300038) (lf 12886040640) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 35737416572945) (lf 12885426228) (lf 35737416572945) (lf 35737416572945)) (node (lf 12544308436063486623764) (lf 1130517865612050452) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056427) (lf 7969903257133114802212) (lf 2056427) (lf 2056427))) (node (node (lf 1204243) (lf 1116978477548339228) (lf 1204243) (lf 1204243)) (node (lf 12684992669) (lf 7379562422871689527354) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 138002266783818) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 8781623067663315697738) (lf 3244315) (lf 3244315))) (node (node (lf 10537361549) (lf 123151745187880) (lf 10537361549) (lf 10537361549)) (node (lf 954875284611940484) (lf 9150620994035402981440) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 135805726941383) (lf 855758700152176648) (lf 135805726941383) (lf 135805726941383)) (lf 3473749)) (node (node (lf 56628540203047) (lf 1053968763756265512) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027432139) (lf 136354072559706) (lf 14027432139) (lf 14027432139)) (node (lf 16040935654) (lf 7969849200743446724620) (lf 16040935654) (lf 16040935654)) (lf 10470088732)))) (node (node (node (node (lf 1106053) (lf 1035922481624170540) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 105564659515436) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 1130488177992351752) (lf 7449731143) (lf 7449731143)) (node (lf 111830139851395718072385586) (lf 792723697592205334) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81000834017453136398098442) (lf 14227767303) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1387172460461703188) (lf 1026943867054456884) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769429) (lf 1130507970409906202) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018049) (lf 7453376409769309945894) (lf 17249018049) (lf 17249018049))) (node (node (lf 954848892909928580) (lf 105563585773596) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 21475369022) (lf 112162668904506) (lf 21475369022) (lf 21475369022)) (node (lf 1585320401457315920) (lf 1130534361910591562) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522861)) (node (node (lf 1302685) (lf 1053944574500093992) (lf 1302685) (lf 1302685)) (node (lf 5436416071) (lf 9150639012831959007304) (lf 5436416071) (lf 5436416071)) (node (lf 827433) (lf 7969930263337716285448) (lf 827433) (lf 827433)) (lf 3539297))) (node (node (node (lf 872488965) (lf 900819990360948790) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786292772) (lf 119858310889516) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6510223437) (lf 666609718516678668) (lf 6510223437) (lf 6510223437)) (node (lf 9224480056518695862450) (lf 7010510430214329516058) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81605370723245044590002182) (lf 1117018061242564708) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 855785096552530086) (lf 8486340043499488362550) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101272277) (lf 138001058676774) (lf 15101272277) (lf 15101272277)) (node (lf 3227913) (lf 909828291610361904) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 8486511165991677591580) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595545776) (lf 9150611983537613340730) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181475939) (lf 7969660047360073564168) (lf 7181475939) (lf 7181475939)) (lf 3309887)) (node (node (lf 2885984291) (lf 1117002666804314152) (lf 2885984291) (lf 2885984291)) (node (lf 972891882211819656) (lf 9150621000632472748108) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131407546245323) (lf 8781316788803793485836) (lf 131407546245323) (lf 131407546245323)) (lf 3424633))) (node (node (node (lf 73735) (lf 981886982677020730) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 12214255668) (lf 4228259887) (lf 4228259887)) (node (lf 1745107) (lf 1130517865075179532) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 6494001601647080685604) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957257) (lf 837755296490520604) (lf 5435957257) (lf 5435957257)) (node (lf 105016045559963) (lf 9150539923744552026166) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066955) (lf 138004682096682) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178773) (lf 999917876880851032) (lf 3178773) (lf 3178773))) (node (node (lf 8043492070650799079562) (lf 1008900880973791272) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15369609411) (lf 9150539929242110165056) (lf 15369609411) (lf 15369609411)) (node (lf 15906676963) (lf 7010501413119470108680) (lf 15906676963) (lf 15906676963)) (lf 3244363)) (node (node (lf 55528894341157) (lf 1053962166686400552) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634058124478226456770) (lf 126458065109076) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7315497005) (lf 6494001588452941152268) (lf 7315497005) (lf 7315497005)) (lf 85771235524636))) (node (node (node (lf 106507) (lf 1053952273296474184) (lf 106507) (lf 106507)) (node (lf 105564995944592) (lf 1035937872303685684) (lf 105564995944592) (lf 105564995944592)) (node (lf 14564368533) (lf 137999849668630) (lf 14564368533) (lf 14564368533)) (node (lf 208915397509228) (lf 855775192826593318) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10403094675) (lf 7527091322972686172188) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244527) (lf 8412580091001303466042) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832803997) (lf 891817187676307518) (lf 14832803997) (lf 14832803997)) (lf 3391773)) (node (node (lf 12684861581) (lf 426024) (lf 12684861581) (lf 12684861581)) (node (lf 1026937276964864132) (lf 8486421118188385828936) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 1108016365720846502) (lf 7305703361494888349704) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3227993)) (node (node (lf 88859811120685952352403462) (lf 16643981352) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832771277) (lf 9150639026026098540640) (lf 14832771277) (lf 14832771277)) (node (lf 131407344877774) (lf 8191327223218675843084) (lf 131407344877774) (lf 131407344877774)) (lf 100064886702120))))) (node (node (node (node (node (lf 155653) (lf 123154631229480) (lf 155653) (lf 155653)) (node (lf 126456052375686) (lf 1116987273641361452) (lf 126456052375686) (lf 126456052375686)) (node (lf 15906480269) (lf 9150639028225121796196) (lf 15906480269) (lf 15906480269)) (node (lf 7315529777) (lf 972858889278406676) (lf 7315529777) (lf 7315529777))) (node (node (lf 1269899) (lf 981896878281670732) (lf 1269899) (lf 1269899)) (node (lf 3691421747) (lf 1117004865827602484) (lf 3691421747) (lf 3691421747)) (node (lf 16577667271) (lf 138001997414422) (lf 16577667271) (lf 16577667271)) (node (lf 2105581) (lf 828759099599880230) (lf 2105581) (lf 2105581))) (node (node (lf 945853788618653843) (lf 100066027552796) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 11732417495893935505438) (lf 7822320309438543102010) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1576312652513787934) (lf 972881980969123902) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3162407)) (node (node (lf 4228112411) (lf 954863182198259752) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106405347334) (lf 8265123239698251857992) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 843877) (lf 936849886690279432) (lf 843877) (lf 843877)) (lf 3473755))) (node (node (node (lf 1138823) (lf 112159514787892) (lf 1138823) (lf 1138823)) (node (lf 90068884532267570048622602) (lf 109962706092076) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 1130500272620437512) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 972874282441244694) (lf 2007219) (lf 2007219))) (node (node (lf 112710479093893) (lf 1053962168901124186) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638307680279) (lf 15301640244) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101272277) (lf 1130534358689366042) (lf 15101272277) (lf 15101272277)) (node (lf 3227907) (lf 8781559997477323096102) (lf 3227907) (lf 3227907))) (node (node (lf 1220745) (lf 9150485866255372320796) (lf 1220745) (lf 1220745)) (node (lf 12953575609) (lf 9150539925943575281722) (lf 12953575609) (lf 12953575609)) (node (lf 123710025179345) (lf 1130534363252768862) (lf 123710025179345) (lf 123710025179345)) (lf 3473717)) (node (node (lf 15101075615) (lf 954868679756480552) (lf 15101075615) (lf 15101075615)) (node (lf 5973352521) (lf 9150539935839179931724) (lf 5973352521) (lf 5973352521)) (node (lf 598057) (lf 6051198665889813790732) (lf 598057) (lf 598057)) (lf 3441003))) (node (node (node (lf 9463472261) (lf 1026920779927552054) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 126455380754476) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556937) (lf 1130493675819008012) (lf 123709085556937) (lf 123709085556937)) (node (lf 2040053) (lf 792718200034115610) (lf 2040053) (lf 2040053))) (node (node (lf 1302667) (lf 1117019160754192486) (lf 1302667) (lf 1302667)) (node (lf 1107989974220161190) (lf 7527172402059630149686) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711885001) (lf 1130522264866586662) (lf 16711885001) (lf 16711885001)) (node (lf 3195149) (lf 8191327243009885143088) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897477251082) (lf 125354795368476) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1663171) (lf 128655343566906) (lf 1663171) (lf 1663171)) (node (lf 15369789635) (lf 972852292208476168) (lf 15369789635) (lf 15369789635)) (lf 3506497)) (node (node (lf 6644129827) (lf 1053954470104891432) (lf 6644129827) (lf 6644129827)) (node (lf 58829979607107) (lf 8412697198885266473044) (lf 58829979607107) (lf 58829979607107)) (node (lf 1126030764498763978) (lf 6125012663782550487052) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3219847))) (node (node (node (lf 1368199) (lf 12483354682) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 1026922976333217844) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 792714906532446228) (lf 1728707) (lf 1728707)) (node (lf 1153058410315284664) (lf 972867685371428900) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14026940557) (lf 1035913683047612444) (lf 14026940557) (lf 14026940557)) (node (lf 1126003273486450842) (lf 119858981978166) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9224371956933029609626) (lf 1130514568956166192) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211543) (lf 8781623061066245931070) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 100059182432296) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295834757) (lf 9150566950839874437184) (lf 14295834757) (lf 14295834757)) (node (lf 7449927751) (lf 828753600028393480) (lf 7449927751) (lf 7449927751)) (lf 3178833)) (node (node (lf 1026915284114751620) (lf 1053965465221333032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058124478159274122) (lf 123159932829786) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906676909) (lf 855760899175432204) (lf 15906676909) (lf 15906676909)) (lf 954848891969896476)))) (node (node (node (node (lf 548871) (lf 136348770959400) (lf 548871) (lf 548871)) (node (lf 26940786663433) (lf 7527109346167288709164) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 136354877866086) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 8191246162823429537812) (lf 974931) (lf 974931))) (node (node (lf 24740957921293) (lf 981901276059746388) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282388643) (lf 1117009263874179124) (lf 12282388643) (lf 12282388643)) (node (lf 122060287918278) (lf 138004682096662) (lf 122060287918278) (lf 122060287918278)) (node (lf 2007261) (lf 891813892429758502) (lf 2007261) (lf 2007261))) (node (node (lf 10182981046450943836164) (lf 9150422815860589019164) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691405471) (lf 9150485882748046737466) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321423) (lf 1130514570432561222) (lf 15101321423) (lf 15101321423)) (lf 3162411)) (node (node (lf 6375858207) (lf 1053942375476805672) (lf 6375858207) (lf 6375858207)) (node (lf 127007486189767) (lf 123158724870216) (lf 127007486189767) (lf 127007486189767)) (node (lf 991335) (lf 8781505937789120135176) (lf 991335) (lf 991335)) (lf 3277151))) (node (node (node (lf 1335435) (lf 128652189450292) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 8633995055385167888428) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 1103490769484300296) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 972886377069330454) (lf 2023603) (lf 2023603))) (node (node (lf 7526974222789667537028) (lf 1035951068926492768) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11437512784544503578662) (lf 16643981364) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272265) (lf 1130500274499485732) (lf 15101272265) (lf 15101272265)) (node (lf 3350935) (lf 972874282441244714) (lf 3350935) (lf 3350935))) (node (node (lf 14563844233) (lf 112160655638556) (lf 14563844233) (lf 14563844233)) (node (lf 106115557171377) (lf 8486484160886587736122) (lf 106115557171377) (lf 106115557171377)) (node (lf 17248821471) (lf 7010393326728413020168) (lf 17248821471) (lf 17248821471)) (lf 3408183)) (node (node (lf 12953297041) (lf 1116998268757737512) (lf 12953297041) (lf 12953297041)) (node (lf 14027399367) (lf 9150593979034708475980) (lf 14027399367) (lf 14027399367)) (node (lf 59930565173291) (lf 828743704692031500) (lf 59930565173291) (lf 59930565173291)) (lf 3457393))) (node (node (node (lf 10000375941) (lf 12214951990) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877965025444) (lf 900819985864507444) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8265082710607389065360) (lf 1130500272888872972) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147495) (lf 7969786158045244817434) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695903) (lf 15704580202) (lf 1695903) (lf 1695903)) (node (lf 16711688377) (lf 8633977046484216512566) (lf 16711688377) (lf 16711688377)) (node (lf 50033349713947) (lf 16845832234) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326221) (lf 936857586492899398) (lf 3326221) (lf 3326221))) (node (node (lf 102814874558611) (lf 128653330300956) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161600707) (lf 8265042170506912530496) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 7010456377123196321800) (lf 15504007331) (lf 15504007331)) (lf 3211591)) (node (node (lf 12013854883) (lf 1008922871206674472) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 8634085149367948017748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742797) (lf 7010456379322219577356) (lf 7315742797) (lf 7315742797)) (lf 3441021))) (node (node (node (lf 9740205138888510980100) (lf 981890281211904064) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416605737) (lf 1008911876090232884) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 1130507970007253012) (lf 1744981) (lf 1744981)) (node (lf 1007723) (lf 7453277329477995986980) (lf 1007723) (lf 1007723))) (node (node (lf 1450129) (lf 819740897712701468) (lf 1450129) (lf 1450129)) (node (lf 12685107357) (lf 126456051843126) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 104465953677374) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 8781587036667273412678) (lf 3326231) (lf 3326231))) (node (node (lf 1279038238836817932) (lf 112155286732840) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15369609349) (lf 8634103152771341254720) (lf 15369609349) (lf 15369609349)) (node (lf 61029808136231) (lf 7674593206973476683784) (lf 61029808136231) (lf 61029808136231)) (lf 3375445)) (node (node (lf 56628003282983) (lf 1053967664244621352) (lf 56628003282983) (lf 56628003282983)) (node (lf 1495254455284244554) (lf 126458467762266) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 7449960527) (lf 7969786150348663422988) (lf 7449960527) (lf 7449960527)) (lf 1053928084040663068)))) (node (node (node (node (lf 548883) (lf 918828891312324652) (lf 548883) (lf 548883)) (node (lf 3288670245) (lf 102266124582956) (lf 3288670245) (lf 3288670245)) (node (lf 6375989323) (lf 1130480481410842632) (lf 6375989323) (lf 6375989323)) (node (lf 1007667) (lf 972862187813158934) (lf 1007667) (lf 1007667))) (node (node (lf 80999653353768227677749252) (lf 1026937272601968724) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837769598262853778) (lf 1053962166686400564) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135254830104774) (lf 137999044395034) (lf 135254830104774) (lf 135254830104774)) (node (lf 1810621) (lf 999900283486847014) (lf 1810621) (lf 1810621))) (node (node (lf 10537312389) (lf 8265006121918684200988) (lf 10537312389) (lf 10537312389)) (node (lf 105015844192414) (lf 8412634134196832010298) (lf 105015844192414) (lf 105015844192414)) (node (lf 1008928926708908190) (lf 1130517869235929162) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309867)) (node (node (lf 12819095707) (lf 954865381221548072) (lf 12819095707) (lf 12819095707)) (node (lf 8486430125394151096454) (lf 125357748158536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121016361) (lf 8191246156226359771144) (lf 8121016361) (lf 8121016361)) (lf 3440993))) (node (node (node (lf 1597603) (lf 837769590141796359) (lf 1597603) (lf 1597603)) (node (lf 59926672416805) (lf 116559775957036) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 1130522262853320712) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 6493992588950267789338) (lf 1859795) (lf 1859795))) (node (node (lf 253969) (lf 15033491552) (lf 253969) (lf 253969)) (node (lf 101717107957927) (lf 8043618185729653817398) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777865) (lf 137999849701414) (lf 1777865) (lf 1777865)) (node (lf 3383707) (lf 972888576092618794) (lf 3383707) (lf 3383707))) (node (node (lf 1777849) (lf 116558702215196) (lf 1777849) (lf 1777849)) (node (lf 141300197695665) (lf 8412724206189379584058) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397716005191888) (lf 828743704423596040) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522875)) (node (node (lf 1843393) (lf 1026930672914726952) (lf 1843393) (lf 1843393)) (node (lf 14564335817) (lf 9150611993433217990732) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133265261609034) (lf 7674512144379207122956) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424627))) (node (node (node (lf 1220741) (lf 954865384644313146) (lf 1220741) (lf 1220741)) (node (lf 8707709976289488437388) (lf 1008906378532012084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229187940496) (lf 1130514566540247052) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2040055) (lf 7969903251635556663322) (lf 2040055) (lf 2040055))) (node (node (lf 3288473613) (lf 774704900767809564) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957909034) (lf 9150503894947532996662) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696388194831515674) (lf 138002668585002) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260687) (lf 972888582535184458) (lf 3260687) (lf 3260687))) (node (node (lf 120409073901723) (lf 837764092583575592) (lf 120409073901723) (lf 120409073901723)) (node (lf 14295834819) (lf 8412634137495366893632) (lf 14295834819) (lf 14295834819)) (node (lf 1876069) (lf 738665108498317320) (lf 1876069) (lf 1876069)) (lf 3342663)) (node (node (lf 29140078370853) (lf 14227767336) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314784459) (lf 8634103163766457532500) (lf 129207314784459) (lf 129207314784459)) (node (lf 892973) (lf 7010501415318493364236) (lf 892973) (lf 892973)) (lf 3383707))) (node (node (node (lf 13490069641) (lf 918844284475113544) (lf 13490069641) (lf 13490069641)) (node (lf 4362477609) (lf 954873077803057204) (lf 4362477609) (lf 4362477609)) (node (lf 1531287650685304852) (lf 1130525562193559572) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2056411) (lf 8191327236412815376420) (lf 2056411) (lf 2056411))) (node (node (lf 1543675923) (lf 10469408796) (lf 1543675923) (lf 1543675923)) (node (lf 864795044787617948) (lf 7527136375461634375738) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101305037) (lf 138002669437008) (lf 15101305037) (lf 15101305037)) (lf 3277083)) (node (node (lf 12684861595) (lf 125351036878888) (lf 12684861595) (lf 12684861595)) (node (lf 1026932878649868420) (lf 126456722931776) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 131407143297191) (lf 891787497708011528) (lf 131407143297191) (lf 131407143297191)) (lf 3490133)) (node (node (lf 88858040197222780681601030) (lf 1117019159478976552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082829) (lf 8634103170363527299168) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407344877774) (lf 7453376395475658784780) (lf 131407344877774) (lf 131407344877774)) (lf 10470121500)))) (node (node (node (node (lf 1138821) (lf 1053936880133685292) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 7822320301741961707564) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 1130493675550572552) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 972867685371379734) (lf 2023669) (lf 2023669))) (node (node (lf 81000834017453136196747268) (lf 14228185172) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11363716796102272647188) (lf 1035951066443415604) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426865737) (lf 1130512368456482842) (lf 66526426865737) (lf 66526426865737)) (node (lf 17248821441) (lf 7674737338654227218470) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256632915856606773254) (lf 7822320292945868685340) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 21475369008) (lf 8043735281518988918842) (lf 21475369008) (lf 21475369008)) (node (lf 193520556818520) (lf 972891876976427088) (lf 193520556818520) (lf 193520556818520)) (lf 3178801)) (node (node (lf 12953313437) (lf 1116994970222805032) (lf 12953313437) (lf 12953313437)) (node (lf 44535120453641) (lf 128656283091016) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121000009) (lf 8781587002582412951560) (lf 8121000009) (lf 8121000009)) (lf 3424613))) (node (node (node (lf 1409359877) (lf 918834388870463542) (lf 1409359877) (lf 1409359877)) (node (lf 11068532859376786292748) (lf 8634085127377715462188) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6510223433) (lf 666609718919331852) (lf 6510223433) (lf 6510223433)) (node (lf 991349) (lf 7305658335394219212826) (lf 991349) (lf 991349))) (node (node (lf 1187979) (lf 15301927012) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925158) (lf 8633913996089433210934) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368585) (lf 1130507971215212582) (lf 14564368585) (lf 14564368585)) (node (lf 3260681) (lf 936849889374634032) (lf 3260681) (lf 3260681))) (node (node (lf 50031738724379) (lf 9150593952646429409308) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 125356808634426) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 8191020976244990836744) (lf 7181492323) (lf 7181492323)) (lf 3350935)) (node (node (lf 2886000675) (lf 13422362664) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 126457528238156) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234498250) (lf 76968632696844) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3449251))) (node (node (node (lf 188423) (lf 1026922978950807610) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 864793387331960884) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 1130525561656688652) (lf 14698586323) (lf 14698586323)) (node (lf 2023607) (lf 828753601907441700) (lf 2023607) (lf 2023607))) (node (node (lf 5436219409) (lf 864776894657396764) (lf 5436219409) (lf 5436219409)) (node (lf 105015911276699) (lf 116560447045686) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 101166881923120) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195157) (lf 7969885257028256448574) (lf 3195157) (lf 3195157))) (node (node (lf 8043618172539944263818) (lf 1026915279751708712) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15369674947) (lf 116561118134336) (lf 15369674947) (lf 15369674947)) (node (lf 15369789605) (lf 7305649318299359805448) (lf 15369789605) (lf 15369789605)) (lf 3293515)) (node (node (lf 125905692565667) (lf 1117012562409111592) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 128657088397396) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726117) (lf 828753600296828940) (lf 15906726117) (lf 15906726117)) (lf 819740903416971292))) (node (node (node (lf 221195) (lf 1117002668079775816) (lf 221195) (lf 221195)) (node (lf 12886352044) (lf 1117002666804314164) (lf 12886352044) (lf 12886352044)) (node (lf 14832803989) (lf 16844668950) (lf 14832803989) (lf 14832803989)) (node (lf 2105595) (lf 891803990382428198) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 7822239228152575868956) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244511) (lf 8486367067296275890234) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832738461) (lf 1130512370872401982) (lf 14832738461) (lf 14832738461)) (lf 3440925)) (node (node (lf 14832345229) (lf 837769590141796392) (lf 14832345229) (lf 14832345229)) (node (lf 1630279) (lf 9150503904843137646664) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 7674638242969750470664) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3277145)) (node (node (lf 127005875298467) (lf 819749693805723692) (lf 127005875298467) (lf 127005875298467)) (node (lf 15906513101) (lf 128657893703776) (lf 15906513101) (lf 15906513101)) (node (lf 909393) (lf 8781623033578455236620) (lf 909393) (lf 909393)) (lf 102263909990440))))) (node (node (node (node (node (lf 286725) (lf 125353654517800) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 11543150636) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898132620) (lf 128658162139236) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 663601) (lf 972878684514615316) (lf 663601) (lf 663601))) (node (node (lf 1663115) (lf 1026932874555457612) (lf 1663115) (lf 1663115)) (node (lf 3959857203) (lf 13690830900) (lf 3959857203) (lf 3959857203)) (node (lf 14967005383) (lf 138002265882646) (lf 14967005383) (lf 14967005383)) (node (lf 2105565) (lf 7010555472807673069606) (lf 2105565) (lf 2105565))) (node (node (lf 1220629) (lf 7084387479601361141788) (lf 1220629) (lf 1220629)) (node (lf 11732417495893667069982) (lf 8265042167208377647162) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1576312102422429726) (lf 1130522266477199422) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3227943)) (node (node (lf 6375596059) (lf 1008906378532012072) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106338197510) (lf 119860189937736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121016421) (lf 972878683709308936) (lf 8121016421) (lf 8121016421)) (lf 3490139))) (node (node (node (lf 1204359) (lf 116557292929076) (lf 1204359) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 7822338316140471222316) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 138001058430984) (lf 13893198023) (lf 13893198023)) (node (lf 2056439) (lf 118759604551702) (lf 2056439) (lf 2056439))) (node (node (lf 112711552835717) (lf 1117012563684425818) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307581975) (lf 15435874356) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368585) (lf 1130494776941264932) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 8781587019075087368230) (lf 3252619) (lf 3252619))) (node (node (lf 1515669) (lf 109961632350236) (lf 1515669) (lf 1515669)) (node (lf 12953575601) (lf 116560715481146) (lf 12953575601) (lf 12953575601)) (node (lf 15101321433) (lf 5460866824533992112136) (lf 15101321433) (lf 15101321433)) (lf 3506485)) (node (node (lf 1286289) (lf 981890277923356712) (lf 1286289) (lf 1286289)) (node (lf 48933703852041) (lf 116561923440716) (lf 48933703852041) (lf 48933703852041)) (node (lf 8120770601) (lf 6124985642184786214924) (lf 8120770601) (lf 8120770601)) (lf 3457387))) (node (node (node (lf 10000343173) (lf 1053942377691824182) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 9150638997438796218412) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556881) (lf 1130494775330652172) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007269) (lf 101165404864538) (lf 2007269) (lf 2007269))) (node (node (lf 1695883) (lf 15436144742) (lf 1695883) (lf 1695883)) (node (lf 12953526455) (lf 7822320307239519846454) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 1130525563401519142) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 891817192172601406) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 9150620974244193681436) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1728707) (lf 136351925076026) (lf 1728707) (lf 1728707)) (node (lf 15369789603) (lf 6051225685288554807304) (lf 15369789603) (lf 15369789603)) (lf 3522881)) (node (node (lf 11208532131) (lf 1117004865827602472) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 8634058127770183745620) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 693631311247785996) (lf 1941613) (lf 1941613)) (lf 3375485))) (node (node (node (lf 1630343) (lf 12483387450) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 12482723892) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 1130500273425743892) (lf 1728659) (lf 1728659)) (node (lf 9445854497302812229816) (lf 828759099465662500) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1187977) (lf 1116978477548240924) (lf 1187977) (lf 1187977)) (node (lf 1126004372998078618) (lf 9150593966940080570422) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224362949183415074970) (lf 1130517867491098672) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227927) (lf 7969903275824812474438) (lf 3227927) (lf 3227927))) (node (node (lf 1279038238836817932) (lf 102258474123304) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15369576581) (lf 119859653066816) (lf 15369576581) (lf 15369576581)) (node (lf 7449927719) (lf 7010510420318724866056) (lf 7449927719) (lf 7449927719)) (lf 3211601)) (node (node (lf 125355399856260) (lf 1117015860944044072) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 125358956118106) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 972854491231895564) (lf 15906480301) (lf 15906480301)) (lf 954848892238331932)))) (node (node (node (node (lf 155659) (lf 1105960) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 8043618180232095678508) (lf 3288670247) (lf 3288670247)) (node (lf 6376005711) (lf 136355146301546) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 8191327227616722354196) (lf 974899) (lf 974899))) (node (node (lf 42334217707533) (lf 981901276328181844) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282388627) (lf 14227767348) (lf 12282388627) (lf 12282388627)) (node (lf 135254830153938) (lf 1130493676758532122) (lf 135254830153938) (lf 135254830153938)) (node (lf 2007229) (lf 909828290939273254) (lf 2007229) (lf 2007229))) (node (node (lf 10537312403) (lf 102265050841116) (lf 10537312403) (lf 10537312403)) (node (lf 105565935583414) (lf 109963645616186) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101321375) (lf 1130517868967493702) (lf 15101321375) (lf 15101321375)) (lf 3195179)) (node (node (lf 1302683) (lf 1116992771199516712) (lf 1302683) (lf 1302683)) (node (lf 15503794375) (lf 8486529204579442917448) (lf 15503794375) (lf 15503794375)) (node (lf 843849) (lf 7453376393276635529224) (lf 843849) (lf 843849)) (lf 3318163))) (node (node (node (lf 1597579) (lf 136348770959412) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 9150503889449974857772) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 1130512367248523272) (lf 16040714439) (lf 16040714439)) (node (lf 2056419) (lf 972888576092618774) (lf 2056419) (lf 2056419))) (node (node (lf 7527046280383705464964) (lf 1053965467436007520) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503578646) (lf 7084387493895012302902) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950553) (lf 138001058660388) (lf 16711950553) (lf 16711950553)) (node (lf 3416479) (lf 111063023042602) (lf 3416479) (lf 3416479))) (node (node (lf 14564139157) (lf 8412670146501176623132) (lf 14564139157) (lf 14564139157)) (node (lf 12953559225) (lf 8634058113476532584506) (lf 12953559225) (lf 12953559225)) (node (lf 15101305041) (lf 7305541231908302716936) (lf 15101305041) (lf 15101305041)) (lf 3424567)) (node (node (lf 15100780689) (lf 12885426216) (lf 15100780689) (lf 15100780689)) (node (lf 14564270279) (lf 123158993305676) (lf 14564270279) (lf 14564270279)) (node (lf 59930564976683) (lf 7010429357724455305228) (lf 59930564976683) (lf 59930564976683)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 864793392096739386) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693858444) (lf 918834384642424884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 941365585509941392) (lf 138001058463756) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147447) (lf 972878684917268506) (lf 8121147447) (lf 8121147447))) (node (node (lf 927828394321723526) (lf 15704612970) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 136352328261814) (lf 9150485880549023481910) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696389844703002698) (lf 138001460477994) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162383) (lf 972886383511928902) (lf 3162383) (lf 3162383))) (node (node (lf 120407060603027) (lf 136349911810076) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235342531) (lf 8412616123096857378880) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 7305604282303086018568) (lf 15772442819) (lf 15772442819)) (lf 3227975)) (node (node (lf 15235080355) (lf 1026937269984591912) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 9150593983432754987092) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315742765) (lf 7969687071156861091852) (lf 7315742765) (lf 7315742765)) (lf 3473789))) (node (node (node (lf 79791760605864921497911300) (lf 1035933476740448320) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288703017) (lf 1026926274868150324) (lf 3288703017) (lf 3288703017)) (node (lf 48933972369429) (lf 1130514567077117972) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007707) (lf 7969786163542802956324) (lf 1007707) (lf 1007707))) (node (node (lf 1712273) (lf 837755296490618908) (lf 1712273) (lf 1712273)) (node (lf 12953559213) (lf 128655075131446) (lf 12953559213) (lf 12953559213)) (node (lf 14832853197) (lf 138001461477438) (lf 14832853197) (lf 14832853197)) (node (lf 3162395) (lf 8191327255104513048646) (lf 3162395) (lf 3162395))) (node (node (lf 156132597465100) (lf 116553870114856) (lf 156132597465100) (lf 156132597465100)) (node (lf 15369674885) (lf 9150611986836148224064) (lf 15369674885) (lf 15369674885)) (node (lf 131407143526567) (lf 8781397851398063046664) (lf 131407143526567) (lf 131407143526567)) (lf 3391829)) (node (node (lf 56628540153895) (lf 1117018059967332392) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495254455082893324) (lf 9150639022727563657306) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 131407411994831) (lf 855785093665898508) (lf 131407411994831) (lf 131407411994831)) (lf 1116978478555529244)))) (node (node (node (node (lf 548899) (lf 954857688062918700) (lf 548899) (lf 548899)) (node (lf 2751766537) (lf 8412580083304722071596) (lf 2751766537) (lf 2751766537)) (node (lf 7449731147) (lf 1130484879457419272) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 999883785980035094) (lf 811059) (lf 811059))) (node (node (lf 81000833945388945089052676) (lf 1053958870366240852) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 29140480991253) (lf 1117012562409111604) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777753) (lf 1130500273828397082) (lf 1777753) (lf 1777753)) (node (lf 9445858999802391134396) (lf 1071957877524906022) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 14295474325) (lf 8412580074508629049372) (lf 14295474325) (lf 14295474325)) (node (lf 1581121) (lf 8633995063081749282874) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1130522267282505802) (lf 1843297) (lf 1843297)) (lf 3440941)) (node (node (lf 14966579355) (lf 981886979388424232) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 9150620998433449492552) (lf 1646665) (lf 1646665)) (node (lf 991333) (lf 8781541966586139164680) (lf 991333) (lf 991333)) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 837769595577647158) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 8486484153190006341676) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750395977) (lf 1130525561388253192) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 747682203357724698) (lf 1859763) (lf 1859763))) (node (node (lf 647185) (lf 15033524320) (lf 647185) (lf 647185)) (node (lf 105015777091751) (lf 8264979114614571089974) (lf 105015777091751) (lf 105015777091751)) (node (lf 2040025) (lf 1130500274633703462) (lf 2040025) (lf 2040025)) (node (lf 3178761) (lf 999917870841004074) (lf 3178761) (lf 3178761))) (node (node (lf 14564139145) (lf 9150566931048665137180) (lf 14564139145) (lf 14564139145)) (node (lf 17248559289) (lf 123157785346106) (lf 17248559289) (lf 17248559289)) (node (lf 1859683) (lf 7305577260705321746440) (lf 1859683) (lf 1859683)) (lf 3244351)) (node (node (lf 1008911880251736208) (lf 1035937872303685672) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 14027399305) (lf 125358016593996) (lf 14027399305) (lf 14027399305)) (node (lf 109412288176133265261609002) (lf 7969660049559096819724) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3252619))) (node (node (node (lf 1351813) (lf 954865384912748602) (lf 1351813) (lf 1351813)) (node (lf 3288719403) (lf 1026920777309929524) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 936825696159399948) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 8191327230915257237530) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 85765396955164) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957909018) (lf 112162400469046) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610379350219) (lf 138003205521450) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293455) (lf 972891881070067792) (lf 3293455) (lf 3293455))) (node (node (lf 120409073868947) (lf 864785690750451752) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369576643) (lf 112163071557696) (lf 15369576643) (lf 15369576643)) (node (lf 7315693605) (lf 6493992579054663139336) (lf 7315693605) (lf 7315693605)) (lf 3162443)) (node (node (lf 55528357437477) (lf 1008926169741606952) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314800843) (lf 125358553464916) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315693645) (lf 7969732107153134878732) (lf 7315693645) (lf 7315693645)) (lf 136348770959367))) (node (node (node (lf 900799099506311300) (lf 1026930675532202056) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91880723694654925561987088) (lf 981894675969933364) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531287650886656020) (lf 1130534358286712852) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 2056379) (lf 792724797103882278) (lf 2056379) (lf 2056379))) (node (node (lf 1812111379) (lf 7084369465202851627036) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 7822284280641524072506) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 138003608961118) (lf 15101304989) (lf 15101304989)) (lf 3293467)) (node (node (lf 86322065875085) (lf 126450682724392) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276696379524) (lf 128655746220096) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 135805189808295) (lf 828759097586614280) (lf 135805189808295) (lf 135805189808295)) (lf 3539285)) (node (node (lf 88859811084653856798556166) (lf 15435874344) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832738507) (lf 125359358771296) (lf 14832738507) (lf 14832738507)) (node (lf 16040935630) (lf 7969885229540465754124) (lf 16040935630) (lf 16040935630)) (lf 94567328481320)))) (node (node (node (node (lf 1204357) (lf 1116987274916986924) (lf 1204357) (lf 1204357)) (node (lf 58827831861283) (lf 8265042159511796252716) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448523) (lf 747672312786239496) (lf 14027448523) (lf 14027448523)) (node (lf 2056437) (lf 101166210138134) (lf 2056437) (lf 2056437))) (node (node (lf 95118293082253) (lf 14228217940) (lf 95118293082253) (lf 95118293082253)) (node (lf 1387172460461588500) (lf 1117015860944044084) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769417) (lf 1130514567479771162) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303889002688) (lf 7969885243834116915238) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1252017190627065862) (lf 8265042150715703230492) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 106115691421873) (lf 8265096210403906191418) (lf 106115691421873) (lf 106115691421873)) (node (lf 193520556818512) (lf 1130525566220091472) (lf 193520556818512) (lf 193520556818512)) (lf 3375413)) (node (node (lf 15100797085) (lf 12482723880) (lf 15100797085) (lf 15100797085)) (node (lf 5973286983) (lf 136352864600136) (lf 5973286983) (lf 5973286983)) (node (lf 8120999977) (lf 8191327221019652587528) (lf 8120999977) (lf 8120999977)) (lf 3457381))) (node (node (node (lf 2483101701) (lf 954863185621057590) (lf 2483101701) (lf 2483101701)) (node (lf 11068532859376786243596) (lf 123156845821996) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 101553310987325458780586000) (lf 1130484879725854732) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958565) (lf 7453232287984164061210) (lf 958565) (lf 958565))) (node (node (lf 1187975) (lf 15301959780) (lf 1187975) (lf 1187975)) (node (lf 1107989974287311026) (lf 102266795671606) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16711885013) (lf 1130512369261789222) (lf 16711885013) (lf 16711885013)) (node (lf 3293449) (lf 7969885249331675054128) (lf 3293449) (lf 3293449))) (node (node (lf 50031738740763) (lf 123155772080156) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 8634112156672061128762) (lf 5033746499) (lf 5033746499)) (node (lf 7181459523) (lf 747672307484508168) (lf 7181459523) (lf 7181459523)) (lf 3375425)) (node (node (lf 3422871587) (lf 954875276826345512) (lf 3422871587) (lf 3422871587)) (node (lf 50033081294923) (lf 9150639015030982262860) (lf 50033081294923) (lf 50033081294923)) (node (lf 1126030764565946594) (lf 855760899175268364) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3506553))) (node (node (node (lf 319495) (lf 1053944576446644282) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 900822184887795764) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 1130534357749841932) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 8781397866791225835556) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 954848888546983964) (lf 9731940489) (lf 9731940489)) (node (lf 1126004373065261234) (lf 8265123229802647207990) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122610245001371) (lf 138001058758704) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227925) (lf 7969903271426765963326) (lf 3227925) (lf 3227925))) (node (node (lf 8043618171440365453450) (lf 1053936877918584872) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14295867593) (lf 8265123235300205346880) (lf 14295867593) (lf 14295867593)) (node (lf 15906676901) (lf 8781388844198808289288) (lf 15906676901) (lf 15906676901)) (lf 3342667)) (node (node (lf 125905692565637) (lf 14630469672) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634004080183119200394) (lf 136353669906516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726093) (lf 7305658327697637818380) (lf 15906726093) (lf 15906726093)) (lf 900805696441352220))) (node (node (node (lf 352267) (lf 13422878792) (lf 352267) (lf 352267)) (node (lf 11879678096) (lf 13422362676) (lf 11879678096) (lf 11879678096)) (node (lf 9003002018649834406036) (lf 138000520839190) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056429) (lf 909818389160345638) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 8264961085922410414108) (lf 14161191059) (lf 14161191059)) (node (lf 34638576148527) (lf 8633941019886220738618) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 1130514569895690302) (lf 1826911) (lf 1826911)) (lf 3473693)) (node (node (lf 8117414155484147122316) (lf 864791188308672552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027628456416746422278) (lf 112163608428616) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1108012517094375590) (lf 7969786148149640167432) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342681)) (node (node (lf 100066766635142) (lf 864785690750517292) (lf 100066766635142) (lf 100066766635142)) (node (lf 14027432077) (lf 136354475212896) (lf 14027432077) (lf 14027432077)) (node (lf 909361) (lf 7969687075554907602964) (lf 909361) (lf 909361)) (lf 112159514787880))))))
set_option maxRecDepth 524288 in
private def p28876 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x406633a8673010e2eec1f08c5307ea343a80bc131184531161158c44a02b19cc5775013807a01aa808c6770c66189c0c88fa505820c52807ccc10ada3432806c7c50d893c2630d867b1e121ec2805c5eb17e140260729007809e02aa802c7c50e1d3f667ec8706a007017c7fa50018d9e1f0c3614f9381060114055471d8cee2d02382c41f1f251ab620b841b1a191aae3aa80bb0d5a1b62350c7050e161a8435586b70ea61c727ffc6d301753ff63008cd49ff702ec36786d30d421a9c35b874f0e3b1c740374ff98f6e1d3a7fbc25d0c02330c6878ff508361c2c355875307093fd60de81f69f27020c33a86731f253fce33b82a1061e0c9466f4fed8cea19cc20b841b1f9f33945dd8ce2801701fc11680d50015313e5dd8d1084ef3e946668fcf1f5609dc7d28fb90cee0644188831505423fb46274fef80d6001408e4fed990201947f6818301f2017406a822d04c601fc7f78ff3019e10247f14ff381de3fc63008cf49fdf19cc043881d0b6633ca7f6cc991fd706a47d44fcf9f4a337a7e5c087083e033a13bc0651f96071c7e7819104ed3fa67f280ba9fcf1edc3734fe58dce3f663db86d284ef03847e581c7009e020c0328fab0cee0c4406783171f7a3f6411482770402337c032862f0c4e15e4210838d00ee08647ef4fe381761b4c35386e702453f7e3008c3284ef19d413b8fdb1fbe3c547f081830c0232227f0c60119413f7e7ea8ca3031631e27eac183030e322a13bc27719bd1c76004838084ef3f7420481c700ca18bc313800b01ba1c7466a842104ed1c7606e86750ce61c745dd8421085a34546508fd51a3d1c760e380650c5e189c13bc5790401002e12e86750ce609dc7c4871d0016017403086a118fa32143868bbb044616cc6434fdd80fa01fc64a4fd9838e013c0f04fcb810601947d586830cfe19dc126819106220c5418b82b701c2033c7de8fcb1fb233346408cdf1932098c0c1807d0812020c02e8f8901ba036467a8c27008a0ffc0574fdb992e060c63f4fd999be3f646574f85810605e47c24fd9845633327e6c7c30dc53f2e33b8315056e3f340228fca9faf07645034fd58b66132c4ed4fa380ba3e8a7e9c06b01763e1e7c386b69fa301947e7c2b703fd1bd63d486f49f9b1a0c33f8083049a19dc18880e1035202aa7e5ccaf19be084c6134fc98ce627e27e3c6770436267a7e2c67706460adc1874fc384d609327e0c25900be19dc05d8f890da60c5c353830f0e0e0a840fa4f959f2a1c127dfc18302393ef60b98fa89f771f143784fb98d0619fc1284fb78f861d2a7dac0bb0da63ece353874f06fd3ec63788faf8f8a1b427d6c1910cee0c9e19383109f573e9467c4fa98cee19d47d3c08502b93dfe319862700ca0b047bf4fa58cee06447b64fa381f23e8605d86d31f3f1a9c373811e9f3b06547b84f9b823a07d4384c6e90f521c227ccc11d00d63e5e3718f958f861ada36ec7c50db93e4e1fa83e09e6b021c79a4f918d561c2a7c7cbbb09293e360988c3883d71c2c05d86ab0dad078e0f1802103d53e2e0de81f49f1309dc05d871d1f0f1f0c3674f85809a02aa7c1c6750ce6106420a8f819a262eec68d4f7f8cee032418a4f7d841e258a7bdc6771ef3030418a4f7780ca1eb60e381fe8d671acc3d64f75804600d40f04f7380963c5a3e3c7c70cf53dc633b86751edf02140b04f6d864a0c4235ac42d0a691abe16b87310e661ad4357871f0e5a0a6410582ac9eb73d6c3984f6b8c9212a43334f69839a073c31d4f67827a05a2390c7cb0e413d960e580369ec71ad439f831a9ec30c6c1578f5f8e7e1cae3ea872a9ebb1dbc3e587928e47192422d84ab09f6045c23f46b18e460c6c35887429eb71f5438f4f5985363cde33d8f370e45198631e86608f6b1ed430d47718f7a1dc23c0c7d50f010b8e33b82e29eaf1bf47aac7bd0e453d4e01880330aa53d46178869688ab1eec3de87948897112c06184549e9f007c01983729e9b07247a44533869614ca5ddc087084e0d2c1f24bb1976216142cb8bba97632ed42c68bb09e973d2c6cd839b1b253d2e1d2839f1b210b9633b82eb05c93d2633b82e49e8f030406185149e8b19543344f4385de1a5a7a0c0670cb20e52000c009000a0004206839906fe047c3a88f3f8f521ba279ec1930a293cee06380cb006d3ce633d879d1e6f1ef43e641cb8392072c31d448d8cb21234033842707293cd621483e49e6719543314f318862033a797c4f5080d3cb63148635091d1e263e187889e5702fc06481b69e5328641758b009e4f19cc33b8b449e4b018c07480769e4703b4790c33305013c7e21f874b0f861d92299c087084e0f72297c627091d124e249862b091914a6299852f0d2d148e29485230d2d3c7661884cb186d3c6e247848d0cb23c62789c087068a3c4a78cc42100ce0eb41a183949e2f018c07583b700ed3c560c9852b08461452789c3f3083e0f72788c67b06321f243e587409e1f13f434b4f0d8cde0f042e684cf899e3c2e33d87811e131f543e345b98cde17341e085b89e0f19bc2ed823b1e0b19ec38c87af0f9d3c0e27a8696889319bc1e084d48887110c22480ce9e03040c0ad4eff8c6a18ac0ff857e88c318f4327866088bf117c23080369dfb18f4330860f05313bee338828905f20b5277cc5d307d93bde13885d504753bd621c843d1759) (ReplayFast.packedGroup 6 0x19cc7ce800b0326322c0c78c790cea19cc8408c8709960c1e2d98bf0801718cc3138f8f1096002c17b82c50e6e0a9c3858419060d1cde7c7884b00160a9c319862705ee0b1438583070e6e064c33b8cd905a625f239bc05b04ca0a9c38580d921220c1c03e818f0302425c835841d20e90c1e132818f0302405438387b70e6e0c1a385c2a704ca063c0c080cd00b60834104870b1946326464b8c8f066631ac41c906d19291d4e1698abe8e1708341538419a12e0b4c6658ccd06662b0a005cf8f2022002c1068cef19c20ccc828400b831e404464d8f8f032641344258f9b19de002c20c90911a1510660c78c9b211a016c33a867304ce269c0fb870b0f1e1d4c20c8cff09962d8c658c5b3199d269e33a86730ada33f45dd8cff0996269a005c18f193601f40c080c1018a016c0ce833320e2036412c90911a1610747c48229199e002c1158c51200e32c2425c19310954146060828119c1212e425901120a233ba20cc0cd018a19d43398bbb07ca33f419e8419070d1ece3e587b30c353e6e84680f90302016c7cd80cd0ce6099c2fb8d0aa09b4044684484b862e3e3c319862705ee0a9c162884b03262644060820d050233a27fac1bd05a608a41104ca38326328a425cff5054e41dc13283172132212c27f818f0302016c34086750c4e19fc3398631091e12545dd8c9f082a0f0456b909b01763f8c36980130f6e1c1c0fa81fb209a158c78c8406a137063c06680c101b632841d9c5310766114a84cd077212e04f40cd8904a12f19dc55f50958cea19dc83b82f91665424e33a8b669f1f064c6639011197a189c0c78c910cea19cc33b8631196a0b4c59984cb1f1e3302570c0f9023d17b62f68ae0a12303347be508f85a632d2846c1bd199d41360c7820d0412413464b508b87f20f82844c26104ae3382843c0cd0ce6104c20b8d111a4a42162ba85faa10709a466d5081819a031483fc67520fb19cc83dc34507c941e62b182009fdf060406083071f330c5c14046bf80b61afc3c7870b03ea004c0038f988d7f016c35f86eb1fdd3e0e20e8f82a0ef19d4572507581760c1c36a87a90e7141ce12f8ccea0e333841538c7e98d703440698c43066631aa7d7cff515fd1a8e00c80bb1f5e1a8a837c78f0e2941b60de83070ce61cdc39d87b70f1e1c1c36b81fb0176158c20e85fb1f0541ae65282d319b51d5639e8754a0d31cec3c786f6a003400405d50678da202ea7d8c2d301763ec40a0506599960b4c6705063987e0c727e8c1c71fa141860299030a0bf016c069809500da417635d86c69f9303e408e4f7185a60882656c1950621311603f82208f07319c0c78fbd0ce63f240ae86330c4e3114524905d195a1e0c15f4cad8d0619fc7918250988b063c7b8801f00623ef43198627045207846228cad1f5a03b415f82c704f53f266338fc90ce6074c0c78fbd20ba2aac0ea8a48a0bb1a0c33f8252a0b70934129905981c60a02399c7cb0e65415e0608280919b038c46650558ed61cf436646cb8e2a1e3c365504d991e412e0718c6b848209ea633c15d1f92326416381311836086464b8c6381da0a02630c08301c609048034c3f8f761d0a466c24104fd1abe33d87b90f961f220aec8cd0d5e3fd482686830cfe0574630818f1f7a30fc635833318ce412c631415d8ce61abc4678ff5209a19d433b815d20a9412e128822d2095415635788cd1fea413464c86810c3e19cc31881a9129a04d4555847f02162f72828c6270c6204d424750458c4e18c424a4f8781763e1c03648cd8cea19dc466808501f605c40af48cd824a306c63c90450ce62332822c67315de1abc7e482a719221eb410b8c8e9f3b17dc646445588aa1472357cf270ce61abc577478383223eb47ce8fbd0062007c7dc81e08d4f1a9c65b47318f961e0a357c2891f9219ac3398731181e18f432786af15551cc6339873116ee19dc1668cef208a3262398cfc90cd641441448730a0a7193c156820f063141463398fc90cd62964143873185ae1cc43ea873f04ea0c627b1cf630e6105760c781a902b91eee3de87ba8edf1f2c3b7504f8c860a1c14d4ff5862e3fd4793504d8ce619dc7fa8afea09719cc524501580be3e2c64a4ff58ce6405417c8b768be33fd42b185f0a0930a1c14c504799fe105c6855045832a0c52821c0850cea19dc01d803d18a231b407d817702bd3e160708f84a08319cc81fc4250bed3db67b68962a07b32542d98c9e9edb09ac81e82771eda083c65d503d9eda18cc313867703220c5481d82c09e3b3c7460d503b8ce617cc31386310aea40e624a90378ce640d621885f6a067095c12c8cb49efb19cc2fb4f6d9efa09ac353867319523db2818c1c703c13db633b8f6c995303342fb470d8f861c32622cca9188a3122817c52509213f1e33a867319a62eec6684fc18ce606f47e08fc713f140b60de856d03f53f667ec8f8aa0571edc3835029823a31f2810c0d901aa3052654c233045a32a235dc7b70d75406e33a867318622eec617501380be083480946a784ee406c8108fab0cea31ec353818b198e3c543008cc2a03701fc65a46a784ee31ec02e8fab2046097405d86d30d4e1b9c80d902780ba047a812c5b31981408e33a8673082e106c6608bbb197d3f8e02e8fe2a04303640988c20a03703cc07c901aa03f037405d501d8faa1cc280dcf9d1921)) (q (ReplayFast.packedGroup 6 0x88411485b1018609fa0e1d0a70bd20df483b826100fa061402d80bb0da21f143ac870f0de20b4c31786270b06070c807871c838717a4313837d0c5e160c1698261030a01f433586730cee133463585b30792089c59f82250bb606f40e281c30ad6304478450a7854619cc85390351a35429e83b826100fa061402d80bb0da61edc3a786d10f8a1c3c37882a318d6429c691c00b00b619d433990bb0a2a0dfc1c383a10ac617ec69085251a4542ee21184311a41429e02d90baa0ef0a8c81b90a7217e106c83b50bfa14e09a40c2807d00b602ec36987b70dce42f65708c7c99af016c19f90bd0016016c33a851506fe0e841ce8cd6a17b108c66a90bb873a0dfa85cc05b15c231ea662ccc50a4a330a85bc42d216b03b406750b384d23f52853c2a3206e336a850c2a70d7d41d612d8265196d3f560c2807d196a0aa463e4cd799aa149466b42a981f20a9c7f142a38cea19cc85082a320ea2eec68890b705520c146848fd5194734946518263083601f402d81bd214e15b485a81ea860b0aa403e818505a60c12154c0d301b60aa2182cd2504c619cc33a8bbb1a22106c043805b01761b3c3e186c3060a33a43008d1f0e0a107c8268c5c860b19cc33a8bbb21663494688841b04c6016c05d86d30f6e1d3c85c80650daa1ea439c800b0a5e347c18290ab0ac608141508308860b021c33a8673067a0f940618304a1733494688841b00b6331c2b68384a16f0a8c66c50b5841a33a2859c6730cea2eec688839d1e26347a858c583215f15b459f5075a1420a8c6928d1920ea342466c85b3215e328e6638ca304ed42be1518673214e33a410689f8a14f002c33b90a7062141d685082a31a4a325466c504d845a4132803c5eb200d413682682a48d4f1a9c65d4fc999fa0c441918cf09f33002c33b8865997a21941884d0b85420c52297c0870cea19cc20f80f10a5e0f92151c6730cea0a8c5dd904490cb0c8c65d44339f56342a182cf9d1f320c12152c03b01310a8e15190a10996346c7c1818700fa002c02d867719a6098c152843319fe0c5415084c901761b4c3db86e71f91132606c90748867334c33b82d310ce219407780ce854b132c1518421054a3432151c4cb1a2a036c8508d1b09923e0c0c3807d0016016c33b843319a6098c05d86d10da61b543e287b70f521c3c37387070e720a8c03290af19fe0c541508fc8a15f345468d867705a6219c06780ed0b63180467242a384c6002c33b8cc1054633fc18a831105423e2a151ccc1037a098c609818700fa19ac1698221044e0c242e785b1054510ce2658d1501b6428468d8f83030e01f4005805b0cee030c219837d19a6098c05d86d30daa1edc3d487070e7242bc838831506220a847c58cc1056e33ca7c5c05b1f160834679832319c942be2658d1b04c634540c382d3060a0c5c300828119c942b606c8413134d42a6205805b067e42a2855c05b21530e741c046a19f16429435050a7864633da7e4cfc9212d42962b185f2a14703640698c4ca14319cc2fb90798c4e18c42178494a0eb3eb4672500780b60e741c24f9f802a0dfa5b1c05b0372005c0de838120f23302297c029019d0ece21585f6801719cc066818f0016034c06d83b31886328438285f7200d0ece29786750cee2ccc0c986270c62123c0c880cd0016036c5b18f9f05a6340c1d98cfc9f3f002c0c98cd918fa03e429780b70302016c2838f9f0f1514be0c986270c62123c5b180cd0016034c06d90190a5e34541d98d0c8a5f2d8c0c9863109963444297800b01b6064c68f80cd076703041d94fc78a62114a154cc5d0e0a347a152cf9b1a31002e005818f019a19d43398b63054a32745dd8c8f200d0a965b1818f00163f740c080cd00b60a940c88193210641d405d86d10daa1f143d486f10e1e1d643c690a1191e19cc33a90a117760aa47e3909b01f2051c169909f860e33fa7e3cc8d213e342a154c2a91f8d42866428cd119fa427e07c909d85a6051a84dcc83190e31ac1e650998cea19dc627c2d316651b6636c80ba854b2d8c0c7800b1fba060406680c9018a016c33a86730322064c838908320da41d405d86d50f521ce48488c4f1776423484b82d30cd6325468c8c1309923c9c1528308992b0b4c33986771929425e64584cb190d423669284cb1f01313e83682d30cea19cc68884cb1a1a0c241f282a1189d421e6468417190d42166688c8f20ed420e841826104c633f46478d0aa107333c6688c8f1f3942063db86e7202941de7e3841719b541467ce9050a0eb033433a86731efa3e0c688908712f93e0633a86731f0141c633a867319fa34245dd84cb19fd41b67e384cb19b1414666782631a1541361f383e0854b16ac2d882a4a02b016c08f4303840a09ec15083170605401e0c78ffb8f0640f465243cd8b660f32154c2a919b13e7613090829f3713fc7c7c37d20893e2615081fe99473f1467b4c958b662d12647c673210931ae13082d3002a005c0a383c5044d313e01a81fe96c70df43138631032612524d3c2190746016c7fd42ab8d560e12152c2ab054a3c224becbbb1a31212e1378271135d1ab63568d130826346a41cc6cf01751cde844825b199d1c2e385826704d232f2385ccc904ca342a20ccc4f1a310aa6265850685470aa41518f0883ef16cc597400b8016106463e41eb83d607da20cc00b019a) (ReplayFast.packedGroup 6 0x1b4c3db874f067b0df41bf8385067a0cfc7cc900f1a350aae1ce840d00fa016c2b58d09197a061c42f84330e1615b4155485f881a01f402d8673085633fc42f90a52151217e3a787b70da641cc05d456b881a01f402d81850ad61c2c05d86d30f6e1d3c36787c30d6e0e74206871d80b61c722b5c42b030a0e74206807d00b6099c05d82610547099465a426780b61b4436987c50f6e1bc43a7837f038706140dc807d002a0cfc0a382d319a506e615181c30372036406d8b3f1f5a217a0dcc2a31a2e099c0dc903704ed099e2b582a303863fda0dcc1b904ce345c7be83bf0386411c7f94d178ad6099c33a82a31a2e40647fe8f1500fa19d43398cc319ce343c644820d1776060c68a84171f8233527fed01900163ff280ccd170bd2099c0e186750ce633f480c8bbb208d345e0e18d1708653f6e7be84328ad706e40e18fdb1efa10cc208902f04ee338412e856aa05f3eb40e181b904ce3f6c7be843308223fce841856a9fb7002c0e18d170866104480c8ffd16c6180403e813b1fb631fc07c8ff31fc54066385856a9ffb18cc31386771f8b0c4418a8323058115ae0e1807d00b60f6e64180f903063e82133c2a30372070c13383db0ad63df413b8b3e8e3b01b4004837e8ad70f6c13381b903860a8c03e805b0cea345c219841b0ad62d8c3a787b70da602ec09f8f150c4e0df43178583198615b438e4b3f8cea2cfa68bc1b91ef92cfe78a8d0287b7099c0dc81c307b63df47e2843287b70e7420682670cea0a8c00581b90a2a145c0e1807d00b63df42198b631a2e04fc05d8b3f07b5345e313837d0c5e160c68b42678546070c1338ff68e9719d428a86270c6240bc66a426783720efc0e190190386016c0dc82a30cea002c28a851704ce0e747be8433081a01f43398677067e0dfc3a5874f0f861edc3b286d3087e0fa41e08ffd017604fc43080ed162d3ff633982631892233c0718b1684cf070c15182671fef19d478a8fad1a0515ae20d837d0cea002c28a805b0ad60cf419f8f99201e0d041c24f998cea19cc7bfc08707c933167bf80ce8ad7106c33a800b0a2a016c1bf8387074215b46624267838606e47be843304ce15b47d68cbc84cf016c0dc82a30cea002c28a851703860df47be8433073a15ac1ed841b0c4e18bc2c1807d04ce1c72793c56d19690f6e20d837d0cea19cc36786d30f861edc3b2874f087e0dfc1c283e7067a0f6c807456b873a070c0dc8f7d0866106c33a82a30016145428b807d00b60cfc1bf874b0e9e1f0c3db87650da610fc1e08f2704cf04fc05d82671f3106e60e182a3085a10c421981b90b5615ac7e4c60119c515ae005867703860a8c2168fc90373070c1518431086610b4211862f0c4e06e4681856b19ce09dc66185830ada08344fb456b801619dc0e182a3084606e46818311064633d20dcc1c3054610c421981b90ad63f1613b860119c115ae1518431084606e40e184330ad6098c1ce8429085a102403e805b0ce619dc7d985b3167e02ec09f8b449f67016c6728cc1201e08347fb4b3f8da61edc3a78865873a016c59f41b983860a8c2148865037233fc7e28cf283733ff443281c3054610c4219856b04c60e7420480c3019601f402d833f0b6641dc10081b9044e3ecc38850778ac642a43a6827f0f8a08a438782249ffb0a8c21481c31ffa40667d68cfe9ffb102403e81c3054610c4219856b04c6016c09f8d0b81761b4c3db874f073a2cfe19f837e90cb070c151856b0852002c33b8d0b10ca33fc188832319e5219615184310c4e10b43178583038610cc00586730cee16cc59f856d10c9342e0e182a3086210cc2b582630852102403e800b00b619dc09f80bb0da61edc3a787071f3206f42b690a903f6342c67f456b854610c4211856b03862b842194d178e3a15b43008cb696c709741338cb695c33ff4665456b8386002c33b8ccf06220c8c66641c38546002c33a81c301a2034c06d85b105a62b84041856b0b562c5c80c8f1516c5304e1538c118b662af25b1c5ab05ee18cc31386730cee34546448cc3058a0a9c7be8abd0b6634822d5c423085a343a2b5c2a30386034c06d8ae1010616c416980d1001619d433985ab162e422c2b54b1780ca033a2d5c2a3085216aa570c6751e2a316a2b5c6751efa3c5468a8d210b6615aa42fc6751e2a339a2d8c6751e2a33522d5c1c301b60a8c21190bb1a2a325466a456b86fa18bc31386730cee42c466144cf8ce610442fb8f80838719d415181c30852021c83e43bf810e41fa0e1d07705a60a8c33a81c30812133c1df8d0d0ad6323c68d84111e2a34522b5cc8705ee18cc313867719820b14292c2a7157d0efe1519077038619d400584090a2a0b4c3398677082e102c1df83c3162e217c4308f7d1a42111c06744cf86fa104c20686ad208234520e1d07704c2061403e805b01761b4c3db86e7038632545708c868387070c83b826100fa061402d80bb0da61edc37382a3038a3df4266c05b15c23232154c18500fa0aa20e2c42d0862344a0e1d07704c201f40c2805b01761b4c3db874f0da21f1416982a309fe002c33a866b214e325460981c30a2a0d040e2837e86830e841ce8d170a4a34520e2c70f00fa005c1a082270b56133a0e1d07704c201f40c2805b01761b443e2870f214e32540e180650da61edc3a782d30546108c68a839d16c6))) (q (q (ReplayFast.packedGroup 6 0x10241828d23210a3df40fb8433082e314c3a541f79f0606e400586750cee07dc1698fc110b642da691c30508120df4209874b0a5e3df4356474b877e3452182c409081a10442058f81191e0efc686430386060c140c28fad1fee17b2182cfad060a0c0c15580650372002c3a58f7d1a2e426466b4d179a0610cc078852f2032033a66bc67519aa314e0788fc48e970f6c84c85079a06108467e4341868234842108d1287b733542108cd0868310942178d0e860b0c0c03e800b0cee0df4182831505420d047be8fab07b603e47cd85070e96098c7f14341860a0c0c0dc807d00b60cf47d58f9b0a0e108c2148cd51a2a098c1a043db80160c0c0dc807d00b6322463e852f04c6321c1a0c0bb194615ac3684305860606e403e800b00b619d46298f7d20a202ec36886d30f8a1edc3ac874f20e60f6c7fe83050a2a0efc66b8341067e328c69143db80fa016c6298f7d20a20f6a629c30300fa016c629902f20a202ec68b8d030846342268bc6d10f8a1d64181902f037201f468b8305084610a485d8ca31a2940be21884251a3d314e18181b9205e41446295073999e340c219852f194633fa817c6750cee10947cfcf9f1a0540664328cfea017016c85e41f78cea19cc33b8d1119b234945dd82d303ee34627fec6d30f6e1d3c36887c50eb21bc40dc807d00b60c141df837f19ae005484e4305837201f46928cd9060a328c68c4ff5810e41ea181c303055601940dc800b0cea03b47e2c8ab019d22161f4888486073eb41814cf1885e33c2651c33f0799141e6518cd8867b18c4313837d08621252181c303067a06142f6842d19f90cf6181833d037219d43398507199e33f42198bbb213d141e19e905100fa016c05d86d50f521e3418181b90cea19dc2838c4f19b210b4668430386061ce60c2818319050c0e19e9051037201f402d80bb18a61b443e2875906063424219842919fe0cfc7fa430385560cf4828807d00b602ec36a87a90e721b4c3db874f0da21f1438786f118a6030c03281b91a2e0b4c0a38015002642ac110856304520c0a68bccd90852335e36987b70e9e335c6694c5380fa016c1edc0bb0daa1ea43c683da867b06e433a8677086210bc2f6833d12fb345c67e45ed830a061c684433d80fa016c2f680bb067a25f41308cee92fb0cf466645ed867a10ac1ce826719dd0cf60618f208387429436987b70e9e1b443e286f1215242ac0e18cfe8557002c31986270cee3f1419e81b90cea19cc1558f7d086617b467e8bbb203233fa432c6750ce632c445245ed8866314c65e42ab85560cf46818cbd037219d431786270842109467e858310be10ca19ec2ab037219d431986270ce60cf420488651efa25f47e08bbb058a421c7fe9023054e17b27fec6751fe73c546904fc18cea1ab47898d0e92fb19d41be841b0d5a3c4c69048658cea19cc2d58f831a4a106c20b897d201516ae2048f7c867b0614155807d00b60cf42d58f7d0e1602ec36987b70dce42e419e82ab0b563df4385867505523c5464445ab837219d43178627084610b421890bb0b562194661433d830a01f402d833d1efa1c2c05d86d50f521e340dc86750cee313c66c818507b706e4283433d855606e433a8677067a1c2c1ed8fc108423e7e59982d319a90f6e0c2807d00b602ec36a87a90f1a06e4317862706fa160c7f981b90cea0f6c42fc56d17d90f6e0dc86750cee313c66d433d830a0aac03e805b085610942178d151986343c19f826501761b4c3db874f070e19cc85242ab899a0cf465e82ab00fa016c42f8f7d0e160f6a629c6750c5e189c1be88658ada160c5f6485f837201f42168431085233f42198cff0ada0cfc8548ff50e9a15ae3e28758867b0cf4266c409081a10442058f7d1f010cf60c281b900fa016c33a86730ad63df438580bb0da21b4c3e287b70de21c3c3ac86e7067a133485c8bbb0552426c859433d9efa01f40c2805b01761b4c3db874f067a32fc1548c8487c3021c1f0433d80b60e7419e456b830a0aac03e805b085a10c4214870b01761b4c3db874f0ad632fc4328cc08ad701f40c2805b01761b443e287590e1e10a421681b90ad60e740e28d0d18a60f2c2d98cd08ad701f40c2805b01761b443e287590e1e1bc4218842d085206e42b58d0d18a6217c1e3456b80fa061402d80bb0da61edc3a786d10f8a1bc40dc856b05a63e7c0a3456ba166336a155c1b900fa016c33a8673055615ac8178ffd1a1233f40c38bbb19fe3df4385843301761b4436987c50f6e1d643738ff5002a047c641502f8cea19cc207840b08313ff62b581b90cea19dc7be870b1ffa423c5994ffd80fa061402d80bb0daa1ea43c681b91ff9402e33a862f0c4e19cc689858320162fb20f5c05b01761b3c3e186b700de001c0f5456b855606e433a86730ad633f45dd842f19fe10cc80cc307199d3fd61e68cce8ad70aac02d81b90ad6102403e81850e1602ec36a87a90f1a3fd40c284091ffb0aa42838c8a9feb06142048ff38a0e331a7e0c1b90cea19dc68bcb3305a633422b5c185081201f4215842f1a1a32fc13280bb0da21f14378870f0eb2314c2b583c698a7099406180c700fa0f9c1f48c5300a233447fa80ae90bf061403e856b98d63342155c07d00b610341ce82ab1efa1c2c42f8d09030e15aa42fc2ab1efa1c2c1ce840d00fa016c0c2856b8176) (ReplayFast.packedGroup 6 0x3e7420c82010ac63e3c21484cd073a036c204805b0162334c637807f007a3e1a20cc677018e19d4005816101e601a43c186330c4e0b147c78429083213360c48c8d190e13262d98c7c88333e7406d840900d21e0c02d8419079a01fc05d86d30f6e1b9c2f8805b0ada323420dc2a7023910661be86270c5e160c06d840901623304182c305190d0f367938cda860b0a9c576426781b61024034878300b632941348fdd207a10a405b80bb0da61edc3a7900683ef19cc0a2c1450bed070e34086750cfe021404180871886101c4428c9e837302140b080272169051e034800b01a6036c62d8fbd194102de0c4818d191502c602d80810d5642a2034c00b0cea19cc0dc80b101a2036406d8069016e428c67380830e0a13240a38fab04ee32dc3508cca828f10947d28cc4816f3eb4034c0b101b206e40fb830503ee002c0dc80b101b6051c0e186750ce614bc133843319fe16cc4ed807d037202c405b81f7028e099c21980db00160f340328d170a0e070c2978cff19461d6c3db874f067e016c034837e879b07dc0dc80b101a6036c0a381c30cea19cc1338c51086632f438286a119fd0c0e65e84330cea18bc31386730b0633f42b68be884cf099c0fbc0b101b2332c00581b90162036c0e185b103ee019466b8421208907de65a81b90cea08444ef41c38cea19dc7cf4147a08202c406d80d301a206e400586750cee340c62d8cd505a6020c42c80cf028b10c483c40b1837207dc058814706063eac13b8145099a408a0a3c1b90cea19dc0a38c4f01620c0c0e186750ce6411c2198bbb08363f02183c2c505550c0e2d580b0855742548494147816219d41818f83028e336c20d84171e2a19d43398418828f02c40e186750ce6348420d84171f822eec68a41459fda33aa058c1f703720aac058814504ee1a9c33a89de828b19cc05881c3001619dc18a82ab0606095c81f82a100fa322407c81831fc502c615581c303ee06e403e805b0cea19cc183873701761b443e286f10e1e1d640a281470e0e4264681843319fa2eec67f88650b660f341e58015002e0f9c0a1822302c608a41168c5101ca02c2383c147028a070c183807d00b60aac0fb873701761b443e287590d9e1f0c36181b90cea19cc3838d030866328c67f80870e0a107c8268c508e0f051c133c1b92131051e0e1830700fa016c15581f70e6e02ec36987b70dce402a0a2c1c3060e01f402d82ab03ee099c39b80bb0da21f1438786f10ce61c1c0a28d03084a17ec6478563134e33f20a2c1c3037201f433a867705a6216c0a38145002603dc0b18221045208b4115904118e6316c6598f7d00a6030c05547078ce6335421285fb191e158c4d38cd08be34094664426783860c1c03e805b04ce1c2c05d86d30f6e1b9c85c82ab0372133633a820d13bd099e0e18267060f061459f85ec84cf0c0c13381f721120aac0dc807d00b619d433b80bb0da21f14378870f060e32f4169885b028e05140098163044208a4116822b188e402465343078da61edc383842500b619cc10685f084cf0aac0e181b90cea19dc66182671a050c0e339903f03863352155c1c303ee06e433a867319ce0c0c2668ceb0e960aac1838cca8e9709dc65b8ceb0d0619d431786270cfe19cc33b837d0ada160c5f48b2d199616cc10d8ce5146e1c1412844cd86060bdc0e181f719ce17a42128fda838713340e1433d85a60a9c55a4267841a099a155c6750ce63f3a0e1c2ab067a3eac30081c28d4f083435341c3838607dc155833d04ee3eac7e48cb7199619cc33a8bbb19ca06e4350c5b30422276a19ec3030c020aac828807d00b606e40e183030e96061405d86d10f8a1d6438786f10d9e1f0c35b813b1f02336c8358c6b0d4210e41e3430383ee06e418142ab8386002c33b82ab062a0cf47be82b719e10cf60fb833d1efa002c33b8315054201f402d8431085e32fc688820d04b2061c05d8fd919a10cf6671842f1ef90aae0e181b90cea19dc7be842f12f9070e0fb81b90cea18bc313837d03860aac13b8fab0b06180442f8cb6855707dc0e181b906062d8c0e181b903ee0aaa0e1cf7d03ee06e40e1833d04ee0c0c5708b63830a1d2a570c1b903ee070c19e827705570c0c828839d00fa016c05d86cf0da21f0c3e286b70de21c3c15586a105a61d2e30084328d4306e403e805b028e0014009806f04de0882181c6750cee419459942ab9996180466d41c3873a0df421a81f7037219d431786270ce6070c2c182ab030a061c2198601196e33a4665856d08522fa42d98fb2855707dc0e1830300fa002c02d867701760aac36987b70e0e1a8418a8fab054240b435346a183860aac1ce81f7060606e418286a1213232f2350c07d00b602ec36887c50de21b3c3e186b7037204ec10681eb00de15b4002843320d6051a182d09919c10c0e3858b631f550aae0fb843503862b8466d41c3873a07dc005805b0ce619dc21881c30172061c2f68cc719d20c5410682a10d4233620e1c1f70556070c819825f196d070e155800b0cee070c18a82a1062210ac03e805b01761b4c3db870706063e2c660430380fa016c68542ab873a07dc03e8673199632d412c820d214a07aa133c2d3132d070e1ce8267085607dc03e805b0ce642240e180ba84cf10ac0fb807d00b6332c667825b04ce02ea0fbc1b9001619d415580650606)) (q (ReplayFast.packedGroup 6 0x19f415e833b05550c0e33a867707d22834588822d099633a20e1c6751892336466a84cb0385022e83a818500fa002c6108c331846309402f80dd08160b4c0de80bb0da21f14378870f044208a4116822b182a3074041804f1f0a038460b80ab01ee058c0a040398072022c8488ffa828b04cc247408b8072022c0a283030c4e002c61480cd019218bc2bd834307620e52045c6330c4e022c66082c5190e0a9c66986770ea5022e01c819301150cf62d98fae811718cc31382c5060605141be808a8373002c33a8c2118323c741538ae4811706e4169808b067906e665a8c7d054e06e219ec6750ce619dc55e8ab50b664232182c00b1e3a42646114303a12200e20a2c039019a3df40a28cff086632c40668f7d0606132c0c98d08828b189c01c80cd1efa18bc2c18633060a00e40668f7d0c4e18cc162833d0c4e18bc2c18144867b189c31785830cee33246468d13054e15a48358aba860b330468d900f058a0c120a2c145067a325465a433d854e0cf41698c7c828b19cc33b814505a63042151c421019d07de06b8fe283870fa45d4411fa002026201cc039023e1ce47fd411f823e326c81b80b6823f40dc2f640399fba002c08f8ffb038600e4091cc29026233ba01cc6330c4e0b1433b82d3007233042928c86807318cc31382c501620b4c0fb80e900720a8c1538c951919022e84c84cb212e0a9c663403985a619d43398677106a20dc55a8abd078613242d983c501f233240de82a902461ba437387a90f6e1aa438986f3003208840a08039011608a40b180ab18bd0cf63398677054e321464684c9215d0a8e64a8cc883ef002c3398677184230646098c388387047c7fd86330c4e0b140588675199e334c65a8c7d19b60a9c20b814506fa06e41548f150016308c074806319aa035c6248045076201da0dcc67520da2b920a2c62f0c4e33442c183cd15d9047e3198627058a002c340867f208206e46338c9b193e306c6488c791942018c07482a7023e10bc0678083028a070a0dcd0410d0219fc33981b9023e019c1be842f0bf607dc85b808309060e3c20382a319fe2cfc6288d0707d20e9443a42a38cee099e169886683ef41043198627058a1a0433a867f038a03a40678083080e07dc67f90711a06221462841f78cea19cc33b82d3106e216c4308853212e0f041538cc0838b18cc31382c5001619d433b8c21183230a478e833c837341043198627058a002c34086750cfe19cc6118ccf19a632d463e806301d20a9c08f842f019e020c4238843028b101c1e0883c823f189c3189038816302c4130825f197902c61518cce80d333cc2658cf6801701a400580b1028a106413b400b80d2002c33b83111fd6047a0a2cfad00d1047e3398145038902c6808806980d2002c02d86750ce619dc05881f719363384641808502c2099c01980f3037233fc1f284090856107c2148ccf20a210cc684807f0316047c05d41b980d207dc6418c9b0cea19dc042800b02c203cc01380310162099c3c18081077e32f466781b90b6610cc26784cd031640dc68444cd80b6133405d44cf8812104c6478cfc899b016c36987b70dce3e2408e43bf810201a40fb8c83193619d433b80850016058407d8c6d1f52058c05882672086338480986b90f8a1b141df818b1a122cfc7de8c5107d2025a1dfc0b103ee33840348c83193619d433b80850016058407d8c6d04ce404c35b87c30dc603cc80a41f7816207dc20c86730cea2eec043800b0c4e19dc31884cd077d047e02d86d30f6e1b9c300811f19110efe1df8069194a325c20f8fe0899b058401983e50852125220cc42b077d07de034878303ee13340fb81c50cea19dc042800b02c203cc05882671f3a106402d8507190e334c03f852f017610242678f831a2a3c5468c450783ee071433a8677010a002c0b080f30162099c7ce805b0102141c05d8415082e102c7f98d248a0f01a428387828a5f4204369441983ee02c40348783038a099c2668f9d038a19d433b808500160584079837d0d5a01a43c1805b0832020405d85078da61edc373901509931324646441980b6334c643807f1f410f6e0c490a084cf002c7de90a28373422439b8cca828f0cfc7da40b180d21e0c005805b0cea19cc33b81f70162326c6418433010a05848218033037201fc13185b319fe2eec1f28cfd0812107c21481471a0634241ce818b1f0d06e666780b183ee002c33a8673016206e47fa81c4837319d433b81b8838b01a47fd40b18162071406581f704ce19d433b80c70016058401886330c4e0d060ff8f23057d099e034878300163284652852f2079071603480b1038a02dc06381f70f06002c33a86730cee1c2c7c7834104ce058407983db0b6610645dd852f1a1d106620c814708423432133cca1084232720e2c0690f06108c85d84291a2a16cc66a40b1818e07dc00586750cee02c40e2826702c203ec7ce80b701b6102402d850700fe02ec36787c30d6e17f406d805b18ee00f41d4806c8a0f17f466d41c58196031c03487830016071485b842919a216cc6864419881201a43c1805b083201fc05d86d30f6e1b9c28385b31982106c643450780b6323420d8cc88833102402d8cd3196a31f404082a701763f94814426780d21e0c33a8673193a32945dd903c8163032c06381f700d21e0c00586750cee099c0b0803101f6) (ReplayFast.packedGroup 6 0x11d6320847488e7190423942998c860a62113c07f044d0b5633882d489ab19bc26a44d18cde134216cc67105b10b5e33882d688e31904238422580fe08920e1c64503851c4e3de87b48e1f1ef4397470b8f7a1e72332c7cb0cc91bee3e586fa8be31edc2f847078f6e1dea36fc7b70dbd1c163e188388e071f0c3ab47018e921d1a378c7490e691bbe3a487288dd31d2438d46e78e921c0a371c7990f2d1b5e3cc87868dab1e643ba46d38f321d8a368c7990e011b3e3d787a68d8b1ebc3b046ad8f5e1e7a30dc7d50c351aa63ea87a28d4f1cf43c846a58e7a1dfa350c73d0ed519ee3d4877c8cd31f4c33d46678fa219ea332c7c90cf5198e3e7867a8c3f1f3433d461b8f62186a00cc6a9003117c635280188bdb03e402e8fbe8b8b190c82443dd810e0f72059c083016502be04180ae8ac3191c2b041ff80ca07fa1efc08707bd0f8e04383e28b7f19cc2df420380ca080a100c06504010816032820485c319dc17045c38c8a198a23fc64908fd138e33a84e28b8319cc2e144e58cea1392273c67509cd138633a84e0872b019c1ca40ad810602b2055c083015516f633985c08b6319cc2e245ab8ce616f203bc06300ed160e32286648a5f191433445258c8a199a173c67705cd0b7e33b82de8a0f0214780415b810a056a0acc08502b1057e042815e89d319d427444cf877a048a005c00b203513260248f248837002c61c43e5801630d21e2c00b18650efe0058c30871b002c61743418016309219ec00b18390c1e0058c148607153c01b42bd8e4a0aae3d7871883ef036480941c58bce09320e1c4b31e6506e60c2805f0579058628a846309cd05763c7873a828b1a1c34a833a82473eb401c40bb8e7a1d7a034c7c30ddd00e60918cf30072048c67740398072048c0c786330c4e0afc03486750cee02140b08027038901a601c813b0c66189c09182bf02ba19f40348683067602ec33a818f1f7a1a0433f86310372070c2038f150289071601881fe824701a401c800b026230c461480bb8102063c7d4817102c63ef40058675184a30648108c15182e096c02e8189008202dc04a86c50f8a1b441f280bb1866105478a8c36816f002c1168c2280d301a40328039010a19d431986270cee063c0b08031068102c6019837880d300e43198627058a002c05881230cea19dc042818f02c203cc00f8fa901da3ef409d815d06060c140d481b9016e3c5c03486810cfe101c0e28cd31a36321c68a8c5500fe062408e841101ae3fa205bc6750cee02140b080f3004e04ec0ae86810cfe41040678407081210c405b81c319a6321c68a8c5500fe07da0e1c1c3055506e60dc8c80860b002c6134303866604c4155800b0d0219fc6108c311832308c15383c10b662b5c61c9041080d071615584c907822b5c1538cb50b6633220e1c3c115ad06e61538cba80d3017402f8c7a80730c1c01c8cef037200e620d86330c4e00e40e18131057e01a419e8cf880d318cc31382bf055640dc03441c3807207141814039838a00e481d800b184a19d461c81c3060907163198627038a106c1e28131057e33e41c6833d867a33ca1c6c03900ca0f1431986270d060efc33f843304a601140768131057e081403b808303422c5c1c68506886703b413f43c581da133c14043bf826210ca0e2c00b038a00e41df841b078a141e313863102661242219c0650c66189c15f87ac878b0b4c1df9041078a002c6178433067e0efc0058c2f208230cc1cd806105a609840768fdd0c3e19d4317867f0ce619dc267827b209608a460e856103763dc438887b70e9e0e042b185fb08623c744cb858b1655133e0058333184d10ce0059041186603b434086750cfe19dc60a840707d2214c5888f1d032610c458b441b8016308c0988ccc8833071c0f343cd871e12421e2c4130816343a1e1c0bb0daa1ea43c68502877f10bc647403980720c1e64c800b0262306a01cc03919de06e600581311851022e031804900ed00e604580390cea06e478a83bf07863fc401c808b0cea06e478a830683873c540e143c38786337a19ec6730cee0b4c19e43bf877e33e2183c3bf078604c40e1c00b1fbd06e60dc800b038906e60dc800b03860c1c61b43c3801604c461241b98cfa00e4341833b0c66189c162813103710efe0058f8c857b03e420d41c38c66189c0e1408b8ce632a4005808b038b30c40988cf2811700e404582bd038a0efc33a8f1509960c1e0988cf686071a0c33e81310675071633a8f1503890af633a8f1519b2132c15e800b202d088636a80ba8387132c183408b8072022c0e181311975070e01c808b20ea061403e867500be070c218851507860c0c16981bd079a08a41e2822102621c543c786d719ea0f96205901e879b039c0d58f92878b04c466f4303a0ea332c66a80dd06050f0e33a90750d061a0433f86730cee094420383c305a60f146738c5b045a284450783c114190f1620583c5189a03741548c40878b102c169867701ae0fa41548a0d045a31fa1e1d0751996312466a80d50607102c7ea41c380be41d40c281c306060b4c0de83c31a3e102c073807d19d2037405d86d10f8a1bc4387822104523e4c7c2816318ea03dc0a04303878633620e1c6830d0219d433f867704a2101c0e182d3078a0c0c6738d1f045a132c50743c598ba0f0e26583bf82620af634186330c4e)))) (q (q (q (ReplayFast.packedGroup 6 0x191c34b85e30ffe024c6ec8dbd054e3792416c21b1016342c0ea882c9a17211c3f6864f19fe22bc330882d0f721c842e24d098fba078467b47dd81060214117822b1b911f6e114801d005a07840ff80830fba1f643ed81d519ee341c169882b9baa08b47344825904a07540ed8806904b1fe40eb882a8fff1ffc0ea8824914b0314043831500711fb645287ec97d318f424d86670c3e1b545f44cd5810e173c2ec8cd49a0f398c70c82a71cb1340e22c847299ff021c04284ed19e533f6239829b19f31bbc3bb4cf7810602146e18e33045a38d2679c45d09cd33c600e8cef805a0782675c59b101933a627f84d099cf0a041254ce5827a22aa649c671010a0b64649878699c70b346584ce184a2337e05e828099b7150431d4cd9803a335e01681e68d67198c359860899ab222c41c8886914b04f44524cd38ce21992409c8130b9e20b264dc6711935334604182d31bce05947024ccf9c1205946f94cbd85ee32f2666c02b003a046a665c7bf08c132fe04385cf0bb232fc4234cc988a6101a663c2871eb1331604380851987118c2734cc1807601b482e82a4997f20e4422473d8c9e0a2414d873d055d22be44b849b115d32f60428e4f1d620b4c7654cb78c9e0a2417c8f60996b11648278cb38e4e1b5423a4cb18caa1492653c0bd04fd3046608861e994b30cc2384ca38caa328625b869b0a49327e7038e4f02ca37c264ec051015d08e632187210cca08e414f4c9b8b9e086c3e3901d05a9310662082f301593266076833304f5325e04084150e090636132818d1ffd325628c8504992303b4647c191019d32360768c8b8326033a644c31b0e821d0c39087bb1df9321e22c84d0990b14ec2ac4c83819e32060428f4898ff18f463ec6af08c131ee1388f109423019c24946cb81de03846da422780760fa404b413f845a02543658c44801b105c2d9826301ae0fa404b86c30e1a1c0c1e483cb001a005c508813f044d31e637186668f9b034c01d87c90a5611340b187cc98ef2eec2998c758bbe16fa639c517094131be07a80f91b4531b602e8fa08ea703d40b286f383061d4c379814098d7015c01b4c678a96196c31d4c5f818617da62ec27905de179c050825086f7109c1bd46ff81260fc437f816c98b70bdc16f4c559eaa1d0a629c30b18a30a2c16f4c4f989a25e42cd8aa2989b168c2cb897498931a6c34b4c4781f60562621c4a918610dee1a5839486e30dc4011837a988303940574c3f80a20fe461cc34506e530de2e186290ac130d614286ef053130ce36a8666986313b422e847e985f116c252847e9853174c30f4c278cba1252612c6350ac2015c1a383729847116c23f4c2187aa216215fc65d057d30762a185aa983713bc1ea84e098331b443334c178cba12ac2474c158a8e00da609c6d50f7e1982608c77108e52fa63dd84730c1a19825b1c5470a8a00da59fc45d09c12cb60a88b2b88c6138a58bc2eb0d2d06be61f831a833f06bc0cf80ce962319a4305866095c30a1c16c4ab58d5e198251bc45909a91bfe36286fe9423020420b8704941f020c07080ce941b007c0f049db89de139a4d3c0510159265e169830892fb014c0f3488592fa060c442497d92fa384c0c58e5292fb06240c2818d1c2d1f2607787c8910b061c0c28e2a90eb40343a648659f9a1b0a430c51108c6138242fc5490bed04760c482a70239216623184eb0a121382429c0fb031e05c40ac48398bba1e9a181c55106050d3e2a9863a869b0d3c1a6863a83eb01fc1308fb083730a9c0dc870903e920de298844a867305f4140833186720cc434b440188420e52122c245080120d60788280865b0cb434b47d5a0ba025a3e9c5df0b811f467af83188f9f0c4418982ed0f791f361f380968f97015c0f047c98a5606da3e2c4f90d2d1f0e169818502811ef61458f48861b0c3406747b783323cc23dac5f90bee1ec62a485c08f5f015c1b947ad8e960dda3d4c4310bf11e9e2a185c08f4715242bf479f9de61074778479d89f211fa3ccc2990e421d0418c47978396079a3c8d0270e1207ea3c7d0271e7e00623afc05101c21d7a3c6c42108991e1e80e87c68f0700d41ba477f9e9a07823a3c7470db51d263a480728efb072c0f4477b885e1dd61a1839488031004057476b8bc20932127c18301f2409a125c24f0d26092a3b1c5df0d2d1d8679c85588ebf0ffc056475986860dda3abc5e104a11d4e7f390268e9f19a4380831a8e970d24202c3470c7509260278249080a02ba3a4c6b70e8f3f34813473d8e561c7a28dc6670dc6146a39dc0ef08991ce636986668e6f116423842c38cba0b1215dc2bb0c5a0b0a266c0650999047e03d811e8e6b0204856448d891a123a397c07f1ee10aa613282a88e5301ec82f471b8c8a3cca38cc6451e890a9603d82a480df016c037406b80b601aa038c05b00e101b602d806c80e7016c03945b78cda16da2dac66d0b69134e33784d28ab318fc2ac414180fa05020fac05f03e9026603d8098813b01ec04e422380fe088a0a1c07d02850e0e0308382870301841c0409580f602521e4c08107910dfe030837e870f01841c3438580c20e120fdc05f03f507e602f81f882430174090411d80ba04721e3c081078d0f2e04083ca812f01ec04b409b80f6026a38ac43b1df10a76321829c8537190c14d429f8c860a7a23bc64108ed) (ReplayFast.packedGroup 6 0xefe26783be9a6f04a40e0481d903a413a690c02900360ddc2f183728adb15b445a45818f721c843ff452787520eac77541c18382019c0318d370a4e0ea4705452780ce0704706852b1b9107061d180631a7a0e5c06580bf038234842298d388383018c29341bf838206fc30d45278a4e14ac69d83991a7115b60318517087a16042b68dc91a7115b628b8581087a0e5c06580bf00ce018c2b684531b2115b62c08397019602fc229856c9adb15042b048c38c6a18a4248456d887a3444065806500c635b46f58d9b093e36f4461856d0bf236726f5c063087a04bc6c24de589be14526f1c265214136f624f84991132196468a45818b0236f421e8397019602fc03383a3075604bc2298eea8b030e8c2c04dd98e420a7a2c0c43d072e032c05f80671bb115f62c086290af937662298e0a9bab13e46114dcb8052006c324864706ed36f621e8397074636f26e4c39719ed36f606580bf00ce114c7664d4b83063e8a692c7b90e420a62691c06700c60e6c6c14d2180ce018c1cd8d369a3f1adc7db837e90eb21d404b42c98cae0b246504d1b8bca1a5a3ccc2850f31346639087411a2f09d418e46ad8d5a0a62689c0cb0192019c6894d1580ce116c2484d138922118c28a485f8afe217c2c04d11896e343e50880cb0192019c28a865508c61242686c7210535342e05f82809a1333e48274d0780ce019467ec5410afd33de06580bf08a51c7635e8751073a1c72672cf3b07293356217839499a30fe437bc34507b91b2607b81650285137626e8f6e827f3da40ff400585a608b43648141000a004c09f46c98dee1bd483786c90e5e001c04a4ccd85da3c3a09fc257027d32fe070817301550d4e23283530c7532f606f8076996312b429a8a110885327e367878498a70ba46294c9b8bb60fb2649c45b1873197431d4c2f8d3a3d0a45bc65d1006228a457c60d0c1e33f2451c46309c20dec24a47a18da61e8244bc56100ae30e244ac5430b7d223e2ed80931117198c36283f08e731ce438a48878bd614f42da488385e6179c054825090f70d5c1b380368163007c058487980a202ca3d8c0870f6121de0e988458c86341a420ce791d1e16cc74b4301840e0c044208ca1108a211e4628591101921061808841108b168c2c6880890830c044208655101921062d28591118a21e441ec69b03850c0618086531077234c416c5a310211fe62a0838f0afd0c061808671011a0bbc0438083105a18f42cb85a3100e20e42f2880b04a61fe42e481d31a0d20b61038ca1060219c404682ef010e020c424880d0512166c45d88390bca232c129882f0b92074c412c6430c3e3d5414c47dd8d363daa046c08d06030c043ee48138c7a127c55a47ed8caa160a046c08d0602234a3ecc6510a7a3c22198c02d03fd0c061038ca285ff31e428e423d895e32c2046c08d036a22da046c1a9011a1fd20a2c5db19a90236412863d0ce222940428813011a32fc420866919fe1b9c421813d028a12ac11e8e4b0436211a11ec649010602142558dcf1c96024c116883d1c9a13e42ef8330828b127c41d835f107a024c0b5408d9026227c10388251026023467f8517018e0314043845b0a2a12ac2478f2d0cb217e42d8408d8c7a19c404685d90cd21bc4144864f02c6145c0a28cff047a1fb416b84ab197a127c3ec423d8bb20a2410d8ce51925051633885d90cd21ba43e38087010a225c10d853b1936324c30d82f7027a115c44789db09ce220c0a2809304d608f2046c64f0a2e18f43388087010601e404285d50cce199437187b90cc2127c04687d91072225443b8cff11460d7c09e88870126372a046c2890436326c7238e211bc63abc18082ff011a3e8c20584150a3d1f660b18083010a22bc43d8cff0fda0d7c3ec8dca9027209431e8671040e126c409882d0c9e19843dc85d50cc920b624d8083010a32fc4228be9020e327c2ce84b51075204e24d882d0daa11b40b18671010600ac00e88130216046c239860d0cc236b411c87b89027126c4268087107218f433884610f72204c332482d8c7a19c43df866708c232fa401c4b5091d081e16688d3040e200c412482b86be114a412c5a30fed2016043880490470a6c40ec6ef0f821982402c5d70b9a206441c881c90070ccc17788018106094412585e519b11ab635687248fbb1f7446947ff850a0a6a103c2cd11a6081c3ee47fb8cb20f323eec5a30ff91f6e2798c2e8fb3024c44542099eaa1712103c2cd11a606a410487dd040e1f6401681ff06660c9409887db027a200c27684eb199a20044028135104a126c6684207805a08a400e81e1040e00b40ff82291cb232643fd8e60840f00b40ff8229017a04c41038d61042609fc73b42079932081a3fdc20d026235523eec229017a09fc1148083003a00b419287dd05a6208c0f0882a8fbb08a400e802d1a11082616688d3045222941998325026208243ed821b0fba1ffc67b47db805a07fc0428e111c6e39147248d4b054e1fea104c1a9036a1f6a103c209040e35c23fdc20d0ff520960418e031d5639ec6f28d7302ca08343ec4823845e08ac6f547ff810e007401681e51072168c40547db865e0cdc1928333005a07fc1148087010600740f087db10461ffc169882d1072209441548238ce218f43fd8cbf10460754683cf370b891ffe114801d005a07840418d07104a)) (q (ReplayFast.packedGroup 6 0x331a72cc467006d2e2624d849d1711357633087b90e421dbc6ae4e538c3211ca724c0ef08a5391e2a08e329b1f363c2394e45986611d2719c6530af138b67aa829e9c5709d44744dd99bb21ee2710c10b1c0d386601b82931c2f119c31d4e13892e124a708cd8f08e9383631a84949c17119c6134e0988ce0412703c7ff1c0b315418e4e038046079a624c645189137de14287d895c32b847ad85c49bcb14846eac6050639372e21e8b9c8b03160423041af835e11826e4cf55053536f631e8641151936760c780ce9b2b126424d89249737126424d8b9a9b27195431d4d919eae0a7a3efc0590fbd363e67c829e9af703ec08d4d71a09e3ca26aec4731a87186414d4d3b8c9e192c1628a5a9a73118452d4d358932126c53e400584b600120fac18503e91c7606d871c916f118c45b418d80be063237fc5db0dfd32562078c94932f09844cb41b984ca06e2697c63705cd0cce07683329927192464946f381f21bca397c2610e5d1ca601d872898f313b463c43db832e0f6a184c197061132162e58c848fbb0b343ee48878b92221a691c0e904fd34860cc8312965b13c459647c983261f22122c0e504890a9606982a49a1f19d433b815f006619cc7d380cd1efe065401c4c1d8bba3072081c197020508f634c823c900b176c4024cbd808a32f2651c2cd1945229633b88a49a170d141ef4cf789c6333e31c8f48992f198c36283ee98f305442b64c6d9e3614d2620c4b5092530b6018801f03cd0cce19981b69767071c1014b978c6e15fa5c9c5430bba15825c7c639058126de7cb806c936b066428a48b180a6046a44cc5970b1a2ce2448c5c90ba617445d9488d999e3942435c4f308fd205e2cc858f0b4230023e6cb990bd62e723a9c65b0a8215e23a3c58d0b4626da293cf4b0746149a36fc6df1726168c4da46df8b4a16844f746b98b0a16642cb8b9689bb2e4c2c68b8e8207040c26e456d88ba138a296c197188d14a631d874b09eb153401b4403862a0c4c1748f4887b710a46f2438d8cb215e219bcff906fd0cbe0b980ac82eb31e4290405980b204d40ba430989be056a02cc059066e15b2124c31d0a421b8c3a241c18c5618e4162417580c605d41ed8d231b0905d61d18058819703d481340958316409a02cc175012a019c02c8397019602fc1d48fc71d9905d604a806700b20e5c69d8d3919ed016604a8067049204d402c83ab1d7d016609a83971b96070404a805900ce018c1c68397019602fc00d81750a4e0c242268c410a5101662018107072e019c293852d0dbe0eac06c80cb019202fc033806500b23a7c1978ee704b207dc19286b70d7240343e684f51ddd1b7e014801b0dbb0fcc7898c3106e514b61d58df689eb062c64b440380ce0eac71643fd84e20c721edc3971b7a0cde69c8dc8865f036403380651c5a3a7c76e832d841a09641ed4309872e019c1fe852684930ccc685417b8312378a0bac3ff0a4d02762778406812b019c03181c11b06019c0318095026a364a04ac397019202fc014801b092e02542368499093a0dcc0ba809d09ea06dc16688b0813b34840318067185a0e3404e8697066e3cac2968a10813b018c0338d4301ea01946b480c9004e0cbc70190270dd6057404e8d4f02b235c41688d8904ca0a9c184409d80c6019c6a180f5204e1b94806802900360dcc1f380651ad202fc03e809d1a5e30fc1ff80ab1b1e3644121840b1af634d406e8fa2813b01043a98165013a0b4411482f482eb0e5c04a846d0052006c033806306e60f9c690849d0932350c07a810702c613f40bd8d2f008205d46a7817f03060bcc81386e5201a025c06a889882eb125c0318067185a0e340ba86971b3a019c0318d950a5a343c458417b872e00a400d837309fa3484032806700c635a46a18c2d071a30fc1ff80a91b1e3644040840b065a35ec12c80dd18da060c65f8d4e812b018c03381070192009c44880951a5e05ec6a7817302b505ee0318067020e224404a8d2f092e30b41c68397017e006c0bd80ad0156092420185e700ce124c6ea888d027a21541758697066e14b479542499baa1f920bdc06300ce350c07a8183204e1b9436e80951a5e125c0838163021a010c0bd8d5c82fb13ec611417b817e09240318067185a0e34014801b02fa05ec34b8337209635ec611886b06e602a440b409580c6019c6a180f5012a353c0c187471c090256020806300ce350c07a80c9004e056c0b1810d0db61b7c7e686c7204e02d404a8d75045208b444ccc991af5224624b80671862124c2848d111122127c44c4e05808205940864d718192009c6b84e0380c6019c6a180c9004e06240c18d891a9e35c60ba82db02b134d612c825f1ae10cd628186a70dd90cb668583350659070669a8135038137ce03386350c5212526f5c6ef053d34d669a8397038236f62988cf69a6b018c6de8d350746361269acdbd00c607041ce81291a69141681386ed0d4e14126dec0671d9a018c03383a91b0507060e08d9d89fe284269dcd3b074234f61ce8ed69a773b3c69bc3a71d9915b6033806307463d2a0e0cd3b0746070469b8d3b00ce15b469e83a7024e3b3269ec067024e3b3a2b6c1c10ada14ac69e4d9b84be400a1fec0cb017e0ff2435c27110d534f603381271da134ee69b806700c63d2c2b68d371a7314ac50844cf8b923cda1fec3fd089d) (ReplayFast.packedGroup 6 0x2ba809cbc10c862fbc33386d705163d2409d8bf3202328dc5e183c1181d403e22c84489ff7008401a837297c319bc3368be09e9b115c64d4df38b422e0a5e7c30b179e2e6c3218a2d178e126c55a8cdb8c1a329264dc64719b52f3e3918b9b0c860c2c5d38a2d17922e0c5e88a3517ba199c21b83c119352e6e3368b9a978f2e345f2849d1f1d2eae58886ef053218543078ab4947b28f42e685cf145128f65d585db14792b9e2a385451fbd28e61768d350bc615841ad8f4d1fbd1dfe337866d178d0c2e2f1830b05da34d41b6877f0ac10c2e7fd815118a60d84391830b155a29d45e78a8e8617178c7fd815106da37cc62985611eee34e41b087230616248c5f78bdf15ce2fcc22c900f19490c2e2f18ffb02a20db46f98c530ac23ddc69c8a39061534e632c857f0af62eec69c4a398c8616dc5fd849b0cc21ee43b7873708e228e43098ab497f7168c2c689e286171c8c1858bfb0cb215fc2bd8d3987261ed25fdc9d50b2a2f6a5e7cd390f721dbc39b8a9895cf2fbc3218ae717f22f3c6fb8bfaa01f12645cf5001a0022f44805c49f170540260f0829105bd401e5738499159d400e69c8aaca003126c24e8b8c9ffb0a1432782ac86170f6c1854df3829a05240a880850a8e151479d8df31fbd3fee34f8c709a6b18dc7a44b4b96962d625f1c26d06312f3e5f18459179d29d653a8a7d153e12645464a759ff634d424f8a749ff729e424e8a889697127c5a54ad995b212745644cc98106021c05e80c719913fde7ea82de8b6f193c3268aec8a7b14f42f585b6952b19bc3368a949be714546f9496b8b42168c4b54a838bb62a0a7f9c08505c5326e3698c9a9fbf0bb47ea8037029a3d227eac291052600da7e7c085010605fa7acc6431eb12fbe337866d17dd2c463e08b109d9b1f1c3c084489b97191c33b82910a8e18ea308c5c90c21350e0838dc89867350c2684a398b92175451c49238b92248a5e0cbc10b9a173c5174bc1948e176c5df4a2d8b9228b2367c5f31db10fbe14289c10767075414c435383320b8a185cc33165a28d41f785cf186619b432183bd17760c2c33186cf110e2f045ed430b87de30cc5dd85cf0cda190c1de8bc917be198c3e386cf0f02221c5ed85410cb20c2c56e864f07663b32185c6470cee0ef4145863b06a6115c7ef84d518e204ec185869e98e3191c2f18ccc986731e47e74bf1839607825e0c3b31c8d0fbe1f78c070b3627e25cdc66f17e10fbe5cd83450c860ef41f78a2d10f20f7c20f8bfd129a29245e0843b1fa90fbe5cd83ef07ee0d841f9836d17fa18445ee86431fe63c7408d894d173a372c085849918e230ca7f9cb9d17e23fc624c8f8e9fdb07547b54feb8c9e3c225cdc34507de3f7c5968bfd0c22191c2f18ccd06c22f747f5869b17362fc47c7c66f1f1d3fae1a28f7f08562eec32385e3199a0d8434f8e471fd32e742c78c0a9fcb19947f0c74106393f7e59683e29fb73f1c0b74e7784e218225c8cf451299248e2ea8a468c23175452445298cee00dc148852887df39dc63c84ed08ba138c09d83bd17223f6c3d083ef0f420d7c4918611181d248e4a0859912453f76119829e972339dc63c83bd1fb61e845c883ef97820fbc4a64b9186be2e427edce7718f2190c1de836917fa28b41b1887908962f04524894d1b963f5639c809318b139de7ea8bbb08b639da516c5d30baa28b27eacfcf1fa92e462cb85a117213f663278aee9fab165c6034fcf86d23f261a283e29b9337243058615104539de73b8c0e8f4329242ec8c068c23190c5248c0703b618447e481688c23041c62143ef8c862924603809303b60fbc3d086c50c22198a7e4c6fd0dce3d54334861505393f1e32186fd0dce3d543348615053539de2548e769f8b0a145784fc18cb6153431d4fbf83b607644b04dc98c7a37227dec63d156926862ce89a09f6b0bdc1714fb38c6e0b7a22ac4550cc13ec62cf88e89f5f30c41a28fad80aa0dd26e4cf090c3e183c6e44fab9e1219344a44fa98c9a2ef27d2c6590a513e8e3218f5a9f43191433b828b0cae18ea7cfc62d0afd3e7614582e69d9b196455a84971d9a122a4abc1db03b2255a5f4c10b17d1333633b8ccc9f37015c1bb4f9389323e3e22c8ca49f1b05941f74f8b812605ba30ec61d0c4215e27c4c1d912c530562b0836d18293e1e0e985609f0b12dc38d4cdb8cba336a652c6411949349669284609f0719742474f818cb20e3c24547a187de1e842ac4f7d89363c227b8c1db1ed70a1414c4deb9bd619a27b0cf4517ed28062e785cd14013d6e61a86689e9710ac067430b85d20a2c18582e0992f024c64b4f4589363d0e08588ae9e67013c0564f23850a3c8a798c49b115d357620f8534915f22bc6ae4f278c3211d2792c5cd0b962ed26ecc10b115e3762791c1d305313c76235815709c53c5e04482549e2b1c9c37786d50cd2184c23a4f0f9a8611d2784c643156930ce61984769e030d2c21383de9dfb012c1dd44d38276134a77cc18f03220b8a779c2e51de30b7c0ca815a9a4b0a146924eef8a823bae32c863a962f19dc58b4ab9a09e0a6c1428ab8957b0a1455e4dd99bb21982773c0cd06253b7631e863f15453b5e02c887e90d301644344ed18c8a1a6434b4ecd8c6a15e275fc26b06393ac683186609d5f167c4fc4e9f8336033a73bc6550915398e3388cc78c86))) (q (q (ReplayFast.packedGroup 6 0x1562523c4a718451df602b877c8fb3165c052c0a5003230240528a4b014a303c0528a470b262ab40ed87d8948f17642e58a46814b328c0524a49820e3d62503c1db140d29162548c22940f3e245034a27887605d2052ca2700321e840528b9b16e2290c5528a3d8c8628e251dc61f1eb21dc47294a2780320294513859b12c5289e25b863f0caa1e845cd86690dde289c0ed8f6b0fb222cc57747d98c7e1f62513c59b12f51e862e487a0822b045c25f847e814b054427880a50caa118c2738f01096e1242052c4f102a20bb4662846313b634441e88f491faa0454052817e94070c6c62a829a915313ec0a88cf287db0f041f648878a320fb2418c66d0c821f6679c8c848c23123c248842d0a29050621c83ec803305040a880190c223444501461182820bb40a884f114a22cb20a6c5a3130105060a0814d153105063088361029a1c8c5478611145a2e6c0a682ed0c8220cc41887c70f02405c09d81408c230534550814d0e462a3c0a6861115311b5e13886b28c231b5c24c86111f1d1b5e0a68a7e8d5f18b4166414d8032328c0a644618ca60b361668ca0829b1abc5cd84610c8600643918a490dae05345138a2d0cd21bbc3ec8ae514763dac0ea89de8fb315043218b9b145a19a437787d9110e2b5c7b581d3149e15823ecc6430fb2221e1e087388fb32e9c7c98b7e8daf29245cd84610c86006439188a9145a19943e387ab0d521b5c51e8a530c8628b4332874108b21f6452283fd16e91f6632187c70d521f6414288868fb31f1c35487d9110f221c56b46d78e460bb43de813b14021b5a529cba917da28ec5b3843b0bd639da500c6570dd11b5e5298b9b145a199c36b8a59201e2ef42c78b7e9153292423088a906c21c8c2e48b9b1402294e5c3858f17d928063218a5908b23e3c24c8ad11bee2e62454ca49003217241b082ed051632041b68b9b0e4628045e488a915ce294a500ca591f1e195c5004a5997b6163c5c14a538cae3e8422b8a01194929265cd864314a605345248a278032194c683854105da178c1b68a030ac205241899008829b00643298d070a821c8c176828b1f42320452c87bd029a289c2a08fa10516194c39182ed184a1a142c185c3090215fc15b82de94b30bb41458c811a0e15042f1836d0ac20d6c7ef81c71a71294e5cd864314a6292651686650e822ddc1fe8a4894a70d847f44a519e9218e42738a3f8852342a51ecba717922f6c443c3c1110d118600c8ca30c86118451e8b6b17fa28fc3368a398cca1d041fe446188c222d4501c4fd0bc60d841b68cc91471118600c8ca302a22f8409d86430e46118451e86670dae2ff45018bd0944f289c527c685038528a61658582944f15042b08c2510f60e3c0e3857e94072ebc8078be48dd312cc459446182a22f84321846117fa172433286690cce1eac37486d702a20db427e85e3027602145b588b5147e2f941388ae7146e0ef450185b31f0e3bda501c5d50bc6182421a84070ac202240e9823e9403125c459c2cb0a5d1c4e24d82fe8de70bb41a9c3530f9e0b8a00cc1a900321abe59682ed02a20d4c29f831305c5164e3368c0e8a7f0bb40a887bc89a710a41ef430ba02a06fe028817e8033006454c8019037e2ab2158c541056106fe00c872315422a3c24d8723061600645018a8e82833d24148829310f500661858141003206fc5f9448b871e0eea1f7c2851eb106fe5f783ef0916303c24b84590c862f0433386d705da404409d84d317863c347e284ff037e2bc2269cbef1782199c36b901102761ef2245c3ef17823e3a0dfc7d9037e30321f7c72317bd0066185801917ca0fbc24d8a2d0c862e6c245860d1569122e516849b173632921f7c7231791006618584d3003228b45e342b1871e0e320dfc38f0cb2333c245401997fa28f4337853f07de190c33786670dae1164224807d0c3e3d543e3872b02c60b4437988b315d20a1432782b105323d640df804300310fbe3218a3d0c3e3d5451483ef15a514fe145866f0c8628f433386d717fa116417686af175d134e3918a270cde190c2698a3515ba0a1430f8f55053207544ea44d38a7e1c8c513866f0c860bb41458bdd0782199c36b8593092e1c4c22b8f831e9213fc269471385da1abe224813b1e91164e321866f0cce1b5c3de813b1746112229fc723174d11863918bd0803319bc78687130892061c29f80f700310506185814114021c8c53a8593152611845428a7d151a2a5c554845907822f3a230c14106161c8c2c98a93140229d454a8dbd08c21abc63e8a528d5f280454a8dbd0d5e293c63e8a4c949f11645e7873707821b546658a588d5f280463e8a4e88c3050418587230b26280453a8a951b7a1abc2308a50952729d452a8a9f15122a4c54841418b260c2c0a04bcf886e11c41f686c50ee52e8e3068f089527193c5d141418e462a4c0a08bcf17822fcc7f88b9e979f28b424d8b9b1fd62b945e3c49b1f1d05063918a93147a05025d1cc130e6d05065e38bfe8033050437a801895272f445138bdf20162e6c518cfeb15b9289e51385db0b9a28c2513cba30b9e289a541cf0b190d164e3918bcf14ea0c2c8098a01152a0a2c33b8a030b262a5a501ca011f1d164e53b8593194a3d345494a0194022a0c5015017946e2a1c1e08aaaa0271c8c5474bcf86162f3c3918bdf05da404a80ac17f01c2) (ReplayFast.packedGroup 6 0x403e02a87da9dd3178417182df0c6e040418485c09d8f3b1c2b48e8a83f309940fc406f81a601ba752c65103de3d5a74dce9b042a082c7424e9b9cce083c72e4c0181de14d2551c6990972170a52bca571d3615947524a578ad2159c77447a38bee1e8c2fc49f593d630044f7858513e925e64f7897903b62582504c1d503ae2a8a4f5c5a30b2e16344f549fd93fa295c0ea8a0893fb07640eb89fc97e301245f84c018b36164460042138662033a01fc03f0425402e01f806c91d723542d188eaa01300bc1ba497d839625f2803c4290ded4006263815a8427084c0354ff5807601b27f4c01f1fd13fc614482d69fdf065c0ac4dc780fe01f46e34fe980660dd25f2c03500662f927efc4e7147e138a44ac5dd11293f761ea89da9abb142c6ae84e0938b271463e8b68988b125c6924bbf83fa07824e2c54b072215fa3aec42907b91c3631c862d091d1c0e33985df18911b661ec84e08d87119c248441780ae34e21e3c5c90ba6271205dcc050bae2efa04dc33f0826018404081830db2419c05d9005201a0f1c622813d013500362d9825d082e0fa4006822d0012001c1e4822320de1d72006c3e9045a16cc12e80dd082e003404c86c30e1a1c0c112813d07950c9e0c883269f8b3da410147f78106092c3fb43f58316032a195c413067e0dfa190c32b06421a5a072c0e5083e0fd4056802307b9227644e87408adb13b42b64f938a923c2a7c4c6710e73174c39c4f8785f2192a44ec7330c9521fe08587fe8c970a1c16b40599f121964463864b00b221fc1b185871179192e7c388b51f12284427f864b113a115624d84549f1319544684f8780b212d443f4f6d89da13827abc28905f20ab27a6c2eb05bd3ce67d98f0b8bc216fa784c57504011c76206871c9527172c549411589f604523b5c2eb0ed537b62758dec977b13c45de4cc58bca331276ec6431db9130e32b86990596130a77bc2691fdd0ce607283389a9701f46a54e05846e3bda11cce05209d08de33c823704723f8277bc6650c3e1d047aa8fdd06393b361c784b5077509e613c80ce8a4b042c82744c3898614925e6c05506e52e267ab904e90d712ec4354b8197122e0424f8bcc9d5b17242e98bbe9d3f0c8c1714e77810a021c2734e6f892233dc2474e6598fa287a729cf830c720afa3e7c2ed010a03143e78ff281bf037c057400581aa0012430c4f110c1385e32e8490959313c45644ba388b211d256dc199062121865d184e710c2065c0674ac7958e2b6a662c54703ba1582564ccc5159200da567cacf16f1101632e84049bef07840e38b688b73086c2dc423b843608ea6f6c50916550c1e22d8fa4816f0d0405b83069bcf19c43368b449baf19bc3388b329bab196470b4d39810e34e2170c19905c108be33a8dd4845708ac7568ded045e39ba115cdd7045608cc6f34dd79bae08b47324dd598fa30e25dec14f177930e62318c389b7b058427240b7816e3db23e5c1c90f9528360188a0c9aef3a8c6cc820d1d8134e61a28036960b2c14583849d163d2c1624d8b049a173e6401c4ad986a20f720cfc543033d2b1e56c849f158d1ac63588298932f190c6de47c384022da207bc0f70f8641a44cb4cf7885a0e52567cb4705f22bc2564c4f108d6053c56484d309cd2b262788ba309c60f7c0a78f3a8297052c2714ac7958e2b2424d8ace99e7196c63e863a9997176c11f4c9f9322267c17c89ae960b127c5824c8783aa1712642c19909252ad60608310943f197470b4a1d943e126c50e45b78c7a16dc55a4c7d851a31f20cfc19f0b7d31f61478036889b108c2264c718c1a11c2609c87b17df1974233828f0c75044e27d845f006e044c23f419b82fe066c7b74beda0022fb25b4c65d05812b6e8038ada96972d2c5a88b5b09322da25a5cb4b093a126c5a64bed973e2f7c24c8bfe97cb0a543a54bdb81fa03fc31d4bc7834e3a7a5e0c19106212ea65d48e85042235da5d1c4f109c12ade1438285156d067e2f085430ac2077402b85c1068a067c215808705e6191c3398bc109e22e8c34b869f178e17e25e7cdd50a3d2f1e27885430c8e19cc3298d070c7600dc07e810102fe138c0c98a0e97830d142158b6b07b92ef623584e2833f17842a185c10856021c0cf4ba38856021c315846b174600da0cfcae90cb2067a5d4c20f043235920cfcd07033d2ba621585f886a70bcc5748ba902a213c41a98cf69753150c2f085bf0b8210ac37b8ae916d7318c4414ae98a8617842df85c10856021c5738ae90c5a2dac5d485430bc217042df8bab88561bda5d4c5430bc217042df842b15ce2ba4316808706da0f4c7ea8ba39a0e17e25b5cae705e605442788cf705c61edc68387a895d3021c17982e505be05240a880cf00520f74638832911052b9e179809f04f20942569c599173d2aa638083fc879f3cbc7fa83cf1e692a7e14b8474952f19642bd4a958b3a2b4253ec59914f92a4e29d85b494b3196c2bd4a538cda2f72223c6990caa12bc2e14441888e110406747d988b61db2052cc9f089100663ec801917ee00643ec8c070e4602943ec801914b2294c31e8aa514862eac0ea89f094b3173c5214a5389362f5a528cfeb15d51db6142876d1fd5293e62d83188edb125c524847e8e17126c54746ad8cda3b3227ac54b09e911ce3b684728c2f1ab464245598c3e1c2c7aa82990c2e)) (q (ReplayFast.packedGroup 6 0xe061fb84d7200d0cc60858f271eb10c062e686ac859b116c775400d905a0032103c2ef010a0b1c74f82068573172413dc10b1eb1079631e8fe4801b00340f24221810e021410f84e90d2218d42e0421f8cea031c0628087010a36f2006c21f001a031405e802f00560074016822119ca070c34d81b70caa12dc2e1852f0d0e1a240938fce8443031c329821f018a021c0168085096e170c29782210cfa1a1c165816103fe3cb42bd426781061a1434482528443194c06380870b861a143da421f888e079210ec5e10f61084e0ff857a83cb211c006838f10fa169440641478baa31ea012c09307e1003600680bd11a60794109802500f30a044004025902200940f280bd04f6085c10c805b010e020c03c801d005a02140f081471cce39b471a8e6b1ba2398410082b708260cfc1d180d30ac6386c7348381030609843554213804a195c3448a28804b00944084147817a0074016821c804b009406280c7017a084c0f2801d005a0c4c0a3880b043b09ec0f08090828f051c1988655010e021410e84e70d0e12dc2e1421d88c60cc20a3c087010a40e40f28025018a031c05e8213042208741898087010a051c71b8e7f1cf6132c42d886d05f2210a0a3c1e5004a031406380bd0426084410e80850626221402d8087010601e410f8e3f1c7a371471d84150746034c1308146843f079406283130432084401280c7017a084c13382811d0d08760628313010a3a0474c82671c8507961648301018a0b2404288190d5e100a048c2110432085c72d408f8ce23f92046cff9065500360478091011a079442384c305720b2406390290bea031405e800d013613f40db409b8bc60872006c02d0402031c05e8451001a202443788ad111209d421d8d7c801b003404d8d6e843b0d8466441f585163202006c1f5010e295c04180850ace15940068e3c83eb07d42b385651cf907d675985691d05026e2b48d968123023c04680bd05020b24423408f811a07943a99029018e17da046c1e50dd20234653808d0122021404d830110160b94191808f0c5a3284462409b99be0232048c0bd003a01dc140883d108d02360468091018a02f400e8077062620f446940918122023406280850626100c047862d059a2312048c08d005a07fc06280850b66100a046c1e52052021c0418079010a02340fa881b0fae21244658871103e160c431880705f235346b98d2d1b1635e46a0821d0436087c06a8413067e060c07c809b04421a8c1e086f50122050a2c1c08505c6160c34984c4903f079481488cb0cda21c4424802d010a23141018821109a218c17382e3101620bc31b8693103e15842e781d31eb5213640382f90ad2359a410cc2b0ad2307a40dc1e503ea206c464808f83ca40a406385fb005a080c0478d68903740a406385f71c8d201e0428d751b12353a047c569011d13167bb8d6c83eb201c40d84c503ea02f400e81c300ed07d681480830d0a1a24128884d1042233c17c827103e91316433808505c6202c34986890989206e0468872898b02f400e802d00ee13140f08c36900f02344038870811b020c40c808d0bca0bbc1284807901a212432383171036218c17c88069037009406280c7017a084c452808505ce202c16786390c5a2fc474d4807862e009406280c7017a084c37488c5059e3b1a374c0bd004a03140638213205217dc2be41f584363aaa0f2c1e503ea33aa2d9c62d172d160e04282e71a5e3e7a0fac0c7018a009405e82130b06217c0fa45838ca607d20f2c1e519d60ae632b80bd003a1ba403b41e583ca07d640388c8811f031c2fc802d0406021c6b58413010634a40428d491ac2018406282b91ade159446085bd0b6217842ef86371036222420185830126023c0fa8d668b0702146a480f91a7d0ae66b085b31add0796062808503ca0ae4316865b08050ae642e88b9057238342bc42b990be079401682b90b05217e063885e8b0740ec06380870f6a1a142c18cea90bb33fc043802f003a0214231885c9173031c062802f003a14541988659117e22e42568376917322ec45c903c917f116c25284909173166443e8445077521764ed83788fef11ec1bb41e583ca33aa198c0c7018a111c28a41e583ca194c063833110bd079632980bd01060074016808505923e7416585830d0a1a243d8828104a207943fb8d73003a00b40f38085117e219c408883303b2351c1698d54903302143fe480b810a0bac17147fd85d20b8a3fbc08304961fdc2cd88b91032086c42e47f790161fdc10d87fc99d733ac45d503d805e00741bc4d8985a6362281dc0c5010a0adc20148078b0a1644403503988c613a26b4cd970ace35a260ac5e3182940de01a8033052940ce08884ab027140be33685cd0cc93fbe019846913b63fbc270502d85d63fda149c54300660a4c785883905ca10ac0ab83dca053021c41c476b85d61dac812c25301c602b2811c66d0b923ef2810c04b00ed407e0ec88e69e3f3c7c195487581ae0cac1f48874a03706240654cb18a1a32c2445c5d711154066323864513e90b66143821b05b1405e4ed90158a5a13823c1c0210f050ae615c81fe9d4301546114e9d8cde187a744c5e50ac1399673280369bbf10c464642e1832e0b82006ce9d1d423a240068ddea027116c70b40df8d221a541284045808a037a808cd0b068a00e260bc45b182d) (ReplayFast.packedGroup 6 0x10bc2fb43078c920c1a418c5d710612c4631e8b108daf175436b4b2f8c823c5207bc18501ed2c5e33a8c38953f0a347e04a8381c2269a3c6c3ad0f19056e22d87231eda056a197c0e1065d295e0298f64865301441a283f906e90c7e18f83290d2d28a626f8f348c5718ac5c74a27895222b250fc0190bce3332505c5470ac1131632984c519f927862a090350af1255625d895493b7179c58b49b78baa187a4c9c6471a35255622d8c6c922b3004227853488ef042c23b48cf821605a2465cbf3027a253a2f5cc0d0bd6303a462c42508a5218632c84908e772d74085891a829721841eb80cf0a26052a11fc0931e0a08fa298c5310e751fde02a87f691831174252850910b212361a2848c9163283445845b5a06e0d3202fc05f058102961e080a50b691f7632a87dc9177174c51348b98c823042456c45b184601541ba8343092122967af82ac91131a6c671487d8bbe33321cfcf75073e31f46fb487184ea258a431c46318351ece3b78643153e1eca42fc35f15e9216e5ad87ed85961fb2426cf85059d205e2cc8597173d1e46323836d045d057e0ac815f032e138239ac031006a3fec60a83768dd731c433046cb85f22d4a118c0bd018a06da10dc21b04611ae6175829306a63bca356d015198517d660c8f668bdb03ec0ad418f81f6063c0ad457781c2013602680ac879b12d41e645718b82094c2158cd0823b205c08e45658bc20bac129454b8c863c4210bc6ad1ade085c72f453d8ac20ec446144dd8b36277a266c54b072215e21cfc053009204e21c2c2b503fa3f448088a1f10dd0e0e2d189de8677021c0328f4a8553021c2148c8a854f1a14349833a80d7019403542698956308a132c10b1a1211da12ec5db192d08c62e4853c83f317a444a41ed97263f7a0f5cf371fd906e62f085c0831b0d6401b855103030f543e9415d8c822a0a08ec6b909b903e60288d3880e317cc2fc842b0b81000e0388dab0006181c365407181da000a035c1c710dd000e001806b1b69000e0388db10842000c2fa4071870601c46d3885f1a4e08341348569074636a44388d9a80e30194001806b1b6a3f2c6d980f900e236c207cc06b1b6a0194001842103f501c60358db500ca000c0388db9084607ea038c06b1b6a01941c1885f1a4e000c00680cf084a36ec2b2825d11121cd2035c38304d6218a02fcf6904010046215887c801f0a3c70440098ae215dc31d4007887e0f9c29984c70a05000e0038d2700060e5c0609020800701ac6da8003081e064c6dc400380d636d40c080091b5e06540cc8da118de36e40018db7204e1bb43538c948007000c07c400980d636d40ae805f1b4200246d3806b1b6a05741328010800701ac6da815d0012369c038807d0006003c6d181951b4236bc4db811c80e301ac6da815d00be00246d38181042201c40f5415d81b608c202fc563037236c402f8d27076206e46d880cd0ee9017e2b181b91b6203340ae805f0ee905760048da704ca07cc0f68daf070a057202fc0091b4e07e46db8211031a000c02f41f983720ebc6d841b99b4201ac6da840d0012369c42f818f0322349c6d18daf01b60aa207cc85b1a4d01ae45280078012369c108818f032236846d18daf054e03e40dc86eb1e7e001c7c886bd00d6158c0fc407184ca36bc03883859f2e01ca0c6c0091b4e08441c28db9075601cc35b86bb1f9a06340388dae80bf00246d3805f03023f4c03e8da3032a0e7a1c2c0091b4e06040cc8384873f21346d743859b5e378c6d0426981b208c642f8d2680e306040ca839f1b4100fe06c803e80d701ac03880db074636d478c8db081f3063c07c415d832a03e62668da08013217c6d08d27032236bc0c98db9031e368c1c2823103fe00241508dbb0bda107413486eb01f2057406c8790846306446d7818f1b460e1406680c9018a30ec61e81cd038e36946d482e705a62f1c0d088db132605bc37386d10cd21d1411889551d7e092a1cfcc6f204d0e1642f8d27018208641c1cdad1e4236aa004cf091b620e140ff8da1054208042b1818102421bb479f87550d7a216c69383a300e200241c1438584023c246d881ff0542158c0c08db7073e368409086ed1e7e1d5435e8383070a002420680711b6a22967b98d268f233bdc6d544cd8bda368a07cc0f900fa060426645f580ce07ee00680ce802710bc2fa40118312017415380111ffe3f8c815801303f5004600780110f2122260c58da090fb018c07480ce90e701fc1308ffe90e33e54039486f8e9631aa436c3b100ed218e3038daa90bf04c46d6485d8762408242dc1371b5921368508da087672f8c62a83b2903f19b440f484983aa2a92423cb7516820be4576448595d62dc417c8b3c89031214240863a9087286c50582f9142920f624384891ed11ba617586e8905b126c536849b02162452410cb5b1232042c538414b89e2052a40fc66f0ce22cba40dc6470831202e37290050e5d20267a289e0900f034c66047d780aa046a37ac6f50422082c6ac46f59cba085c6b246e985ca065416f46af8d5e34ac1078d288d5f084410c8dda89b3065c26c8fa68d5b082c1088d5e8b07145410f80ce8a5f04040ac40918b06024429785830122355a355cadd164e0be45ae46a392d2255c4d445b38caa12a42e14583842a085c1058d628a5f083c6a944d78ce22c3a1fbc0e92041))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29c29684ff02761e44014894f17fe2ab45a386430ce20bfc33384970da230c44678bde850312ac61840a788c6123c25a80a682a7253c5568b4717be04de33883d0814f1a54451815308c6125424784970f2200a43478683014e15242408283116e04dc0e9828105772b4c604428196221bbc14c8c4c826f1e440a982eb05e61a3c2318495091e1a0c34a88a3014e1524240852f032a22dc60d80c109c20bbc09b85751f2505664fd827516f104de76e83bd05760a0409b80911392267c7c489e8814f1a5417588a302a6118c24a82ef014e32b454040a788c60bcc17584950d2a138478081530d1e1a0c4518a9f0696019c73b852f020231f406080a705de0a0420b824a82a7118c34a84e105e60bac24a848f05de1a3c34181590182054c3d28f01096a228c2a48481052a00840e580ad19cd1e96231848f096a1a5417582ef08c6306c6f3815902a6138424a834b00ce123c24b813b0f2200a473b881d1dba1e943dd8a5118111eee6f384970f8e40743dd8feb15291eee5788b471f0e2de23d2c4630d2a39dc27082eb092a019c1a5815902a6207460d8de715561a544518463091e125c27083bd0f222a9440985e915261e943dd900290270bac177830f0f2200a4231868f0d0604fc54b8637102524a617c8ff090272ab453f8aa11a76204a40ecc15198a105a0acc4630d2a138417982eb092a123c3c8868f0d0614bc0ac863b129a306c40e892911461504552859714f925367808549096a0dea494c38f06c23d4a40ec46305d6306c6f3881d091e1e4401484ab092e28c45ef481d8c861a3c341846305d60bcc297863b0d2a123c24b813b0f220bbc014881d096a228c2a08b3d1476042c2cb890c903b11b4321828704f6207447b87870c9523de17c8904903b246440e88f6921719542318509095e123a429c85302161854597829a90a7190c3d6c6670daa0cc23c8c6891f090f460858cc6813b1904321896e80531a2450187ed1252142417988530ba600a455e8bc280530bbc17989290f921a3c17582f310a6280c49485090a2600a41e8865d08c61a5473b869306c2242c7ee83d50a5e056404e8031004e02842de87b704020b121e8c3611642242a1a6c94d17fa3d145ee40299252144428482eb05e6280c32e885308c61a5473b8689005225043f68491069a330c1a583d10c6e1e44501865d08c600a424882eb05e6214c494834d09fe142434487ed0ba63f745f68a87125a29923c8c3df0f22242a1e8c37b0d121fb4231868f0d062c5c64d854912150d36289865d0d1e1a0c2978159162e0d3400f8cf70a821eb20afc65d1e021242014c3d1005224a4284885308c612dc179815f12152c8623185491fba14bc58b43d187a224a417984970a1213fc42985d3096e29965d6892b174a2a14590851c87a3214c49485090052174c23182f3157a29940afc2f30d2a0bac1e883d502be007c1bb4abd925a2a1a532c7950b962af23caca65154900a6494869505d60bcc24b850909fe280c42985d308c639dc34786830d2612dc0148b8917421e542a08ed70f211e563ca88e90b4e249a5d3cb5d1e8629ca3cacba70a3a1e543dd86610c9a2e642d389f6974f2a847a18bd097430bac17988531252142427f8aad129e2e845a3904f02162f7a5d0c7270dc614745ff4b8997122f0a014c46305e60bac34a8035005200cc0118d3902bd2e2628484ff171215047d486610f7e1b8c28e8bae9713118c5f7889702bd24b65d7892d1e8a2e9a494c929140622de231869509c2309c1a580671cee1a0c34988b7193635b40ef8c7c916f1a5445b492994060bcc34a88530ba624a2540c68f0d060024162492988c613847c184b7092e2e241ea85d1176a24a45d08f4315012e26258890b8ba217244854b778b2e27c25a2cb89119d2076327873b10392bbe4878b271e8a2d1a501caef05de174c501869316ae17245a28b7694070bac17985d310a61a4c5778bb70b922d145014b718b922aaa5a2c54307aa1702577c8530ba60bcc17582ef16e1280e555894d168a2bbc5018bdc976f2e9c4968a8716362b5c501c10b050a0be45014b718ba217245db8b7108c62f5c4a28b3d154a2bac603810b1fba2ae409d871f203a3e1a429c4630d2a0bcc1758bf117ea214c52286ad07aa17442e48c0690a71a0c347869505d60bcc5fa835f07a2214c602c46304d22f8c59f86ad153e0dea55ec59d1739214e17782cf17ea1a5417782eb05e6174c5f88c0507aa0c3c1af8229095609a442983f3020e0fe460884850b962aac5ce8bfd181e3f6424f8823103a2af2608cecb1d9237bc0928d81074e201a602c463202e09a25facbf10ba617445db4bf18d2a0bac1ae8cc517c7118c73b84ab04d2214c50f8bd580b234525cbc62d09210ace159830e96772e5c48a4b219eba11da532cbd71ec225124a0c0591a25242e4a08aab17ea30147a28bd490a7214c6f6470994ca2c8459a890b1e8a2cea16acff105aa093c3848d9a82bf057c2734a1f8222046401b495589e6255243ec87d143d0f3632c83cc859b192416643d187a23fba2e7c2eb1dd108ee2e7823a972f13ac6ae4005830a0012266c6590999004e2ba80128023021c00840b79f7202da5c7c0d31fe901be01d806e967f12ac809457789da2cfa0bcc1790aed063e0b8818e96eb01ec6e34b418ce6189c31785f30afe) (ReplayFast.packedGroup 6 0x175c4d142618ba62d5212cc2590b3e169c5a74259934226a2106c00d05de00fc3ed8363198a0d744348a1e839f073c2a18259007e001424b86290692091c17782eb0052111c6eb87db020e116c114848f118633dc1af8bb1041a2264794420d850e174c7ac41cf84b200fc00284970c520d2434486830d1e0bbc22d82610aa6072c0e788bf12aa0d243ed8cf70762049c10642618c52116c1b1848f04b733dc4614259807e091c17782eb0052111c3ed82290a9215046eb810704b22bec5b682870b923d6212cc643020e174433486ef0b2e35c2123c2ef14e507061a18b3e807f0bbc5ae844705de0bac1798029000a2d9c114803f0382091c7948a7110423d9c37e8f550a49091e24e8af314d2090e09e810b168900fe002803f092e07da106c6f5135d07ee662887a83ef1a2434a8535075a124a0e0c919093a244201fc4ff00520bcc17582ef007d0626557887f14b900fe48d8b0314e62d9c39d813d05fd001617582ef0962068c01f81210009029e42d8a7116ca208405341218cba0194033849106220702002c1a30d121a5425880050a6a14340d9803f05e604843f680cf11a6227c4198f430fe9061e2d188e882f706cc0fd41218cba06cc2588d1503f500fe00282eb00520bcc1778447007d03c6533890f02162c9a072ca5b120a042c56e403f8d12068c18784b10d2a14d427f8fa7007e2c0c55f8a67168e243c14281af0c9e208c08380e4807f12c401f80f105f206bc4658e5081e312c45728a5b120a04f47288e4f05fe049c072c10b0fb61aaa01fc4b1007e049c3ed805b96ce29cc5ae873b014d00fe7278ecb0a3a04f45b3400585d600a417981a31f4e12c40028e4f007e0bac193800509620bac01482f303463e9c01f8e4b1ca209841218b751b9e03c417787c9024e04c45088e571bfe38544428d51203601747e580d31fce016c72a407d823604e201fc2eb00520bcc0d18fa70962001401f8e4d1c9e01f412d82591ca20adc720407d85d600a417981a31f4e12c4002807d0262354203ec2eb00520bcc0d18fa70962001401f8e150542393417780d900fa394415b8e41041a1afc3e4818b1cad01f6175802905e6068c7d384b1000a00fc70a805d05420bbc0c4812103661f247f38a111cae3f2c72a8e4b082a21ca01fc4b105d600a417981a31f4e001401f8e4e80b710547ff403f85de1a244264005800a1a2425886950a56068c5088c010a2e0bbc7e588351d8a3b0401f8e24800b068c17582ef0622001201fc18702f50016258852b0a2e00a41798229000a0394123805b030a01f40fb803f1d6e05ec71141f79cea38740bdc4cb082a0cd4127403f83761cbc38886bb1fce00fc1278d450262389a03eceb51ce638bc0dd880b049d016e7718edf030e132c20a85030f163f9c1278e28800b1a2425886950a56068c5088c010a2e001477181871c52093c7e586ed1dbe1a9c26584150a05001634484b10d2a14ac0d18c0103ee0354002805b1c4e096c6a584151db5016e258800500523c4c76a400581aa096c0c2826b0d1212c434a852b0346284460085170052049c09884931e5a001403e805b1f9635dc7178d9902f63a8a03ece311b3e0cb4754400581aa096c0c2826b0496071c7848c770676016c7078eb702ca001202dc07d099610541e18d4b00b6351219dce2f0f3e352a0fbc25b1bf637c4093813100063704699824f01b23cfc6a586bd082a10740fb8df91bfa0cec6f0451d91ee246a17fc1690dfa1be47aa8781186504de22d8f1a814f34246814029805212c43448695005214242318c6c8053029c32e82ef05d60bcc32c869508c600a43c8813705fe1474423805904d21ab408881191a72161c66284848a3b18f418785750a3a29ca2bac5b7160615d456145b78c7a0c3c28e45758ce21db228ec74f19da049c13442ff955a2de45a38af10c8615d20afcf5902a7041c134413785de0bac17980290f22029c32c865d026e2a8449f8b3717a22adc338827a826f054c4cb81370ce22bbc5334137826e246c5398be916b904de2db874f09361aaa053c79105de0bac179802908c61a5405384e309fe057c0a98997026e2a845338a8f0ce21c4a09bc2ff127e2cdc09b8bd085ff2bbc33882ff17d22d74593808f108a08544ea42ff921e24d4338849b19b63df20afc2ef05d60bcc01487910d2a029c661846309c60bfc3478683095609a408881191282041c69c815f039614745398e631605147617982eb0a3a23d4731890e8a3b18f4175851d14ce296c2bac67105f21d3a28ec2ef1f8e05bc0448c6304950bfe27f8bff155a2d1c32182870ce20bfc24b8a491861057e61884630d2a01541a28e770d1e08bc3418be3180a15441af815e8697041427a42819ed20b0a053c2f305d6029c29687910696299c59b828115dd0d2e1a582eb05e6029c296813b05de00a4338851d123629cc2ba849709562e9a2bac91b0c7a199c3688c31119e2d7228ec029069618f417582f30ce219943c980a70a5a13fc2ba8aa10a3a125c24d8c31151d15d61a5813b0052192c24b84ab0ce221140e9863d0c3e1dc433287b905e615d437589348c9719c401482eb05e60d2c42281d30c7a1f1c80e813b0c960bdc05385130a5e14b42318491186215d449f88f7126a126c5408faa8aeb18f433386d102d607941e8c08904d6092a1a5c2f305d6)) (q (ReplayFast.packedGroup 6 0x2240e9824a82d72ac41068b0880fb0bdc22d8695184600a41758169007e0bbc347868303ee05ac0b78089035e19646eb8b0f06c601f4242876d0b0e2aea0d7c11105d61a3c3418be514ae092a03ec2eb00f905ae37e8fc71eaa1ffc14f8ab106c6155c55c416985d6299c0b58005005200fc0d7823915222a2422c813d08ea1ddc3738168847305ac0028029035e2a4409e882905de29b445a86950d1e1a0c22d8269022212ac08c823904e61cb43a0828104c22954144905312e50a0641488b516c613d454d8587153909ce39987311fe20b5c52a861919d23e0a11cc829116a0bdc17c81f714a906be0148a9905de00fc0d7816a83ef046422d865d167e09841a186370502287a0d7c6710c7a3d9c2fa86fd0dce1b443b8879b0e8a07dc539831b063a0be40d78a8f182e296a0fbc49b1a0505ae17988f4811f039c045403f801a023c4b5800505e60bbc795803e82a71c2c550403f811e25ec01f808f0b3e1654552825f154d00fe047803f14b5047e63e80370aa2324a084c69502a503c600e9008811f041c34a8269011e0bcc177873a811f03c4083863d00521a540fb8a470472042c0478109037a04f45e2859f1395042611c810703ee1a54523810b011e04242e889ce821300a408380f103ee1a5452382390216023c08485d11789042600282f30d2604240ec8794821312d40848457079a167c2ca8bd28213171438f8781027a2b8426884d509fe0ef42d78f2d0b820d32047c1f701e219c40148695020e291c0848845047218f4085808f037a04f410a89ca821308e4084810b00521a5408381f7148e03c401f82290546074c2e2871f0e4e1c843c086d10dc61d0415682d506360c7417d82fd179e13fc5e4889b13aa04f428084b51f0609cc0b5811f08ae0fac26a42d5800a22d444989cd04be16545e542ad8216345c4c242a38d2635b411c810b020e07dc34a8a47172617244e9859517b108e6083800505e61a5411c8497184624fc24d893484730014179893f05e607dc01f87f30fea241411c86610c9a252412f8fb11289097e3478683198a1504609423981e219c431e87b90f7e1f0433286e30e0237920fbc0f100520bcc34a810704d216840fb420b913a0c6a0dec671011e2114334826b03a61b9c125808902d503c6083869504d20bac53382eb05e603c408585a311b503c617585a3132900fe34a810704d200fc17582f301e106be27f86050a3d0396083890714ba042c1348af6807f0bbc1798005007e039441680290c9e19843dc876f035e042c39b8a6a835f0bcc17787371225039601482ef05e600fc083869501ca09a402d40e58d2a0bbc24b8c230b46269201fc2f9035e0be414486710c9e041c32f863d000a1a541148497184600fc39087330cca3bec7f8831b196e1d0c39f824f0e1e1b94156900504be06f411185ad0c36115c23780e50b2a082c7b58a75079a2a2a072c02901ca04f44e540e585e6237a01fc2f9051219c4327863d0e5a1d0482982ad055e0c642c686030f0e0b52002c02905e60bac01f8447000a03941518dd7020e1f6c4cb832d0692193c17c82890d2608e449c893508b20c6c358874f0e82074c3d985570a6e15844a244158ba61d3a11cc1070fb60d2417c82890472042c396874120a627521a4c2f911ea2a6409e833b9ec63fc219ac42b07b90cb608387db155a2f7c085894e8547001401f80e505f20a24223802905e60a8c556829b0e3e40744658ff08547001401f80e500520bac6eb82f30c7a0bfc17c88f5153204f47f886f10e6619a43a082a2864f0b5415742ff85f20a2439e829b0e3e1c84395901d0e823ff4829858d05a90396002802905d6375c22380e5168e0bfc53382851eb201f42d08b0e80fb0d8c1af807c85ff001417580e500522ccc5338b270ffe116465940e585d60bcc08387db01e1001600282eb05e600a40728abe8547180c18c40e595ca241452d80e504b304f482787270da205a2072c1070fb6039211cc2890e421ccc14d8ff1020e04f43ed82388487018c09c41f79706249c53f8243170d05ee041824a804f1a5434484210d69001632e8005092e1a240d180271a2a2554286817a830f09d4473415d8622394a013c6890fda0bcc0138121830e253a013c0270052048411c813d0d121fb43388005092e09645568a8f093a29fc0fb84ff02ba174c2e88a8706c22a9212cc1210d121fb408581b284732f240858a9883672f7c2d189d482430bbc1758005092e068c11c81210a1a00a417980270366096406742a1926a127449342598fea227c4558243106508e601482f303461a243f68027007e001424b86950d2614d46008a111e5a3f2c4cb8259047219c454c85c116e217d211cc671050e0a6c11c87270da23d9c5e4860304f5096647a8e2b0471009e1758867004d091e2cb86de841b2d8c13040278346001424b82eb05de04840d9802680fb17442e98b14804f009c28681a3019d009e0d18005092e1a5434485351802284415184928037006c013806300f9073e1418285050e0a8201fc1cf048e00fc17582ef0d0609641068283050a0a866498aae841b0bbc1758029007e111c11482591e521f6c08382471bae3d641068afb0b3a175c42f8af284b30bbc223825916f1098664981c118f9096601f87db020e0bbc1758029048e0a1c6eb8f59041a09641af82610b3e) (ReplayFast.packedGroup 6 0xf5c084415f818e0f5c27284e70f6e18d42d8410989d6142c272407f80fe095c7ff4103930e263c24d898481cb040c29684d908fd029e31686370af5016e02d8bb50bb6290202dc5d90bae28ba01fc13b041500a62a881d0800b0bcc17586950d0608a4002803f021205a402d8791014e24343f889470ce20a1c014893302be09a4083904f0e3e1cac80e81871206194417c89291df60abc7ab824f03e207cc37290050b92088a014c79105e600fc0538109128e00a44a1858b11cd00a6072879105d60bcc01f80a7121a19c40b488770f220bac179803f014e24343388005005205a4321893d01ca199c369893708b205ac4958f8f03122e4c4a541899e1a0f04443416b8f2200fc1798005014e24f401480e5126e0d846ca8f8e81cb00a43c882f3007e029c49b8459000a24f407286d50ba2174c4a1892b06c2365423840e58e4e05a43c882eb05e600fc053890d050e17442e4894312960a640e98b92814f00fc014879100b605a417580a702d6039468c89dc82d705ac09e805b007e1e44175899d1a3205a402d80a702160a7c0e98ba30eee1c04373831d07a205ba0b5c169014e042c01f80290f220bac46786fd1eaa1dc45d180e58a4a2cc2053c0e5014e0bac3c8803f168d029e3418695000a04243c8805b007e00a40b48671050e05ac5f588a713ba061c571865103de0be4053418780fa09a41b1810704723d620b5c16900b604f4002803f0f22190c08486950d0605b40de8af111a601f413483630471039601f879117bd029e452831a80b7016c01482ef16cd016e177803f014e04245b9805b0b0a2dba02dc2ef007e042402d80a716b62dcc1b1858f16a1029e02d82ef0d1216cc5ae405b8d12016c24b871b007e0bbc5bc405b85de0bcc014822905d600fc23686950d12016c3f680a71e51016e072846d00b5039648380e5031233e4681416985de29cc34482eb02d216cc002802905de073c344816b0fda25944b88967027a05b20b5c6890fda09d41068fe10e6605ac5488a55027a24a20b5c1c3030e05ac24c8a8e830f29dc09e8186841b298c53081c314be12640b541cf85d60bcc477810911e205a434488d704ea1fb447682f90fa23a920c3ca5f14d205b45264169807e2ab2084c03f0f222ab401f879105d62d1c01f80290f222fcc0b48259007e1e440b4810b02122f7a0b6c2f9067505a601482f302d200fc3c8893682d31a2417582f3007e05a40b6866f030e070c48687f10fde097c4a185d1203e21120c3c2f3007e061c49285a511cd061e34487ed02d105b63f688f282d709d421e824882d31a24179803f02d23e1447941698d120bbc17582f3007e05a43498791121a240c17c86430cde061c78887990ba2074c6b6894282d33e1448c407d967e06bc60b403f8b4205a403e82870ce200fc002802905e61a54347868302da0bfc0b5820d039e0d8c523835f1eb2098411c87eb0bae1f8a130c8fb0bae240211cc4a717aa0d7c1aa83650222047c44841cf88b61f7c3f081cf11f1083682787270da20a1c3388f671eb22e1c1b185d117cd05ae0b4803f00fa413c39386d102d600a411c8f67041908e601f816902d605b41798f3100fa0a1c3388f5905fe1f9c3f2891d11fa1744497825f1262165446f420d9e622f220b6c16d02d200fc03e8029209e1c9c36882870ce23d6417982ef0ba2245c7b38b60839f2cfc60b81f706862a7c67b416d85de05ac0b4807d050e19c401f8f5902da0d8c1b485d3169105b67988b5c82d705a403e803f000a00a4177816b02da2d345af8363196a2d620b6c16b000a22d40b4807d007e00a40b6820d027a2e1445082ff039d08360b4803f00fa05ac00288b505e6247c3f482ff11fe097c49d859511c105b600282f3041a05b449f420d82d200fc03e904f0e3e4074494816b000a22d40148b851142073e56f825f17f505b60b4803f00fa413c38f82870e4e1b443c0816b0ce200147ac816d171a0d8c0e783eb146e2f420e7c169000a0bcc1b18361125905ae0028bf70ba205a403e803f1cc501f60b582eb000a01f40e785a1160d073e1b18597166905ae0b482eb000a01f40148b290cde0bcc484803f163e22bc582816b0ba2174c59a8361162505ae31e87ac80fb00a41758169007e01f40e7816b09362c74337820d15660a1470386031eb108360e782eb00fa00fc0b4816b09360834591859513290836175807d007e05a41798005039e05ac24d885510ae2c1432f825f132a167c38441cf80fa0bac0b4803f05de3cc457b41af868633da03ec02905d605a401f82ef0d2a1a3c341807d15f219bc0d781cf0b022aba0e7c02905d600fc0b486830d1e1a54177807d15f219bc0d78dc910a2213c1068afd0c9a208c0e78269022204640fb8b630aa22bec2e58afe841b1a0c347869505de0bac03e8851109e116c54f81f784d22cfc1a18a1e835f2144427845b092e127c6118af306be0d8c1aa8af515f6287c2eb85870eda2bf454f8aae80fb0bac179890f02d200fc03e816b82d60c7475887410c1e34320b5c6031b9101f60068695092e308c175849f022200145ea805502d200fc31e868300fa09ac703831d0e821c8414d829f0c2a0a0c33283070aae05ac1af836306aa2c5455c8b39023e40bc2ca899a82d701540b5407d892e127c0028bd502d200fc03e831b0e821bec390816f053e))) (q (q (ReplayFast.packedGroup 6 0x922139c01b04e5097e00d825e8323006c0c841f7803607da08fc01b023d12ee00d8a1e83f7006c0fd439f80360e7a0a5c01b02950aa600d82a88973006c39a438580360e1224fc01b09e9121600d8fa488e3006c4e240f9803603e2237c01b10dd105e00d841688d7006c647445f803633ca22ac01b16c5110e00d85828883006c70c441d80363fda13cc01b04f1106600d8dde880b006c56443f180362f1a183c01b060d0fae00d8d38845f006c117430d80360c32089c01b02250f7600d844087a3006c63e434d80363f521a5c01b0a510d2600d887a8677006c646432d80363242193c01b141d0c6e00d87b6819f006c06743198036110a01bc01b006d0c0e00d845e80cf187c7aa8f6b03a6019c1358fe485bb0c64135888285ab32943068fbc85132c14586425b8bce02a412941ef85120be432783271ead06360028696830f3ecc0dc415583de06341b4801b09ae19bc5c3866d173a05540f7818d06de22040c3883907b2137c7ea82e6830f2dfc0f7866f170e1174276818d0cda2e741b781551102135c78e84e118f2096c1ec892705220b540c38a2501662d4c049827104fa312a16ac01b06de40b20c6c66f170e07bc22e866d173a220426b82d51fba055c00d836b03190b563378b8703de135c5bf82d5171a112c21d830305ba22a418484a91f5d0b765bf81550cda2e7416e84d68613205c5ca4303972a19bc5c381ef09da11742708faf0952205a16ac66f170e14243378b8703de13b422e84e109763eba0f7c66d173a19bc5c381ef0a86060416a42dd8b9e249c512809310f2316216ac1ef0cda2e742a185dd112e20e20f7cb9506e219b45ce866f170e06042a485851731055600d866d173a19bc5c3888109ae19ac0f7864502aa0b7422e82db05aa150c2548c3100aa0d747ea8d9285ab19bc5c382dd09da117416a8b8d03de19b45ce888109ae2dfc21d84a91f5e30c445484e7020e0154493813b02ae0bec37f830285bb19b45ce82dd0a8605540f7866f170e135c2318ca31f42348216ec1550cda2e743378b8706e20b6e2ef83d5030216f42a487a882ab07bc3368b9d0cde2e1c26b866b10c60b7422e84ed0ada15dc0aa82db09523ebc2ee854318923e8418942dd85aa19bc5c3866d173a218c5c681ef06e20b7424b84630caa123a16ec66d173a150c5c18b7f087619bc5c386130cf20b74278892708e21dcc362871507e20ef404983038372289216ec66d173a150c2ee866f170e225c61284e085ab19bc5c385090cde2e1c27581ef0d3219b45ce82d508ba12e418142d58cde2e1c0f784d705aa0b6c6f642d58cde2e1c34c866d173a13ac322866b1da20b742ee837083df006c3368b9d0cde2e1c44084d7173e0c2424b81ef17da117461880550322205c2c68b9517320d7432c82d483df07bc3378509170d07be00d8309092e19b45ce866f170e220426b866b06362fb4324845d09da31e42b685771862306c78e81ef07ae3ebc02a8fa50bf2225218dc66f170e13ac18484970cda2e7426b8463184237b442c8f8302aa0f5c48a869d06250c265cf82f70cda2e743378b870cd60c245c6832d09fe0cec5c1864909da205c5ca85dd06360c845a9431b8cf20c6c3808b108677182c22a432d86122e343368b9d0cde2e1c1968b8308ba306c5bf844b087612ac68e432d94fe2e7c3378b8709ae22bc0858b2d124d0c265cf866f170e19e453f8309170611746a1886a861322bc08581ab124d096e00d825b0db200da181cc1b16750bf631d82fb80360c0a16ec4ef0ec5090e2f08696817f07f452c401b8036328c05f880e819318e45cb40bf8b46234205ac4c707b90166461857e8037006c02c82cb11a202d44638595101d02d602c865b1a0e22f42cd880e80b3016476b406785e602a4032c5e704a9016602c8d110d32070a031c0b500d90166167801b85ba02fc45a801b1dae019c0328063096a310412184ff020e209c02c84910c5620fc3ff87270dc60eec21a851e817f3b5c06480bf097a090c08b81b685bb3b5c0d584c100ce018c62087c90775006e76b84b508da284400d81ab128106fe02a81be85af18dc31686330c7204fc2bf429b965e0a6c30a86191c890b5632386771b96386215dc64917b611e452b41c78a8e071c2b04047808e01da157c0851b39091e12382ba801311fc340800884730ddc1b985e31ad9023e11c808e855b136c2148ad88547197424888c30c6218e4139409988160fa421f905501310a0613a827111a909ce2028e6484c300cc184425b88d6096a12fc3cd08ca396212dc469006d092631a834a8473071c1008049038e018c1dc800d04920ec412d823910f615bc40d8bef0c62218212dc1c70ea6079a124c3b10772071c031824884b3258413889ac84933bfc43040ff81fe326c0f3423980921062110c1b908563c2a027c04f03cd087e3388b46841b17842a885be84170bac3ab41f38c86042c6f541f188d604120f7c19505ba14ba0e7c0c1019a114a0dec51d121d06462a78551143d062632487c4830f0ba416f416b84b63cb20b4ca0712f6075c7eb415f88c6123a084c13b01ce0644031810902be033c043821f04421a443d887a90b79057e1eb815f09ce13a434884310b79057e1eb80630c6a057c34885c08213039c0c8806309d606d408480cf010e39dc31a8639062217043498c828213) (ReplayFast.packedGroup 6 0x1472267c38f0cb20e3430e857d0c6a18bc09f44cd896a3e0225eccc5093b07fc20b40a78c7218b409f80a6892b12f42ab847e85af189416b44718ce219b44cd445388c60f3202cc659071e0162174c2e909d1105e32c87f887e30a147ac88e30216273a16cc45b0799044e3368eaf0a6901ae089806a83df17d4126414d850a09ea089c4170b4207bc00682d909b61504662836f1d120d740e9811312d631140a642d9882e0fc40f78cc5001a0dbc181835d0c2a0fc40f7800d06ba0b642a0836f0cee138216cc41707e2150474481d303de0da42d0801308a6105c1f885411d12074c4b58d25092e07bc1b78cc5001a0d7418180130cb2192400682890b3a1a043088ca905b1114e0aa8acd149a2b1455885cd1089105e0f7872308e2105c2d081ef09e629fc0f785a102aa114c3ec44718b4205540f784db06d218f45c68927144a13ac5bf44178b420532178c587186106262f3818885b3196409f8a96854312ac2ba4289897609a20f9c95d13da238c4e1866d111d07be1f8854103de25ac2d081551d12074c009863d0b4626044dc84cf1ed507be6f9841703e6168422982a1002605542b1863d0cca19a439686f10b4606ac32f8ac7169600640f78288854329fc0aa863d0cce1b54198892683e7105c24e845307e207cc0a682d912d63c8c15042d9893a055431e8f36829b004c0a642a19ada171c34885e305e212740aa863d0cd2187c37786f10ee23c3c083830b027606c450e865f1702006416c828883e7105c1f8801312d6127431e82a103a607cc229c5c90baa288a0f9c15503e619a461a88f8854312740aa863d1ada171c30f877106620a8220bc4170b4229fc0e980131a4a053220bc3f11ada171c2d0815505a90fee692897a84bb0f0412e40b7816e40421f8c65f048d0f960a38950870b028420342738b4609ca1a3c5a311ad08be2d1822e856f163415b40ff8b4603fa18cc4670c09053e087814e862313dc34e8f50856f17242e98bb8856b19b4605427786061852009c5a3002502fe2c689d0802702fc00983190b4226f2139c58d12ed09962d1858d0b2a278a117c58d135508ae2ae8272839f19b44fc40138026168c05f40ff8b1a180c4f140bf8b1a27da035c5a10e8d004e29780130cb600341c78cfd03fa0d2430789e11c15004e05f852f0a823a240ef8cc50c8e0034009849705460e441c9803707a20e14307806b01fd004e05f852f0a823a240ef8cc50cb6191c006801305460e441c9803707a20e1430783e500d70adc2fb8a96802704d405f852f0a823a240ef85e5039e196c323800d08e201ac31886730c6619d434082bf0456309c1c98bbb002609dc1208391080e08ba115c48313c101ae2978541017e3a2400681df0bca33143238bef00d600dc20b86390686133461384310f6902fe29780bf0abe14bc05f822b018603342ee865b07262cfc4f08e130926125409a82bf04ca2f0400c81b684cb06a46298264845714bc05f85dd0cb608ac1a3834313c2309a115c52f017e19fc2a08647001a2fbc115823907a20c1a115c52f017e17742fb852f00aa012c028836f0a82191c05f867f0bba171c32d865f0ea615ec15a8c9b162e120422b8b9b027232645f6822b194a28d215ac00d05160ad409c83f1092e09962d18264817f14bc6b68057062207842a0865b038e02fc2178cfc862314bc6b685410c8e0c440068f75045f015c1e88373045e0e144da8c168623003429786470a8235b402b835b07a20e1417b865f06220da40e9896b07e22fb4644860a862300346b6805707a20b1c2d881e0839f14bc32f800d0c56186c0e7836103f60eb422887530c1e317a0e7c5411d12077c3158647001a073c225845307f60d6c1e88c5d0d3e276c18883848c3714bc315861b06c218a42ee845118be0e3c3a9462b884210943a946298c36196c6b683ad06ce2efc67e461b8896178c6b6854100ae0fcc0f087a7017e317c462426592f627544748265133d185625d886a8c1f191c339854317dd18361d8808f19f903fe32d82c1011e04e418280fe87cb0b0404783e517b604e2305cb5d1236376453946058cba39ba301c97711ca3d144e845f59e6609422e7c3d11925172e32e845b0b05171631b87cb0ac115162a2816a8b6f0f4401b827308ce343c08245b1838e2da22d7c0c3019a06da035c5410cb6191c0068bef090201ac67e43858cb60afc1c282c48b5b042c45c45a79ea62fba2cfc4bd0aae30c22cecc310b0e0d1425d4595893627422c5c56d0852161e22e84ed0d59160e324863b0d0211fa2c0c3bf016d125631c84948aef0014129457589f215d423f8359097515d61b58302809f093402782508adf403c1ba452f8b2e14ba08fc673023d14be32f89f50cbe14bc1238319801a0e3c620850f0a1a033c18c80751d9908fe2ed823e8aaf0d5425d4553851e0b0229bc5d31d39053e0a781f08a5f14bc32f824713d6196c006838f096a3104461857908620fc229ac66d180d14be32f82470f2a197c4fa8529871e2cfa28fc5a30b9227b228ec5a311c5142e2d189ce8a030bac79c44f588ca1212275c43b111d13a6186841c89c30d3416644db972a167c4de44d78bde033a268c4d1158213443658af289a32c3c17c8ad0898309440e5804e8577052413c425b85e6096a00dc01b05750abe00d82ae8547006c15142498036)) (q (ReplayFast.packedGroup 6 0x9b6136823e8c6318c41a4463986ba12ea02fc65d07a2017a318c2010aa50c0e1b7830288bb0d7c140845d004218ae0e584ea8aa719742a941fd882e07f41c786471dfa0a8a314ccb1019d189627981f680e3150c03842df8c8e087c16f85930516150c58b461d8c8625d210dc6a90436258a30ac6410c29186e2ea85c912bd18563218a8e82c30d6c1b683d082bb130c06380c5010e021425b87ed0cfa1a1c344816103ea0572308c45b153e07da2a7c5390a3905ae2a7816a83af15540eb445f8ce6117a307c08304a1119623280368b0f161c09c42438ce6090a24ac3030929086e4fb821b133d061e0c3820a8c1b00d4701430d95ce0c32305cf4d0442317418646058bd231d2301c66f13bd00a6148802885eb001417a445f8a92117a075c0eb089d0c660198318824719d43398bbb02451406320888a8013192400442db85b6218a15dc26f047d044e2a28112830f061c3fe850108560aea2fac5970b4625722e7c96313e23dc44bd45bd8a2631022dcc5411d1116c6028825287e3197423386108133035c04c421b843627e2178c36f06ba0fc205fc2f118620d1405f45ad97b61f5a2cfc45b09561974308459d8ce6150c1b7902906ba173a2cac10b196621fa2c6c671133d162e1758264829b053402885648b0f039c8104545972601aa17ec67305f909662a282588ae3020c05e8ce687bb0c9c1ee454584ea15122b1c59b14810d3e0e5834e8aaf16445fc40bb9e4a02ea2a2c26f143114d61de8838849318dc124452f8baa17444ae430b8c6a16aa0cdc5d50ba628ba057c19b015e0c2a1eec3dd1e5d147e1358f168a3b18fc3b0451b8ce219b45a1450b995a2b6c27140af80a202ba16fc66f17e5065616f831305be06547a444f78baa174452044cf8aa2133a057c19b015e03047b743d38a9e0f4a27ac0c30bf113ae812824c89d3243c58d8093142905160a288051029114e77a845289c3174c2e88bb489b719bc3388b30899f153c17d8f3b0bf10f4e1e987d2899b17542e985d1145512f61e988388973024c66544ad86863d0224fcdd509ea00da24bc37b19aa3072242c6f70b810b363398549059911c6019837688a72df421d8b8a88833f2401c8fb91ef63cca20ec41d08810e761ce8d6488833b3c69e8d86873b3a341ce8e9080e301c42df42fb8b7e16f404382fa800700f401d8002883b10746c283991b0510761d08d3687fb3b4c2b48e9687e311542e743c798ce127c22f434781063382198c08304a50b661af88c085ab036c03642b9822e0bac64084bb05223d2437485ec856f150416641d792ae1a8c0eb89fe856b15042a24137894a04da0cfc02d033d0a0667f859e830f0bac0c3427b8c86334a139c6431c0909962b885be84bb19dc22041f38caa289a0a5c463029502962e680a4833f008425c414d8bc21daa081c671108903fe2f0819e819b3fcc20e40bf8b0e0f7c0668c470b1501ae12e80bf00d6168c0f9826501fe004c32f8985131a040c0a641f381fe168c2cb8013131102fe39180be81ff03fc089c5a316ed03fe15a81f30b46097408980ff00d6004c23884bd0031044e03581f306c2168c132825d0c8e004c006863d0f8e1aa407f8273082e0e3c15884bd05ae17a400c81ff004200c40e3867f090a118c13d849b13a626fc08989ca84f727044ad89e5133216e44eb42738b4601ac1328c7e83e701ac2c685a304ba27cc336836303e509961b083c684bb06ac05f41f38c9e01ac0f98361056d07ce1328fbc82a71a14344824c817f02fc13980bf068e01ac05f865f189e0d84555866d002618f42d1896d097a114c4a8825d12e102fe07f85a300d602fc0e7859709e6004c31e83631312147c4f688e307de1db41af87c70cce115c22e89c30f021b4c4ec83c11f1a112205fc1530b4602fc2d1858d002623944f9898b050a19b415c41e5821631a413d415382a61504035836101fe18f42d183c703e6073c334861f0e021bbc3b88f6b03a63a240da82d50662237414081e485ab25641fe89a483e701ac0a983610b460f1c009863d11b226144c6866d0f59054e00985a30b2e273c4f688e31312147c085866d07dd03fe07f806b06c627ac03582d901fd044e1e0873881ff03fc08980ff02a5044e55585a300260fc44b240ff81fe01ac1b082d481ff03fc16a86470b46044c0358013001a0f1c256828503e6125c25e8659071e105c245836705ae18340ff8d6d006219fc2428463099a27344708be104f5133631e849b11be25644df877f09d512b61e3865f0c7a261c4c1898d11b2040c4c2843b0cda146c2d684ff08ae13320f9c1f31fd50b562d1859709b5053633682d48227044c03583610226053415ac36300d50536089806b029a1114139414d8b4616340a68a2d022601ac31e8445095a0ad433486ef129221fc4e844ad80d6044c222858d00262bb2222d03f05610fc6327902283e719b45298b9117f9044e035811306be053421a863d0b46165c0f941138cbe313c0a685970f42044c2d1801307e22baa0a6c06b095a133c1b18445002616342d183c7039e138425e89d111ca05344c544e18b4625ea256c4cf00d612b42c6859709c2116c1d68861180513862cb85a3022601ac26784451122004c32f8c4f0a3a273c0a68988899f01ac00984cf097a0d8c07f44cf80d6004c32f903f099e27d226dc50b1012) (ReplayFast.packedGroup 6 0x39746308ba881730154003886c813701fc0238517000e03cc07d8e1f1c72060c05c8ddd009a1d7c748809b204e1bb4350803b2042359201dc07f0ebe3a44003804d01323a4c023851701b60e9c01d409b872e0ec46b280db00761da435d807301362ea205cce1f01f638e40c180f301323a4c8138f3f0d7a04946b283ab171d0266258804680770f9c1fc803b087d01fe0d5804680df2e3c06987d4808f01fc0238397076a0edc1d68d651d1a387c05c8e8f00de0cac6ee87510ebe3cfc0bb8098817335947468e9301fa02e203fce911c3e01fc2058e8f010e005c292407f80aa01fc0778e8d0186060c71c81711af504a61f48ddc81df03bc74a8193000e10b400680ce8187030c7498e91008e0e5c00081170d6e049416a8d64822f3edc7e6837f002a409a077ce91081e030c749851909fe011c70f8129022e03bc6b24117872e045a094c18b1f9a1e2412785031c72131c0c7411781b6146435b877900e6168c25140ef8762124a074c865049d030e25a80468137233437a40478252026c7468e93008e359406180ef1e7e01fc07480ec81fb0ffc1f98ddd00f63a3a061c09b1d1a01fc5e68345018503be35e83a10e3a2e3c74883ff1bb9026e02a807f197232ec3ac834306e60f9c0778e3901361f5c07e8e1f022e15046ea411786860dec1ca8cf70ef63a3c2048e95049e132c372856b10820f2a04dc07f00aa0d0c1b9875909fa026c087807f00aa1d641a18373006e115408b851f1d26001c8108d65075609fc5d489b11366126c38c89ba822f01fc65c8cbb033e072424040ef80fe03a607d81710fad01fe083846d00fe3a442558e9301d2387c10c82251aca036c077811714f2247c25087790cf63f3435e824f171e402c6c8816681df03bc746834308fa11e403f8e91044a359406d84ab1d2603a470f8219197232ec28c8e95085a33dc7a0822d1c72093c79f86bd171e402c6ee8e5d01060354144422d80aa02140b880fb069614b2112c0e9008f001c0234219800e0e9c0238d6481df03bc03f8e911c3e0864111c1251ac9086638e8f3f049e063c71c40ef89560df40038cff0926144c28880ce81db38e41278e1e81d312ac38c845b06c6038e1e689f48173001c071407f80fe001c05c80e3883e114205cc0b9076e359403f80070f1a3a3423d8e9301873a3c03d81791bb902e6225807f800e01fc7468421105502661278e3880ff12ac74983ff07e6377474781251aca01ee1d0806f867e104c68f8b8e80bb0fa478f40178822103c74b84191d29001e04c8007002d00ee2058e8e800f02f4061800706763a140778e910af20f9c00380ef1d220fa47478345097a38e451f85a9200e0ab41c080bd01860cec742803b1aca14d42dd8e7904ae08b4037805d044901be65c8cbb05a20b4c74583210a1500ee074807a800f03bc74880070876030406183271bba005e0768e850736030406183271bba039c6b280ed1d0a14d415286c70d7601ba003ce95000e3a340708ddd01ce03b400b803b1d1d005e0738d6501da3a140778e91081e14d40688017087e1d9c806839b0549005e0768e8501ce35940778e91081e14d406183e71cf20d141ef85a9002e017602e8710802f08b412b80610446005c19b807f0316387a02ec6bb171d001e04c8e9500ba001c6b280e906b63a12003c0e31d1e02e40778e91081e14d406882190d6e1b043c486a1000d086629a8b8e81c703bc748840f0a6a0f0c3b486bb06b63a1407180e904763772037c21900dd0f0e29a80ef1d22034421f83e91bba038c292405d80ba02666ee80e300f73a1407786071d2101760778e911d2a103c29a80d100f6387c02e818b078500ee6b2803b1d0a03bc7488535073602621e1c70507861d94263843f07ce0fa41fb45798c023a5a29ac0ef1d220ea46b280e90a4b181c74243f78a663a3a1d1c3a31d190f16403839b845a39e21adc2571cf108ee5c78d64838f071c0ff42098476082438b42f985f200fa1a0c6530b85002e317851f0bca0d6c7448361001631841ff8cbd0682181c1e2400b8d06002c1fb8250801719d431786270ce614941de8bbb07e63dfc00583c508560e6c2bc87cd083514962c080388a3f06a45b5436d86a60db2283c5250e3e1e0429a8a36882b1c04373831d0a3e05ba16ec6430ce2105201fc03f020e413c390874105b900fe27e80a905e600fc0bf429b8c820a6a26ac53509a913a64e38a8503aa28ba25ec4df0eb90fae0d680ce864b25e41928a091f7e2812192c9ef14122902011c02308be0c1433b83eb00720c9418743eb804600cc01a83ea88bf19dc03b80c31ef240421b6c54306da191c17582db1e1606e425e834d15d20b9430586e9032a141c22f414d8bca150c1a9858b0302053215ec26f03aa08ec15e8c8684eb09d44d4826f142d05b664f8843037a1abc0498ad709d205b45ab421183be077401b4003800601b2107c20f04320844743420f9af2083c6b3469d81c23cca2d8c0610102104c7ff41d783ae1a8c53781d5142d14ee248849308c63d1a224c0570b61029629d85c9089202943c286c50bfa0fb21e9c2eb06da0f4c1a681948d1f0c3c01c464f8d3a193a330c1d30205193e323864e8cb7190c6f540d58912121c0e5407f81aa01fa328c4b70e3111c600f84708c9f178c781464d884a17e213ac27504e22572325c61b0c3d)))) (q (q (q (ReplayFast.packedGroup 6 0xd1c0fd401583861a6c342838b00220d8c00a400783861a6c0034015813a375c4fc85c90e9e26ba008c54306c21212003ca01061d000e1c584471e7a0ec40e18687090e39dc28986470caa0e3c33e84b30e320b2c7e2800701aa0e241c5868906c61a6c223865f072e0d841b3855d0692078431d825d01e62f6c08082290566139c1de83df002a05fc19980030022083a001c58d193e0274001401581fe2a0a001c17f036e0ccc06884f5002a000c6c685ff1af1000e00188070e521af4446867b0e72128a00acdbf1b9a34b40c18748802316444234007890e0e3c1c4838b0966070c34486870cfa1a141b1869b088e282c5c9856106c20ec41b38637000e2e4c22387190caa191c1658fc50022144c73b81ed006e04ec197815704a6379c1998a2d02da024404e864b0e9e3d5446e8969134a21fc4bf40119e8e14545cd8615134e0b8482b82530122186c10d87c6800f0e241c584051e7900060208e8d00223a3c19f84131c3e000401e8387000e1b942b583c90b52429400a4017886217ea00ace8d00223a3c19f8413000200ec003c0111d1e3a3470f8001007a0cac1cb833f0826005400b8e0101ea01840408007012a093c80d8e951c723a2c0458e5d0086011c1e4875b0be206ec73c4047800e021418d8011108100f600b8e0101ea0044747833f0826001c3a687510ad63cfc1e48095049e406c74a8e391d16021418d8840802b387c74680111d1e005c7008d65007a011c00a832a808f0e8c6b2403b8dca15ac42083c8802b1d443aa8f3f0d82018c06540019c3e000474883e71d1a001c00a8ddd0076359409983b7092614ac226403b80223a3c025803a802b387c0008e9107ce00447478e8d0826005c7008cb919761d7c0b98e39030600547428f731aca00f406c80471d26012e1da8836808f0e8403681170d6d00563af8051048a0ce2000c3e7002e380407a80111d1e3a3419f80610102001c1f48ddd00a22a0c64e832f02c638e40c1801501b603746b28e85026609047498e791cba00040dd878e802b060c00b8e0101ea3a340088e8f008e1b947f38fbb0b62050c2658e9503260c9c2188014808f060c00b80cb1c01005674b82631cf100460088073002a3772008c01100e63772008c011002e04e2008c0110083001c42e4011802e01547468e93002e3804748801102ca38e470f804707b63a5428c8040808f005c70080070a2e01fc020c40d03160132008c0171c02004407a8e1e80233a440238e9300de01740088d650e5208a4020839b1d090106003827e8023001c42e8e91008e3a4c037805d002e3804020807b07ce004408686db0dc201a4352804b1d2a1464250404b868a005c70084bd200e134c71c84c70d9206140848e8a80233a44037834500f60f9c025846d06e617f43038e971d0a2eac2de801080f73a44746840d008e3a4c037805d01ae005c7008041000e025c36686a1087e146403f405d87320174746406f808e3a4c74880171c0201040038e8f07d201bc6b2807b072e408203dc0171c0201047488e931d1e0fa40378d65000e21d442e8e8c80df0e9c03740479d22035c00b8e01008204cc6b280151d1e0fa4113806f0d8e0e747f384831d2a005c0238e0080e7021c00383f9134e01ec039853302963c0203dc3f9000e269c00b817d000e01441fc834506f2021c4d38c9d00f602342998492811b17945de821108aa158203dc00707f23274028834506f2269c26981a901fd01ce03984ab187d01ce746805107f2001c64e834507720ed42538d651d220de466280f901e6023200ac073072e0ebc1dc83b51d1a35947488b8f081a0052039c0171c0201cc02e84831d2a387c0c580cb1e7e1af45c781331ac901ce0398e91083e0fcc298407380e601ec6b2407381ae01cc746840d002e3804020806d002b1adc7db837f002a023670f871d1e7e001c04a807f85523a5203dc133000e0aa42494073886a3a341cc839d02663a4a02ec397000e01cc810805c80e7109c00382ae80bb359402e8397002e380401e8e3900e60f9c1f983f91d22377406b8e1f02ca03a404b407386f60d14299856d16560dcc1b8869100ae35b202ec397000e120c74983a71d223c4c1f984df1bda113202ac34500960edc36e404d81ea1412023c3f51c3d00ee03d8e92802f00ec74880171d1a02647498f731aca0e8401d8e911ee6359403f875f1bba01545c786b70d7a3f3433d804708da046c07d80ec808f02647498c73008d00ee00b8e8d01323a4c03f8007073200ec3b486bb00e63a3c0268ddd171e088a026c3f9009900ee00b8e8d00ba00ec04c8e930732103421a80470a2e04946b280db087e0f9c1dd8bcc807702647498399081a0d1474780730ed2088c023851701b600ec094843e80e7026474983990119017674680991d260e64206807f008e145c0038073068a0d6474789a71bba035c02e407388da3a3404c8e9307321034023851709421de43838fb70ed20cac74784930a1210a43ae8cd107ce377406b843e802f088c04d807f008e005c74883ad047a1f5c0398369048d01ce1d68421000e113a00bc0731bba011c00b83e91d1e021c21380070c0e3a1406781a520ad005e04c8e93074e2e3c36086a101a6011c28b843f08163a3c04383c5002e3a12039c0991d2601fc3af8e910172359406d83a700761da435d900b00e6) (ReplayFast.packedGroup 6 0x2c00a800508b61e0c7f480f1068607dc25d803719ee1a44004805105860cb412a404f8956116c1af85e70f3a0dac0028331002a197422d847b09223e0c1a18cf7009e048c126404f88b6192402783c6801700540058c9306c612ac15a400b895618bc005801508b6172c70b812300bf05e47dc402b860a039c03b401f8952222400a865d08b6192400f87ed00fe0b2c160867d1ed207da00fc6870fd900561468005002a189405e81b500f1005600a828d051e007c0628cff0b3d005625580051d421a44224400f801e0a341478015023200ac1b7805f09da310c523824680bf2cfc007828b005618dc1b7836b0fb6178400285330b5617a402b836500a2044c12a806709b61384229826b1dba1aca019c5bf066a1702015c00f051e0a3400ac5e1000a0054198801f838200da00ac00f0c6e007c8148014803f003c146828f0ce60bc40f3400f8ce6324c2a185510bc21974002845b0c921c8c255808100020d940f3833105f9000625a865d0002119c401804f001e00cc00f802b00621b0c06883ad00be1a2c324868d0162035c5148407197e1a34345800f006628a420381970056028605080ce81af000402f86490162188432e84670ff6200c3d48c7480bf119c027800f0cba200c0cb80d70fb6017a06bc04f000203640588c2d08ce1fec0078d0f0b4e177c5008007000a416a000c0d70001036625a80d881af013c019801f005600c432380d681b3119c3fd803104020b1c2a940d78aba16da02fcc3107e1013e019802b006212ec027805f1e9e11c406b80db025e036206dc467051e00c465780da81af007c015803101ae002c506405f80be049c2a9405f805600c400f825f0401013e018802b006612ec0e9805f05960b1c09780d9000202c400380050bce013c82c8576809f179c02740d98066007c11c831880bf074c02f80d881b701143e140d9851e00cc00f8031005612ec32e86c30f860e3c11c405f851e00ac0198467003e12d43fb812d0c8e0c14022805e81af191c0b0822a81ab19a47ac86ef050e0a7c4ce81d51425034e756851f124503461c586c308ca1242065c205042d01961b8837700a20192061cbdb069a0a52056c45b092206bc24740ab815602b400281c4804b1b4c012409d813a3fa205fc26f097102e631f861c8047008c68540af8b3626f204ec031005615d4238409b85e6090a04cc5451eaa3c8a04bc35f017d02560ea8102811f1a1c611408d8baa337430f408b8d0a094a00bd029002d02062a4816a80ff0b2c0ae407b8cea110203ac5e104c901ce2e98140804b176c012406f8b9a0fb2036c549099d01a611982351fb5019e52286870b65018e1de873880c30a7c0e9841480bb190c4db81d51c5901563218066809b176451e404b83b60a1c30b4017802e0532024c4f303e5011e09e8506808b191c777404393fa25944a981db131101060b489f11092290a01ec4d71f2500ee13084bc802f150c0dc81dd03be0a4c1ec8036802b00b400e8087037207a2008c64303d5001e0038edd00260b3c2fa827d0b2e09d466e85970026168c4c485d50cd21bbc2e74007800e158c4b0400784fa09640f18325195613dc76e8669155226b42cd8b6e8003000c2a289fb1726001c00084451d99001e2a280030b223032000c00d0262005c25a853d0006005c2a28007082e30340008b93076217cc00a4007802e0d842f280450cfe01d425a85451726000c3238d23076e0ec41ab855b000e19641c681fd027e118c1f18011054e00f2008c31b0925001e00b83b1076e2e4c1b086910d0a01d425a85450006303401d81cd040a0afc620831b190a18a42f580111db210ec003403d84b2399c75d8de91d7a0fa4274403b8c62080a00bc08f082e01241d8855f002e031c67785f9000a20041a38207008e232200bc55f0aba0d5c1b0803b011e105c0018211002e16fc25a83b7076201ac2df808f181a17ac098839f007a06d40204017811e0ec420b801715d220e200bc017188100f613e806b059e303412c80010ad23ae201dc6470006023c20b836106c615742af803b00860ee41d88049007a31043618627009617042f982cf008d012e21486f70702142434f8697000a2832021c3b1077200cc606806b0ce6310436185c1097a0e0431684290dee37b40f8814f0d3e0634458403b8c8e15742af836306c2023c20b8003007500f60158031054500ee1d8802b011e01d4620803b0256043c45880430079011e00a8000808700142e084290dee144c13c81ee80770ec41dc86c30c5a189c620846700ea0edc019802b0092023c08284bd0b82283402380430075011e0d88c2f0a1a0ba426c404380d617cc2f580418022001c21d8ea70ad23bb201ec5f30002005401dc06b181900562b383fc8023155c4f340078b22271a001c4b30e3204c400186550966111c24983610776108c29d8450800712cc32a800302be000c1c7838b03861a2434386850caa0d8c34d84b30022005400382f7091e1c34796845708ce158401d836107620d9c13e8a2d007a40c4162403d8d562ecc3208c9f1736199c36a8475020e02bc43c81bd02da0594357401583861a141c580110006070c34486850d36195422384b3091e1c34233803b1e920064778400780060e3c0e186890d0a1a6c32a84b3002a001c50083b1091e3cb4233856100762ecc13e820e8077)) (q (ReplayFast.packedGroup 6 0x26a099c079045904be03c8610825b01e4121412980f2127a053c079014d049603c8310823b01e443e411b80f2276a08bc079063d044e03c846e821f01e412e410d80f225f2084c0791f89041603c834a820301e409f40ff80f21d2a07ec0790d2d03ee03c863a8087196c1f7804280af0a2c02b40f99e8215cc2138c1c81ef060403f40f589de01fa00bc2db002d03ce20b80f18bba071a077c35d06de0f42076c58f002103a621c801081cf172406540e38b420d8c00840af8b420042050cc53000d01e680c8623079a1914323824680ef12fc03b401181d20044165865101d100460748ca316a629fc03c8ad1050a190c44083170022055403d8a25014217442e485d3172a2e745bf8d6d06da074c26886b08143190c0aa86650e82345c4de4079973216444de401194fe00445a986910d2619fc0578b950d0a264c51280e700f21a44349867f015e2e543428993144a09c42f18b7f0bba2e743218155041208fc7b58b0f124e3d5405085370103054403f40798d221a4c33f80af172a1a144c98a2504e2178c5bf85dd173a190c2e3815515a226f40ea80ef05760a2c49380790a7e186403f8f070602196c07b814680f31a4c62d83b2802300442f280e2802326f403c80ed0b8e0554040859b172a177456680111445020603c80e90d261a4455587030bba0dc43ee80e880f326f42cd89bd00f20b442d486930d221a1433f8b95132603ba03cc9bd01e6164458580f10102179403c40f18bc601e2040ca2101da2b2c53d8fed0e4a0aac2d480e911122dec04080f1124103ce23080e881e312bc00c40ef973a29fc58782bd144903b616480e9937a168c5cf40e783aa26f2071c0af1729037e2e98661172500ce0198549044103761488f4881b70db402b40d9821611ca06bc8f31cc62432032cf9b00c9007600e802f03ea065431b862d04ba0334062831281a340a41e940cf85d616bc1578f48812b175404a40cb9eb2186445c401b86ba12ec2a3801b0ac1030e32385ac817f212c4388a1a80eb174c21d807481771e0409e84d4816310ec0fc86d6814309c47da8798812f0c0c31c847e8107080c0e684028103075405f407f87062fcc03f8b8709ba000c5f3407f8b4a277a03dc5d5147101e62cd8b9480ef195c4594075820609ec3d582150c1101ce320866880db2a1447980931409017e33986270c5e2d04035857b0bd6106a02bc0170d7100ce2f0830c8017001439187db201e002c1b4835d0066044481485e5042213aa019c00b06ba12943ed800f0012116c03588c10066015c2498125091e014438686591dce10bc15c85eb159e2e7c6c68ee1074e3b9202bc1370067002c0028009094a0da400788c11f92013c1ae85e5201e1f6c391845b0c92143c29185ed006633dc24485410c562f6c1a38036806701ac2c98ead000a015c1718acf173e00cc33186c517862fcc60783c100e500ce6828d01073233ea005c00b05b2179c252800f00be0ca41f98033079e2eec249403380be021c005835905b2403c3ed8009000a116c324867300da19642a482cd0066030a036c00b00be0fcc0078329010e129416c85e70fb600141bd83090a4e064412884c900e9017e005805f00da143c041850d014101b6252800f08b6123c32c811c80bf0024027800b0bce00142798649080e148c09b404f8cee1a3a005c00b08f6003c027872309261f240928127083a0c2202bcc850625013e1a18fac801712ac007845b009e124c028834307260dd402b811300163032028c493095a123a027c1930fb630c47a38723036d00ce0e5855100e900c6260824c802b00140c4800f132607ca007c7230062003c27984ed002a16bc79e4015894e003c27680150bc20d541af8f2d006500c61b184a71112116c071400f802a17841aa836506be291c088806d001e0a04019400f802a17841aa8723001e0d7c0028649041a170401983d708ba19642fc4015894e116c3fd872306be00541b18365000a13ac34285b313e9005600a835506ca0014066800f06c6116c1b286490f2e19541af8723094e025c40f81d306c601ac05d86590caa30341b1854f1811007e1a682e4802b129c0048015190a0c5400a801f0062003408884a706aa0d94007800909760d3418388c3040a0742018c3650e460d7c0028031148d007e22d83cd002a129c22d8b9706aa0d8c007864908b6013c1a7401586c6116c1c780150332013c4014015802a0ec41c7836308b60d941aa800f0c92335c00f81cb009f19544fa401f86ca1c8c1af8277092a00dc819869d0666037a00ac3b1071e00240898015003e00b40bd826704060c4c2d983230dea203200fc00906be1c8c1c58015062a0e3c2fd8365000a007c24a80318d2213aa00fc38f06be0d940028355069a1c8c08983b11e02003c324803109d60b94342815b0b6620f42f5821713f50056089838b071e17ec1d8845b0012066440186550bd6032c4fd400f894e0d7c00480050cfe1a04750872309d619cc33a8fc9007219dc03d8315077e0ec4642400b981216245cf40098012002c00a8005167e305c216800f00fa0e4400f867f0cea048c68589b51f32183c0cc83dd0add007e32e845b0c92072c66c8c2d08dd003e59f84ab0012002c00a800f0cba116c324835f079a0e241a7862f0246017c2c140098016007c22d80e3009e305c59f842d0956) (ReplayFast.packedGroup 6 0xe200dc6551545003e004801b0082003a00dc4a9111209f2007c4a9001e04ac38c400f8012078c32a800108b60cf40808090801b16cc00780090caa078c254888904fa116c08c835f099a041c000867d0d0e1a241aa800d003604ac3fd801d02120a240488029017203340e780e700860bdc1f2401b89521c62006c4a90e3219f400780090caa078c254888904fa116c1af84cd000204ac3fd8109012202e42c68c9f0e9e039a004c6550952222400483410a821a1433e868900ce006c2b0834719e100261b18655095202b2000c077001212ac00081b5182e2cfc216872318a60394163836906c60dbc1ae8587001a134c23e802b007303140e0400d8b3a0002004c00106de00340888008801b12ac0068001056a1c8c3ed85cb046203ba004c65d08b612ac0068001056a023459f8c17085a002439183690166016c33980f9024607b401c80b7156a408202dc4ab001a000415a845b0cba03ec1418199020e0da400482f1028a3d640c2400d86c6000600686870fda003400486810cba116c09f800d09f6071c34a805b00da0a2c60b800105c24002000c4ab001a13ec000809c80db13ec26c8c1680b7003427c800909f621e400684f90012016c27d81a500da054403e88ea80db00240cd806c80fb076c05e81c680db003427c800900b613ec0d281c70cde1a5403681fd02ad01b676e806d0f7a19bc10181671ba60b1c0ae826d030501b602d813d1b86040c036400d80ee01fc1348111167e0d0c08c800d023e06540d280a1037500ae015807c81430694294819f0a7200241af805b036d01fe00480a080c7018c2ee807e813f057c085816080ff026403f809f03aa05e203fc09f0baa06a403f866f013e0bb404c81710c863e8c33480d1051609c43808a4e80c706a403140bd8cde07f2052c2fb0b8210ac05a409f806602ba03fc0810cee072403f8087017a031406387cf03d60494221407f813e19dc09281c9014a1bcc03f40a585da333a04fc67705da072407e80330032027c0f081eb03d210c4185409f8d3e06741f5409b839607740f440638066001a01ec1f31f1d00ce0d5811702de05ac06981a50c7e00f401981c9013e1a7c04d8189038a018c0f4409f806607240d64033822e05ac337803301c605bc1e080d3034a19bc0b7863f0e7100ce01e80d3034a045c0b785d7042e0bb42f082e505c60a0c17b8033029602640b881d31f86152a01ec117042e034c0a48081014a15242f0803d0442170404f80b50c1a1592052c0810276045c06981a501c61c8c0b780a50365045e08e81170d3e1c8c0a180e2822f178433b80a909fa0474441869f022e061a10bc9f501a70d4c06980e3035219b404c86430cd21c040b88d1702f106b610b81ad043307440eb8442841b08340cf42178392020417681eb00fe021c1a881bf003d07ae04081c903d5032e06586131b1d01be037816e842b03b40cf420f831e05c40c58146841b16440bc42098baa02ba101c20302c9081e7e38e6302ca059c7c5815e8407024c0b342018132042c09040e981d205fa0f6c42903d9013e3398f01009d07f631f855883b306940ec8098814b11640524011874200420fdc3a9002107e61d2801083ef10f400841f5875600420f9c499002107c62d2801083df131c28a41ed898e0f8203fc4e300fd07ae272807e83d3139c03f41e787aa01fa0f0c3d700fd07761ec807e83af144403f41d18a2601fa0e6c50900fd072e234807e839313c403f41c789da01fa0e2c46300fd03e633a807e805b119c1e6401d805a0072038c5dd00e100ce10e803281b703e424b4035a052036a017c02f006900f610e803c8383330c28a41879032061a053c633014d04be814836c80fb04bc03e41bd8c8601b462b41bb8b3200420a0c9d5132205044bd41b98e9e075a0dbc19b0a3906be21b80108297209404c4035806a0a82009c013029506960098c088287004c0a140d78026035a036c01300d9035600980d4833f004c606419b80260c920ccc01305bd065e0098452832b004c28d41918026066a0c7c013043d0566009815880b7004c02d418d802617aa0c5c013159d06260098592830b004c417418380262c020c0c01315a905fe0098a8482fb004c5d6417b802624f20bcc01313f505de0098a3282e3004c5bc416f80262f0a0b6c013168d05ae0098bfe82cf004c58c41658026284a0b0c0131649057e009890c82bb004c4ce4157802628120aac01312c1054600988f281e7004c75640e38026303a069c01301a503460098af0815f004c525409980262ab2046c677051603ea00bc2f30532074c04540138b4602bc009899116ee15140e9801706c6275424d83fa80d7218c03f40178026005c0da89e8802f2ddc079808d00d62ddc00b851f06a6327c4bd89c905ba267a00bc8e9011a2ddc03580990c06005c2c6409980d618f44bd89910132038c61489d51392042c06882ff133d03ce057806b01e608ba046cb770cbe0b3c4c8897b04fa18f404c8963017e02320a7c5e120b5053666c857080cb0e3c032414b964a398c546406980d209cc7ed4069846e05bc37e86d11eaa1d1414f80690639050e3368bdf0c82147c4a785c9155a19a43778c5310fe2bc20a0c8e90b2a1164485807e81cf26a42c289aa80f319b4073401d80f2007209fc0790ef900c603c8030827301e42da409b80f2))) (q (q (ReplayFast.packedGroup 6 0x8c4fc85c903e607dc0ba4023805223a4017897b004600cc1a9851f133e037c4e4403392f627c42e8803303a607f2019c029025a007c4f4825b139210ec28080890115008e4bd89630baa00cc01189f08067003c00389af12f6190c00f89e90006150c05881f71392181436b402f800e1954408866f0b1a073c17680811a6a026c06e81bf021d00a6017802911d100be00386870386003c4bd810b0d2a1a4400f89e9135e07cc01589c901ea19bc68180690eee258c3778060805707cc0d784771eba1482014c01f13d213f40e489c90052174c01e4029800e1a1c0e14027896e001a011c04103f9007e00384c3000206ac0a04015801e26bc2aa81e312c605a405f827d19560132009c00113a90046003800303e1003e6518006801b001c10281010c6a38ca005c5af0019002600384b300b1001e0008099004e001c00f809f0025001e321800f004619a4377801518a60024003801f00160a740e98010804700a405781b30cda038c309801f001605e42f0859b034a008c03840298452009c00f8643001e00a404f818f01a900a61148006804f0b4400f800b0025007e013803302da05e401380150362190c007810303b2147c0d9816b02de01d42f4820d0562007a009c00f0536004a013c007015e05e404a816c804735b40e98e10802b06cc00a8099001e080414d4015801e008c0b881b30c82005405780290312051c17b802702da0bb46284027802a009a014c00f03660054057806302da026404a8178802b056400a8171031e01cc380831c804f05e405780e3057a0262011c0230066001a011c0990046190c10780ae804705c40c5816d0132008c16e803f0301008e17c82dd02dd00760f3806b070a0862007c5d1034a003c013801d0a2e0d845f6401d8ba605bc2e881a50b92038c2a185c7004617440d285c901c60824097816d036617440d285c901c6082404c851f08b2048405d80d8801f003c10485d30a3e05ba007c099001e00ac17785c901c619cc2e881a50b8e0074097864f00522f4200ec00f036a0072015c5c901c617440d285d50055003e2e480e30ba206942ea800f005706440bb809911d6150c0038165008e03da007c099001e009a014c17b004a2cda013c5d302dd003e0d981210ba206942e480e3001e171c0b680258a86011c011c1e70b81007e33881f3117500762e9817c80371ebc6b683708023083400885b90349005600781a50023166c0bc400f8132000401981210366214c00785c901c5003e0978057001e00040d9400f806619dc23680110242003c141862d0c6e030c04c82cf03c900462e485d301c604bc0b7400f806a062401980990242042c0154007800e018c0d58018800f0044057800f01320004003819902f2002c02e401198a6003e0578099001e000409080d102e206cc1388e20801f004404c8643002a175430f8f55001e1ffc068401582aa0044007809900ba02ba008c20d0cda038c33781b5038a19e400780990cee19642a480fb015e0a4400081b302f207542cd80cb034a12745f6400f8002002e10081b280130a1406840018012000400782468003000413481c709561f6c007800908b603b40cf865910c20e4c006848e8003002c004811106ba000441d82108003116c004800f0016014c2af80010b8a004422f801e8023002c2af845b0012003c2e2906100be007a005c36900220024391847d020e003c005844b032e12ac08c870d01920d742168014801700441418009003a041c252800b0e1a06440e6866f1eb20262008c009003a1c8c083800f00521294005835d004a21e40c8801b026e108c3268401039a03ac05a8c1d01c6008c0bf81570022054200dc009003a00a43918107001e006c08880e9034600240058191094a003c22d802309260144246802702b63d241034023801200040e6866f0055006e0048029003a1294012845b001e0d7473787230016064443c82b5037a049c00d85dd01b6124c01181cd016a1702014c009003a000439184ab08fa0d740888119020e1a7c01480f303120264015c3ef01a100a622d800f004a39bc31382b5000240a42ee80db006e03f424982f50b820294014803b03a2020c17340258002116c430804f056d007e0228214803b049c00f4015803a0d340c7801510f206440de80d50cce035c0bf802502ad007e255801f0e1a0324216845b001e0d743168e6f036a0684099835d00562e4c2694023801210c40eb84290cde307433380e30da601ba00fc00f001206d40cb844b0012116c67a80451726006e0c686ce80230f040498df91a6200446fa40158bca0014275400f894e116c3fd800906c627d2004c00900cd00360c981ee8013003400484a911120004007801b0d3213cc024895502360054286830f0045006e22d84a90036218425488890012003c00d814d0222046422d81150caa0e44247801f020a039200fc45b0caa12a424788890012003c00d814d07220e4c08c8005022a0034000801f061e342c086814f005e00ac78085e70652094a017c0c120ae02ac125402b83de071c0e0401b88b6003432a84a9003600bc737401b801a002432a84a90b861a1c456400f8012003c05c81e30222046422d800d0caa12a4444800100361c642e1812b0d0a1a1c297848f092222b4216834319921dd4082830f0b1a327c0dc8d5b03ea39c200ec085010e) (ReplayFast.packedGroup 4 0x10bc2358001000a005433e86890d0a0094124857f05c604e40a98379042200b41b94021800a0054344800d0d0a0942006c001000e04c4013848b004e005c1c780050066001400a867d05ae03fc342801f03fe0034010854d207e0de41f985c0804f005c0028015002619f40138e49084a1084006857c804f001c09884330052009c0fc81f51af9009e6bf81fb1d85005e00b8007804e001a017c6890d0a3ddc01740338afa1e8c2f7903e801f166c601400b801e002a017c00f20b500ae00780ce8053003c05f40078e32001a012c00f068d008e00785ae803f13140034019801e318a00bc2cb000d00562e1800680271a6400340058ca6001a001c01312f6001400189f10ba2214a001c007002a25ec002810b003e27a400185e503e600ac03c89c913f204bc012899e802b001c007865512f60014085816308da190c4d78963002a02fc13e807b13e219ac0e78c650a86030a002c00f000e23a4014897b0c8626bc01780170d1200141768963028e1fb464f4017800e23a400f897b004627e4019800313e2005c4b180190096267a00bc007004627e400f89e912f600a4474802f0b9200cc00189f10c86187c7aa8035139210ec418850105360a5c04480171f0900d60078007135e25ec02a8a01132100ce00f89e9005223a4017897b0c86)) (q (ReplayFast.packedGroup 3 0x742fb800b003500761058ef9064d006e00280150026005c006802f0012000401180190d121a14012867d0bee029c2bd802b0a9a038412a8c2d022500260028015002600040118019002e0034344867d0d0a00242fb800b004e18d4018400b800a0082004c017000a00540098001001a1a2434280250d0e19f42a48027003e33146b681df01e204e404b80090a92008c00d8e49003a04a4005870c804f005c002801500320034344867d005e15fc09c8065000e049c002808f0029008666285410425000600c8005002a003400b802f000e049c0068005002a1a243428025004205cc05182490152069c00b857b0afe) (ReplayFast.packedGroup 1 0xc00280070002003a003c5910005001600880028003001c09a8005002a1a24009800d002e000400c80230012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28876 : (runProg 6 (evenMask 217) (s28876,get4 s28876 0) p28876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h63 h64 h75 h76 h80 h84 h85 h87 h90 h98 h107 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s28876 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4152 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5197 u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1966,Z5855,Z1966,Z1966⟩,⟨(R u56 Z2888 56),(R Z7097 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4512 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5367 u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2217 107),(R (R Z6196 u28 28) u75 75),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3198 126),(R Z7575 u85 85),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4960,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1565,Z5519,Z1565,Z1565⟩,⟨Z2403,Z6581,Z2403,Z2403⟩,Z3456⟩,⟨⟨Z705,(R Z5090 u84 84),Z705,Z705⟩,⟨Z1788,Z5668,Z1788,Z1788⟩,⟨(R Z2664 u116 116),(R Z6839 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4252 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,Z5253,Z1044,Z1044⟩,⟨(R u71 Z2010 71),Z5980,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),(R (R (R Z7228 u28 28) u75 75) u85 85),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z289,Z4624,Z289,Z289⟩,⟨Z1341,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1341,Z1341⟩,⟨(R (R Z2264 u12 12) u43 43),Z6276,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3318,Z7617,Z3318,Z3318⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4997,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u80 Z1635 80),Z5545,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6688,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3564⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5115 u84 84),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1827,Z5711,Z1827,Z1827⟩,⟨(R u56 (R u52 Z2683 52) 56),(R Z6884 u75 75),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4332,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z5301,Z1114,Z1114⟩,⟨Z2058,(R Z6036 u75 75),Z2058,Z2058⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7328,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4696,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1391 u75 75),Z5431,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u76 Z2286 76),Z6428,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3359,Z7719,Z3359,Z3359⟩⟩,⟨⟨Z620,Z5043,Z620,Z620⟩,⟨(R u1 Z1674 1),(R (R Z5580 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),(R Z6755 u75 75),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3615⟩,⟨⟨(R u1 Z827 1),(R Z5141 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1879,(R (R Z5749 u63 63) u127 127),Z1879,Z1879⟩,⟨(R Z2769 u85 85),(R Z6913 u75 75),(R Z2769 u85 85),(R Z2769 u85 85)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4408,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5330 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z6108,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7501 u85 85),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4914 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1496,Z5484,Z1496,Z1496⟩,⟨Z2342,Z6500,Z2342,Z2342⟩,⟨Z3420,Z7790,Z3420,Z3420⟩⟩,⟨⟨Z651,(R Z5071 u84 84),Z651,Z651⟩,⟨(R u98 Z1750 98),Z5626,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R Z2608 u116 116),(R Z6806 u85 85),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3675⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5172 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1921,Z5819,Z1921,Z1921⟩,⟨(R u126 Z2807 126),Z6967,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4172 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z973,Z5216,Z973,Z973⟩,⟨Z1977,(R (R Z5862 u63 63) u127 127),Z1977,Z1977⟩,⟨(R (R u56 Z2902 56) u64 64),Z7141,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z247,Z4536,Z247,Z247⟩,⟨(R u57 Z1248 57),(R Z5375 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2232 107),(R Z6216 u75 75),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3203 126),Z7581,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z457,Z4972,Z457,Z457⟩,⟨(R Z1579 u63 63),Z5526,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u107 Z2428 107),Z6592,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3503⟩,⟨⟨(R u7 Z722 7),(R Z5096 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1793 107),Z5689,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u52 Z2669 52),Z6849,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4288 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,Z5261,Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z5996,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z7261 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z293,(R (R Z4646 u63 63) u127 127),Z293,Z293⟩,⟨Z1359,(R Z5413 u90 90),Z1359,Z1359⟩,⟨(R u107 Z2271 107),(R Z6356 u85 85),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3323,Z7627,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5006,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1641,Z5559,Z1641,Z1641⟩,⟨Z2488,Z6718,Z2488,Z2488⟩,Z3570⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5121 u84 84),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u52 Z1837 52),(R (R Z5731 u63 63) u127 127),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2719,(R Z6889 u85 85),Z2719,Z2719⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4364,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1121,(R (R Z5309 u63 63) u127 127),Z1121,Z1121⟩,⟨Z2074,(R Z6056 u85 85),Z2074,Z2074⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7334 u85 85),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4708 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1427,Z5447,Z1427,Z1427⟩,⟨Z2308,Z6448,Z2308,Z2308⟩,⟨Z3376,(R Z7736 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z628,(R (R Z5050 u63 63) u127 127),Z628,Z628⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5587,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u121 Z2544 121),Z6766,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3620⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,(R (R Z5767 u63 63) u127 127),Z1894,Z1894⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6921,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3874⟩⟩,⟨⟨⟨Z160,Z4422,Z160,Z160⟩,⟨(R u7 Z1149 7),(R Z5340 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R Z6131 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3121 u116 116),Z7513,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1530 126),(R (R Z5493 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2347,Z6524,Z2347,Z2347⟩,⟨Z3427,Z7822,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z5075 u84 84) u90 90),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u98 Z1755 98),Z5636,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u52 Z2623 52),Z6811,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3691⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1928,Z5828,Z1928,Z1928⟩,⟨Z2825,(R Z6982 u28 28),Z2825,Z2825⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u52 Z980 52),Z5231,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1987 7),Z5902,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2942 57),(R (R Z7176 u75 75) u85 85),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z265,Z4562,Z265,Z265⟩,⟨(R u121 Z1279 121),(R Z5390 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 (R Z2239 u75 75) 107),Z6244,(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨(R u126 Z3207 126),(R Z7592 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4979,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5534,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u107 Z2438 107),Z6644,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3521⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u107 Z1805 107),Z5694,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 (R u52 Z2673 52) 56),Z6864,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1083,Z5273,Z1083,Z1083⟩,⟨(R u71 Z2023 71),Z6008,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2959 121),(R Z7287 u75 75),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z297,Z4666,Z297,Z297⟩,⟨(R Z1365 u28 28),Z5419,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6368,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3333,(R (R Z7648 u28 28) u85 85),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z5016,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u80 Z1646 80),Z5564,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2498 80),Z6725,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3589⟩,⟨⟨(R u80 Z800 80),(R Z5128 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u98 Z1848 98),Z5738,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2732,Z6894,Z2732,Z2732⟩,Z3833⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4372,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1126 u85 85),(R Z5317 u90 90),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R Z2080 u120 120),Z6068,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3033 57),Z7366,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,(R (R Z4730 u63 63) u127 127),Z334,Z334⟩,⟨Z1447,(R (R Z5453 u63 63) u127 127),Z1447,Z1447⟩,⟨(R Z2318 u46 46),(R Z6468 u85 85),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3384,(R Z7751 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z635,(R (R Z5057 u84 84) u90 90),Z635,Z635⟩,⟨(R u65 Z1703 65),Z5596,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),Z6775,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3647⟩,⟨⟨(R Z859 u85 85),(R Z5152 u84 84),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1902,(R (R Z5773 u63 63) u127 127),Z1902,Z1902⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6948,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3878⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4464,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u56 Z1197 56),(R Z5350 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2157 u34 34) u46 46),Z6151,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7535,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4947 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1542 126),(R (R Z5508 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2384 126),(R Z6544 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3443,Z7837,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5080 u84 84) u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u98 Z1759 98),(R (R Z5642 u63 63) u127 127),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2655,(R Z6818 u85 85),Z2655,Z2655⟩,Z3710⟩,⟨⟨Z932,(R (R (R Z5182 u63 63) u84 84) u127 127),Z932,Z932⟩,⟨(R (R Z1950 u34 34) u46 46),(R (R Z5834 u63 63) u127 127),(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6997 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4232,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u52 Z989 52),Z5245,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u7 Z1995 7),(R Z5964 u75 75),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),(R (R Z7203 u75 75) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z270,Z4582,Z270,Z270⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5396 u63 63) u90 90) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2253,(R Z6256 u28 28),Z2253,Z2253⟩,⟨(R u126 Z3302 126),Z7602,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4989,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5540,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2459,Z6664,Z2459,Z2459⟩,Z3531⟩,⟨⟨(R u71 Z751 71),(R Z5108 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1823,(R (R Z5701 u63 63) u127 127),Z1823,Z1823⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6870,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,Z3763⟩⟩,⟨⟨⟨Z35,Z4319,Z35,Z35⟩,⟨Z1095,Z5288,Z1095,Z1095⟩,⟨(R u56 Z2042 56),Z6028,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2963 121),(R Z7322 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4680,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1378,Z5425,Z1378,Z1378⟩,⟨Z2280,(R Z6410 u28 28),Z2280,Z2280⟩,⟨Z3352,(R Z7690 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R (R Z5035 u63 63) u127 127),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨(R u80 Z1652 80),Z5572,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u57 Z2509 57),Z6743,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3610⟩,⟨⟨Z811,(R Z5134 u84 84),Z811,Z811⟩,⟨(R u98 Z1859 98),Z5743,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2743,Z6898,Z2743,Z2743⟩,Z3859⟩⟩,⟨⟨⟨Z88,Z4390,Z88,Z88⟩,⟨(R u7 Z1135 7),(R Z5323 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z6083,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7489 u85 85),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4906 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1472 u30 30),Z5466,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2325,(R Z6484 u85 85),Z2325,Z2325⟩,⟨Z3390,(R Z7762 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z646,(R Z5063 u84 84),Z646,Z646⟩,⟨(R u98 Z1743 98),Z5610,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R Z2585 u34 34),(R Z6796 u28 28),(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3663⟩,⟨⟨Z879,(R Z5166 u84 84),Z879,Z879⟩,⟨Z1914,Z5779,Z1914,Z1914⟩,⟨(R u62 Z2790 62),(R Z6959 u85 85),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨Z194,Z4496,Z194,Z194⟩,⟨Z1222,(R Z5356 u90 90),Z1222,Z1222⟩,⟨(R u98 Z2171 98),(R Z6172 u75 75),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u62 Z3181 62),(R (R Z7568 u28 28) u85 85),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4954,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1554,Z5513,Z1554,Z1554⟩,⟨(R u126 Z2391 126),(R Z6568 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3451⟩,⟨⟨(R u80 Z689 80),(R (R Z5086 u84 84) u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u98 Z1763 98),(R (R Z5652 u63 63) u127 127),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R Z2660 u116 116),Z6830,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3725⟩,⟨⟨Z942,(R (R (R Z5189 u63 63) u84 84) u127 127),Z942,Z942⟩,⟨(R u98 Z1957 98),Z5845,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z7023,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4160 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),(R Z5204 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u98 Z1968 98),(R (R Z5856 u63 63) u127 127),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u56 (R u52 Z2891 52) 56),(R Z7109 u85 85),(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4516,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,(R Z5369 u90 90),Z1235,Z1235⟩,⟨(R u107 Z2220 107),(R Z6200 u75 75),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3199 126),(R Z7577 u85 85),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4964,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1574,(R (R Z5520 u63 63) u127 127),Z1574,Z1574⟩,⟨(R Z2423 u43 43),Z6584,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3458⟩,⟨⟨(R u7 Z716 7),(R Z5091 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1789 u43 43),(R (R Z5671 u63 63) u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2665,(R Z6841 u28 28),Z2665,Z2665⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4256 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,Z5254,Z1046,Z1046⟩,⟨(R u71 Z2012 71),(R Z5984 u85 85),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2952 121),(R (R Z7234 u75 75) u85 85),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z290,Z4628,Z290,Z290⟩,⟨Z1352,(R Z5406 u90 90),Z1352,Z1352⟩,⟨(R (R Z2267 u12 12) u43 43),Z6284,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3319,Z7619,Z3319,Z3319⟩⟩,⟨⟨(R Z519 u43 43),Z4998,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1637,Z5546,Z1637,Z1637⟩,⟨Z2482,Z6700,Z2482,Z2482⟩,Z3566⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5116 u84 84),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u52 Z1828 52),Z5713,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u56 (R u52 Z2684 52) 56),Z6885,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4340,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1116,(R (R Z5302 u63 63) u127 127),Z1116,Z1116⟩,⟨Z2061,Z6040,Z2061,Z2061⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7329,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4702,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1392 u75 75),(R (R Z5442 u63 63) u127 127),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u76 Z2287 76),Z6432,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3372,Z7723,Z3372,Z3372⟩⟩,⟨⟨Z621,Z5045,Z621,Z621⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5582,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u121 Z2538 121),(R Z6757 u75 75),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3616⟩,⟨⟨(R u1 Z828 1),(R Z5142 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1885,(R (R Z5752 u63 63) u127 127),Z1885,Z1885⟩,⟨(R Z2770 u85 85),Z6918,(R Z2770 u85 85),(R Z2770 u85 85)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4416,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5333 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6124 u85 85),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3118 u116 116),(R Z7503 u85 85),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4915 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1497 u85 85),Z5486,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2344,Z6508,Z2344,Z2344⟩,⟨Z3422,Z7791,Z3422,Z3422⟩⟩,⟨⟨Z652,(R (R (R Z5072 u63 63) u84 84) u127 127),Z652,Z652⟩,⟨(R u98 Z1752 98),Z5628,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2613,Z6807,Z2613,Z2613⟩,Z3677⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5173 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1922,Z5821,Z1922,Z1922⟩,⟨(R u126 Z2815 126),(R (R Z6972 u28 28) u85 85),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4176 u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u52 Z974 52),(R (R Z5221 u63 63) u127 127),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u7 Z1981 7),(R (R Z5865 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2938 57),Z7153,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z259,Z4540,Z259,Z259⟩,⟨(R u121 Z1274 121),(R Z5377 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2236 107),(R Z6224 u75 75),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3204 126),(R Z7588 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z459,Z4973,Z459,Z459⟩,⟨Z1580,Z5527,Z1580,Z1580⟩,⟨Z2429,Z6600,Z2429,Z2429⟩,Z3505⟩,⟨⟨(R u7 Z723 7),(R Z5097 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1796 107),Z5691,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u52 Z2670 52),Z6850,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4292 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,Z5262,Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z6001,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),(R Z7262 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z294,(R (R Z4648 u63 63) u127 127),Z294,Z294⟩,⟨Z1360,(R (R (R Z5414 u63 63) u90 90) u127 127),Z1360,Z1360⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6359,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3326,(R Z7634 u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z586 76),Z5010,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u80 Z1642 80),Z5560,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2489 80),Z6720,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3572⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5122 u84 84),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u52 Z1838 52),Z5734,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2723,Z6890,Z2723,Z2723⟩,Z3827⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4367 u63 63) u127 127),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1123 u85 85),(R (R Z5312 u63 63) u127 127),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R Z2077 u120 120),Z6059,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3018,(R Z7339 u85 85),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),Z4716,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u76 Z1430 76),Z5449,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2310,(R Z6452 u85 85),Z2310,Z2310⟩,⟨Z3378,(R Z7737 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z629,Z5052,Z629,Z629⟩,⟨(R u65 Z1698 65),Z5588,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R Z6767 u85 85),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3642⟩,⟨⟨(R u65 Z847 65),(R Z5149 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,Z5769,Z1895,Z1895⟩,⟨(R u62 Z2777 62),(R Z6922 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3875⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4430,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1182,(R Z5344 u90 90),Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R Z6132 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3124,Z7515,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z367 71),Z4935,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1535 126),(R (R Z5498 u63 63) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2377 126),Z6532,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,Z7823,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z5076 u84 84) u90 90),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u98 Z1756 98),(R (R Z5637 u63 63) u127 127),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2630,Z6812,Z2630,Z2630⟩,Z3696⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5178 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1934,Z5830,Z1934,Z1934⟩,⟨(R u56 Z2826 56),Z6983,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4192 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,Z5233,Z982,Z982⟩,⟨(R u7 Z1990 7),Z5930,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2943 57),(R Z7179 u75 75),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z267,Z4564,Z267,Z267⟩,⟨(R u121 Z1280 121),(R Z5392 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 (R Z2240 u75 75) 107),(R Z6245 u85 85),(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨(R u126 Z3208 126),(R Z7593 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z473,Z4983,Z473,Z473⟩,⟨(R (R Z1604 u87 87) u127 127),Z5535,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u107 Z2440 107),Z6652,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3522⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5102 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u107 Z1808 107),Z5696,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u52 Z2674 52),Z6865,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,Z5275,Z1088,Z1088⟩,⟨Z2024,Z6012,Z2024,Z2024⟩,⟨(R u121 Z2960 121),(R Z7308 u85 85),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z298,(R (R Z4669 u63 63) u127 127),Z298,Z298⟩,⟨Z1368,Z5421,Z1368,Z1368⟩,⟨(R u107 Z2276 107),Z6384,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3335,(R Z7672 u85 85),Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5019,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u80 Z1649 80),(R (R Z5565 u63 63) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2500 80),Z6727,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3591⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5131 u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1849,Z5739,Z1849,Z1849⟩,⟨Z2735,Z6895,Z2735,Z2735⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4380,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1127 u85 85),(R Z5319 u90 90),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R Z2081 u120 120),Z6076,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3046 121),Z7367,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4732 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1461,Z5457,Z1461,Z1461⟩,⟨(R Z2319 u46 46),(R Z6472 u85 85),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3385,(R Z7753 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z638,(R Z5058 u84 84),Z638,Z638⟩,⟨(R u65 Z1704 65),(R (R Z5597 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2556,Z6793,Z2556,Z2556⟩,Z3649⟩,⟨⟨Z864,(R Z5153 u84 84),Z864,Z864⟩,⟨Z1903,Z5774,Z1903,Z1903⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6949 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3879⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4468 u63 63) u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1199,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1199,Z1199⟩,⟨(R Z2159 u46 46),Z6152,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7553,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z387,(R Z4950 u90 90),Z387,Z387⟩,⟨(R u126 Z1546 126),Z5509,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2386 126),(R Z6548 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,Z7839,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5081 u84 84) u90 90),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u98 Z1760 98),Z5645,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2656,(R Z6820 u85 85),Z2656,Z2656⟩,Z3712⟩,⟨⟨Z935,(R Z5183 u84 84),Z935,Z935⟩,⟨(R u98 Z1951 98),(R (R Z5837 u63 63) u127 127),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z7005,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4236,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R (R Z5246 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1996 7),Z5968,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2948 57),(R Z7204 u75 75),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z271,(R (R Z4585 u63 63) u127 127),Z271,Z271⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5397 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2254,Z6260,Z2254,Z2254⟩,⟨(R u126 Z3303 126),Z7612,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4990 u63 63) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5541 u63 63) u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6672,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3534⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5111 u84 84),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u52 Z1824 52),Z5703,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6874,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4324,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1098 u30 30),(R (R Z5291 u63 63) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 Z2044 56),Z6029,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2964 121),Z7323,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4688,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1388 u75 75),Z5426,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u76 Z2281 76),(R Z6412 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3353,(R Z7691 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z599,Z5037,Z599,Z599⟩,⟨Z1654,Z5575,Z1654,Z1654⟩,⟨(R u57 Z2512 57),Z6744,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3611⟩,⟨⟨(R u1 Z817 1),(R Z5136 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1869 u116 116),Z5745,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2748,Z6900,Z2748,Z2748⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4392,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6084,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3059 121),Z7490,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4907 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1476,Z5471,Z1476,Z1476⟩,⟨Z2332,(R Z6492 u85 85),Z2332,Z2332⟩,⟨Z3412,(R Z7763 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z647,(R Z5066 u84 84),Z647,Z647⟩,⟨(R u98 Z1744 98),Z5615,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u98 Z2592 98),Z6797,(R u98 Z2592 98),(R u98 Z2592 98)⟩,Z3665⟩,⟨⟨Z882,(R Z5168 u84 84),Z882,Z882⟩,⟨Z1918,(R (R Z5782 u63 63) u127 127),Z1918,Z1918⟩,⟨(R u62 Z2792 62),Z6960,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4500,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5358 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u98 Z2177 98),(R Z6184 u75 75),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7569 u85 85),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4955,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1555,Z5515,Z1555,Z1555⟩,⟨(R u126 Z2393 126),Z6573,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3452⟩,⟨⟨(R u80 Z692 80),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u98 Z1764 98),Z5658,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R Z2661 u116 116),Z6832,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3727⟩,⟨⟨Z943,(R (R (R Z5192 u63 63) u84 84) u127 127),Z943,Z943⟩,⟨(R u98 Z1961 98),Z5848,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R (R Z2877 u87 87) u127 127),Z7031,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,(R Z4132 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4164 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5206 u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u98 Z1969 98),Z5858,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u56 Z2894 56),(R Z7114 u85 85),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4524,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5371 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2223 107),(R Z6208 u75 75),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 Z3201 126),(R Z7578 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4965 u63 63) u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1577 u63 63),Z5522,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6585,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3498⟩,⟨⟨(R u7 Z719 7),(R Z5092 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1790 u43 43),Z5680,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 (R u52 Z2667 52) 56),(R Z6843 u28 28),(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4272 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1047,(R (R Z5257 u63 63) u127 127),Z1047,Z1047⟩,⟨(R u71 Z2013 71),Z5988,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),(R Z7244 u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z291,Z4636,Z291,Z291⟩,⟨Z1353,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1353,Z1353⟩,⟨(R u107 Z2269 107),Z6292,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3321,Z7622,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z5000,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u80 Z1638 80),Z5549,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2485,Z6708,Z2485,Z2485⟩,Z3568⟩,⟨⟨(R u80 Z794 80),(R Z5117 u84 84),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u52 Z1835 52),Z5715,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u56 (R u52 Z2685 52) 56),Z6887,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4348,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1118,(R (R Z5306 u63 63) u127 127),Z1118,Z1118⟩,⟨Z2067,Z6048,Z2067,Z2067⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7332 u85 85),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4704,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1393 u75 75),Z5443,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u76 Z2288 76),Z6436,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3373,Z7727,Z3373,Z3373⟩⟩,⟨⟨Z623,(R (R Z5046 u63 63) u127 127),Z623,Z623⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5583 u63 63) u127 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u121 Z2541 121),(R Z6760 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3618⟩,⟨⟨(R u1 Z830 1),(R Z5144 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1888,Z5762,Z1888,Z1888⟩,⟨(R Z2771 u85 85),Z6919,(R Z2771 u85 85),(R Z2771 u85 85)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4418 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5334 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6127,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3119 u116 116),(R Z7508 u85 85),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4916 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1498 u85 85),(R (R Z5487 u63 63) u127 127),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2345,Z6512,Z2345,Z2345⟩,⟨Z3424,Z7793,Z3424,Z3424⟩⟩,⟨⟨Z657,(R (R Z5073 u84 84) u90 90),Z657,Z657⟩,⟨(R u98 Z1753 98),Z5630,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u52 Z2619 52),(R Z6808 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3689⟩,⟨⟨(R Z913 u84 84),(R Z5174 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1923,(R (R Z5822 u63 63) u127 127),Z1923,Z1923⟩,⟨(R u126 Z2816 126),(R Z6973 u85 85),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4184 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z976,Z5224,Z976,Z976⟩,⟨(R u7 Z1984 7),(R (R Z5868 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),Z7155,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z261,Z4558,Z261,Z261⟩,⟨(R u121 Z1276 121),(R Z5380 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 (R Z2237 u75 75) 107),(R Z6232 u75 75),(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨(R u126 Z3205 126),(R Z7590 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4977,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1582,Z5530,Z1582,Z1582⟩,⟨(R u107 Z2432 107),Z6632,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3517⟩,⟨⟨(R u7 Z725 7),(R Z5098 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1797,(R (R Z5692 u63 63) u127 127),Z1797,Z1797⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6855,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4300 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,Z5264,Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z6002,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),(R Z7274 u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z295,Z4656,Z295,Z295⟩,⟨(R Z1363 u28 28),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2273 107),Z6360,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3328,(R Z7639 u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5011 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1643,Z5561,Z1643,Z1643⟩,⟨(R u80 Z2490 80),Z6722,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3574⟩,⟨⟨(R u80 Z798 80),(R Z5125 u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u98 Z1845 98),Z5736,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2726,(R Z6891 u28 28),Z2726,Z2726⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4368 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1124 u85 85),(R Z5315 u90 90),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z2078,Z6060,Z2078,Z2078⟩,⟨(R u57 Z3020 57),Z7349,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4718 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u76 Z1439 76),Z5450,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2313,(R (R Z6456 u28 28) u85 85),Z2313,Z2313⟩,⟨Z3380,(R Z7749 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z631,(R (R Z5053 u63 63) u127 127),Z631,Z631⟩,⟨(R u65 Z1700 65),Z5591,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z6770,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3644⟩,⟨⟨(R u65 Z851 65),(R Z5150 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z5770,Z1897,Z1897⟩,⟨(R u62 Z2780 62),Z6923,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3876⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4440,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1193,(R Z5345 u90 90),Z1193,Z1193⟩,⟨Z2136,Z6136,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7516,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4937 u90 90),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u126 Z1536 126),(R (R Z5502 u63 63) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2380 126),(R Z6535 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,Z7826,Z3430,Z3430⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5077 u84 84) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u98 Z1757 98),Z5639,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2632,Z6813,Z2632,Z2632⟩,Z3707⟩,⟨⟨Z924,(R Z5179 u84 84),Z924,Z924⟩,⟨(R (R Z1945 u34 34) u46 46),(R (R Z5831 u63 63) u127 127),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R u56 Z2828 56),Z6988,(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4212,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u52 Z983 52),(R (R Z5234 u63 63) u127 127),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u7 Z1992 7),Z5956,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2944 57),(R Z7184 u75 75),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z268,Z4568,Z268,Z268⟩,⟨(R Z1282 u90 90),(R Z5393 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6248 u85 85),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u126 Z3209 126),(R Z7594 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4984,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1605 u87 87) u127 127),Z5536,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R Z2451 u127 127),Z6656,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3524⟩,⟨⟨(R u71 Z745 71),(R Z5105 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1814,(R (R Z5697 u63 63) u127 127),Z1814,Z1814⟩,⟨(R u52 Z2675 52),Z6866,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4313,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1089,(R (R Z5276 u63 63) u127 127),Z1089,Z1089⟩,⟨Z2030,Z6016,Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z7309,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4670 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1369,Z5423,Z1369,Z1369⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6404 u85 85),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3341,(R Z7674 u85 85),Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R Z5020 u63 63) u127 127),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1650,Z5566,Z1650,Z1650⟩,⟨Z2501,(R Z6738 u28 28),Z2501,Z2501⟩,Z3596⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5132 u84 84),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u98 Z1855 98),Z5741,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2740,Z6896,Z2740,Z2740⟩,Z3837⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4382,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1128,(R Z5320 u90 90),Z1128,Z1128⟩,⟨(R Z2082 u120 120),Z6080,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7384,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4904 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1469 u30 30),Z5462,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2320 u46 46),(R Z6476 u85 85),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3386,(R Z7755 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z641,(R Z5059 u84 84),Z641,Z641⟩,⟨(R u98 Z1740 98),Z5602,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2560,(R Z6794 u85 85),Z2560,Z2560⟩,Z3651⟩,⟨⟨Z875,(R (R (R Z5156 u63 63) u84 84) u127 127),Z875,Z875⟩,⟨Z1905,Z5775,Z1905,Z1905⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6950,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3881⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4472,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u56 Z1200 56),(R Z5353 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2161 u34 34) u46 46),Z6160,(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7561,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1547 u90 90),Z5510,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 Z2388 126),(R Z6552 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3446⟩,⟨⟨(R u80 Z681 80),(R (R Z5082 u84 84) u90 90),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u98 Z1761 98),(R (R Z5646 u63 63) u127 127),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2658,(R Z6822 u85 85),Z2658,Z2658⟩,Z3713⟩,⟨⟨Z938,(R Z5185 u84 84),Z938,Z938⟩,⟨Z1954,Z5839,Z1954,Z1954⟩,⟨(R (R Z2874 u87 87) u120 120),Z7016,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩,(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4240,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,Z5248,Z1038,Z1038⟩,⟨(R u7 Z1997 7),Z5976,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),(R Z7211 u75 75),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z272,(R (R Z4586 u63 63) u127 127),Z272,Z272⟩,⟨(R Z1312 u28 28),(R Z5398 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2256,Z6268,Z2256,Z2256⟩,⟨(R u126 Z3306 126),Z7613,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4992,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5543,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6675,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3545⟩,⟨⟨(R u80 Z787 80),(R Z5113 u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1825,(R (R Z5704 u63 63) u127 127),Z1825,Z1825⟩,⟨(R u52 Z2680 52),Z6877,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4328,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1100 u30 30),Z5294,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u56 Z2047 56),Z6031,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7325,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4690 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1389,Z5427,Z1389,Z1389⟩,⟨(R u76 Z2283 76),Z6416,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3355,(R Z7692 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z609,Z5040,Z609,Z609⟩,⟨Z1659,(R (R Z5576 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z6745,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R (R Z5746 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2766,(R (R Z6905 u75 75) u85 85),Z2766,Z2766⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4400,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5327 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),Z6092,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7491 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4908 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1485,(R (R Z5472 u63 63) u127 127),Z1485,Z1485⟩,⟨Z2334,(R Z6495 u28 28),Z2334,Z2334⟩,⟨Z3413,Z7778,Z3413,Z3413⟩⟩,⟨⟨Z649,(R Z5067 u84 84),Z649,Z649⟩,⟨(R u98 Z1746 98),(R (R Z5616 u63 63) u127 127),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u98 Z2596 98),Z6799,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3668⟩,⟨⟨Z897,(R Z5170 u84 84),Z897,Z897⟩,⟨Z1919,(R (R Z5785 u63 63) u127 127),Z1919,Z1919⟩,⟨(R u126 Z2803 126),(R Z6961 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4064⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4508,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5361 u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u98 Z2180 98),(R (R Z6188 u75 75) u85 85),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u126 Z3195 126),(R Z7571 u85 85),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4956,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1556,Z5516,Z1556,Z1556⟩,⟨(R u126 Z2394 126),Z6576,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3454⟩,⟨⟨(R u80 Z693 80),(R Z5088 u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1765,Z5661,Z1765,Z1765⟩,⟨(R Z2662 u116 116),Z6834,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3729⟩,⟨⟨Z958,(R Z5193 u90 90),Z958,Z958⟩,⟨(R u98 Z1962 98),(R (R Z5849 u63 63) u127 127),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u56 (R u52 Z2884 52) 56),Z7033,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩,(R Z4136 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4168 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,(R (R (R Z5207 u63 63) u90 90) u127 127),Z971,Z971⟩,⟨Z1974,(R (R Z5859 u63 63) u127 127),Z1974,Z1974⟩,⟨(R u56 (R u52 Z2897 52) 56),(R Z7133 u28 28),(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4532,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2226 107),(R Z6212 u75 75),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3202 126),Z7579,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z440,Z4966,Z440,Z440⟩,⟨(R Z1578 u63 63),Z5525,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6588,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3501⟩,⟨⟨(R u7 Z720 7),(R Z5095 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1791 u43 43),(R (R Z5686 u63 63) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u52 Z2668 52),(R Z6844 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4274 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1049,Z5258,Z1049,Z1049⟩,⟨(R u71 Z2016 71),(R Z5992 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2954 121),(R (R Z7253 u28 28) u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z292,Z4644,Z292,Z292⟩,⟨Z1358,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1358,Z1358⟩,⟨(R u107 Z2270 107),Z6352,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3322,Z7626,Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z5001 u63 63) u127 127),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u80 Z1640 80),(R (R Z5550 u63 63) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2487 80),Z6713,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3569⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5119 u84 84),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1836,(R (R Z5716 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u52 Z2686 52),Z6888,(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4356,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1119,Z5308,Z1119,Z1119⟩,⟨Z2071,Z6052,Z2071,Z2071⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7333 u28 28) u85 85),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4706 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u76 Z1426 76),Z5444,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2295,Z6440,Z2295,Z2295⟩,⟨Z3375,(R Z7734 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z625,Z5049,Z625,Z625⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5586 u63 63) u127 127),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u121 Z2542 121),Z6765,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3619⟩,⟨⟨(R u65 Z840 65),(R Z5146 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,Z5764,Z1893,Z1893⟩,⟨Z2772,(R Z6920 u85 85),Z2772,Z2772⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4420 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6128,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3120,(R Z7512 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4919 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1499 u85 85),Z5492,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2346,Z6516,Z2346,Z2346⟩,⟨Z3425,Z7819,Z3425,Z3425⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z5074 u84 84) u90 90),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u98 Z1754 98),(R (R Z5631 u63 63) u127 127),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u52 Z2620 52),Z6809,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3690⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5176 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,(R (R Z5827 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u126 Z2818 126),(R Z6978 u85 85),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u52 Z977 52),Z5227,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1986 7),(R (R Z5871 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z7167,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z263,Z4560,Z263,Z263⟩,⟨(R u121 Z1277 121),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 (R Z2238 u75 75) 107),Z6240,(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨(R u126 Z3206 126),(R Z7591 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4978 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5531 u63 63) u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u107 Z2434 107),Z6636,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3519⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5100 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u107 Z1799 107),Z5693,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6863,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4308 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,Z5266,Z1082,Z1082⟩,⟨(R u71 Z2022 71),Z6004,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2958 121),(R Z7279 u75 75),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z296,Z4660,Z296,Z296⟩,⟨(R Z1364 u28 28),Z5418,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2274 107),(R Z6364 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3331,(R (R Z7646 u28 28) u85 85),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z588 76),Z5015,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u80 Z1644 80),Z5562,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2495 80),Z6724,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3575⟩,⟨⟨(R u80 Z799 80),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u98 Z1846 98),(R (R Z5737 u63 63) u127 127),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2729,Z6892,Z2729,Z2729⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4370,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1125 u85 85),(R Z5316 u90 90),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R Z2079 u120 120),(R Z6064 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3022 57),(R Z7358 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4720 u63 63) u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5452,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2316 u46 46),(R Z6460 u85 85),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3382,(R Z7750 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z632,(R (R Z5056 u63 63) u127 127),Z632,Z632⟩,⟨(R u65 Z1701 65),Z5592,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),Z6772,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3645⟩,⟨⟨(R u65 Z853 65),(R Z5151 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,Z5772,Z1898,Z1898⟩,⟨(R u62 Z2781 62),Z6928,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3877⟩⟩,⟨⟨⟨Z164,Z4452,Z164,Z164⟩,⟨(R u56 Z1195 56),(R Z5346 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2140,Z6148,Z2140,Z2140⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7518,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4938 u90 90),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u126 Z1541 126),(R (R Z5505 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2382 126),(R Z6536 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3441,Z7827,Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z5078 u84 84) u90 90),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u98 Z1758 98),Z5641,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2652,Z6817,Z2652,Z2652⟩,Z3708⟩,⟨⟨Z926,(R Z5181 u84 84),Z926,Z926⟩,⟨(R (R Z1949 u34 34) u46 46),Z5833,(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨Z2863,(R Z6992 u28 28),Z2863,Z2863⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4214,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u52 Z986 52),Z5241,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u7 Z1993 7),Z5960,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),(R Z7185 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z269,Z4576,Z269,Z269⟩,⟨Z1296,(R Z5395 u90 90),Z1296,Z1296⟩,⟨Z2242,Z6252,Z2242,Z2242⟩,⟨(R u126 Z3210 126),(R Z7596 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4985,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1606,Z5538,Z1606,Z1606⟩,⟨Z2454,Z6660,Z2454,Z2454⟩,Z3530⟩,⟨⟨(R u71 Z746 71),(R Z5107 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,Z5700,Z1818,Z1818⟩,⟨(R u56 (R u52 Z2677 52) 56),Z6868,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4316,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1092,Z5287,Z1092,Z1092⟩,⟨Z2041,Z6020,Z2041,Z2041⟩,⟨(R u121 Z2962 121),(R Z7320 u85 85),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4672 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1372,Z5424,Z1372,Z1372⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6408,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3351,(R Z7682 u85 85),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z592 76),Z5034,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u80 Z1651 80),(R (R Z5571 u63 63) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2507,Z6741,Z2507,Z2507⟩,Z3609⟩,⟨⟨(R u80 Z808 80),(R Z5133 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u98 Z1857 98),(R (R Z5742 u63 63) u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2741,Z6897,Z2741,Z2741⟩,Z3854⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4384,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u7 Z1132 7),(R Z5321 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6081,Z2083,Z2083⟩,⟨(R u121 Z3048 121),Z7392,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4905 u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1470 u30 30),(R (R Z5463 u63 63) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2323,(R Z6480 u85 85),Z2323,Z2323⟩,⟨Z3388,(R Z7759 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z644,(R Z5060 u84 84),Z644,Z644⟩,⟨(R u98 Z1741 98),(R (R Z5607 u63 63) u127 127),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R u52 Z2573 52),Z6795,(R u52 Z2573 52),(R u52 Z2573 52)⟩,Z3661⟩,⟨⟨Z877,(R Z5165 u84 84),Z877,Z877⟩,⟨Z1911,(R (R Z5778 u63 63) u127 127),Z1911,Z1911⟩,⟨(R u62 Z2789 62),Z6955,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3966⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4492,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1203,(R Z5355 u90 90),Z1203,Z1203⟩,⟨(R (R Z2162 u34 34) u46 46),Z6168,(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7567 u85 85),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4953,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,Z5511,Z1553,Z1553⟩,⟨(R u126 Z2390 126),(R Z6560 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3447⟩,⟨⟨Z683,(R (R Z5083 u84 84) u90 90),Z683,Z683⟩,⟨(R u98 Z1762 98),(R (R Z5649 u63 63) u127 127),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2659,(R Z6829 u28 28),Z2659,Z2659⟩,Z3715⟩,⟨⟨Z940,(R (R (R Z5186 u63 63) u84 84) u127 127),Z940,Z940⟩,⟨(R u98 Z1955 98),(R (R Z5842 u63 63) u127 127),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R (R Z2875 u87 87) u120 120) u127 127),Z7018,(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z2875 u87 87) u120 120) u127 127)⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4248,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1041,Z5251,Z1041,Z1041⟩,⟨(R u71 Z2007 71),Z5977,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2950 121),(R (R Z7217 u28 28) u75 75),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z287,(R (R Z4588 u63 63) u127 127),Z287,Z287⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5401 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2259,Z6272,Z2259,Z2259⟩,⟨(R (R Z3315 u120 120) u127 127),Z7614,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4995,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1634,Z5544,Z1634,Z1634⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6680,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3563⟩,⟨⟨(R u80 Z788 80),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u52 Z1826 52),(R (R Z5707 u63 63) u127 127),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2681 52),Z6878,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4330,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1102 u30 30),(R (R Z5297 u63 63) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2052,Z6032,Z2052,Z2052⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7326,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4692 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1390 u75 75),(R (R Z5430 u63 63) u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u76 Z2284 76),Z6424,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3357,Z7714,Z3357,Z3357⟩⟩,⟨⟨Z615,(R (R Z5041 u63 63) u127 127),Z615,Z615⟩,⟨(R u1 Z1672 1),Z5577,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2524 57),(R Z6751 u75 75),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3614⟩,⟨⟨(R u1 Z825 1),(R Z5138 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1873,Z5748,Z1873,Z1873⟩,⟨(R Z2767 u85 85),(R Z6908 u75 75),(R Z2767 u85 85),(R Z2767 u85 85)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4406,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5328 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z6100,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z7500,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z361 71),(R Z4911 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1495 u85 85),Z5481,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2336,(R Z6496 u28 28),Z2336,Z2336⟩,⟨Z3415,Z7783,Z3415,Z3415⟩⟩,⟨⟨Z650,(R Z5069 u84 84),Z650,Z650⟩,⟨(R u98 Z1749 98),Z5625,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u98 Z2605 98),Z6805,(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3670⟩,⟨⟨Z909,(R (R (R Z5171 u63 63) u84 84) u127 127),Z909,Z909⟩,⟨Z1920,(R (R Z5788 u63 63) u127 127),Z1920,Z1920⟩,⟨(R u126 Z2806 126),Z6964,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4074⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4510 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z5362 u63 63) u90 90) u127 127),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2185,(R Z6192 u75 75),Z2185,Z2185⟩,⟨(R u126 Z3197 126),(R Z7572 u85 85),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4959,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1564,Z5517,Z1564,Z1564⟩,⟨Z2401,Z6580,Z2401,Z2401⟩,Z3455⟩,⟨⟨Z703,(R Z5089 u84 84),Z703,Z703⟩,⟨(R Z1787 u43 43),(R (R Z5662 u63 63) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2663 u116 116),Z6835,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3732⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5195 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u98 Z1963 98),(R (R Z5852 u63 63) u127 127),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u56 (R u52 Z2885 52) 56),Z7064,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩,(R Z4148 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28876 ok28876)
