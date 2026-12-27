import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s38862 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10201686040) (lf 8781695110963702595632) (lf 90117)) (node (lf 12148121765) (lf 8265006121918684200988) (lf 12148121765) (lf 12148121765)) (node (lf 1495254455082893324) (lf 864791188308705334) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 69826572574799) (lf 1130511268005314572) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 81000834017453136398098442) (lf 100064014286859) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452267) (lf 12214550582) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 126450683035706) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 1130522265135022122) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321931657363) (lf 116558433779736) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120623129) (lf 16107044970) (lf 8120623129) (lf 8120623129)) (node (lf 12765696389844702937114) (lf 963882476483821644) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293467) (lf 8781505937789120135176) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236565) (lf 1008889885857890328) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 9150620983040286703660) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 123153758814298) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539285) (lf 909808493555613716) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597579) (lf 1008892087766876188) (lf 8191246189211708604484) (lf 1597579)) (node (lf 1400875) (lf 9150548916650155622428) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 9150449851752004452406) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913457) (lf 1130493676758532122) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 385055) (lf 105561572507659) (lf 385055) (lf 385055)) (node (lf 106114751766673) (lf 1032250) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577667287) (lf 131949851967546) (lf 16577667287) (lf 16577667287)) (node (lf 1040507) (lf 891817187676307518) (lf 1040507) (lf 1040507))) (node (node (lf 6641530511650192507012) (lf 9150359763266782461976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094124085) (lf 9150395803058917769260) (lf 4094124085) (lf 4094124085)) (node (lf 69825364451415) (lf 1035940072937799756) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326247) (lf 666609712812425228) (lf 3326247) (lf 3326247))) (node (node (lf 120956816359564) (lf 116558702215196) (lf 120956816359564) (lf 120956816359564)) (node (lf 117111747289221) (lf 864790088797077556) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143297191) (lf 1080987064327864416) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473761) (lf 7453376403172240179226) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221568645) (lf 1138794) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 98967589650476) (lf 26941055082509) (lf 26941055082509)) (node (lf 16175079631) (lf 100062672404534) (lf 16175079631) (lf 16175079631)) (node (lf 974947) (lf 138001460477984) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 1117010364661170262) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 136353133035596) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882073) (lf 954868682575216704) (lf 66526426882073) (lf 66526426882073)) (node (lf 14093884496544902529086) (lf 1130525565549002822) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 117659959230610) (lf 819738702179123224) (lf 117659959230610) (lf 117659959230610)) (node (lf 96111964126363120197550110) (lf 1080958476085575724) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018337) (lf 116556688998484) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359035) (lf 7231817308207136849932) (lf 3359035) (lf 3359035))) (node (node (lf 53328528777241) (lf 774704904928591900) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047012421) (lf 864790092957876276) (lf 7047012421) (lf 7047012421)) (node (lf 16712081641) (lf 138000118751274) (lf 16712081641) (lf 16712081641)) (node (lf 3375473) (lf 7969849213937586257956) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10201727113) (lf 98965375107124) (lf 10201727113) (lf 10201727113)) (node (lf 3288719403) (lf 105565196386356) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 1035933474257109050) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 1130534359360454692) (lf 1728691) (lf 1728691))) (node (node (lf 1220755) (lf 136348771008632) (lf 1220755) (lf 1220755)) (node (lf 7986405415) (lf 14362329174) (lf 7986405415) (lf 7986405415)) (node (lf 136904298930389) (lf 9150593972437638709312) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293449) (lf 7305541231908302716936) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 8486421091800106762264) (lf 1269787) (lf 1269787)) (node (lf 4362592305) (lf 9150503889449974857772) (lf 4362592305) (lf 4362592305)) (node (lf 15638225093) (lf 8486511197877514797142) (lf 15638225093) (lf 15638225093)) (node (lf 3457353) (lf 8560199054298754662412) (lf 3457353) (lf 3457353))) (node (node (lf 11476967587) (lf 8264961085922410414108) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 8486466143189543338036) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742797) (lf 1130512367248523272) (lf 7315742797) (lf 7315742797)) (node (lf 3219847) (lf 8560181056392919564330) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286731) (lf 83572212580376) (lf 8781532989073698357310) (lf 286731)) (node (lf 10846928735012479320070) (lf 9150449837458353291292) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13758980237) (lf 1035927976698921014) (lf 13758980237) (lf 13758980237)) (node (lf 110621361578709332299202606) (lf 1130531059214909452) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 95118293049477) (lf 112159514787898) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715651750) (lf 131953610063926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 990909030104334484) (lf 1035951066443415610) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781943) (lf 855780694075883568) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670547) (lf 126454038577176) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120705049) (lf 16107159664) (lf 8120705049) (lf 8120705049)) (node (lf 15101304989) (lf 9150548943038434689100) (lf 15101304989) (lf 15101304989)) (node (lf 3178785) (lf 8560172030501967134728) (lf 3178785) (lf 3178785))) (node (node (lf 33537051025421) (lf 1008889886529028120) (lf 33537051025421) (lf 33537051025421)) (node (lf 13624729795) (lf 9150666019036560490540) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 131948912394330) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490135) (lf 8191327227616722354196) (lf 3490135) (lf 3490135)))) (node (node (node (lf 873787397950750852) (lf 85771236130844) (lf 8191264204709729747014) (lf 873787397950750852)) (node (lf 90068884478223274941366282) (lf 85769021243420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695947) (lf 918834386655871030) (lf 1695947) (lf 1695947)) (node (lf 1657386792662138928) (lf 1130507970409906202) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1187979) (lf 112159515033676) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 12885639232) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16577650887) (lf 918839883140268096) (lf 16577650887) (lf 16577650887)) (node (lf 1007725) (lf 1130525565012131902) (lf 1007725) (lf 1007725))) (node (node (lf 7822230220957683957892) (lf 7896017195049270280216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575917) (lf 7527091331768779194412) (lf 4362575917) (lf 4362575917)) (node (lf 105785658228184424664121374) (lf 1080976069211586636) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309867) (lf 6493920523659648335884) (lf 3309867) (lf 3309867))) (node (node (lf 6375612447) (lf 126454307012636) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 1080962874132086836) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 9150666050922397696102) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424615) (lf 891803990382395424) (lf 3424615) (lf 3424615)))) (node (node (node (lf 11074183301) (lf 16644137080) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 112161729380396) (lf 97318390292645) (lf 97318390292645)) (node (lf 16175079569) (lf 1008906380545622070) (lf 16175079569) (lf 16175079569)) (node (lf 811091) (lf 122053643190304) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 9329000538) (lf 3288473609) (lf 3288473609)) (node (lf 3557187605) (lf 123159530176596) (lf 3557187605) (lf 3557187605)) (node (lf 8120901717) (lf 963875880487796800) (lf 8120901717) (lf 8120901717)) (node (lf 3195139) (lf 1130525565817438282) (lf 3195139) (lf 3195139))) (node (node (lf 18143619751945) (lf 954846689523875864) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691372719) (lf 7822284272944942678060) (lf 106115691372719) (lf 106115691372719)) (node (lf 193520556769312) (lf 9150593983432754987092) (lf 193520556769312) (lf 193520556769312)) (node (lf 3522875) (lf 765688905285763084) (lf 3522875) (lf 3522875))) (node (node (lf 87045020344130017658339344) (lf 810733698726395932) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7047012361) (lf 8855355988668131672116) (lf 7047012361) (lf 7047012361)) (node (lf 61030211084331) (lf 138003608412254) (lf 61030211084331) (lf 61030211084331)) (node (lf 3506545) (lf 7969849215037097885734) (lf 3506545) (lf 3506545)))) (node (node (node (lf 352267) (lf 98965375369268) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 12080332852) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 105561572507706) (lf 1744981) (lf 1744981)) (node (lf 958517) (lf 1130507971215212582) (lf 958517) (lf 958517))) (node (node (lf 1269907) (lf 7895909108658213191704) (lf 1269907) (lf 1269907)) (node (lf 12819292339) (lf 16107044954) (lf 12819292339) (lf 12819292339)) (node (lf 1117015867454570708) (lf 9150620994035402981440) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260685) (lf 7010429355525432049672) (lf 3260685) (lf 3260685))) (node (node (lf 50031738740763) (lf 7896161310237346398232) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362477601) (lf 954857686116761644) (lf 4362477601) (lf 4362477601)) (node (lf 15637979301) (lf 1008923972731666518) (lf 15637979301) (lf 15637979301)) (node (lf 3260747) (lf 693635708623208468) (lf 3260747) (lf 3260747))) (node (node (lf 12013854883) (lf 864776894657544220) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 98963160776756) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315497005) (lf 1130531058946473992) (lf 7315497005) (lf 7315497005)) (node (lf 3441021) (lf 8560289142783976652842) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548899) (lf 774704907143184412) (lf 8781541996272953114686) (lf 548899)) (node (lf 100617059360931) (lf 8486457122796149047324) (lf 100617059360931) (lf 100617059360931)) (node (lf 13758931085) (lf 100064014319670) (lf 13758931085) (lf 13758931085)) (node (lf 131957436235982) (lf 1130494775867523092) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 6346382602072256233604) (lf 9329000506) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62125695672337) (lf 14227767354) (lf 62125695672337) (lf 62125695672337)) (node (lf 65427317907527) (lf 126450951569466) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147497) (lf 1130514568956166192) (lf 8121147497) (lf 8121147497))) (node (node (lf 117108525703317) (lf 10201579544) (lf 117108525703317) (lf 117108525703317)) (node (lf 33539064422427) (lf 7084360466799689891884) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008927826794610844) (lf 112157300310092) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3178789) (lf 8191246156226359771144) (lf 3178789) (lf 3178789))) (node (node (lf 10478020867438799912972) (lf 83571340296216) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 15235375299) (lf 7527091336166825705524) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 131949851967578) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473755) (lf 882790193923620890) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 1138746) (lf 8560262136579375169606) (lf 2483101701)) (node (lf 783720904639398026) (lf 1008892086894460956) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 954863182601158710) (lf 13893198023) (lf 13893198023)) (node (lf 16175194289) (lf 1130522264061280282) (lf 16175194289) (lf 16175194289))) (node (node (lf 1302667) (lf 963886877818667092) (lf 1302667) (lf 1302667)) (node (lf 1080969475564863632) (lf 131954281152576) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5973401685) (lf 9150503900445091135552) (lf 5973401685) (lf 5973401685)) (node (lf 2056413) (lf 1130512371275055172) (lf 2056413) (lf 2056413))) (node (node (lf 12282224793) (lf 9150395792063801491480) (lf 12282224793) (lf 12282224793)) (node (lf 4094009373) (lf 9150404810258172526636) (lf 4094009373) (lf 4094009373)) (node (lf 123710025162911) (lf 8486466160781729382484) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178801) (lf 7453151215494289850380) (lf 3178801) (lf 3178801))) (node (node (lf 1302683) (lf 10470015004) (lf 1302683) (lf 1302683)) (node (lf 127008023044291) (lf 7822284277342989189172) (lf 127008023044291) (lf 127008023044291)) (node (lf 1908841) (lf 131949851967594) (lf 1908841) (lf 1908841)) (node (lf 3441003) (lf 999895880608120864) (lf 3441003) (lf 3441003)))) (node (node (node (lf 73735) (lf 810742500255236140) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 123156845821996) (lf 130304007577741) (lf 130304007577741)) (node (lf 131956429406352) (lf 9150666024534118629430) (lf 131956429406352) (lf 131956429406352)) (node (lf 2023651) (lf 138004682096672) (lf 2023651) (lf 2023651))) (node (node (lf 1187981) (lf 1117015862219309152) (lf 1187981) (lf 1187981)) (node (lf 99517816152213) (lf 136353669906516) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288921) (lf 1008911876090445888) (lf 6510288921) (lf 6510288921)) (node (lf 3318163) (lf 1130531064315183192) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233353) (lf 7896071238244798824472) (lf 48930482233353) (lf 48930482233353)) (node (lf 105565935550622) (lf 8855301941074556616748) (lf 105565935550622) (lf 105565935550622)) (node (lf 123709958095064) (lf 1117009263874359380) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309887) (lf 909804095509102604) (lf 3309887) (lf 3309887))) (node (node (lf 1335331) (lf 8264952078723155656732) (lf 1335331) (lf 1335331)) (node (lf 7047159817) (lf 954862083089530932) (lf 7047159817) (lf 7047159817)) (node (lf 61030076604459) (lf 1130488177992351752) (lf 61030076604459) (lf 61030076604459)) (node (lf 3252619) (lf 8191246172719034187814) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1400971) (lf 98964502642695) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 131953475846196) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486509076) (lf 112158642372666) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147479) (lf 1130522264866586662) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 9150287705672744402968) (lf 14161240211) (lf 14161240211)) (node (lf 16577454263) (lf 15033253984) (lf 16577454263) (lf 16577454263)) (node (lf 1117015867454570648) (lf 105561572851776) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3244303) (lf 891787497707929608) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897477251082) (lf 8855392002071987912728) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581246) (lf 1008900880974168108) (lf 1581246) (lf 1581246)) (node (lf 127558517031076) (lf 117656200757334) (lf 127558517031076) (lf 127558517031076)) (node (lf 3440973) (lf 7305604288900155785236) (lf 3440973) (lf 3440973))) (node (node (lf 8338730055520019054755) (lf 85769020981276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 8486511179185817124916) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941709) (lf 76973665943564) (lf 1941709) (lf 1941709)) (node (lf 3359103) (lf 7305793455477668479024) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335429) (lf 864776894657298439) (lf 8781623061066245931070) (lf 1335429)) (node (lf 126455515504802) (lf 963856088204754972) (lf 126455515504802) (lf 126455515504802)) (node (lf 8707854107422429315212) (lf 864791190053584950) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080995317645164718) (lf 1130512368053829652) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7527046286980775231620) (lf 954868683447631936) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124835161333678096) (lf 15435874362) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14564384979) (lf 131948912394298) (lf 14564384979) (lf 14564384979)) (node (lf 16712122584) (lf 1044931878828441648) (lf 16712122584) (lf 16712122584))) (node (node (lf 99516339626117) (lf 774702704831594520) (lf 99516339626117) (lf 99516339626117)) (node (lf 94905178124558541550665770) (lf 8264952087519248678956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701915) (lf 1008918473831350348) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211559) (lf 8191327221019652587528) (lf 3211559) (lf 3211559))) (node (node (lf 86321998758028) (lf 100066027552796) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111747289283) (lf 8264961099116549947444) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 1035951068054077536) (lf 131407143526567) (lf 131407143526567)) (node (lf 3318163) (lf 999883785980084250) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 14362435670) (lf 8560289160376162697290) (lf 4630618117)) (node (lf 1417261) (lf 1116978477548781596) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 963870381855916086) (lf 16040714439) (lf 16040714439)) (node (lf 1085498367919587504) (lf 137999715434528) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1695903) (lf 116557561708628) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 13690945612) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 8265096213702441074752) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826975227967) (lf 1130531062973005892) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14429905043) (lf 7896026202248525037592) (lf 14429905043) (lf 14429905043)) (node (lf 35738356244511) (lf 963864884029112364) (lf 35738356244511) (lf 35738356244511)) (node (lf 123160269275294) (lf 1008922871206723668) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309873) (lf 8781316788803793485836) (lf 3309873) (lf 3309873))) (node (node (lf 1826975) (lf 7084324429206577840156) (lf 1826975) (lf 1826975)) (node (lf 126458200121538) (lf 8486367063997741006900) (lf 126458200121538) (lf 126458200121538)) (node (lf 8121098345) (lf 137999045009434) (lf 8121098345) (lf 8121098345)) (node (lf 3211631) (lf 891820483057057824) (lf 3211631) (lf 3211631)))) (node (node (node (lf 9739988966106397196292) (lf 1008900883859898412) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062946280693907596) (lf 136350985551916) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 954868679756480570) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 1130507971080994852) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 136347495776263) (lf 1204243) (lf 1204243)) (node (lf 12148048020) (lf 126458199326806) (lf 12148048020) (lf 12148048020)) (node (lf 119311441764505) (lf 1116998268757950528) (lf 119311441764505) (lf 119311441764505)) (node (lf 3383707) (lf 1130534363923857512) (lf 3383707) (lf 3383707))) (node (node (lf 14563877013) (lf 7822338305145354944536) (lf 14563877013) (lf 14563877013)) (node (lf 1581121) (lf 918828888023990316) (lf 1581121) (lf 1581121)) (node (lf 1859779) (lf 117654858448982) (lf 1859779) (lf 1859779)) (node (lf 3162439) (lf 8560145011103226118156) (lf 3162439) (lf 3162439))) (node (node (lf 6644097059) (lf 810733703289798684) (lf 6644097059) (lf 6644097059)) (node (lf 50033081294923) (lf 9150539922645040398388) (lf 50033081294923) (lf 50033081294923)) (node (lf 109412288167125515646877738) (lf 1130496974085505032) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3449251) (lf 7453340383171314171946) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42334217805837) (lf 100064886997046) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 105565330604086) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 1117009263874179130) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800631) (lf 1130507971483648042) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801155093) (lf 100065759117336) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421721) (lf 15435907174) (lf 3691421721) (lf 3691421721)) (node (lf 52232909840411) (lf 8265096220299510841420) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 7231979435594699227144) (lf 3227925) (lf 3227925))) (node (node (lf 86871888846986) (lf 8265105198911463276568) (lf 86871888846986) (lf 86871888846986)) (node (lf 5033730115) (lf 94566456442924) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 1035951066443415642) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391829) (lf 765693303332274196) (lf 3391829) (lf 3391829))) (node (node (lf 99517413499043) (lf 7527136358968959959068) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679437) (lf 1116991671688314932) (lf 1679437) (lf 1679437)) (node (lf 62129856929895) (lf 1130496974353940492) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473791) (lf 8191246178216592326704) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 155653) (lf 774702708119928856) (lf 7305793463174249873470) (lf 155653)) (node (lf 11611185285) (lf 8486367050803601473564) (lf 11611185285) (lf 11611185285)) (node (lf 12249124496039062568972) (lf 954863182198292534) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 69826438324327) (lf 1130512367516958732) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 95118293082253) (lf 100064887291958) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 123157516910646) (lf 12819226791) (lf 12819226791)) (node (lf 990910679573217476) (lf 7114276922) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16712130775) (lf 1130525563669954602) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516071190675) (lf 117657945423896) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362510361) (lf 16643981418) (lf 4362510361) (lf 4362510361)) (node (lf 12765696388194831515674) (lf 8265105227498765598796) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3391773) (lf 7305793433487435923464) (lf 3391773) (lf 3391773))) (node (node (lf 18143888236557) (lf 83569997987864) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 1080958476085968940) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780391) (lf 126450951569498) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359063) (lf 972858889278324756) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335443) (lf 1035913685531148316) (lf 8560181070686570725444) (lf 1335443)) (node (lf 58827831877675) (lf 963856090620674076) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 864791192469504054) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792662171752) (lf 1130494776270176282) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 647199) (lf 105562445430848) (lf 647199) (lf 647199)) (node (lf 132504104607917) (lf 112163071557696) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967038163) (lf 136347898544186) (lf 14967038163) (lf 14967038163)) (node (lf 1007723) (lf 1130512370872401982) (lf 1007723) (lf 1007723))) (node (node (lf 7822122132367603810436) (lf 774702707247513624) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094124077) (lf 810742499382820908) (lf 4094124077) (lf 4094124077)) (node (lf 69825364451407) (lf 1080976068272013388) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162411) (lf 6051198665889813790732) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 117658213859356) (lf 1302559) (lf 1302559)) (node (lf 13758931077) (lf 918833285130829876) (lf 13758931077) (lf 13758931077)) (node (lf 135805189808295) (lf 1117015861346893920) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490145) (lf 7969903251635556663322) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000375941) (lf 16107266160) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416805) (lf 100067101294636) (lf 59926672416805) (lf 59926672416805)) (node (lf 16175079629) (lf 1080963973643976758) (lf 16175079629) (lf 16175079629)) (node (lf 974931) (lf 138001863180320) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 123154631229530) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 13691240524) (lf 12282388627) (lf 12282388627)) (node (lf 6510288981) (lf 963875879414054976) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544902398014) (lf 1130531063107223622) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 117659959279768) (lf 8855256894083166552088) (lf 117659959279768) (lf 117659959279768)) (node (lf 96114251527134608856825886) (lf 1116987273641410604) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 193520556818520) (lf 8486511196778003169364) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391803) (lf 7305604284502109274124) (lf 3391803) (lf 3391803))) (node (node (lf 53328528777233) (lf 8855211860285916020764) (lf 53328528777233) (lf 53328528777233)) (node (lf 4765294601) (lf 7822338320538517733428) (lf 4765294601) (lf 4765294601)) (node (lf 136355549880550) (lf 138000521404464) (lf 136355549880550) (lf 136355549880550)) (node (lf 3408241) (lf 8191327236412815376420) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1138699) (lf 864790093830291508) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 112162266251316) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 105560230330426) (lf 14430134467) (lf 14430134467)) (node (lf 1126035161941164210) (lf 1130496976098770982) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10403094675) (lf 85772107743256) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680295) (lf 15033172058) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709622493337) (lf 1008911878103760960) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178765) (lf 8559919828922833928200) (lf 3178765) (lf 3178765))) (node (node (lf 50029859676187) (lf 918817893981454360) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362592289) (lf 918828890439909420) (lf 4362592289) (lf 4362592289)) (node (lf 15638225061) (lf 1008923971389489238) (lf 15638225061) (lf 15638225061)) (node (lf 3162443) (lf 8191327223218675843084) (lf 3162443) (lf 3162443))) (node (node (lf 12013838499) (lf 8855256896282189807644) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 9150548929844295155764) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315742765) (lf 1130514566271811592) (lf 7315742765) (lf 7315742765)) (node (lf 3375485) (lf 7969903260431649685546) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548875) (lf 1008889888743620632) (lf 7969885257028256448574) (lf 548875)) (node (lf 10847144907794593103878) (lf 864776898818342940) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 100062672142390) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361574202983892762670) (lf 1130534357749841932) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 112710479093893) (lf 9328869434) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 136351656640566) (lf 1450033) (lf 1450033)) (node (lf 990910679573102740) (lf 123152416636986) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16577650871) (lf 1130507971886301232) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136283283) (lf 10201415704) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405158271735988248) (lf 16644030584) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 14832804045) (lf 963882478899740748) (lf 14832804045) (lf 14832804045)) (node (lf 3211553) (lf 8781532959386884407304) (lf 3211553) (lf 3211553))) (node (node (lf 18143888187405) (lf 9150593950447406153752) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 1116987274044571692) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643271) (lf 136347495776346) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359067) (lf 8560262109091584475156) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 11543863340) (lf 8560199086184591867974) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 1116978477548650524) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695943) (lf 8855355989767643299894) (lf 1695943) (lf 1695943)) (node (lf 1657386792527921200) (lf 1130511268944838682) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1302673) (lf 1080976070084001868) (lf 1302673) (lf 1302673)) (node (lf 1080969475564880044) (lf 123158187999296) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9076798002144061571270) (lf 8486421113790339317824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 892989) (lf 1044939575007182910) (lf 892989) (lf 892989))) (node (node (lf 7822230220957885309060) (lf 8264952076524132401176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362575901) (lf 8264961094718503436332) (lf 4362575901) (lf 4362575901)) (node (lf 105785658228184424395685918) (lf 1117004866230616140) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326251) (lf 7010429357724455305228) (lf 3326251) (lf 3326251))) (node (node (lf 4228112411) (lf 10469851164) (lf 4228112411) (lf 4228112411)) (node (lf 6912925767) (lf 1116991671687921716) (lf 6912925767) (lf 6912925767)) (node (lf 9076843046387410583718) (lf 1080990362862747750) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457383) (lf 909820588183601184) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221666949) (lf 1032199) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 116559775957036) (lf 97318390292621) (lf 97318390292621)) (node (lf 131956429406412) (lf 1035927978309894198) (lf 131956429406412) (lf 131956429406412)) (node (lf 679987) (lf 138003608223776) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 136348770959450) (lf 3288604689) (lf 3288604689)) (node (lf 4094074901) (lf 126458065109076) (lf 4094074901) (lf 4094074901)) (node (lf 5973385241) (lf 8855401031261475225664) (lf 5973385241) (lf 5973385241)) (node (lf 3219847) (lf 1130531063375659082) (lf 3219847) (lf 3219847))) (node (node (lf 2214797333) (lf 1008889885857628184) (lf 2214797333) (lf 2214797333)) (node (lf 106115691372703) (lf 8265006130714777223212) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321437) (lf 1008922873220038740) (lf 15101321437) (lf 15101321437)) (node (lf 3162431) (lf 855760899175350284) (lf 3162431) (lf 3162431))) (node (node (lf 87046200935750735069642768) (lf 7084360458003596869660) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7047159877) (lf 9150503893848021368884) (lf 7047159877) (lf 7047159877)) (node (lf 59930564976683) (lf 138004682154094) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359091) (lf 8560145025396877279270) (lf 3359091) (lf 3359091)))) (node (node (node (lf 614411) (lf 1008905281906409524) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 123157382692916) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623812) (lf 112156226453562) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023543) (lf 1130511269750145062) (lf 2023543) (lf 2023543))) (node (node (lf 1466515) (lf 702645110793535512) (lf 1466515) (lf 1466515)) (node (lf 12282388647) (lf 16643981402) (lf 12282388647) (lf 12282388647)) (node (lf 1008925627905638552) (lf 1035933475868033088) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293453) (lf 693629111553441800) (lf 3293453) (lf 3293453))) (node (node (lf 50031738707987) (lf 954846689926742040) (lf 50031738707987) (lf 50031738707987)) (node (lf 11806208975238779502624) (lf 9150539918246993887276) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15906414757) (lf 9150621006130030886998) (lf 15906414757) (lf 15906414757)) (node (lf 3342667) (lf 6272586620770541846548) (lf 3342667) (lf 3342667))) (node (node (lf 15235080355) (lf 918820090991296540) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 1080962874132348980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974509) (lf 1130534357481406472) (lf 1974509) (lf 1974509)) (node (lf 3473789) (lf 7969849220534656024624) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 810733704162213916) (lf 7969903271426765963326) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 8855392004271011168284) (lf 127005875298467) (lf 127005875298467)) (node (lf 14832738445) (lf 7527136373262611120182) (lf 14832738445) (lf 14832738445)) (node (lf 131957436235950) (lf 1130496974890811412) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7526974222789667537028) (lf 136348770959418) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215908654132681342992) (lf 14362001466) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151174) (lf 1080990361923141690) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121032793) (lf 1130522265537675312) (lf 8121032793) (lf 8121032793))) (node (node (lf 99516071190661) (lf 7527046284777389129752) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638576115739) (lf 7527082324569524437036) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 1080976068271882316) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 8560181037701221892104) (lf 3195173) (lf 3195173))) (node (node (lf 86322065875085) (lf 1116976278928293912) (lf 86322065875085) (lf 86322065875085)) (node (lf 8338874188302428700867) (lf 7822239241346715402292) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288199) (lf 136347898544218) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490139) (lf 891797393312579610) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 12885426187) (lf 8781623065464292442182) (lf 4630585349)) (node (lf 95669055742090) (lf 1035913683316555804) (lf 95669055742090) (lf 95669055742090)) (node (lf 14966972619) (lf 8265096208204882935862) (lf 14966972619) (lf 14966972619)) (node (lf 16175177961) (lf 1130525562596212762) (lf 16175177961) (lf 16175177961))) (node (node (lf 1433739) (lf 1008922874092453972) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 136352327729216) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 918839885556187200) (lf 66526426882133) (lf 66526426882133)) (node (lf 1941725) (lf 1130514570298343492) (lf 1941725) (lf 1941725))) (node (node (lf 14429708441) (lf 810731504266543128) (lf 14429708441) (lf 14429708441)) (node (lf 1564735) (lf 819749698637578284) (lf 1564735) (lf 1564735)) (node (lf 123160269340878) (lf 963886875604074580) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211569) (lf 7969660049559096819724) (lf 3211569) (lf 3211569))) (node (node (lf 12819095707) (lf 6641602571436743295004) (lf 12819095707) (lf 12819095707)) (node (lf 127008023109831) (lf 7896071253637961613364) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 136347898544234) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457387) (lf 891817184522125344) (lf 3457387) (lf 3457387)))) (node (node (node (lf 319495) (lf 94567328596012) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 126455380754476) (lf 130303739076749) (lf 130303739076749)) (node (lf 131956429389968) (lf 1080963974583681078) (lf 131956429389968) (lf 131956429389968)) (node (lf 2023635) (lf 1130494776941264932) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 123154631475296) (lf 11879456905) (lf 11879456905)) (node (lf 12148162724) (lf 14228111444) (lf 12148162724) (lf 12148162724)) (node (lf 8120901657) (lf 1035933474257322048) (lf 8120901657) (lf 8120901657)) (node (lf 3449251) (lf 1130534362850115672) (lf 3449251) (lf 3449251))) (node (node (lf 5972959257) (lf 8855301930079440338968) (lf 5972959257) (lf 5972959257)) (node (lf 105565935485086) (lf 9150449846254446313516) (lf 105565935485086) (lf 105565935485086)) (node (lf 1859683) (lf 1080980467258097748) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 972854491231813644) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 810733701947621404) (lf 2617548835) (lf 2617548835)) (node (lf 1477237858288320580) (lf 8265096207105371308084) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 58830516477995) (lf 137997836353544) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375481) (lf 8781541983078813581350) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1663115) (lf 864791193341919286) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 136351522422836) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 116554273030202) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147447) (lf 1130525563401519142) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 702645113209454616) (lf 1220629) (lf 1220629)) (node (lf 16577388711) (lf 131956428636256) (lf 16577388711) (lf 16577388711)) (node (lf 1117015867454554264) (lf 9150666030031676768320) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260687) (lf 7231889363602151653384) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897410068490) (lf 9150539907251877609496) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953567408) (lf 1035922479141044268) (lf 12953567408) (lf 12953567408)) (node (lf 129757540286628) (lf 9150666042126304673878) (lf 129757540286628) (lf 129757540286628)) (node (lf 3457357) (lf 7453178241490100633620) (lf 3457357) (lf 3457357))) (node (node (lf 1351717) (lf 1080949679992553500) (lf 1351717) (lf 1351717)) (node (lf 113263389532298) (lf 9150593965840568942644) (lf 113263389532298) (lf 113263389532298)) (node (lf 1941677) (lf 137998104789004) (lf 1941677) (lf 1941677)) (node (lf 3383707) (lf 7969876242132420296752) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 864776899690758172) (lf 8781695118660283990078) (lf 1597573)) (node (lf 126456052375714) (lf 8265105201110486532124) (lf 126456052375714) (lf 126456052375714)) (node (lf 1695823) (lf 8265006136212335362102) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 1130525562193559572) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253969) (lf 105562445135936) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 868410) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610110881991) (lf 136347495776314) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905708339416) (lf 1130531061630828592) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 117108525670533) (lf 8264916047727113371672) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124558541550665754) (lf 8486313016404165951532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690034719) (lf 8855446073854818779212) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227943) (lf 8560262102494514708488) (lf 3227943) (lf 3227943))) (node (node (lf 120956816408724) (lf 10469457948) (lf 120956816408724) (lf 120956816408724)) (node (lf 13758931139) (lf 8855256909476329340980) (lf 13758931139) (lf 13758931139)) (node (lf 127008828350631) (lf 1117015860944126048) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375457) (lf 7010528444612839030810) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9463472261) (lf 1138778) (lf 8560289168072744091736) (lf 9463472261)) (node (lf 26941055131685) (lf 85770363551772) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 9150548930943806783542) (lf 16040845519) (lf 16040845519)) (node (lf 958563) (lf 137999849668640) (lf 958563) (lf 958563))) (node (node (lf 1695919) (lf 117657073041494) (lf 1695919) (lf 1695919)) (node (lf 12282405043) (lf 126457528238156) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348761) (lf 8486457142587358347328) (lf 53332287348761) (lf 53332287348761)) (node (lf 69826975096895) (lf 1130534361507938372) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14429905055) (lf 819738701105381400) (lf 14429905055) (lf 14429905055)) (node (lf 69823350956091) (lf 94564040261676) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926440472734) (lf 1035944469373599828) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522869) (lf 693631310576697356) (lf 3522869) (lf 3522869))) (node (node (lf 14966841503) (lf 7822194192156302082076) (lf 14966841503) (lf 14966841503)) (node (lf 126458200178887) (lf 864790091615698996) (lf 126458200178887) (lf 126458200178887)) (node (lf 16175145191) (lf 16845283360) (lf 16175145191) (lf 16175145191)) (node (lf 3285391) (lf 999907975236206624) (lf 3285391) (lf 3285391)))) (node (node (node (lf 83572548509828) (lf 94567328989228) (lf 83572548509828) (lf 83572548509828)) (node (lf 1062944631225090188) (lf 11543756844) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107619411) (lf 963875879145439290) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 1130512369127571492) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 136348770959466) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 14362165334) (lf 1499191) (lf 1499191)) (node (lf 136904298930391) (lf 105561572720704) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178761) (lf 5460866824533992112136) (lf 3178761) (lf 3178761))) (node (node (lf 14563877001) (lf 7896125281440327368728) (lf 14563877001) (lf 14563877001)) (node (lf 4362592317) (lf 8265060173910305767468) (lf 4362592317) (lf 4362592317)) (node (lf 1859747) (lf 1080981565830021206) (lf 1859747) (lf 1859747)) (node (lf 3227975) (lf 7453376395475658784780) (lf 3227975) (lf 3227975))) (node (node (lf 3422904355) (lf 819740897981153308) (lf 3422904355) (lf 3422904355)) (node (lf 58829174317131) (lf 954862085505450036) (lf 58829174317131) (lf 58829174317131)) (node (lf 109412288176132714901618730) (lf 1130500272620437512) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3473785) (lf 7969849217236121141290) (lf 3473785) (lf 3473785)))) (node (node (node (lf 80999653353768227677749252) (lf 1008906381418037302) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 112162400469046) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237829) (lf 116556688949306) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798679) (lf 1130511270018580522) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190509573) (lf 10201022488) (lf 46731190509573) (lf 46731190509573)) (node (lf 8120623157) (lf 131956831289446) (lf 8120623157) (lf 8120623157)) (node (lf 50033349713947) (lf 954875278302806092) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195163) (lf 7305766411889671651336) (lf 3195163) (lf 3195163))) (node (node (lf 85772310036618) (lf 8486466127796380549144) (lf 85772310036618) (lf 85772310036618)) (node (lf 5033746499) (lf 1008900881645305900) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 123152416637018) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424597) (lf 855765297221861396) (lf 3424597) (lf 3424597))) (node (node (lf 11611185315) (lf 7822284264148849655836) (lf 11611185315) (lf 11611185315)) (node (lf 59928551710789) (lf 98964503085108) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574827) (lf 792710508083281932) (lf 69826572574827) (lf 69826572574827)) (node (lf 3506559) (lf 8781541988576371720240) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 286725) (lf 83572212318232) (lf 7969876249829001691198) (lf 286725)) (node (lf 12148056197) (lf 864776897476165660) (lf 12148056197) (lf 12148056197)) (node (lf 1495254455082844172) (lf 100061598400566) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 69826438324303) (lf 1130514566540247052) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112710479126669) (lf 105557411708935) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 126456051843126) (lf 16040452263) (lf 16040452263)) (node (lf 990910679573217428) (lf 136347495645242) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712130743) (lf 1130531061228175402) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108257235091) (lf 10201284632) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120705077) (lf 1032298) (lf 8120705077) (lf 8120705077)) (node (lf 15101305045) (lf 8486466156383682871372) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 7453367386077380771848) (lf 3490077) (lf 3490077))) (node (node (lf 33537319477275) (lf 1080947480969560088) (lf 33537319477275) (lf 33537319477275)) (node (lf 14161584323) (lf 1116987273641803820) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 1080990361923141722) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408215) (lf 1071938082556870676) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597587) (lf 85771235967004) (lf 8781541999571487998020) (lf 1597587)) (node (lf 32438747488291) (lf 1008892084881145884) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449731143) (lf 918834385582129206) (lf 7449731143) (lf 7449731143)) (node (lf 13577312605488510992432) (lf 1130496975293464602) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 647215) (lf 112159514902604) (lf 647215) (lf 647215)) (node (lf 132503030833297) (lf 116561118134336) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134471) (lf 7822338327135587500096) (lf 14430134471) (lf 14430134471)) (node (lf 1007707) (lf 1130514569895690302) (lf 1007707) (lf 1007707))) (node (node (lf 7822230220957885309074) (lf 7527082313574408159256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094124061) (lf 819749694074175532) (lf 4094124061) (lf 4094124061)) (node (lf 69825364451359) (lf 1117004865827848268) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195179) (lf 6124985642184786214924) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 10469720092) (lf 2214846491) (lf 2214846491)) (node (lf 14295801989) (lf 1008905279020417076) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266394310) (lf 1117019159479009382) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3514795) (lf 8191327230915257237530) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 16643981319) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307651620) (lf 11543199788) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15101173905) (lf 100064014581814) (lf 15101173905) (lf 15101173905)) (node (lf 974899) (lf 138001997414432) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 126453166162010) (lf 3288473613) (lf 3288473613)) (node (lf 819754100241744018) (lf 117661971955796) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 66526963769429) (lf 8265105220901695832128) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544365527102) (lf 1130534361642156102) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 117659959279762) (lf 9150404799263056248856) (lf 117659959279762) (lf 117659959279762)) (node (lf 96114251527134608588390430) (lf 94566456180780) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1585320401457315872) (lf 1008922871877861460) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440955) (lf 7453178237092054122508) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293661) (lf 9150359765465805717532) (lf 53330676293661) (lf 53330676293661)) (node (lf 7047159879) (lf 918833286070501428) (lf 7047159879) (lf 7047159879)) (node (lf 61030211084387) (lf 138001460928574) (lf 61030211084387) (lf 61030211084387)) (node (lf 3457393) (lf 7305703377987562766374) (lf 3457393) (lf 3457393)))) (node (node (node (lf 106507) (lf 918833289358835764) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 116560312827956) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 1080969471201902650) (lf 14430134419) (lf 14430134419)) (node (lf 991349) (lf 1130500274633703462) (lf 991349) (lf 991349))) (node (node (lf 12013707411) (lf 7526974227183351070744) (lf 12013707411) (lf 12013707411)) (node (lf 65425170161703) (lf 15435874394) (lf 65425170161703) (lf 65425170161703)) (node (lf 136903762026649) (lf 1035933474525855808) (lf 136903762026649) (lf 136903762026649)) (node (lf 3195149) (lf 5682263782215928414216) (lf 3195149) (lf 3195149))) (node (node (lf 50029725442067) (lf 9150503878454858579992) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356162593) (lf 7896161321232462676012) (lf 35738356162593) (lf 35738356162593)) (node (lf 15235326117) (lf 8855446079352376918102) (lf 15235326117) (lf 15235326117)) (node (lf 3195211) (lf 8560262104693537964044) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 9150404801462079504412) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 963869284760207412) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194637) (lf 1130522262853320712) (lf 7584194637) (lf 7584194637)) (node (lf 3391869) (lf 8191327239711350259754) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286739) (lf 83572212711448) (lf 8191246185913173721150) (lf 286739)) (node (lf 10847144912193109417990) (lf 918820091930968092) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14832738501) (lf 1080963973643714614) (lf 14832738501) (lf 14832738501)) (node (lf 132507192058063) (lf 1130488178797658132) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 112711552835717) (lf 123154631229498) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695688749) (lf 12214845494) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 1117015860944044090) (lf 1761367) (lf 1761367)) (node (lf 1117028512710705334) (lf 1130511270421233712) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 86321931657349) (lf 131951596797976) (lf 86321931657349) (lf 86321931657349)) (node (lf 1405189058732671000) (lf 6715425585324827770924) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 14832803997) (lf 1008918473160212556) (lf 14832803997) (lf 14832803997)) (node (lf 3277089) (lf 7453376393276635529224) (lf 3277089) (lf 3277089))) (node (node (lf 33537319477261) (lf 1008889887871205400) (lf 33537319477261) (lf 33537319477261)) (node (lf 15235342531) (lf 819754092120686644) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643239) (lf 8456585306) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391835) (lf 765696601867157530) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 12080734260) (lf 8781560015069509140550) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 85770363420700) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1827023) (lf 9150503894947532996662) (lf 1827023) (lf 1827023)) (node (lf 16175194345) (lf 1130512368456482842) (lf 16175194345) (lf 16175194345))) (node (node (lf 1433745) (lf 1117004867103031372) (lf 1433745) (lf 1433745)) (node (lf 1080961229026328720) (lf 126456722931776) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1777753) (lf 918839884214009920) (lf 1777753) (lf 1777753)) (node (lf 1711434936395595836) (lf 1130531062570352702) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 12282175635) (lf 8486313005409049673752) (lf 12282175635) (lf 12282175635)) (node (lf 4094074925) (lf 819749697295401004) (lf 4094074925) (lf 4094074925)) (node (lf 105785658223678075989245982) (lf 963886874530332756) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391789) (lf 7231790286609372577804) (lf 3391789) (lf 3391789))) (node (node (lf 6375596059) (lf 131951865233436) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 98964502691892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 1117019159881777254) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359083) (lf 891809487940616224) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221798021) (lf 1032203) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 117659287601196) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159128408208) (lf 1080963973644107830) (lf 123159128408208) (lf 123159128408208)) (node (lf 111830139851395718072385586) (lf 127551201411104) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731940489) (lf 9329164378) (lf 9731940489) (lf 9731940489)) (node (lf 3557072917) (lf 14227947604) (lf 3557072917) (lf 3557072917)) (node (lf 66526426865689) (lf 9150548936441364922432) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227907) (lf 1130534361910591562) (lf 3227907) (lf 3227907))) (node (node (lf 1677893641) (lf 7527136356769936703512) (lf 1677893641) (lf 1677893641)) (node (lf 864796144030826654) (lf 8486367059599694495788) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321433) (lf 9150621005030519259220) (lf 15101321433) (lf 15101321433)) (node (lf 3244351) (lf 882782497342226444) (lf 3244351) (lf 3244351))) (node (node (lf 87046201075363972919820304) (lf 7822230220953321111580) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5973254153) (lf 918833288486420532) (lf 5973254153) (lf 5973254153)) (node (lf 61030076801099) (lf 1130480481410842632) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424627) (lf 8781505954281794551846) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1155211) (lf 98965375500340) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 126455917625396) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486623764) (lf 112157300195386) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523817079) (lf 1130512369261789222) (lf 8523817079) (lf 8523817079))) (node (node (lf 1728659) (lf 8486204919017992585240) (lf 1728659) (lf 1728659)) (node (lf 12819292327) (lf 1032282) (lf 12819292327) (lf 12819292327)) (node (lf 9150593986187843240088) (lf 1080969471202246720) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3162383) (lf 7305604282303086018568) (lf 3162383) (lf 3162383))) (node (node (lf 85231410240267290920763402) (lf 8265096191712208519192) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953567408) (lf 963864884297777196) (lf 12953567408) (lf 12953567408)) (node (lf 129757943185604) (lf 1035945570495938646) (lf 129757943185604) (lf 129757943185604)) (node (lf 3375437) (lf 7010456383720266088468) (lf 3375437) (lf 3375437))) (node (node (lf 12013887651) (lf 954848888547131420) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 1116991671688183860) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177933) (lf 1130484879725854732) (lf 16175177933) (lf 16175177933)) (node (lf 3506557) (lf 8191210149419573297200) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138821) (lf 819740903416971292) (lf 8191327250706466537534) (lf 1138821)) (node (lf 127005875364007) (lf 9150539909450900865052) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906480269) (lf 7822284278442500816950) (lf 15906480269) (lf 15906480269)) (node (lf 1080995317645164718) (lf 1130500273425743892) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7527046280383705464964) (lf 9329164346) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914795126800) (lf 737338) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104422856315822162) (lf 1117019159478976570) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 13872496543863466164312) (lf 1130525564072607792) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117108257235077) (lf 7822194189957278826520) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576050203) (lf 7822230229749414133804) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 112158642487372) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309861) (lf 8781541966586139164680) (lf 3309861) (lf 3309861))) (node (node (lf 121506572230797) (lf 94568469331996) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 7896026217641687826484) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 8855473106447699329120) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162463) (lf 909811792090497050) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1409392645) (lf 12886040640) (lf 8781650087062056714310) (lf 1409392645)) (node (lf 94569476931722) (lf 1035913684658733084) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714443) (lf 9150539923744552026166) (lf 16040714443) (lf 16040714443)) (node (lf 16175177905) (lf 1130531060154433562) (lf 16175177905) (lf 16175177905))) (node (node (lf 1695883) (lf 116557561544788) (lf 1695883) (lf 1695883)) (node (lf 3691421747) (lf 12885934144) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603545) (lf 7896161332227578953792) (lf 48934106603545) (lf 48934106603545)) (node (lf 16779149532) (lf 1130522266879852612) (lf 16779149532) (lf 16779149532))) (node (node (lf 14429905049) (lf 7527091320773662916632) (lf 14429905049) (lf 14429905049)) (node (lf 35738356244535) (lf 864785690750566444) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008928926440472734) (lf 9150548947436481200212) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244337) (lf 8191020978444014092300) (lf 3244337) (lf 3244337))) (node (node (lf 14966579355) (lf 6715389547731715719196) (lf 14966579355) (lf 14966579355)) (node (lf 117661570228418) (lf 864790090541957172) (lf 117661570228418) (lf 117661570228418)) (node (lf 7584161895) (lf 1117024657439916144) (lf 7584161895) (lf 7584161895)) (node (lf 3506539) (lf 972881979022753824) (lf 3506539) (lf 3506539)))) (node (node (node (lf 581639) (lf 864785695783780396) (lf 581639) (lf 581639)) (node (lf 792728653582860428) (lf 11543593004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 1116992771602710582) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 1130496975964553252) (lf 2023603) (lf 2023603))) (node (node (lf 1187977) (lf 1117019160754192486) (lf 1187977) (lf 1187977)) (node (lf 12148162708) (lf 14362034262) (lf 12148162708) (lf 12148162708)) (node (lf 123709622509781) (lf 105560230543424) (lf 123709622509781) (lf 123709622509781)) (node (lf 3482023) (lf 1130531064717836382) (lf 3482023) (lf 3482023))) (node (node (lf 5972893705) (lf 9150449835259330035736) (lf 5972893705) (lf 5972893705)) (node (lf 864796144030826654) (lf 864785694911365164) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181492323) (lf 1117009264277127252) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 7453250294686092181516) (lf 3375425) (lf 3375425))) (node (node (lf 2885984291) (lf 8855247889082935050268) (lf 2885984291) (lf 2885984291)) (node (lf 1477237858288304136) (lf 954862084163272756) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 109412288176133265261609034) (lf 1130493675550572552) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408249) (lf 8191327237512327004198) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1155085) (lf 918834388870463542) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 12080627764) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530389) (lf 1008922871206674490) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800679) (lf 1130534359494672422) (lf 8523800679) (lf 8523800679))) (node (node (lf 29139004497941) (lf 94568200896536) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974220161190) (lf 136354475212896) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909905995) (lf 1080969472141819968) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293455) (lf 8560054936911655288840) (lf 3293455) (lf 3293455))) (node (node (lf 87421711769747) (lf 954846692342661144) (lf 87421711769747) (lf 87421711769747)) (node (lf 1581232) (lf 94565114265644) (lf 1581232) (lf 1581232)) (node (lf 129757942939812) (lf 1080981566769725526) (lf 129757942939812) (lf 129757942939812)) (node (lf 3490125) (lf 7969687075554907602964) (lf 3490125) (lf 3490125))) (node (node (lf 10773132750418740527108) (lf 1116978477548388380) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112163810721930) (lf 1008905281033994292) (lf 112163810721930) (lf 112163810721930)) (node (lf 15906480301) (lf 1130493675819008012) (lf 15906480301) (lf 15906480301)) (node (lf 3408255) (lf 7453376415266868084784) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204363) (lf 918820095219302428) (lf 7453376426261984362564) (lf 1204363)) (node (lf 126456052433063) (lf 963856089278496796) (lf 126456052433063) (lf 126456052433063)) (node (lf 5302214727) (lf 8486367065097252634678) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 1130534358286712852) (lf 1974385) (lf 1974385))) (node (node (lf 385041) (lf 1008911878976176192) (lf 385041) (lf 385041)) (node (lf 132503030849709) (lf 16107044922) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967054551) (lf 8456585274) (lf 14967054551) (lf 14967054551)) (node (lf 16712007896) (lf 1130534360165761072) (lf 16712007896) (lf 16712007896))) (node (node (lf 117110136348821) (lf 8486276976612030644248) (lf 117110136348821) (lf 117110136348821)) (node (lf 94905178115550791936065562) (lf 810742498040643628) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825498701911) (lf 9150593979034708475980) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 8781695088973470040072) (lf 3260711) (lf 3260711))) (node (node (lf 120956816408716) (lf 105563585773596) (lf 120956816408716) (lf 120956816408716)) (node (lf 14295802051) (lf 9150404814656219037748) (lf 14295802051) (lf 14295802051)) (node (lf 135805726941383) (lf 123153758896224) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408225) (lf 7453340374375221149722) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000343173) (lf 15435874315) (lf 8781695132953935151192) (lf 10000343173)) (node (lf 33538393350187) (lf 1080949680932519964) (lf 33538393350187) (lf 33538393350187)) (node (lf 15101190349) (lf 963870384271835190) (lf 15101190349) (lf 15101190349)) (node (lf 958547) (lf 138000118136864) (lf 958547) (lf 958547))) (node (node (lf 927837191354318986) (lf 1008923973604081750) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12148170915) (lf 13691076684) (lf 12148170915) (lf 12148170915)) (node (lf 8120901719) (lf 8855392024062220468288) (lf 8120901719) (lf 8120901719)) (node (lf 69826438225983) (lf 1130514570432561222) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 100066162573458) (lf 8264961083723387158552) (lf 100066162573458) (lf 100066162573458)) (node (lf 69823350956087) (lf 1008900880973905964) (lf 69823350956087) (lf 69823350956087)) (node (lf 122609909481630) (lf 1080980466318393428) (lf 122609909481630) (lf 122609909481630)) (node (lf 3178809) (lf 6272586616372495335436) (lf 3178809) (lf 3178809))) (node (node (lf 53328528793629) (lf 7895981168451274506268) (lf 53328528793629) (lf 53328528793629)) (node (lf 1035945575865442498) (lf 8855301945472603127860) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16712016103) (lf 137999716098084) (lf 16712016103) (lf 16712016103)) (node (lf 3309935) (lf 999917870841004064) (lf 3309935) (lf 3309935)))) (node (node (node (lf 83572548509828) (lf 1116987274916986924) (lf 83572548509828) (lf 83572548509828)) (node (lf 1062946280693858444) (lf 100067638165556) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 105559156588602) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 1130514568150859812) (lf 1859795) (lf 1859795))) (node (node (lf 3422773267) (lf 9329164394) (lf 3422773267) (lf 3422773267)) (node (lf 4228309043) (lf 131955757547606) (lf 4228309043) (lf 4228309043)) (node (lf 123709622509721) (lf 8486511185782886891584) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227913) (lf 5682227753418909384712) (lf 3227913) (lf 3227913))) (node (node (lf 119307280490633) (lf 918817892907712536) (lf 119307280490633) (lf 119307280490633)) (node (lf 35738356260913) (lf 918828889097732140) (lf 35738356260913) (lf 35738356260913)) (node (lf 15504007363) (lf 1117010363385856086) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 8560181039900245147660) (lf 3293511) (lf 3293511))) (node (node (lf 6644129827) (lf 7084369465202851627036) (lf 6644129827) (lf 6644129827)) (node (lf 50032947060803) (lf 963869282344288308) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941613) (lf 1130507969201946632) (lf 1941613) (lf 1941613)) (node (lf 3506553) (lf 8560145027595900534826) (lf 3506553) (lf 3506553)))) (node (node (node (lf 81000833945388945089052676) (lf 100064887128118) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 116560447045686) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237781) (lf 1117010363385823290) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798647) (lf 1130512369530224682) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801187861) (lf 105563317338136) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362526745) (lf 136354877866086) (lf 4362526745) (lf 4362526745)) (node (lf 12765696389844703002698) (lf 8855392030659290234956) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244315) (lf 7969849198544423469064) (lf 3244315) (lf 3244315))) (node (node (lf 86871821664394) (lf 9150548914451132366872) (lf 86871821664394) (lf 86871821664394)) (node (lf 5570650179) (lf 9150593961442522431532) (lf 5570650179) (lf 5570650179)) (node (lf 57731273252903) (lf 1080987063388209242) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473749) (lf 882786895388737556) (lf 3473749) (lf 3473749))) (node (node (lf 12148056227) (lf 7896071240443822080028) (lf 12148056227) (lf 12148056227)) (node (lf 42336231399437) (lf 1080962875072053300) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929871) (lf 1130500272888872972) (lf 62129856929871) (lf 62129856929871)) (node (lf 100064886702087) (lf 8191327243009885143088) (lf 100064886702087) (lf 100064886702087)))))) (node (node (node (node (node (lf 286727) (lf 918817896196046872) (lf 8560172060188781084734) (lf 286727)) (node (lf 810742502000967812) (lf 8855301932278463594524) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13758980293) (lf 1008906378532044854) (lf 13758980293) (lf 13758980293)) (node (lf 110620845065368920025317422) (lf 1130525561656688652) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112711552868493) (lf 105562444922938) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 12214681654) (lf 16040583343) (lf 16040583343)) (node (lf 972894631594852500) (lf 8456454202) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577781975) (lf 1130534359763107882) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626131) (lf 123155503644696) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120606745) (lf 136355548954736) (lf 8120606745) (lf 8120606745)) (node (lf 15101305037) (lf 8855401037858544992332) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 7969876220142187741192) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 83571340165144) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 94566456573996) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798918) (lf 126452293746778) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424599) (lf 7453250299084138692628) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597603) (lf 1116978478823964700) (lf 8560262135479863541828) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 1035913683048022044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 8265060179407863906358) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792662171696) (lf 1130500273828397082) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 81605370723245044590002182) (lf 1008918476045942860) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607889) (lf 117660629778496) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967038151) (lf 7896125303430559924288) (lf 14967038151) (lf 14967038151)) (node (lf 1007675) (lf 1130522266477199422) (lf 1007675) (lf 1007675))) (node (node (lf 7822230218758660702340) (lf 7822230218754297856024) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362575925) (lf 7084369473998944649260) (lf 4362575925) (lf 4362575925)) (node (lf 105784551419033653416149022) (lf 112158642618444) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244331) (lf 6272559594774731063308) (lf 3244331) (lf 3244331))) (node (node (lf 4228128799) (lf 123155772080156) (lf 4228128799) (lf 4228128799)) (node (lf 954875284410613892) (lf 98963160514612) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266394278) (lf 126452293779558) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359079) (lf 8560262112390119358490) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221601413) (lf 16643981323) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307602444) (lf 105564659515436) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16174915729) (lf 9150593966940080570422) (lf 16174915729) (lf 16174915729)) (node (lf 1007699) (lf 138002265882656) (lf 1007699) (lf 1007699))) (node (node (lf 2214731785) (lf 7114276871) (lf 2214731785) (lf 2214731785)) (node (lf 1482805) (lf 14227816532) (lf 1482805) (lf 1482805)) (node (lf 53332287332377) (lf 8486466149786613104704) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 1130522267282505802) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 819738703521300504) (lf 1253401) (lf 1253401)) (node (lf 96114251522628260181950494) (lf 7527136367765052981292) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457315872) (lf 8855446078252865290324) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3506491) (lf 7969687071156861091852) (lf 3506491) (lf 3506491))) (node (node (lf 53330676293657) (lf 6715425576528734748700) (lf 53330676293657) (lf 53330676293657)) (node (lf 5973270537) (lf 918833287144243252) (lf 5973270537) (lf 5973270537)) (node (lf 61030211084363) (lf 138002266234954) (lf 61030211084363) (lf 61030211084363)) (node (lf 3482023) (lf 7305766428382346068006) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 954862086377865268) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 117659824472116) (lf 7449485359) (lf 7449485359)) (node (lf 963886882651390098) (lf 1116998268757737530) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 958549) (lf 855775196517744678) (lf 958549) (lf 958549))) (node (node (lf 14161191059) (lf 7822122132363240767512) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 868442) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930329) (lf 8855473088855513284672) (lf 136904298930329) (lf 136904298930329)) (node (lf 3244301) (lf 666607513789169672) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 918817895323631640) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575921) (lf 8265096202707324796972) (lf 4362575921) (lf 4362575921)) (node (lf 15906709669) (lf 9150593984532266614870) (lf 15906709669) (lf 15906709669)) (node (lf 3244363) (lf 8781695091172493295628) (lf 3244363) (lf 3244363))) (node (node (lf 11476983971) (lf 819740902544556060) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 1035926877187555380) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194605) (lf 1130525561388253192) (lf 7584194605) (lf 7584194605)) (node (lf 3416479) (lf 8560262121186212380714) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 10470121500) (lf 8560181067388035842110) (lf 548883)) (node (lf 88859811120685952352403462) (lf 9150503880653881835548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906480325) (lf 1116992771199549494) (lf 15906480325) (lf 15906480325)) (node (lf 132507192058031) (lf 137998641659924) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552966797) (lf 7114014727) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446957) (lf 12885426234) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641470535) (lf 123153758814266) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039929) (lf 1130512369932877872) (lf 2039929) (lf 2039929))) (node (node (lf 99516339658901) (lf 136349643374616) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638710399003) (lf 810742494819418156) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832738461) (lf 1035940071327088716) (lf 14832738461) (lf 14832738461)) (node (lf 3293473) (lf 7969885227341442498568) (lf 3293473) (lf 3293473))) (node (node (lf 10478020867438799962132) (lf 1035911485635477528) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14161633475) (lf 7084369478396991160372) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 1117024657037197402) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440987) (lf 855768595756744730) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 12214951990) (lf 8191327255104513048646) (lf 1409359877)) (node (lf 96218878664867) (lf 9150593952646429409308) (lf 96218878664867) (lf 96218878664867)) (node (lf 1958095) (lf 918834387998048310) (lf 1958095) (lf 1958095)) (node (lf 132507192074417) (lf 1130514567479771162) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1695889) (lf 112159515197516) (lf 1695889) (lf 1695889)) (node (lf 1080969475564880016) (lf 12885770304) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53332287348821) (lf 8855355995265201438784) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056429) (lf 1130534361105285182) (lf 2056429) (lf 2056429))) (node (node (lf 14429659283) (lf 8855247886883911794712) (lf 14429659283) (lf 14429659283)) (node (lf 4094074909) (lf 8855256905078282829868) (lf 4094074909) (lf 4094074909)) (node (lf 123710025162959) (lf 8265105231896812109908) (lf 123710025162959) (lf 123710025162959)) (node (lf 3457325) (lf 7305577262904345001996) (lf 3457325) (lf 3457325))) (node (node (lf 6375858207) (lf 136349911810076) (lf 6375858207) (lf 6375858207)) (node (lf 127007486173379) (lf 7527136372163099492404) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870067985174806694) (lf 1117024657037197418) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391851) (lf 972874282441244704) (lf 3391851) (lf 3391851)))) (node (node (node (lf 7231862348606289805445) (lf 1138814) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390243469) (lf 11543461932) (lf 97318390243469) (lf 97318390243469)) (node (lf 131955221430416) (lf 100064014712886) (lf 131955221430416) (lf 131955221430416)) (node (lf 2056439) (lf 138004279394336) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 123154631311456) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 131955623329876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8120967257) (lf 963875881829974080) (lf 8120967257) (lf 8120967257)) (node (lf 3252619) (lf 1130525566756962392) (lf 3252619) (lf 3252619))) (node (node (lf 2214797321) (lf 7822284261949826400280) (lf 2214797321) (lf 2214797321)) (node (lf 105565935550638) (lf 864785693569187884) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101305049) (lf 1035944470984310868) (lf 15101305049) (lf 15101305049)) (node (lf 3277119) (lf 891789696731185164) (lf 3277119) (lf 3277119))) (node (node (lf 87046201075363972919787536) (lf 810733700873879580) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7046995977) (lf 7896161325630509187124) (lf 7046995977) (lf 7046995977)) (node (lf 61030076801067) (lf 1130484879457419272) (lf 61030076801067) (lf 61030076801067)) (node (lf 3506547) (lf 7453376409769309945894) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1269899) (lf 1116991672963498036) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 12080463924) (lf 4228243495) (lf 4228243495)) (node (lf 12544308434414017740820) (lf 1117004865827602490) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147495) (lf 1130514568285077542) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 8855139800492854706200) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 126458870415456) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117012018962530456) (lf 1116998268758081600) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3211535) (lf 855758700152094728) (lf 3211535) (lf 3211535))) (node (node (lf 85232590831888008332066826) (lf 954846691000483864) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953567408) (lf 9150548925446248644652) (lf 12953567408) (lf 12953567408)) (node (lf 129757943185572) (lf 1117010363385987158) (lf 129757943185572) (lf 129757943185572)) (node (lf 3391821) (lf 7231817312605183361044) (lf 3391821) (lf 3391821))) (node (node (lf 15235113123) (lf 85767947239452) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 98964502954036) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177901) (lf 1130488178260787212) (lf 16175177901) (lf 16175177901)) (node (lf 3539325) (lf 8560145030894435418160) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204357) (lf 85771235573788) (lf 8560262132181328658494) (lf 1204357)) (node (lf 100067236438178) (lf 954848891365916700) (lf 100067236438178) (lf 100067236438178)) (node (lf 121509793800333) (lf 7896071254737473241142) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957436039342) (lf 1130507970007253012) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 7527046286980976582794) (lf 918839886428602432) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91882494649641645491191824) (lf 15033172026) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12618104419557713788998) (lf 126452293746746) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16712122600) (lf 1044931878425788464) (lf 16712122600) (lf 16712122600))) (node (node (lf 117110136316053) (lf 7895981166252251250712) (lf 117110136316053) (lf 117110136316053)) (node (lf 32439015923739) (lf 810742496966901804) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034767) (lf 8486511192379956658252) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162407) (lf 8560199052099731406856) (lf 3162407) (lf 3162407))) (node (node (lf 121506572181645) (lf 98966515908636) (lf 121506572181645) (lf 121506572181645)) (node (lf 5704884293) (lf 819754094268170292) (lf 5704884293) (lf 5704884293)) (node (lf 131407143526599) (lf 9150621011627589025888) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277151) (lf 972862187813208090) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483134469) (lf 14228217940) (lf 8781695123058330501190) (lf 2483134469)) (node (lf 95668988559498) (lf 1080949679992946716) (lf 95668988559498) (lf 95668988559498)) (node (lf 14966972615) (lf 954863185017077814) (lf 14966972615) (lf 14966972615)) (node (lf 16175145137) (lf 1130534358689366042) (lf 16175145137) (lf 16175145137))) (node (node (lf 1433759) (lf 1117009265149542484) (lf 1433759) (lf 1433759)) (node (lf 3959857203) (lf 117661435084876) (lf 3959857203) (lf 3959857203)) (node (lf 6510288983) (lf 954868680159297600) (lf 6510288983) (lf 6510288983)) (node (lf 69826975227999) (lf 1130525565414785092) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12282224787) (lf 7822239225953552613400) (lf 12282224787) (lf 12282224787)) (node (lf 35738356244527) (lf 954857684640153644) (lf 35738356244527) (lf 35738356244527)) (node (lf 123160269340830) (lf 963886876946251860) (lf 123160269340830) (lf 123160269340830)) (node (lf 3260721) (lf 8559955859918876213260) (lf 3260721) (lf 3260721))) (node (node (lf 1564831) (lf 774704901707366428) (lf 1564831) (lf 1564831)) (node (lf 126457663250626) (lf 8265006135112823734324) (lf 126457663250626) (lf 126457663250626)) (node (lf 8121032807) (lf 137998105485324) (lf 8121032807) (lf 8121032807)) (node (lf 3162479) (lf 999903577189629984) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1122313) (lf 94567328858156) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907620) (lf 131952938975276) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839167571) (lf 918839882200645690) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 1130500274499485732) (lf 2056419) (lf 2056419))) (node (node (lf 1450129) (lf 131950724382826) (lf 1450129) (lf 1450129)) (node (lf 99517749035156) (lf 123159664394326) (lf 99517749035156) (lf 99517749035156)) (node (lf 136903762043093) (lf 1080969471202115648) (lf 136903762043093) (lf 136903762043093)) (node (lf 3514795) (lf 1130534363252768862) (lf 3514795) (lf 3514795))) (node (node (lf 10268876937) (lf 864774699795087384) (lf 10268876937) (lf 10268876937)) (node (lf 105015575691422) (lf 7822338316140471222316) (lf 105015575691422) (lf 105015575691422)) (node (lf 1892579) (lf 1035945568885227606) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 7969849200743446724620) (lf 3547567) (lf 3547567))) (node (node (lf 2886000675) (lf 9150395794262824747036) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 8855392017465150701620) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609002) (lf 1130494775062216712) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424633) (lf 8560262118987189125158) (lf 3424633) (lf 3424633)))) (node (node (node (lf 42333143965709) (lf 954863185889493046) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702695) (lf 12214288438) (lf 11879702695) (lf 11879702695)) (node (lf 121510330785989) (lf 1035944469373550650) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800663) (lf 1130500274902138922) (lf 8523800663) (lf 8523800663))) (node (node (lf 46731190542357) (lf 98966247473176) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362526773) (lf 15033417824) (lf 4362526773) (lf 4362526773)) (node (lf 52232909905947) (lf 1116998269160849472) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326223) (lf 7305703361494888349704) (lf 3326223) (lf 3326223))) (node (node (lf 711654513434574986) (lf 963853889181499416) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1597507) (lf 1116987273641672748) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1117010363788755030) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 8781343814799604269076) (lf 3375445) (lf 3375445))) (node (node (lf 1315075282931302404) (lf 85770363158556) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 113263322349706) (lf 9150620987438333214772) (lf 113263322349706) (lf 113263322349706)) (node (lf 1957999) (lf 1130494775330652172) (lf 1957999) (lf 1957999)) (node (lf 3441023) (lf 7969885249331675054128) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335435) (lf 85771235835932) (lf 7969885260326791331908) (lf 1335435)) (node (lf 1035927981531652258) (lf 8855401011470265925660) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6375989323) (lf 864791191127326774) (lf 6375989323) (lf 6375989323)) (node (lf 62129856946225) (lf 137999044313114) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 647185) (lf 105562445267008) (lf 647185) (lf 647185)) (node (lf 132504104607919) (lf 16643981370) (lf 132504104607919) (lf 132504104607919)) (node (lf 14564384967) (lf 1117024657037197370) (lf 14564384967) (lf 14564384967)) (node (lf 2056315) (lf 1130511271360757822) (lf 2056315) (lf 2056315))) (node (node (lf 117110136283269) (lf 774702705905336344) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575931) (lf 8855247897879028072492) (lf 4362575931) (lf 4362575931)) (node (lf 69825498701903) (lf 1008918475173527628) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309863) (lf 5682263784414951669772) (lf 3309863) (lf 3309863))) (node (node (lf 990878240020267148) (lf 112160655638556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14295867589) (lf 819754096684089396) (lf 14295867589) (lf 14295867589)) (node (lf 135805726941351) (lf 9150666047623862812768) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440993) (lf 7969849208440028119066) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074084997) (lf 15436177510) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 1116978477951549468) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174932173) (lf 1008906378532306998) (lf 16174932173) (lf 16174932173)) (node (lf 1007735) (lf 138000520839200) (lf 1007735) (lf 1007735))) (node (node (lf 1187857) (lf 1035945571368353878) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 131955086458956) (lf 12148170899) (lf 12148170899)) (node (lf 5973401625) (lf 9150539929242110165056) (lf 5973401625) (lf 5973401625)) (node (lf 14093884496544902529118) (lf 1130522267014070342) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 117658348617874) (lf 8486322012608304431128) (lf 117658348617874) (lf 117658348617874)) (node (lf 69823216705591) (lf 94565114003500) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 1117009263874228308) (lf 1843297) (lf 1843297)) (node (lf 3277113) (lf 7010456379322219577356) (lf 3277113) (lf 3277113))) (node (node (lf 35736342732825) (lf 8264916049926136627228) (lf 35736342732825) (lf 35736342732825)) (node (lf 5973270597) (lf 9150449850652492824628) (lf 5973270597) (lf 5973270597)) (node (lf 136905372803303) (lf 137999850315814) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342703) (lf 1044953867785797664) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9664798852) (lf 819754097556504628) (lf 9664798852) (lf 9664798852)) (node (lf 1433647) (lf 12080070708) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 1008911876090232890) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 1130525563267301412) (lf 1859763) (lf 1859763))) (node (node (lf 5570256915) (lf 1117024658312331376) (lf 5570256915) (lf 5570256915)) (node (lf 4228309031) (lf 136353804124246) (lf 4228309031) (lf 4228309031)) (node (lf 136903762043033) (lf 1008911876761583680) (lf 136903762043033) (lf 136903762043033)) (node (lf 3260681) (lf 630578716770140168) (lf 3260681) (lf 3260681))) (node (node (lf 118757524668552) (lf 8265060162915189489688) (lf 118757524668552) (lf 118757524668552)) (node (lf 35738356260897) (lf 8855355984270085161004) (lf 35738356260897) (lf 35738356260897)) (node (lf 15504007331) (lf 117656200626262) (lf 15504007331) (lf 15504007331)) (node (lf 3408201) (lf 8191264172823892541452) (lf 3408201) (lf 3408201))) (node (node (lf 11208532131) (lf 7822239228152575868956) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 8265105214304626065460) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194667) (lf 1130511267736879112) (lf 7584194667) (lf 7584194667)) (node (lf 3187075) (lf 7453367404769078444074) (lf 3187075) (lf 3187075)))) (node (node (node (lf 81000834017446539126980612) (lf 100064014286855) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 117659958689846) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 117656200593466) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986667575) (lf 1130514568553513002) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980732527781374738436) (lf 112160387203096) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120705079) (lf 15436071014) (lf 8120705079) (lf 8120705079)) (node (lf 12765696389844703002650) (lf 954875279644983372) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277083) (lf 8560145008904202862600) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 963853891597418520) (lf 1286173) (lf 1286173)) (node (lf 6644392003) (lf 1008900882987483180) (lf 6644392003) (lf 6644392003)) (node (lf 61029808365607) (lf 1117015860944044122) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490133) (lf 891794094777696276) (lf 3490133) (lf 3490133))) (node (node (lf 99517413499013) (lf 864776896402423836) (lf 99517413499013) (lf 99517413499013)) (node (lf 1495254455082893380) (lf 1116991672091082804) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 69826572574823) (lf 1130507969470382092) (lf 69826572574823) (lf 69826572574823)) (node (lf 702645114081869848) (lf 8560262124484747264048) (lf 702645114081869848) (lf 702645114081869848)))))))
set_option maxRecDepth 524288 in
private def p38862 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x451e16d8208a23f06dc01b8351049e447c1418ed8a23f39d4728911f224944868908716a23f00dc1a8824f1d3a093474381d700a6032c1308239223d45161b48292a23f0da416d90998526424c104470b8fbe1c5a01bc3510d5e00dc03880b10e16096a01bc3510d5e00dc12d81b70e170d448a18e5104f2382c11c835306b24264385817f030605e471b470b8186444403281c90e161b2c372807b005600d40168e1d223e37aa84cc1470296053c70e8deb0092426201bc351228609e412482370032008c01b81b706a500de8918e6106a208e432d835905a6382c01b8e510186444403286b11c6e06740c1807b132e1b9416686cb1c3a1c2c09081470391450e357914184b20974038827f227944fe12e913d83c208da89dc351015602b41a982a106e944d63ef8758a263029c37d91278fc21bba1a8c1b706a1442e38481caa0ab032c89843519ca241541a8817f224e05e41ba8e3706a602b488050559ca2051c0a5814f1c3a37ac01e905500b50d468898e87224a0bb473a826903ae014c16d8e5122220d4405680bf06a60d6489a4351a2263a1c1a89139224a0bb473a826903ae014c16d8e51222201a48859137226609e474e51398d6201b4037819d104a088c40b513780a60da489ac20903921c5c3ef8708a2670d4c05e8359083644c60e4912f814e440c384510b9ca21ac406180c71c1637ac036803b22160244896c19b2257055c02e51298076017a893c17f02f238dc8808183019e382a0bcc06f02f14406880818300da382a892c34f06ae09e41ba5123836643a2890c7df0db5447e0ab9098a23b0fe41f2511380e2444a88dc40907e54466368871ea22f1fd43d7c7e70f5d445638f80a70da21bd2889c27f046544460d181a51c6e443e037910aa21b075c104510b81d205f2884c293220f029c882c73122071f7c376510182fe06040c18e1d1c1643fe0218090a1cf108c20f90a99d8a425c7664351a1520d448734b819702017a87ec0ab21f702b41ab50e78cb629645218a4f1056291417d8301148223d416a8103021e26540bd90e6a1f30a0c878c1df042d42a687885c10b620d4434f83331486296c52a8a570cf2177c85450f18c9e1a5a1a8c3510c9e43c434b50f788fe049a878c3510d3e0ccc2d885c10b7a295c52d8a5321e2295287ac28321e7077c10c47c58ff21b5631286d38daa1f121a8c6d306a22962878c5df0cea42a685486c0a1df017c876c0ab20ab02b40698ed986ea0d4a5c0c6af0cae00fc020857286a316c41a884ad06661a7c52d8b398cda1b044ded0550d291b4e35786570ade15b402686d31db2195c32783c91d8a41d417685a686a31abc32b8ed306a215bc2b68ed9009a0f44369d0711bd50d464de83510da62e123d4c01b0db3009c10346d38b6226f47698b8b0db22e242dd8b810cea155459c87f70da61ea42c383c7077e37ac75d90eb808241c259ccb8b0d3e0ccc36046d9937a2ddc5c585b106661a7c2ef86230f821b643d687f10d8a1b04290864116de175427c81b7027243a471b49bd836e43ac76984d321da04b48748e370d62196425e84c916da2ce45b28167090a04444de50ed897a245a875ced30cb2193c09a813921da3b1425590eb1d9a01cc21983f707060efc75d50eb9da643ac269891f07be13241df8913122a0e7c75d50eda1d238dc7699097094e3b3476b84f921d7134c48c50e980de05f2873c1671c6d0d463278698869f0d4405b834ea1cb0a1c30d90e381720d4a870c4cf0b72429286fc50b0905437626b869883d707a40f586628daf1b5c3ee50db8382151286cc66f0b6e1a5286bc167031d435633690b8a1a7043c86750d18cf60eac24950cf85760b52866c2c10051432e3428698a19342fc2a250c7a11a00a23aac6d90ea9431634184df0d31430e33c86c2a183150c85fc7790fce1e7285ec111033542ee22e84d90a1a044424250b98d421b0a85bc11705a940ce25b83ab20651f363e6864c8ef71f643bd45bf8b7e42d634086968e8f1e4c3d287468f171fcc3c550b3892642c63bb87838fe61e0a857c2a7053e02f2042c50f010a0672856c27d046142ae35086bf2153188c853c7f10fe61f02852c69508a7150c3eb87d90f3d112e22580af08a5428e2b686b30905428633384b108ae11aa84fc017004a0e9a84ec07103c2426e13f8230a133034c02d509780e610c41c483f6a12b0a54849c71721231f7c398474b8fbe1d2a2c9c3b70b17162c2c98662a11f02d4014508d83c60794331508b88620ed2844c43b0179421e0738466a10b1a0434d47958fbe1e52841c0e1024542062fa86b4a0ff034c02f507d84f6186283dc54b0d6941e62168451015614e283bcde309f2379a1f7c07307060fba83ac42b0a6f0e041db45338a6e02e4299507388561142838c0d500bd41be21583b6a0db035402e43ef880e10a41f7506b88560ed2834c20503fa00a2833c50f0d69419635283df0bc2418e27e86ad0f1641863f987e2a0bf0a041194245848a1cbe356872f0f8e1faa82ec5f520b7141c35a50598d4a0f7c28150578b42087a82ac7d320a71fcc3f8505188be1184014504da09a413e2f18b00a09b295c825c20114e1412635382b9066a0c7c18c421f83ce09f410f50478d4a145422d84fca08b410417f9043950612e453f5041954e12e4555503f85fe2a2234ac6650d29) (ReplayFast.packedGroup 6 0xf0c75b5269817202dc20e84211d823b5c933c5a10c3549962e88ec8a4c70f3c758526184e63a1a92fd23b0d5e187431c85a11cfa3a3c7228ea304d6032492ec3650531496e1ac82aea4b302e405b85910c35495e05b80b1221a08248c58e3ca4ab109c873515fa2be0832602cc4506763012929ce47212e3912928c6bd0689493e379924d8f761d3a71cce3d247238e2925c637055944f613c91f88e531e643944e579cae39dc038913ca48f491c71b523983c248e2924c1b9093a04fa923c3151d0d491613a8e62a48701b41258232a33b46740535241808a093491fc1e1040d48f673b83151d1548ee0389218a47301c41248234a46f01240ef8206a46b02ac1545233a3a61b9a918c315044d48be22d851509fd48b60d9922b84f20d4a914c069044d484e90980a6a44b183432b864f2449489e87480e30341489621585a4a4471abc12e825b244309d411b47438fce1d0a90fc5bd0d2d487632d864f05e91bae39487990dd5486e2ca83baa33701b4067824f233548660f3827d046d485e13b8216a42b1ab43ea87e70fc944be89781cca4271eec379521186660dc28b4c0ab22d1483e31886168daf1b5c3bf520d84ee43c2903c7f50f1b1f9c3c647d78fb21f5a902c6f5014d480e54d8b05240a0ccc19d9202a40b48148878e1ea40b4804906890b240e481489287f50fce1e345738b050d3e04d456d845b0a4213fa906d201028e052c0a7910f1c1a374401e90ed00b5482e3c487a50ff51de63f38778a40f2b9c58286b1036606ec9038e32a413043c16a520595ce2c1435892051606435428992078a3214845788adb09ba1542902cb050c9e1a7c34c84df09ce2b6c3618af0a4070dc45575201a21e38a2848c2371cf11c8e391909105251d56029910d0412462c71247418eaa1d028ffc22d0e4e1c943e887e10e361ccc8869189067a15dc8fec2990c3a1842361c6770a3a1b0a8fdcea508423aba8fcc1b306ad443e0d8910ea3ef0ae419f831aa3eb104404a47e38fc61ab28f7c287085e18b430b47f18fe61fc486a513b8516195c32791ef2222454c52d8a55227617ec2d385bb14ad47ce71285d11c5d47c683b8dd08a4b05a42928e32a3df0a1c0db835323db0a2c1ba51eb885e02f28f4c43b0a71479e74283c91cf9479601e906ca397108c20f91caa3c7038c89150ff815602c487f4e0f9c1e478c6f681811bdd478e0c581831c19383e7078e1f030e37ca8f0c229224f029c8938724a37b1f7c3914241848246f46fc51df807e41b28a4c4250842106c8e1914d1c091b3e73f90971cf91b1e0298267014e1bc4367871b0dda1b1c39881d7231244348a4857705b6452c1a78b0506b217fc14c51dd80e209fc1198237047207448a451db87e6470c1fc802d00f947660eb8585041d475e029910d041a161473e51d5814e457c8864e558fa21c6a120c241047e39528e9c7d10db947466f190971bc100be029802ea39f174473751cd884210948e5ce6f212e39b28e4c7f30e81471e06480c5223637328e2c0b906ad470e039909707e6102470151c1819603246e951bf99ca339c2ff8cf0a2d71c948b58294a37b08ec6fa402f805e01628ddce6f0b0a3af28b6d16d00fd441e8838294a3730b6c88650619c4638bc2c290971c591f2e32686ad20c21f2a8dbd1b30d8546d633290d523671ab483087f0a363380c8d28e068fd31fa435651af81a2466e02280908d9701ac8cd8053036e469474181ad0d96029c88486f106b21b3c1a7871b05b608328cdc0cb1c791b2e0db91a51d0613e40d6806b00a6443c11c86cb014e02fc06480c51bb237e4896919a8d9708e403580530dde1bc436586cf0df61d9438d820d04160b6c006801121fa0d5c0b783e5016605fc1fc8079012e37e28d6c06900a6075c8c4822923571c648d4c7e10e49457e8af871aa34f014c8c451a5886e45fa8d1c5fb1b0d46867378de32312032484a519f834a060c053807d233b1bb43ef86e2a33701b401d8090a333325c2fd8c90a25b1ac489691978d6200ec01e819ea23710a488d51958842109475e51938d9e464637880a6a31f1f443ad518d80a60154736518b83a208da8c4c1d70415461e74791858b0a0dec1d6511b80da446a8c1c14700b946060118236a2ff129c29e517d884210948bdce91212e3a3a8bcc5d106f613e41f55177a12e3b028bace2d212e38ba8b9cb0104462a728b8c03f20e145be01f805e852f0a5c053516d8dca45ae3f08732a2d300f402d516780e6459621480bc99cf33d4676860319cd458e1b48e44a2c32abc55a85fb1561457e3e886f0a2bb017c6ed42978dea0a5c368c6d10e71456e27c8ae6a2b31744573515780ce01a47125155873615b28a9c283036e3b628a8c6031635440e02c80a722061b6a37fc7bb0dfd453e0558ed8a297088c5508603153144ee52a8a5b0c06294a888c0370506444488fc1b706ad44461768037806e4444728435185b60d6484c4037a23e398473a81d300a600dc036913b06a2452c74e827904963a1c0348269229e06dc1ab82db04121c6c3e886f1017a106c053514f806e39440638deb229b00ec838514ba23e398473a81d3006e01b41a882390d5e0a2c12b827f046e008c8918e3700ce452c8a480cb1ca1452e13f803700da44ec20d90e7017a06ec76b514984c6014c05391090de20d64367834f0e36)) (q (ReplayFast.packedGroup 6 0x39e28bbd23b1d0a098438bc0a70dda1f7c398836905310d7e88781a3017202dc02881b9036e0d7c30b861d22ee1c5c7118e3b1cd239cc8e58067018e029c37687df0e624a4492e8e64a52302e405b920f06bd1c5e05b835f037202c402892a10e2e392c06392831d2a0d9494a81d103ae08dc7414717a2ee02e405b835f0c3615dc88781a30162014438b8e1f018e45d49298237004e07441fb837f00d638ba929d1571c4a075c1bf5175883e108c8ba4717a2ee02e405b835f0c3615dc30b81a300a2019c38b929125520dfc20f842324a54aa606486311c7d4a4605b80b103a2075c948471780ce4a848bb80b9016e0d7c30d85770c2e068c05880510cae193c06392a90b6216ac1d490970e2e0744006800503ae08dc367841f09f2029c37686ef0de21bcc3ef87e10fa21eec36d86fb0e361e5c02c817302de083419f81c10a511c5e30e837f0416107c38b87df0c621cc492e8e90a553031c03392a122ee02e405b835f0c2e18740d1805125064adc9549105814e0d948828298a56f02e405b861b0162107c21192b506ca4a540e881d7046e1b3a95ace9b0b1e3a3a954c0b9016e0d7c30b92830c5a3a6a950d177017202dc1af861b0aee06dc0dc81a300a2480472090911d52019c063837f24db107c2118ea524af425c7515177817202dc1af8617036e45dc13782630c623a2a8bbc0b9016e0d7c30b81b71cd209943188e6486bf06dc1af8dbf9b7e09c41398e689b7f39d41378eae86bf4a840db81b9221e068c05b80b100a20d7c73a8e371ca23abc76b90e700ce029c37687df0db636fc743823703c239840a7927a9b7f443c71b80670346014487380a70dde1f8439286fb017202ac058831503ae089c11c910102e213e4766909707ee3b141c188a187863aea1afd2a1036e06e4887835f1ce63aa471988a11d060c546df8421084a395e8bb8ec89b7f228474181d7221e38cc03381a3017202c402880a70dde1f84392822d0ba249b2450d10f1c66019c0d180b9016e02c40288237004e07441fb8ec908420dfc2bb8585076e3b021afd2a1036e36fc1b9835f11424aa472b8e3b1cd239bc73286bd24ad46fe1b28cda9caf46fc0db8373016e02c40e881d3212208dc72b86bd1c7a39fc92bc36509f2336a8dfc4270346014403380a70de61eec3cb86f10fa21c6c37687df0e6206dc1b9837f0412161416d92b50d7a495c8df8e4709f2301295ac577084e068c05c80b701623a947518e791d1613e411b8233004e08e41de8295091a17fc29652578d7a46fc1b29257180946fe033842719b646fc92bc4f91d2122860db8373084e443c0d180b70162388c7148e1f1c4e389435e8365046e22840e891be86bf06dc6df8373084e443c0d1806906be388c7148e1f1c4e075c1b291be9b7f109c950910f017202c46df92031c46495c8f9909707ee38b4958c38324ef0f0c7155257a21e068c05c80b70162014411b9243004e07446f7806506fe15dc2c283b71c5936fe21392a1036e068c05b80b100a2019c05386ed0de21bcc3ef87d10f761b6c38d879706be4aa46df8e3b1c82391c71e8e390d7a13e411b927b0a5a008c92b8147091a0b6c0a04dbf884e4a840d1805100ce029c1af92a90de61eec3cb86ed0fbe1b6c37181b7016e02c46df92b50d7a4ac427c8e7f0466490c11c92771c094ad603380b7016239e41199243047249dc6ff52b1a542068c05c80ab0cae193c2968529091a14fc9588e7d25670eec22886370b4d4ac688780b70d62490c91c819d145a07040c1927b1be936fe21392a10346014403380a706be4aa437987bb0f2e1bbc3f08765036e195c327869f075216bc9588dbf1cd239bc35e84f906f60fac643852d1b0e15542e38313061e124424787caa563109c0d1805100ce029c37887d10e3602dc0588585255a4abe11b81d104154ab673c8e7f0d7a13e46c352a9817202dc05883d707ee009c1c182370d6f39ec1e186ce86bf109c95081a300a2019c05386f30f761d3c37887d10e361bbc3f087650e4a1bb43ef86e3036e02e4058835f212e0fcc1fb83f90706446c35b92ab2552380c0c191daa557019c7358df70066060c03e52a980a24a9e2c291888d6f39141bec3c31c850d7e033842703461a7c88a835f1cd242446e28ea509f20c5e2e88c83045236341f483eb06220c5c35b837c86bf1a7c35e83150686321c1a38c9d06be13e427b85cf0b9239bc6e392a585ca0b8c3e55115a22a3902951c5d119054a860db81b9221e02dc06380c90182387c7208e4b1ca238fc6f99243223638f488ace47062a174427c8c8286ff4454105437d8bd20df41bf87caa53f1e6438f820aa53b10842129252a5370c5453b524fa49e029a94cc0b9016e186c30b85770c3a4a4e949820ca52f174473c51bf84e2014406480a70dda1bc43ef87d10e621c6c14c820b0c3a17e42bb91bea52b098c05c80b70c36185c2bb861d04164a4e8498298a52308dc71e528f83763902946c33b14ed4a2e11c8226a51318dc1574c05980a4a1e19a833d190d4a1660c8cdb067e3172941c0b9016e483a93dc05124f54a0618a8340a4ff474c39a5091816e02c40e881d7212149f62088092a4f700c402c5277805a49da93cc5770c3549de0c1807aa4eb3a1c91c8e60a4e7446c73f5271a41e39da937c26b04c23a2a936cec9212e49ae1fb8ec10706) (q (ReplayFast.packedGroup 6 0x3274115822d07ce372435c833125054a2e76b84f92151386e0dc8e1aa2c348ec73e92671d3543fe87f826b04da3a8c9338eaea1ff48ec73c8e7d24ce458274dc6cf08423a1a70cd1611d3538060bf8e450302060c70c8e03233643fc7008e5aa4d3060c8e14e1b86be0a541f5925b247645dc8879157034601440db9179062a09ac0538e1b0dde1f8437d872519ea05b40068227045a08e49348ec11dae425c9325269a21e0d7c91d91570346014405386f30f761d3c1f58295015602dc27c90a90d7a0d0c1ac82a8a4b702e405b920f24aa3b0493485fc9c3705fc1af923b07d645dc0db917904d60c5488791570346014405386ef0de61f843dd87250e9e33d492d8ec11dae392c84b818103063b2470d8e070ba243fc11c822aa4b745e4135831509f242a435e834306c6391484b9114a2f33a8c754909709f23a928bbc6cf09f23a0a1f5c3eb22ed3a6e73c826d1d5d0fae1f58e9b19ea443c1af923b22ae068c02881b70dba39e4757826d014e1bbc3f0876524b645e4752525b87d602e405883f723eb0f0c1c18e9ea2ef33d488780b9016249f495883f69c270fe41f94e0183aa4a2a1f5d10f06be48ec8ab8e9b0346014467a9161014e1bcc3dd87970dde1f843b286fb0d3e380493e925b1d0e370473f837b1c7a45dc70981b91d061af427c83eb190e05bc29685cd0b8e0c4c18780df09221f2a709c35f247605fc0c08e13008647d4721525b99ea380493e910f06be48ec8ab8e9b034601448b080a70dde1f84392831524b6089c11c928ea4b733d4700927d062a443c1af923b22ae3a6c0d1805122c2029c37987bb0e9e0ea414a80ab016e074491d91610cae193c10c82170b4a0b6c31b925b06814a3e67a8e0124fa0c54887835f2476455c74d81a300a2458405386f30f761d3c1d48295015602dc32b864f055a4a3c31b85a4a51f087415482db06b20d02941c1dd03b617a43e5527d86be48ec8879261a40647cc71b52599c0a382c27c92478ba20faa8fac0ab016249f28bbc35f247638f48878e250d6237e40ce818322ee479e35e84f91459458613592609c030d7c91d80b901620fcc203911b07f23804721c3c31cf5380674d910f06be48ec8ab805104d60f0c7158e01005a467c7214e9b99ea109421181b91dad393e1e48e3499eb4a0c14a437da51e392a14ac35f052a0df48a98e8a86fb0d7c14a80b9016e0df48be8e9d24b2499c74d83c91d1d0df61af923b052a39dc135910f1c4e0c546e19157034602e405b80510d3e029c37787e10df61c943b2837d1d1e425c74883e324ce3a742e88c9d190608b411583e70d7213ec00681dd03b617a40b6871786621f2a1f1c26b062a003c008817307c608b21bed10f06be48ec8ab82951cee09ac0d18051014e0df4300c3c91d350df637987bb0e9e443c14a8e2706be068c92c8e9d1c7e0df40dc8e9486fb48ec73b826b062a1af41b18342852b0df41af80b9016e186c2d09259052a393c1e48e4486fb0a541af91531c8218041af923b22a60a548878e511c3e38f41b9831518c617441be460186be0a548a983611c810df605c80b11c8e425c1fb8e4507060df22fed0971d910a561b4829506be02e405b861722a60dcc38b8cf52476472c88791570346014435786010bfa38dc743924721ce3174631825922120f8488d8ecc8bfb443c1af923b22ae068c02885fc8c03443c1af923b22ae068c0288eaf0bfb44242fe860119e133d605c80b70c2e0a3c67a91611d5d33d61478a8f051e02e405b8617221e0d7c91d9161248d1c5e1af80b9016e0a5430b915306e648ec38b836919ea319467682231d0e39e435e917783723a0a38bc35f247602e405b82950c2e454c8e58373221e068c028836922ae0a5c67a8c6519da18149238eae852b0d7c91d86af0e2e45dc8a9863923960a528cad1951d8a10747664295829e0a5236ec1b91d510a5630e835f2476479c028803100b21b743e88735052a497411d8e78a3cf0d7c0dc80b72522397a8bbc717221e0d7c91d9157034602e405b80510c3649642d092a10472479c130823f029e45dc0dd8ed51c0e47d488d86db1d921f7c93492b98dda029a8bbd2a123ce08fc11c835f24b202e405b861b0b421874887923b22ae068c02892b923ea3b0c8bb8e09083a446c76552b9a542479c11f826106be496405c80b70c361874887923b22ae068c02886db0dba1f7c3e886ed0e6a029c92f925d083a37fc95bd11b1d4947d605580b100a20f3c02c83c91d6200ac8fa8e02a3cf0d7c05c80b70c36168492c923b23cd4a86357835f017202dc30d85a10e2e1874887923b22ae068c02892b704b2446c9508e831cfa39fc0dd841d2396441a950c6af06be48ec95b8259223602e405b861b0b421c5c30e910f22ae068c0288261257606ec95092b906ca38b4717841d052d4aee1af80b9016e186c2d0910f2476455c0d180511d823b2420e9106a5730984357835f24b248ec95b8259223602e405b861b0b4218748879157034601441b992a106ca0c5414b8c5d18c60f8476583c91d794ade89d837325420d9452352a186be02e405b861b0b424964931cead07923a8a873c365062a2cd238bc35f017202dc38b8427083e108c873861b24b2168475e8ec307de498a38bc61d0e2d4a460ef85bb04311c5e887835f2476455c0d18051036e1c5c8e5d26f04ca) (ReplayFast.packedGroup 6 0x9e4954926a9d6713e46e38e7f0b9e097c0b58ecd24aa06b40338051062a1af475982771d22032405386f30f761d3c1b083429d6705ac27c8ecd0d7a371c73f83151cde0b7c199865b0c9e0bd46084dc78b9e097c059816b09f23b3492a81ad00ce014413f921904ea3a947378e910d7a032405386f30f761d3c6e382df068d371e0b5925500ce06b42e7825f00a213e413a8e91019202cc90c8e6f1d9a09fc75286bd0176371c27b869f06260c3c0ec8577237641d475983bb079a127c76341d9814e1bd43cc87bd0de21f4438d837f041a18240ec82e50c3e1f2a2e7c16b09f23b3427b9255035a019c14a8051212639fc136927d24d23a941ab92a9014e1bbc37886f30fc21f443dd87250e361d3c17685cea4d339fc18a86bd112a02f406b9268a4fb05ac27c8ecd212639fc1369255035a019c028927d014e4aa60638e46a54b1af4550527d82d613e476690931cfe09b414a86f10fa21c6c765927d1d493b2e37a87990f7a1bcc3dd874f1d9a09b492a81ad062a1af41a183591d960d847484ecb88563af40578ecd055e187431b86090af23b2a849c16b09f23b3492a81ad00ce4a9484992a8a54b03240608e9124863812935ce6f0d8e3a422e7c26d052a39bc2e78ea506ae0b6c93545cf9cde075c1368dc7035a019c34f83150d7a089c1168343068e178c19485cf25494aa60288071243208dc737802703a209c41bf8577076e46ea93ec35705b649ac1768e6ea4d7014488651ff85be39ba849c0b502d613e47669255035a019c14a8051243208dc737802303a207841388e5d014e00c437686f10fbe1f4436d871b00b2082476ac1470a470b6c09e416b8a4605ac0399097086a49aa393c4350d9a185a0b5c52302d6019c0288ec9085e1c9c12f827b050a0a1c1408e951ce63aa474180c903ae06ac8498ec11daa0f848ff8c9c9dab10bc028837f0aee184483a862d1d6e0f3c76a5093885e10741bf85770afa18443168ed48e4f10bc2918ec902d6019c14a86170c6218b474a86e51daa3a0c76182610192186c2bb805107923b049338e7303ae46241bf871b07c21f44393822c9d87069472547398532424c886452380ce06b427c8739016602ec12f827b050a0a1c14085231cf245e47528e8b07e6101c06483c925423ab475cc5770c5a1842291c73905020a1413d825f017602cc27c81ad02d6019c93e909707e6446c20386b72526148c3168eb91d620f3c7614eb987920f0c75c452380a218442bb92a11cda148c74752a180a2108c8c99290a52703240608dfca523014438d83c3231239aa35bc4f90d6d49f6140828504f6097c05d80511cfe3a4473780c90a46183c3168ecb07923af483a83cf1d65148e0eb86110aee082c1bf871b0a461f4465087270e9a089c14783428e7313e40d68067052a014493e842f0c2e186c30e86310aee1b943668ea51cfe3a441a980c904c20d6414c87350e721f443cc871b0dea46240538e6f0846499c75e527d89f205ac14a842f0c2e18c431686e524fa1b34938c295085e185c31886e524d202f474886af24e149f627c86cf24e70f24742527180da381412c823f10a549a67488e7f06661abc0688e4706e6440670282590dcf08fc87346e58d5e01c41198237017a078493446cd80e649cc1f94225847644ea0b5c29500a205ac3668ea9050e0d5c1a982db05da0d64739842f0c2e186c30e86310aee089474a46cd852a1abc18a8e8300e20a04119823703c210bc938416b852a014427c910102d645e4143835706a60b6c1768359085e4a4430b861b212e187431885771cde3a44112c0c904c64a4a0b5d10109f205ac0b3816900ce0a5402883a9084649f4217929107d63a94060802d00e60fcc1fb83f906ee01f437386e50fa21f8436686ef002608940535291885e195c327828723de0d5c30d82ed0b5549f614a842f21fe39fc73c807307e60a1c30b9273888e02f2880c4f9052a1abc18a910122ee01c41408233046e078492d8ebd085649c630b80bd0c6249a6068825ca4b701c41408237004e10d41fb515b8c3644562bb837ea2030c5421183a909f2019c028842f21fe39fc71e837d00e60fcc063802d07f2467c12f826524e143fe21786570c9e01c490c828106bf185c30d862d0b550a5605b80b9221e0a5406480c106be389c6f7911b241e49f270dc61724ce18c47474e01a236382a1f5cea91bfe13e495b437d9d0637e427c927286bf0a5406080c706be48ec71e8df32236391c1f58e510ba23804199915b06f9380614a80c7018237cc88d835f247638f41f58e51222a06e472543eb852a031c05c80b72552185a14ac35f221e02e405b83eb052a38b484b926724f90a560dc829499eb39149349194852b0fac1af80b9016e0a540db90fe852b33d41af829507d6496c70d910f2476455c0d18051014e06dc37987bb0f2e1bbc3f087650e4a1bec8ab81a3017202ac700817102de003c70b83151d463abc84b92471d49385e37987bb0f2e1bbc3f087651cf21b3c7418e8707ca1af41fc85290a7e1132700c1a3015602c40bf928f220238047518e41212e06040c18ea51c2e37fc2e8804307d20fe40494e01862a38046438c83212e499635e9264a20339447579101062a08e40b9800d044d4a3e73c8e3d1d063a1c35e8529038a0dc466d46f78dee029a941c3150d3e174427c84fb07c6)))) (q (q (ReplayFast.packedGroup 6 0x1b8c03380511cb6380c01883dc87d7019c02880a70dde1f8436486ed0fbe1b8c6fa803106ba39bc6fb837b07d50d76028835c9beb1bbc3f086c90dda1f7c371806700a239746fa837b005a0fae1f5807aa4f309cc03381ab00a2029c37887d10eb60a5473f8e6324f249f68d28e7ca4f30a54028837b0b0a0eb493ac48d24e710b429e51f58102384c8fa5269a34a46528fac29523ea490e8d28ec4a3eb0a541e38ed323ab10b48c9c54d0a71148e37887d10e361bb43ef86db1d0e01c490c8e75066636fc14a805124ea09d40e9927b046e08240a380230a45384e21d8e1324760a148bbd2670c3639f42c892729c270a542bf8e431c263ade8d28eb38b9e43fc73e45cf875210742e74e4384ca09bc7324e13852a10ec0d5806700a2029c37887d10eb61c6c70991a51cfa390c14092789cbf0a043724e4380a239b473e807105024aba709c295087614f4246853900a21b1c1bd83ad0aee0f1c30d82810e3f153474046c78752173e87f8e7e8aff10ec292c27b241d13de2c28a9886bb16141bf416b828e050a040c08102d60d0e84b8ec107860fbc75b416b810205ac0638e4a85cb161464841d984ea490a0b5c16b01023b5c7648421052a076475482431d0617441728eaf1ce50b960b580811dae090c741826d00ce05841728e95160a1b1c2928a9a85cb019c14a805104f20d5c72582db034a4752121c067052a0144038921904fe39cc11b835704e2074416d82090e3e1e6437a8ec3014d07660b580811dae10840338051035609cc05386ef0fc21bec392876503b248ec74185d1062a4a0c116800d02d907660b580811dae108403381ab00a209cc05386ef0fc21c9473981d91d06174418a81d7045907660408e7302d63b5c21080670356014413980a70de61eec3a784fb1b921a7c27b8e950486187430f85cf015a02ec22783f903b215fc1a38343193a0b94171835d0b0717343e5457f8842029c37787e10eca17ec2ff83e700220dfa0ecc61f00ce06ac13980a70de21f4438d8313061e32840ec85830afe1f2a650c273067e17fc10645cf80e20a5402882370dca0744215837f0b0a3b02121c07104e6029c37887d10e361bb43ef87311b921a7c14c910706ba08e411a81d103c20dfc1048e5f0b0615fc17182430f9513de03886ef0fc21b2437687df0dc60204033805104ea490c11982371c0e08e40e8802d07bb3acc03d83dd07d70594009408182d60a542e780811c8613dc65080c107d60a0c8b29152994302040b585cf1c8613dc63f826d00e649540d6806700a2029c37687df0dc632848a98e8b23260faa700c23f1c2532862e78e43052a1b3613b916489ef06b403383150d9a09dc27b80730d9a02ec1fb8383004e09dc1358221212e495402886af014e47d437986f50d7a1eec3cc874f0f7a0d1c1a1911b04b22d14700860919420a3c7474e0185b615dc10d4ca18c120a3c1e18e8c8d9b1b3406092a51c011b361358221212e495414a80510d5e029c37987bb0e9e45dc8fa86bd0686446c1f786cd04b232845a2828f1d1a0f0c74751f5a4aa09ac02880a70dda1f7c3718e9d00e638048c9c23f0852384e7098eb29c8702042e7816b232647d472180c107d609e427b4e4382d6173c040919323ea31fc03980bb07ee0e0c12f909724aa06b40338e4304f249a4950926b8b0a0f0c7354e439c8645e28fac07301760fdc1c19097062a4a9445051938b9e0a548c9916509ed464e040816b232631fc13685cf212e01cc92a81ad00ce014405386ed0de21f7c3e886e323ea49a488d83ef08520fcc1fc92910b0a4aac71d526998fe3a8c73686c71d1d47d68bb85cea2cb01cc8b2519382d6193c2e790970cae16bc04081ad00ce0a5418a91930d7a325c64e85f919421b3621486cca327464c0608e00a32739d40eb826b212e01cc92a8051014e1bbc3f08725044e45dc74e88a1047e0e0c705840b07e945de039829522cb10a435bc0d70179020614a80810d6e48ec73c8eaf8506371e17683568d6f02042e780730d6e371c05d827f07ee47d48bc4e4387863a7a6e3c6b70b9e01cc9344a338bf617fc8cc8167146531fe8888eae8d6f02042e7909702d649540d6806700a23a1c7318e7904e21adc8b2919308111ade2e7807301760fdc1c186b688131c6c138829506ae0b6c8eb40818b9e01cc20480bb07ee0e0c040923b1c8645da040c5cf00e6102405d83f7004e097c6e38275046a020427bd11b2525020611c816b0c9e173c84b86570b5e01cc1fb8383004a0fcc27b9255035a019c0b0829500a21ac432c80a70de61eec3a788a10d7a446c0408c9d068e325c16d85f91942110c647851518fe12ac09e8159033a383c4fb408180ce014405386ed0fbe1b8c03983f307f21a7c0b38313061e02048ed8df71b6e37f42c281d8914322847624dc782d63a1c6e380c106f910262e79165081248ec8bb83ef1c8545960398295017e4592204c16b066636fc2e7807324aa06b40338051014e1bb43ef86e30812371c934c237004e424e21483f69d6700b403f4dc78d7a05ac92a8067035a0ccc6df8051014e1bb43ef86e30c9e173c84b86570b5e01cc8bb8e630b0a325c0b3837d085200b4709807c881301cc0338e87046608dc11c802703c20fd473083f9081200c403f8e0a8b9f13e40b59255035a019c76685cf1b8e39fc7598ea50506) (ReplayFast.packedGroup 6 0x58c1d481dd0026020403380510cae193c7358c7f0b5e10941bb8b450eb61f4437880a7034a05a427b8e3aa333195c327825f06bd39ae1d48081052a077429c80130cae193c1e38759050e0d7a3acc54d1d4d058e1d48081052a077429e801300ce01440b186cd04ee1d6463f91951cd609b48ed80a72332371c75251db834a371c720519986f609dc246829500a21bc43e8875b075a15dc10c801f1d8f035c4fb4e6ba476371c73c475984ee483a0b1c3a903ba004c0408067052a01441ec8c7f084a3b1c1bb875b0fa21bc405381a502c6391c72086c984f245920b1c013075207741ec8c7f084a019c14a8ec700a202041bb875b0fa21bc4053816302d206943ac87df0dc6058435883d70d920f7403a802d00fa0f7c0ce89f086ef0a5429c8e6b06ee0dec115911580e60fda763c25f04da09c473180710d6d39ae21282950a7a123429c8051075a0f1c2c28e6a9d6b2bec5808603161133d62d7858515f22bec2fd8afe9933324c64e85ff1931324e8cc8c92968b099c1388e648027020414a8013018e2d148d28e44968b004c06380c11be601b40648e3f07ba0c5405f829503ba27dc88d86c893ef09dc05e46c98752195c32783d90b5e391c7288e3b0ba20b921eece3d03b237ca1ecc6570c9e49aa0edc6fb0e4a1d940ed401381020a5435783dd04420c541ec83d700e6425c21983f30a72004c36489f70d9a3a3c8e1911524be01d411f90a90c0a09645a249f780e602042199097052a14e411081610d621abc4fb8ec71d1e470c03a823f04b239140ce8183136d27de039843307e6425c1eb81610d62195c32790a90b5e470c03a844319ea06744f98a3313ed1b2604083d902cb01cc21983f707060a546db85388027020414a83d9086614e403983f707060fcc1fc909707ba09ac0d5806700a2029c37687df0dc636dc758803300264a443668e8f238608fc03f401387b201cc040843307ee0e0c84b82950a720ddc1ee826b00ce06ac02880a70dda1f7c6db8eb100661bbc3f086c90dc6075c009816523b536de1e383c30a9a3ad21ecc081052a36dc6de83d92541499e142926687b302041ee8db71b7a0a5420d8539062a10841ec83e118da49a48ad9115850a4452934c891052a106c9348ec7248549a614a91a524bf0ccc7478e4506e647d61b28c62a22b110c30b4ec78cae193c13d86170c3637d49344dbd852a106c29c841d045536de1ee826b03560204033829500a2029c37787e10df61c943b28db71b7a076c9504dbd9b6e0f7413580670356014405386ed0fbe1cc41998081052a36f48ad91151d8e4a8288ac2850c2e186c88a859124bd456e14a9242a22b09dc1458e1a9d8f020414a8dbd0a720f7413580670356014405386f10fa21c6c37787e10e4a0c54199929103ae08b41ef92431d8e3b44308844306e631c462b833d22193b4602891149d8f09ec6de8295248601448ad4dbd886e10ec7624db787ba09ac03381ab00a2029c37787e10eca1c9437d8081052a3b440ed81dd0a7208ae1e3854d1d8d0776216808083b70c5413581ab00ce1a7c27d83e30ba20f9c1168891045632741fc85e9001a07540ee81db04721ae40b6817f066201e43e58db71b7a011404c4ed187ba0c5476891f51d9a0a1493851f581020a5493e80bb050a45b429c4ed1a3ea0f7413580670356014405386f10fa21c6c7688e6f05be4432768c3dd04d6019c0d58051014e1bc43e8875b0dde1f8439286fb04420ccc040829507c610b4738853d0a720a2424683ad07920f1c2bb86110a9a18b476851f587ba0c548fa827724fa49c4766527d87ba09ac03381ab00a2029c37887d10eb61bbc3f087250df602041f18e70a3eb0ea404086570c9e47d4766843b24d709ec30b861b24d318bc2d551f587ba09ac03381ab00a2029c37887d10eb61bbc3f087250df6020414a83e3085a39c429c827b22db15341e38ed29ce30a54028842d0a7a14e424683ad078e15dc30d854d1da50f760d5808100ce0f741eb8073212e10cc1f983f707f2009c1c191f50e3e496c11b823504ea08e493490a91d1e3ac401991c322da39c2934d097084a22828fac295086614f4246807307ee0e0c1bb8027212e0ccc028871f2432496c11b8dbf04ea029c37887d10eb622848fa91bb1cd947d6028926b07591c7e21983d70e3e1b3a1eec081052a384c9348081052a0f7491d927d1cbb48ec216871f852a14e41e3871e87bb47d413981ab010249e41ee8e5d25054a868d28ebca50702040d5806725064a4614a91a51cd94a0e1398051014e0a548d291bb80e21bc43e8871b0dda1f7c39886db04e60a540288e8f1ce208e411a802303a207841048e5b05b649ec87bc147027939c6139829306ca391272ec27300ce06ac02880a70de21f4438d875b0dda1f7c36d82950752397473791bb04160834008800505b60eb402c816b891a05aa72ec06700a2029c14a837b1cba1c4405d8539078e39ae2a68e708e2301c437787e10d921bb43ef87110db6019c0288233046e08e400c802303a207847298031002601640fa80db028e0b1c1e383c31c2239c487b8e6a9cbb0dec0388051014e1bc43e8875b052a16141d6848d0a7a02ec11b83eb83a20dfa1eec07100ce01440538081052a09d491c81d9046608dc11c81d107d637d41ee8ebc9beb10dc35b43dd8dde1f8436486ed0fbe)) (q (ReplayFast.packedGroup 6 0x8e484c40dd80260a5414581cb247609dc06e841b0922458470d858118fe035c05e88cd0c0a23222c0d25500260a5475f83151cb6222c6fa4491883609dc1d491650a4a465206ec1cb04ee0a542c081cb04ee0a546e380dd039609dc91d828b00260a542e68e1b0d763b0424886b68d7731fc06b91651d8602f235bce871cf21af406b88cd01791736216842f01be08ac291848f1d7d148e2158ea2891f0c5435e8c86845710bc2158ec481bf10ac73e40dd839609dc14a8dc7039609dc91d801300ce0a5402880dd241e386405386ef0de21f843e887650eb6037c24783430a721b3472e822b06f635ec738448f80ce01440e5923b04ee03749078e19014e004c14a848f09230c5444586b681bb072c91d806700a203742178e19014e1bbc3f08765085e072c91d842d068503760e582772476004c033829500a210bc70c80a70dde1f843b280dd01bf39e463f91651af63a9206ec06700a2029c37787e10e4a1bec0e5827700261a7c24783151906321c1e1817302e21af435d8ebb001a037c06e8dcb07de089c76583310bc6174c3e5448f8de61eec3cb81cb04ee48ec00982950d3e148c6e086bd0a5a45946438d8d0922123c73f8313061e171e2e685c70f953b0e6db8ea49d8309dc91d8013052a3afc29e915b0d9a3b0418a8c83111617446fa8ebc9d83129c73e4ebf9d823a0c76b9097062a4a8c76443438026019c76b8e8306863b246bdc37b248d35666c68d7b0a3a35622c0c1ab23b50f8e0d581ad1d51072e14a81cb0b020f8c462c279222249542109165232a46947644581839609e414a80130b02231406b91650a4a02f4737911100e223242e88e62918b16040e58279052a193c00986571d7e444476181a509ee14f425380d71c8a16bc05e858511893b0e0e580130b023afc8af91109d7f09e4735c29506a6185c41d90ae8b03160421684f68b03072c217911100ce1604735842b1cd939ae14a827906ae0b6c7614dc580a23afa2c0c1cb085e444413c8295002605843588dc51c764594737837b1cd609b473181d90b0237da8b1c1831349371621781cb1b8a44428afc279052a0d5c16d80671d87014413880a70dda1bc43ef87d10db61c6c71c8ebf829e016400282088487090c7414e39852a09e41ab82db00a2082488681d31c7139ae0e58e3b04f20a540a7842f222202bc05a801300ce014405391330dde060c3f08df70eca07649238e629b8b0a540e5827906ae0b6c033805104e216142bf4581830606744d2457fa2be029a27bc1ad1d850c5e134910c8397004c14a81cb01ae0c5c20d852523f6160492b43178396035c0098295062e3aa421685250b0213da18bc1cb01ae3714734801300ce0a54028869f035a15fc2928dbf18fe029c37787e10e4a1d942c08ea3212e3a946db80bd04ea39e40eb83169b6f01c494b88c88b0331fc73486570c9e0ea42c285af118a360c6408d87017a17ec13a8d851cf20a741118b728aff072c73480130cae193c215842f1d4616bc63f85851b06361c2fd8d850c6e39aa0e5c013052a072c2c0857f1b6e3ac68d28e5b88360a5429c919507de153475883cd1d7d36de20d82950a720ea48ca85fd87de36da2c0c41b07c6495476b8425084217f494143e3883614920e5c3e3085a06ac0338051052a15fc6df80a70de21f443ad858106ee1bb43ef87090db614e429f854d234a391475f8151039649ec0bf81831cb6466c7014581852a14e48b6915a87c7004c14a91630a4a0f8c7398e750d7a035c64388cd017a0c5492243e38356019c02891630a4a36fc05386f30f761e5c00985810752425c1f1918b062a320c9328c86a3170a548c5927d9d06479e06b92aaa31706ac29280130cae193c35e852d0a52123429f80d7256542a60c191e687c706ac0338051014e1bbc3f087650e4a1bec00985232152035c18a81d707c60f944458171044e0fe403c817f0472025c70545819b7e004c14a86570c9e16bc94185810b0a360c6408d87062a1af42fd8e8324fa36122c0c6ef0fc21c9437d81ab0026019c34f8ed71b96148c18a81d71906321c0b88173044e320435d80df01ba0cc42f185810f95458e2178dbf231610ac8b1518b8356019c02880a70de61eec3cb80130cae193c1d485af231639cc73a92b78d7a14b41d58d86a31706ac0338051014e1bc43e8871b017602d400992b70b0a32046c38315067e1af4741918b041d4ade0d5806700a2029c37787e10e4a1bec05d80130d3e3b5c6e5852308523b2c18a871783ae320c643817102e6089c2e585d30d76037c06e8716a55f1f843b252ab80e209d405e43f380e60fca952c2df041d4a0e32b864f1d823b142d786bd1b0e321c6c685f9062a364473e927d84ea49ae038823324bf0a9405e452d8d7a14b28b1c0131d823b1435e8aec82c737fc0ec8e78810306ac0098067001e0dec0b983150d8d004e14a80810026058c05f80c7019203047208e3f1be609e403681dd885a02f20b1c16301020a540ee85390a7a497c935854d234a0a547228e8f1d7e05448b18375224a04d447e526ba4be058c040829503ba14e429e81610d6209e42a680d706ae02f4253813500da391475f8e03033a05440c187fea4d331fc76cc287052a3b6292fc16301020a5400984f7a34a3a8a0b1c081052a077429c801302c613dc8a983c70eb139ae1e48eac89ef) (q (ReplayFast.packedGroup 6 0x5cc0b8800d01b605fc1138239047e08ec8e1852d091e17449508ebe8687148c1bb86c700ce01442c080dd010248ec8e580a70dde1f843b286ed0fbe1b8c009834318fe35ec7528073223610a47008dfe8687148c1bb86c700ce01442c080dd010248ec8e580a70de21f443ad86ef0fc21d9439286fb00260a5418a8c83190e222c0b98171001e003406d817f044e08e411f823b0a4e14b4247860306860eb4246853c8a5b38747058e6100922d12293c013062a222c6438067015e10b4214834324b21af40488e1d00923982291c3770d8e019c028858101ba020491d91cb014e1bb43ef873100263a1c73c91cb06de0d8466a8cdb0bf60a621bbc6c700ce01442c080dd010248ec8e580a70dde1f8439286fb050a0ddc291842f0c36499c2c892628a470a140098067052a0c544458173001a089c11f842f0c3602f42c880d11c12499c1e48e0286ef0a1491d842f22ed020636385810026019c02880811b7e029c37686ef0de21f7c3f087d10db61bec39287650e360ddc29185271d4639a463f90971d4a4624923857706f241d474f4527802608842e68dbf0d8e019c18a8c8302e60034113823f2386149c8e78e748a4f1b1c0338013062a05cc00180d9052a01448868ed500b1148e1bb86c700ce01440408dbf014e1bcc3dd87970dde1f843b2858101ba004c14a852d1d46148c7348e79212e1b9475280ad0c0241d474f837907ca0f341fc83bb1d4e1134246849b0a7e149c754460180e2029c37787e10eca15dc1bf81d1002208d41f2823907f2441c30e844e8a5b0ddc363806700a202046df80a70dea1e643de86f30f761e5c06e8013052a180473a8e6d1cc64a442158e730dca14b435e8529015a123429f87168c030ddc363806700a202046df80a70dda1f7c398858101ba004c64080710c02228405d85771b1246ec6e58d8d0bf2441c11c83b7004e08d26e5c6030bfe39746414d899d8a41d475d83cd0776127c7694c8186ee02042c080dd00263a1c36783d724f23afc35e8373237e38f2450c071014e1bb43ef87310afe0dfc16d81d1180a08d411c82928c0301c4300858086ef1b1c0338051010236fc05386f10fa21c6c37787e10e4a1bec2c083a906ee228418a8e69254e31fa450c64f0cae16bc00980671906321c445817302e2320400680db02fe180c1138e1d114208e411f804b1c162d16068809086ef193c0408657075216bc6df86c70b02004c033805106ee39a473c8c7f00e216146c1837f1b0e07442fd82350472441a1bbc0130102193c32b83a90b5e1b1c03380511b7e029c37987bb0f2e1bc43e8875b168a39d4731871106ee4adc7394711817610a4388837b1cdd2d1600980dd0102193c32b83a90b5e1b1c03380511b7e029c37887d10e361bb43ef87310b020a546c48e1500e21b940568b450c3a441c14c8239180a39c411a4b458c9e195c1d485af00262d1400983a900ce014405386ef0fc21d9445083ef1d9a0dec6e54e1587523a1c8eb858519020cfc6c34d898102193c32b83a90b5e1b1c03380511b7e029c37787e10eca160405a80bb085a10a46c48601846e18041194d899d0e0d0c2c292ac968b16145a28d8481031b1c06e8067010210bc6c4926f1c2a3a8c73481d71da2184483a862d1d3e0f3c7564e1580ce014405386ef0fc21c9437d842f0b02004c18a8c87111605cc0b8800d02fe089c11c823f04763854729c051014e1bc43e8871b0dda1f7c398910d1da20cf48fe4d89885e037414a8d891c37397c73c4d898d8e0204217858101ba004c03380510cb6193c13280a70dda1f7c3988d890d9e398c70d861d05320bd46024e1b80ce014405386ef0fc21d9421780130c2e18440568ed1089e004488e46c78356069472040818102037493785810026019c02880a70dde1f8437d87250d8e39a418a888b02e605c4006817f044e08e411f823b1c2b37dc8d78e528d8f1bc43e8871b0dda1f7c398842f00a244348c482db0aee15f4308861d0c5a0a646028eac81030ea4009806700a210bc87f91991cf206ac05386ef07920f0c3f08e851cf61bec3b2862d07de020430b86c7015a372e1f283f9089d18060e882391b95160606e8013052a16043008e9d0d9a3a3c8bd8dc78856370c8ac8e769b8709fc37246cda2a6399474e86570c9e0ea42c285af15c918062c0833301ba17dc934458181ba019c0288e8b0356180474e8273014e1bcc37a87bb0f321e5c3de86cd1d1e10ac7458e9d04e606ac00982951b8e3a542c0852d0d7a39dc24685290dca14fc0568717a0e61874304857707751b3606e8e8b0356019c02886011d3a09cc05386f10fa21d6c37787e10eca004c14a86cd247639dc2c083c70686475474946cd9d3a1b3421683768c0303742178717050a386c30b862d0c011c5e06e842f1d1606ac6e1801300ce0a54028869f1c86399405386ef0fc21bec3928e151d1e45ec72f8dc71cee48f438b8e949c2b037474581ab0026019c1d490ff247a05cc0b883c70786036406d817f1d263a3470a8159009611fc0914e7183a2451a72ec33b0531372e0338051014e1bc43e8871b0026442494382089b8f0a548bf4d89852a397a5a2d1a31b051b361d4864f0cae16bc7458e651d3a3a5435dc6bd0b0a361a35bcd911b12180c6c245819d16123c74e44919b7e2d1401b41cb817602d411b823303a2) (ReplayFast.packedGroup 6 0x1b241af4081a21e05240be9097005e004c02886570c9e388c7168e2704c6020488885af084a1614929883d23b905f601782950d91052601782951d5e052488780c70026387a0a4c149221e004c711826304e2389c04e8e368293443c0a4802f0666004c7138e2f1c4605f4210926882fb004c717806b005e0a5402880a723ba1bc42968e250fa20a1c38d91b906ad0526017801324060a54028827906ae0b6c8878e2f1c46387c0358149014e106c1f08e6b1189052637686f10fbe1f4436d871b1b8900be0099201005e425c0398013052a05240be8e2c829301cc14a814902fb05f401290928293004c21492b12229020684b8013052a10d488a8025070643a471583c31c5900be11e835d048608f40408dbf221e004c14a8e370a5a389c7178e2d1c4601ac210802f234a015a017c0c900a2029c37686f30fbe1eec36d87970192004c14a91a51c661af427a80e11c1a00bc0a48e1e89eb01c4009805109ea49ec02c8e21005600cc0f08029070238aa27ac013052a46947198147027e123424f852b09a238c2121c23d04860d7691d910f0a590b8e7488e770ba23a72121c23d010236fc88783a9232a004c71b8e2f1c460d742c2806b0026389c064805105be15fa11ec013052a10bc121823d050a499c716806f02f205f405e80e305c508f6121842f0102443c11e42e38d62160211ece4300260a547178e2d1c4645fc00982951cbe38940eb92030b96174c0358e27019236e4028869f00ae38cc8ba837f014e3b4472986f10c221f4430e871b220e443411e82230cfa0b8c64384f50f95160606881a08487443c121435f818e032471f4243885e004c7178243050a186c2c88e4e86bb069c70f42438102004c7138295048614e41e3854d1c61090e0098e2304860a0471281d7083a01ac13280c900a2015c1e4837f1d7238d2121c3a90cae193c1af422ba4de472c73b40818026480c14a809d045638a463f806f02fa009404085d121263a92040c22b010209d473c422b813a0a541158581247609dc121835c8b0308ac00982950b02173c039909707ee38b4012817c8b9f160404e8dbf0456443c0099203052a01447168e371c4638bc296806b084201c491c81d904ea49ac6fa8e211bde015c71981d301821af41bf85f9161117361d491950026014471b8e231c5e14b42c2837b24720eb4710875d03a64a7a2c0c22b00260a542c0807307ee00941c190e924ed160604e822b221e0a548f3852c84871ac4121452d80264982115c22b0176027491d910f06bb004c90182951c6e45948f9422b802610b405d80b524060a541ae822b0a5a05f4011823701be17448b2842b1d7914b62158e2c86bb02ec14a91650026015c04e8dbf221e106c05d80b50026480c71b8e231c5e47cc03581d9046e37bc0e880c106b9149e74385851cc514961378e62848701bc0bc817d01c602f406781a0813b10bc292408180260a547148e7900de46040be4057835e443c7194013852a004c02b80bf0192020404e929300da446c95480dd22221b346e38e8e81bb0a1c8f5409d8102015c06080c7013e027405f801300ce0a5413c86c906ae391c6f9806d03b202f471e842b085e39148888d7b0ece1f4438d8e3905da38ea040c2430026015c06080dd010237fc63f911b22b23a921eece6918fe195c32785af1d460dde2c28d828103004c040824380ae03240638e3f00ae030406383dc82cb195c32783a90b0a16bc6c386bd24f90376217852500ae03240098e8b06ee0a54217852500ae02fc949806d017a0a1490e4081862a2a5202bc013052a0374040841b014a0594121911122a60d0c2128dc300ae3a6a1edc0510e71090e06e8ed902cb020406e8013048605941a183db062a320c643860506e63944291c36518b90f6e040816524aa47ec63f8ea9212e109472d41658486020420d829502ca499c142872707b63a8c20e8ea487b7106c30b82950e4e004c18a92711906222c1ed80bd088e31aa0b2c08108360a540b2852324da3aa48bf8ea28a47004c06e8491a43a0dde1b7849082cb0ddc121808108360a5420e842302ca3aa475285fd0a7105960408423083a037400983150a4605946de452384421abc764911b04b2381c11f8b3a86ef0374040829506ee3a3c8bd841f234a3a52248cc0525090dde04080dd083a108c74881651d29090e04080dd00260a54121925506860ddc21284211d62395a204c36525090dde32d864f18fe3a1c038921906e639441b282f525090d0e8be8e9c8487020406e829502e239e412186cf07ae107c7098e828487108c2e7871f1d0505c620d8e5e810303740098581010205c488891530922090c02bc05100ae195c3278a9515da2b9c30182230ba217ec57291a1212e16ba121c0dd010205c48a984912222160400982950cae193c1218dc31cc62bb4573860315ca16bc1d486cb0d9d090e04080dd02e2454c248911100ce01442168343014e06b41214343852a020405d835705b60d4c1ac8581085603740b891530922444437887d10686072c3888e6c839701440e543438812398a0b8c0dd1db202062c080dd0026019c14a80510d8e020491d91cb014e1bbc3f086fb0e4a1d941bb8523068605c463f8ea3212e3a946db85d1248e0fa4007801107f205bc114817f047208fc6ff80d1012d05c62e691cb0d8e019c18a8c831116))))) (q (q (q (ReplayFast.packedGroup 6 0xd9417181631b92381c189c18313fe27a4505802f14090b8e76b8e0b09f2060c4ff41db9c86004c6ed8e651c7e0d0c74e81631d2a45340ed422780a64a920edc0530356019c6fe80c3014e1bc43e8875b02e202ec29e848d234a461a0b8c0710d5e44fc1194165801e0dcc02e817103964534007805d06e605c435886af04b206740ed83d902ca003c1b98e43085a14e429f822683b71abc12c869f1d0e370471e8df906ca060c4ff89b913d2282c50284fb0bc60c8c18986b90b05072e0098deb1bb2374c2e8831523e90596007816482e3390c1718e651cee48f41a18e9d111e32746418c630d7a0cf40ed8e950fc21c648d291d91d1d0176007805d00e20a0411b81d1003205c405581cb00be004c6eb8dd32382014c1b2929483970064009915c82e31abc0388281046608dc0f0825d047205c472181ab00ce0f740e580131bae374c8e0805306ca44221eec0131bb6072e06691ea80bb003c02e81cb0026378c05583731c8e44a41a841cb80ba02ac0dc81ca87b338ec3738df6852b1abc12c80131bb20f746ed41cb801e0dcc1219129052905960b281ca80bb003c32d864f00ba3a4473f831505ea0dbc8ff836118010df62da90aa8103317463480131bc61ac476485210a32316c62f80810aa10d4673f8e910d5e440202ec42f001e390c0d5806700260dcc1a88dd71cc6399471d80d5062a0d94065888518c631741f084f9014e39cc37685390fbe14fc38481cd039e06040c181471c2237dc021805c86a3003c1b9842f1c86014c0b285390a7e089c0688351062a0df4894854d0026374c6f2836518c631741ef8c570822377c8d283bf1bc10df6007805302ca390c1b9842f0a7214fc1138351062a153471f8e9309220d8c2178c6307be315c20884431d1a18441e583bf25690d4621785390a9a14fc1b98e431cee38f47408365019612441a88c6307be315c8d284111cfa0efc73d43518356019c0b381cd0e1a1eec3798eb7014d089e02981ab00ce1ac43578259033a0df418a81d707b20d441fb8df3047e031459f822707c2449a1fbc3dd062a1ac40ce836521ce27a41208e0f007e055c83643dd8026374c3738dcc87b30c5471f8dfd03060d8c4f4437d8356019c73b8df91c7a060c062836506bf073450289ff0e1a0f84909430f8de6029a0b2c053001e0dcc72181ab00ce0a54187831506ba124427c8e4b06ca032c63183e1014e1bcc3dd874f02c90d760b18e94861f01d41be8490852b1ac43578259033a0a5418a830f06a213e472586e71c0d0d4662e8b3b06ca08fc6f9430f9c7e37f474a818309f227ba14ace771bf238f4741818306ca13e44ff4243802637646ed8dd323e20c5429141cb82c639ca0b2c2df2501058e27c84908103137402e400f801e02c405b8081013a498411b8019002641c46e84081801e02dc0588013010237740b181651cf1058e040809d18fe003c75281630ba202ac0dc80de82cb0a5411b4081813a0204766800f0d6206e490e8e471d921af40b283151cfe0764702819d030647fc1b881ca82cb47fc6084081813a058c1d4800f015602dc05881b902ca44b41218019007608dc04042438156017a040c243062a0c3c75f848f13de0204728430f89f24a2c7258e070ba2060c4f842439d0e37e471e90a91d05059600986b11bd647c46f38dd3091e37640ec819d215237320b1c00f02ca3a9473480b907b231fc75185850c9e195c2d786b10dba390427c83dd0ba239e40b181d9030606745134165801e02e41ec80ab03722e040b2400f801e01c413a82370032004c121907f1bb9090e007807104ea090c172c0d7085602f2121c00f00e209d411b809d04860a56069807e848705f40b241cb93ce276c19d89dc82fb035c0ee41658c9e195c2d780131bae37ac6f091f10d76379a03fc01900bd015e8ce807e801f195c327800f00ae49840d583e31d4a39a473c8c7f234a17442d78ea307ba16140b48c9080af05f4714816500ad05f61f18165a34a052206fc0131bba0ea48bc805f007a00ec8cb8e0f145100be189830f09f61ae42e3400f801e027401792608103060c705402f805e034c5c0402f8026195c3278dd71bba378c6f583150ba2320c8f891a50b5e0b946f0400f9cfe027474384211cc6014c0098dd91c4a00bc8ab8e3d0102003c05380c31bf2026e01d907e801f3a1c2108e6300a61bc43e8875b001e469429e8e7d091a0dec29383ac801f1bcc3dd87970dde1f8437d8e870842004c6ec80d31cc639e474184f9251e05bc0b2800f1c2d020674386570c9e037c216842b0a4e3a0c2d792ac805f00bc13582691cd100be2928e7880270a540178eaf221e090c039817d0102026c050802f00260a547118e2706a2389413f835306ae08dc1ac82db004e072c1fb435182fa004c7138e230486425c1eb802f2406195c3278351222216bc830914b14a6446c8a143518102026c050802f052a0a1c21a835306ae185c1ac82db0c3a0f6a121d10f02fa020404d80a1005e004c14a80511c46389c1218071222609fc11b823906a60d5c0e883508487004c040809b014200bc14a852d1c4a0a1c1a9835706b20b6c1ed861d047b10bc30b417d81020284009829502fa443c70f81a91c664694716814924ea17320a4c43b07b102060178149047a02048a98295029200bc11e80810506459211ec02f052a) (ReplayFast.packedGroup 6 0x37c00786b1033a076401bc5d1013a00da0edc03d225507668b18df881bf09e406980bd083613dc03584f907be39cc7418e0700a609a40c180c3233e44cc0159182814f003c13c81b706a6004c3588dd11ba6029c03881d9222606746e680df05460a840c180bd136226944d691f10bf610ec6f540a7801e09e40db80a701be01b404e817d001e44440098dd704f2195c32791f105ca37842d7837681bf003c0098dd31ba209e4358819d1b9a037c0c191f1104a05f20e5c61703060a8c89c881081bf004c6e992030d6206746e681831451029e0098dd9013a17446f5408181023a0a007d10f001d00be01f907e801f003c91d80df1c5e49840178e2d083a0dec0e5923b22ae38a470f81a7005e38b402a8e2504d6389c06580a70de21f443ad86ed0fbe1c241b28373050a004c6e881db007e077c8368219028e15dc0e7815b075a12dc71841db9c4e48ec71286af1c42095c11d8a468397037c007923b02cb027493040df801e48ec00986af01be05946ee8ea51d1639e40e58c7f0ba2035402f803d007e00ec8cb82570482383c4e041cb80263774142802f1d4610bc30b862d1d5a0f048758e9e82cb037c1b9800f2476004c0b28de31c8e45341a84165801e037c1b981650396076c06a8373247639dc7438e3d06ca44a471e8dc10d621a7c0ce83131bf1072e00780df06e605940d5923b0456455c142802f085e185c30e81cb03b70c5483886b10d5e00f401d91970082383c20c89ef13e20f7c4f541cb9cee38f47598e7d019601548824165a476004c6ec8ddb1ba6090c14a831503960d94142843b005e318c62e86171bc20f7c3168c571bd210441e08dde81bf003c00986570c9e09dc06f809d02ca076c6ee4165813a037c00782770026195c32781651bc6076e14b81db0c6e169410c8289803241c20b2c00f01be02740b28277052e034c13b828905c718dc0ed4297885a034c35886af00be005400d803b008237d483584190a621132144c6570c9e169403fc07f0431076e069827706e20aba0b2d23b04ee004c6f58dd90ba20c5444881b902f9037e007923b22ae004c1f181651bba3a9473c8e411d52034c20f84f9013a31fc70c85d1118e037c7518d7b0eca1f8437780a7018644a46ff4165801e48ec0b28e471d9239fc18a809d1d9a1af41b8836318d10596007923b013a0dc40b28e4b1d060c541b181da82cb13e40b28315091e076c1b18e5082cb3a1c71e86bd06c6336a017c43924cd003e0178e2300a638bc035800f1c52390c713920306e6387c0d3836501960a240b292611c6e01c421080a70dda1f7c398910924ba08e42fc83eb046905960658e2906ca388c029920302ca10741f08e2d08120b6c94c91a482cb032c0d3806b052e18740b242978196069c0298365052e08e41718e2500e2417a171c0131ba208fc8a68dee8513003c0178e271c3e032c7148365034e0dcc71180531c5e01ac721865b0c9e38cc8ba80a70dda1bc43ef87d10e621c6c17a82df24ba300461188730eaa15fc30e8ca1017615dc3088e3682cb014c21786170c220a042bb925280bb0104836402f805e39a40078e8b04c6014c75280671c820694065805d23f6029c37687df0e121cc40b283690532187483c853f0eb2054c0e741659c8206940338e8b019639a4029826323f6029c37687df0e6231fc1b98ea50026377475484f901aa45bc72c81d306d20dfc14c85f919a901767458e41019606941b98e6904c6014c033836902ca3aa421d805d014e1074751828903ae424470d42898196014c94a91a480bb10ec06582630dda1f7c39882990c3a017430b82811cf10596033841f09f2442444d8c5d19aa08e4111905f1cf1058e140861a80bb1bc43e8871b0876098c029861d0c2215dc8c4402f80ba003c7218373005e058c7378e911c8e014c1b280cb02ca06e47644163805e06e4007816306b9076e62e8c6309f202062e88ed6805f003c1b9805d1c8606ac0338013005e378c7378e911d9a391c0298365019602040b28ec903b601d4144853906861c343dd86f32292029a144c41b07b9076e7488e470196019c3588e05033a05c40c180bb1416281429c86050a7e44ba0b2c0131bc6391c76681ab00ce1ac492a86bd014e336c63486ed02ce1f7c5058709232e06740e480cd230502067488e4706ca004c6f18373051239fc1a8831500da00ec06681dd010100be007837300ba05940ed816305c60d7c1b091a51ca236ec71d86570c9e1a7c2d78e450b0a334c6308ceb005e33921afce430356019c009836501960d7c73a8dd7239a10b429c83430e1a1eec37980a7234a46321afc0cb06ca06ac033805306be108405386ed0fbe1c241ec83dd068614e21eec05300e202ec119823922110f660d580670196014c21080a70de21f443ad8013085a14f424691a5230a37821afc05301960d940d58067002637ac216853906861c343dd86f3014e107492143438a7e033401d9183039d0b8e2898e430356019c358819d02e202ec29c853d0a7e12341718e3b1ca24a746f98053018a029c37887d1234a1d6c8c28e4485c706ac033836501960b8c6fb818310320d7a171c1ab00ce014c1af81831c16108405386f123621f441bd85850eb60eb20b1c00f06e601740b1914d002637ac6e991f11bce0d9435e8cda82c70dcc358819d05c6058c72542e38d3e)) (q (ReplayFast.packedGroup 6 0x1604236877b0fed389e28485509c43195416a4e1f8a0a1ad270ec505090504ae3428dbc824b04ac00b81249c3717ec3604e1984020b4a70bc39508d5385632e856c9c270e241db4e118be61ad2706c5511c170dd43f283709c13174c369862a9c0f034404a4e03808e102c700c383074d37fe2e0869c9bfb197c2b94df78de218026fac6830d3137ce28c85449bdf115c6f5c77908d537a610082d69bcf023c0d04de584020b626f1c39f0911378622e84869bbf15bc32b86b49bbb174c37385d89bb719742b7856d009a0e141d34dd988ba12126ebc2bb05ad37561cf85729ba71de46e8c51d1b9f1e742a14dcd8ab600a26e5c77b08d9372613f8352980b156c6024dc78d9a1f8a6e2c29d24bd370e2f586b49b830a8c1ba4dbd8b821a5a6ddc2a306e536e690a86949b6f0adc18e4d8980d601942004d83885a112405e4d7b88b2140a3aec0530eba463c88c91910012082a669c06b08421c52650c017040d32662878085017a3246036819c9907011c0494347862a0d1a640c509034131fe63f8ff7079a3fc263fc3c3078e3fca635c27b0c6210bc30a4c63836205e262ec5f50831316e05780ad0c2d315e0698c118082017a602c55900511dfe09e8145093a057a0eac23b03aa1dfa5c0c2ad0176113a5b6c0d300c11676246852a8b2f165c2ce8662968b17cc12d4b3f8a1a1ad259dc38d0716198a59cc6b90a5528de1c383a69467049c286819c940b117424149ff84f20aa24f7c6510d2d27ae21c83b693830aec16948c78a1e0a22462c0d7251122860db80bc911f06e409e4885802a017a411c27b0551206613d862f05591fce16f83168fdf18d435a47ed85521fae05d844c8fcf142c35a47e584f206ec0be47e18bda419a3dbc1bb0f6d1f7e091812b01ca0b4a3ecc5ed0d691f4607081448f9f01341d340dd836e03723e6c577076d1f1e09f80250769016e00b805a8f571eac18c47bf87020ed23dec2f105d2198a3ddc2630af6188430347b7850e42223c9c793062d1ece28584848f5b129c1da46338c661ad23d5d1c90fc51e9e1c0849b07691e96131857b0c42425410547a38e2a442a3ccc1b70f2f038409e47938e3a1adc1854789850e1e1e21c80bc8eff09848b582288eeb03442088094852b01a411d81d505290e1e1c383850cc5094e12986b48ee746cc35f476f8c021dae37d85428ecf11641cb846a8ecb00fc02d47639caa0c5a3b0c13f0d160bd23adc0cb226d0a56130829480af019402b437f80a60dfa2bfc0530afd1d6635091b68eaf030c8cf43db84c60f6a3aac06924611d4e132925c8ea301ac6bd474f80aa47623a6c6a123691d2613491ac8e7f1a9c8fb473b802647c239cc6a116711cb635090c28e4f02b48a74725802641da02cc05100b1176e35185da8bb31a8c2ec45d78d46175a2eac6a30ba91406352850089fb1a9427e416d80ce05b2104c053041108a6034822882df019c0b7417380ce05ca03dc06500f50f9e03583e6875b01541d6420f80a6083a105c05304150836029820c87cb01ac1f243e980d60fa203ec06500f90b3e33482ce88e3199c238446f8cce11ba236c66708d908b6034822c8d7f1a8435f43198d4e0c62281c6a50a0513fe35284fe863b1a9c18e431b8d4e0c6a235c66708d51b0635086c08d8b1a8436247238fb21f3238fc7d90f0d17f63f385fc8e371f9c3b747178fce1cb2381c7e70e051be63e886f88e2b1f7c95c47138fbe1eda388c7df0ec51c363ab87488e0f1d5c39d47058eae1c1a37dc7a50f451bd63d287928de71e943c446f18f4a1dfa377c7a50ee91bb63d287048dcf1f1c3d946e58f8e1eaa36ec7c70ee51b3e3e387608d9b1fcc3d646cb8fe61e9a364c7530f7d1b0e3cc87bc8d771e6438a46b98f761e5a35bc7bb0e7d1ab63dd870c8d3f1f84389464d8fde1ab2300c7ed0d5917f63f286ac8ba71fac35645cf8f9e19321a0c315035609ac1a0431780a60c5a2e6c50d2179172e215921a8b8f1a9491745818d421b0a296c68321b9149e03890ac8a4b01c484d452381aa41ca04cc06d01310256036809487e301cc1f843f580e60fd211bc071046d08c60388230846701c4119423580e208d2049c06d012502460368090812f01b404b417780de05da0bdc06f02f500de1eb803689f701c491044f78026474227ac389211512460098dea891f004c6f34409802637921fbc0131bc50fae0098de087c7004c6ef43e18026376a1eec0131bb10f660098dd686ef004c6ea435f8026374a1aec0131b9d0d460098dcc8687004c6e843138026377214bc0131bd10a563918228851317c435a42438bea095a120c2410306060479842419ea2061c7c0422b84ca032c1b2829283970b7c06f4165804a0eda0a4c7990ea1037e137805303564a04886871b0fa21d3201bd10f006d029e06f9202813709e488f40818a3a2db201bc0a7006e01c41449220806f029c04d80370101037e06f8c9902ce28ec5198a3681bf363435b85ff1b050206358819d01a6076c70789aa806f003c32781b704f21ac432b819d006e46940a485af222249842e88e631c7a37e473e81830b0a208c0be403782ca1ac4007819d014e034c13c81b706a600dc04080df1c950206358819d01a6020406fc4f9103e076c7074081816a3a0c04081cb1c0d00de00780df006e38f20ecc7530ed5037e00780a7036e) (q (ReplayFast.packedGroup 6 0x3b947c981871e9d3b960c581811e85378e22e850b1bc53b7e33686be9dbb3b747738edb03063b9276ecedd1dbe061c7754edd8316060476e5079a17e11c283bc5eb0ad941ce22b90d0a0c30fac35a505f8d061a5a7fbc45708d53fce85c876b8ed61fea7f1c6850d2d3e8e15182069f3b17cc1008f999bfa0b4a7c7c5f30ae93e062ab85aa9ef3115c86885430f061e6a7b6c019042d3dae131837e81df03bc072819a9ed3074c394c27104151c0600d8021004e414424346eba11e0eda374c0af015a186a0e4c38307e105b638481c880f7036c0c3816e801b07ac10b4003862a08fc03d816d00060034375407b8e021bfc39486e90eaa001403d417389f205ca375c2610dd53d4e1c88662841f09a41074f4b860629ca79fc19d19023b6607190e88f231b9c3c84ed78432007c05e4ed58cde1a52768c5e907fd3b3622e8ecb8d16198a320c5df0a32190432486430baa445c35f4ec9a2220a1c30946418a32177c3208eb89d8719b434a4ec186623b02700c56f0ada01347004ec18bd201e475fc5d30dba101275ec68b09553aee15f810b05ad3ae628c84fc9d6f17d404782589d67011c04c4eb186de0a2c3124ead80da01c4754c5f30402096a752c4e50d313a8e33082d2912b1a8444a478181ee1e0274fc67d1d3b15543e54e9b8cce3a5615c833f066d234e1ab836e91873a54461852111a53a5628a851d11993a4e00f82169d1b0ab41ba4e8b9ca61512740c4db1be928ce70f88c29173414c360487b8bd221ea451c65f05a522762f0885a90bf01b403882a310bd226628284d51bb11b0e30486c32409220e111881580e220544418183030e3de2441c81500da01c479381811e9121f605980b100e60d5c007487b8bc622a22ebc2230bad21e61ef84fc90ef1164236478188ae12d423647078e0e1e02439c06d003a00540378a330331018e031801d016204f4439814490eb170434d4873a18a2122435c5d30da6188a42fc5ef04b11ff636a85d280c7018c19983710ff92056036807100de3cf47c6818b1ed51ff641880631d16220c19d88728e8b155c331434d9b8e175a19cd1b30d810cde35383230f55018e74780628623177c2f288a881f721442f1886c80c720bc188886b016202cc1a68063062220c407d8874831f21e474040fb864a0ae400e80b1027a01cc036806f02ce3cfc7ce831b0e8a1dec17f885f01f6141428388b91132225c079845907fa11ba07dc06d00de3cfc44e8f8f03163db40ac811710fa2262031c31110620074058813d028a02cc036806f031e13740ac883b1d1e0d3403180fb10d6059c74040fb80de2054439887b02ce07147c740639d1e20ec00e80b1027a063c0ad8159028a136426e849d062220c40a3807300da018c0378e8d114620543fe887710e6059c0e2833706723da479d8f951f323bac07d841f0182440a451c8311d1e0bfc4514e8f816202cc1ab83709cfb20bc17d882c831f063c41d48799cfa3dec0c38f4a831f02c400e8145031e37641888831016601bc43c834d1172205443b887302ce220c19d84c91f3d22e645c8e8b866a228e19f88a2917321ac0b3806d00de3a0243cc0b1003a05140c78dd9062220c409e80b306ae3a3c7458167117221e2745ce8b02bd22e6036806f02ce132445c833f1d033a047c74e8f902a21dc0b384c910f301b403788791ee93a2e17d881305b23a1e017837490fb01b40378459098a11b443ccf9703163d1a0c7c0b101660d5c039800f003a02c409e86b506e217740c7811710bd063e43a80f30cca0c4441886a710f2205443b8873064a059c22c86010dda1bd40c784ff038a144c2a8887a90f321ac33286a7064a0bfc44c845910f23a3c6e548798aa2228c289833f0e9921d643c82ff113521ae17f881a90cf3e7c7da81831ead0c467458665003a02c409e8e87028a42ec41880b5016601b40378c9910c60664079810f10ce21dc43d887510f21164262846d0de20c4443e48678cca0bec433886510d621a422c84c508da1bc443683118d4e01cc038806f0bc20f7c7f18fa306221802748c6b303393a3e44c84c51139218e036806f0a12067242fc86310e60c1442f486385fe0bec4314e8d913a0cd443d4e8b803a02c409e8e87028a37d442446d78dae11b2743c06d00de05640cc4e85816a02a42284dcb9b961fa2741cdf708d53a067b6818b1e7d39f60c081831e5539ee0c38f529cf309f40f382189cef09dc8794e75808e0252739c6a10bc6180c2fe87f51cd91eae2f182230f5507b60f681ef0cc539c6035841f0e2939be13781af232107d60e981f49cdb19d43604e6b88720eea734c6370856113a732c0251c9641440914e638c4a398636987da9cbf1dec3d84e5da40e13fa1f2c4f907c91bae11f86ea9cb7012409346eb80f61bac9144e5987be3d121f3c5d107cd395e919807a9ca71bec3004e5180e209fc05e4e4f809a00a2725c55d1c8f1a243314e45854217d404382589c8715cc2f885f3013101fe05d80af00fd39060d880e9028938fe24d84370775384e2188e128c831bd43fd87910dce17ec2ea86410d7d094612882b1819e0252155c2b1015a0aaa6f3c50f1bcd38f613c83569c77139c34e4e0d8a0a383271cc5091c2127b64f6832b18b138d622b84af08d938a622b8e289c67115c257851d219211b2718c5451c571bec3fd4e29895e) (ReplayFast.packedGroup 6 0x2d762f285e716b94a7638f878ea53319b43398c4ea52f0cb48a352958cde36e2949c04301214a4628c8758a51f0cb45a6528b865a2d2a944c2770c714a1e19689c4a50b0c9c1968b52a5071a242af8662a427484c67052818086033c0484bb98a4214646b3492d925a0c245dc52798cba194c93c4b1b97720ca458d527d96320ca45db4ba7974e2f0293cc2130b5d36e63328db89c1b138c70652778bd6155c2dd856ca4eb19b43378d20a4e31a1c331526f8d1243fa1c8c5eb072149b619e8e72a4d70a7c1b7445388a63b0a88bd221222e4992934c4591367115c6ae47058e0a26cc19489caa4cf0c9c197832d1371154e2a9856ca4b710a492d493397820c2449952658c0619d435f526388b23a0a92fc3971d0549761948600a4b7110c1f9525981ee24ca92bc4c91d85495621483f2a4a7006490b524b8a3a1afa923c68505e949162aa86030b0d37362ba856f07463732921c6fb0a3a150a91ec4df0d061a6a82fc5c120bd48ce34188749d07199c7415231a15e0dd2903d207178145468a88b22a45f011404c4f53871e3d4a911c5d30dce48821c8c02700360e42910c5550c06175290dc5e30bc22c4a382c33106562c420c8c64d00f21c140c8509580f21804201c6ef08050e461c88383212948661d38572a3eb011404951afa32e2f648fa8cbea32f46bc8cb5215860a2a92909c2f7188d483e1828af4a40f180c5dc5201895604d42794f85860a2aba7bbcf771f0a060c79c51ff8aae16ec2b751fd80ea09726fbcdf708e147ee34385a4a3ef147474551f585ee30d28f9c0d706e547c62148450a34302b405791a0a3bb02bc88a51db8d0e16ba8ecc2fb1511475e17d8a86a3a3148427e51cf8cee14843ac51cd92660c045cf51cb885244528e1c0252229470605c91149ac7133c25e8d628e8f1d1c18e51bf817204f2632c32118c945868b08ceea3771e346e751b9864e0c8463351b7804a006c09351b5860a2ad28d8c305060e253a8d7c30505f630524a9c307060a254a60cc2fb1831264e67b8303132546b62318028a34f19e419e86c0a32f2ec417f8b92972f465c5db49f185fe2e5a4e9c9f113a520f634384aa8bb71a8c2aa86750bb518ee41e863b0c7a17643c88502907b1f8c6ee878b1079469632786b483df07bc0f0856ea347488c35a51a1846e009c88a464197a219045ea519f860a33c28cec65d0ca212aa8ccc5b90d2916ce2ff85b30e71465e17f8b98a32b1bec2a4518b865e0c9c504518993ae0cac5df5187886a185a320c64117b546160e28190a11716f4845518393de15b28c0c5bd216945fe33a85ff0d7d19065eb864117a545f606b82aea2f72ac417b8a88a2f30bdc54651778bf6180c6ca51758a321474696516d81fa03e4479516b88ca198a819cd4d206634d28b2c5211ac1458e17b8a86a2c30c14581515f8f161e6a8aec6330ad9456e26284709b6f0c846db5159860e242a391c2b51d3d176e39185da8b0f0eac2c345db8aaa180c2ed51578a3a15128a7c6f10fba3b0a8a5c3a30f63080c2b947238e461ec28a4c6650cce2f62736c5ff1cd937763518ddc93e30c8419789f0a28f1a842fe87d51d852e864ea8325175127264e48ba1064a272a8a2c2fb227f0c1c47c5139850218e289bc0fd038a3e0a899cc890c06323a819c6032065435e190832f064e27a2813c66d0ce62e7a4e4c32b063e27225d3c2ff173d274e5d3832513a5407e35086a317f53cfe2848f3e80070994001477f83721dfa737c0531cdd3d2e0659144868f09ac1a343db81920f6a06dc32521ad00d606d80349d5f409c80f46418bf619020b9c1ad02e539a61848f4a83eb00c40fa4e3781ae39a2716c0d7249536262f28d888eab09ac3aa475381961d4a3a8c41d0ea11d3e136874e836b06d40bb4e23836e3aba393c0cf0e4d1e9e033806b1c5e425c71680691c4a48ec711925b1c6e195c32787a6a25f05ec0128179017244540d9800e81e306d407841eb8b1a07aa44ec5e9113922563538894907b192428147a78b0a16bc41e4437886e1e9a896c33306e544ae1458372a2531bbc3e4512784ee0872890c1df04354476106912100b144360a187d102bd442e0688096845708ec115420983a60822107c1d7041d3e5e024812893db27b418f832513f539ee197833116411bf637e8e7b1f2d44262828484a20b19ec33886771b59030634485570b4900b601680c0a20300f40708157024543fe331838721cf157c01449bd8cda26f435f50dd870241aa864c94712660bec4c950c38b1e27aa293c1e70a4d395e13782df0afd03060608e5700b103c607890e89e87053c06380588c2714247a146118c2202ec30941eb8ca2195c32e81eb04ee086234fc69f0e3142f625a84bb09823522394c5850e5142b628781a0a153142c244509b88b211aa6f5c7d508b237aa84cc1d31ed5394e72985488a6b153429a454f8a9e1ad284ac2070ae53d1e23386628dfb062c0c08f4681ff14346ec4035806a061c07f46f98df21bf2849c56d21231974244508b8aae15b2818c5ff067a39b2811c3c507963c0a80fd031203e0f448115031879a0f3c818502787860f241e39026a113075c1bf4f1384d2469a784cf13077e3c227a7c3bf1ded3d0e2f786b4844b08941ee4eeb806e0fda773c5570add1d5e2e185570ae516b603387568b5316b432885a89dcb)))) (q (q (ReplayFast.packedGroup 6 0x4c0c61a539ba5fe32fc2618ce0a5ff132497f53899aaa130c6d152f5a7124bd26f5ccf719d6330466d8deb21b13ebe1b083631f5d4e66488830314e94d4628c8aa89a7334bc2908d3892f34d444c0852112f14cd626193349fdb261c28a897e9f6f147428c8ad49f633ec41b083691f6d3ec67f683631f6139a65598e69121d4e5e73488f6a72b2acc54582fd121d4e4e184939185fe23e29c7cb0b271e0c04488538f98460c244a3538d867a0cec60751b5961646d453a538b98f2321463790c119194e2666c851919c14e1e16c8950a70b4b4c52e8a6105fa23da072c0e501ce198a9b4c66d26d14e0e18285b915614dde56884b115bd4cb62878c5ca60f43a40cc517994ea45e455a52e1a5c229aa97accb119b2430465f520f860e4bd25dbd20f15552ed65db8bb5175e4cb45d852f98bca382297bc66f1ad9255613d82ae92a3253c97c8a72929f4bdc98344cd92aa32fa260c4c1096613042668950898332d4260894ea6eb4ddc265937492ab333425a8954a7031324269891492df1324269896e92d313242698968a6ff12f4269891696cb132425e8b649a67132425e8d32a6fb12f465a537b899212f469653798d0e169a9bbcd35097e25ca9bac4b112f94dce17c890e911f223c25551618cda19c46ba4d6b8a121ad25ffc6751ad52fe68b08bf89327264c5ff53718caa1a629b7c3810771125633b849486ab09e41aa536d8d12169a731c5fb1cc63b0a2c3c5f90b0d4dae05792308d7f19dc9ae86bea6d319dc33c8c3aa3db47b4312536789ce1a629b2c45908b634d2222c445087a02f2965c6a325954d8e343866321cf15748735361a50600a224ac78308b6148424a4bdf897a2f7a9afc39909114d76905849489ff192c27f535b8782124a992caa905fe2a0296ecaa505fe29f2909ca7505f62a325d3cba705f60c146114b5f96be4b7260ccbff19ee0bdc62a49f1a4262fca388c711060a27c2388cc1917691b8e38886e291730ea42d247c191721f02945c4d70d35397633b845b0a42397485c51d187be474293ed28b24f9022e04590aca2ef45dc9928da08e471a8c3348722987330e417c8976a6b305840cd4e319c6242e296fc081065a4b7a9abc39508314d5628c851d1ab54d4e6c885c71ae9020628c8080a6a3146428e89769987146466152d3a5a60c0c17b88f89ea710d47a991149af735ec3c8c7910ba94d3e1ef83fea69b066c0ce8043024d4d2e17b8aaaa6930a140065319a63215b29a3c67f09294d165c58e2916dd497635185e324b94d0e05c844ca683118c834533fa652150a99ed29d208d4cee730862a97ab10cc1f94bc388c6198a320cbc317a22f541ef8640a673373c5e653378962132c4bc5335896e13444b453338232081416b4dd38986374c850533181e60b526e7c4c31b9d4cbe34b869d0d0613aa996c51921830e5c26190c121354cae28e917ea6531bec3e45327851e1892365c6cb0f814c962fc8d98a64702540678374a6430e5c850531f8d4617f298ec5570ae14c6e2f591fea43717ac2ba4dcf88b20e5c90d909b07be1de45f48dcea6330134103531788b20f7c261921b872e11ac1ff8cfb8dba1df25e3c39724c52da65b485e90bc22cb25b4cc290bc62ca25abcb570bd217845b44b5799f6178c5ab4b1da4362f1c58e531588b24162989c5fb0c454c4600c8027074d4a8e1cb8ca89c8f190c7414d198aae391a688c6a325452d6668885e10bc62d625bdcb7b0bc2178c5ad4b7b9a3217a45bd530f8b6e2b2a986c3971a3d4c2e1cd8572a50b4a145df832916414c2626592f2a60f297417f8a60a60b133c6a553038986311a980c2fb15054bfe2678cb8a5fb35fc22c8d48a5f74bec5f984c317b14bee26784c917a54be654582f715654bde18282fb14f14bd618288fca5e7262c2618972a06713a46a48d5520663542975c4571d054ba697584c3099e4ba2977c5b9121942f697584c3099e25cc85e8d34a5d74bbc26492eaa5e339040cd52ef9a5e12f46a452ed876a16a2975c4b11acd4ba625b8d34a5cf19b4339866f18954b96286811125c7139424286531d492fa65fd851917d146ee2e38515237514062a1915f0a012fde2dc85b517ed24a626884b712514b8696f8bef0a2a2f9296fc51d0a322f7296ecbc106522c8a96dca610652290296cc5b914e12f1e2f48bc6a5af134c25e8978833f01bc036819ea5ab156c0f852d391fa0be453c51bfa37e0fca968c6a50d46362a66ac6a50d463352967c3df258d472e8e58418a59b09d4118528b864e4a2a965c7e30f164162964c307128107261cf81c8a54f0bec9534d2789ca1a725c3cb870bc2178c5b14b87970e17a469352c78a2a46ec82350c9860e4322962c30712cd2d7e193832d16a92d765ae85e10bc6177c5af52a1899e150a5c4d2a10bc6177c5c44b85970a17842f18b60970b2e142f48d24a58716f484252c18b7a1a6a95fc5e30bbe2cba95ec51d09721dac76f512d851644b295dd1b31dbd4ae608881a09a232dd42f48d109987147466146eb8ab6155c37552b7885e114295ad05324c94ace90982fb060a306a958c213255b16ac2d3843907694aa617d8c48a54f0c1c49e51d188b64742952c5f121154a8e35086a51b19348e2678d22a4c71a9493152a19b5e179c5c24d238b72451a5c1c51d21b52d765ae8d230bd22e0a94fc38307e9) (q (ReplayFast.packedGroup 6 0x118c7038ffd069e434c15d868b20664bcc4b7866306120f7411188fa9ffb4e6c7fe938d27ce4e529c6c2ff252b132453e4ffda5d2453486982bb219e1a2c97981930cc60c241ee831306860c5447d4cf1804e006c103914d1c0e33c47fe9295069d405618487391212180c4854ffd804e006c2d88e07040e4e347fe8c1f27ae2d4a60fcec30fa6414c70189bd21aa4e7460f4fd5a02a0f6c16f8fd4a7cf482432d90669ffb143c8a693e687b73c647f28ffd07b63f529c6c5b1229a4fa495a938d0626419a95acec305fe1f4c54293ad256a2a1a9f4d14d252b434c279840920cd33c668885b127d233c45aa8cf718d233ac2f1832325294fa6287939f27cf434c27984090c654f2e1848910a73f2c2c8d5c2ff151943962f18b049bd74e7c6f547f181de49dc8a685eb0472023c3f893cb0a1235ac32b857307ea093412790e507ee003c1ee83e109220d3c8a9826120de174416d83d907d6075c3a791ab04514f2e0778f9d011e03bc93b8bb7236a4ee49ef830525f64f72787c3c11e1d4d962d893ca93674d944d94e3fa6ca26cc69f47f1811e03bc93b914d0bd600942ac8573040209343f885091ad619641f183dd236a254492a839321ca0fdc00784910ba2448c2208bf90776485471f813512dd38fe2048e3f0e764f7495147f18bd615640778573040215b493b93890b62023c3f84bbb9d8626f43e98bbb20a63e149328aaca7bb0c149ee8a6f0c0629b23f8cbb70fe24ee29e5cbb727724f7c9e587f0a77346d45db92f5242a2aa45518e0321811fc68da93df27ba3b0c18293b90fa62f9c19d87f0a7bf2b445fc8be995d64c5c5604be797d214643018be6a403480431c535195a2130c57a4e03a6a22aaa077c04700da17ac07791ff0b764f7c2848775010607ec12782531c0618e4912839d0c1e00a405e810902e9380e701806d0bd6020c12782530c72037400753e18caa0aec9dd800d070216aa9efd3df0ee94f1e83493bb278d4f7e07785eb23fe023c04181fb27be4f829f2c68927c74e0433153e18b76113405d842b0b52030410b5309a71a4c229efc60d08994f5e9eb8cbea7bb4e949dc833b0e714ed6646851d18f935769da8d5ca7b731a41118cf0a7b32a34550833515694a369ce928d14f14f5e6108c671d3633ba9eac2b7066d4b5e26792d6899b13345535215a42a29929e9cfeb1f8208ec7ed4cb7997e0cec63c4c7398e60cec65b53d181da198a9e7c0ad01560d4a9e6c33b1ce54f2e18292faa79336cc1118ca2a78f041c16a53c1a78229629e2c68b22d54f0e5208305148d4f062db8a529147228c2b753bf8ade197c2ac855b05ae4ef60838028a7770af415f8028a1c70e74871538185824ef2872d0e50d6903be0778774a19b04e48668ecc8eeb011c3ba513396fa130c5b544a1894212643315033a7024bca496cb7d0a322dda077c0ef0393380c21481c881df03bc2b2824f0ad207ec1008083011e011c03685eb226625444969033073a40f681e93b3825a00a281ec4f1275540ce5db91b5072a0e9c27492e9070214cc900844d017602e41a9903d2766374c9879032a07b40f480b86bd20754806217844c925b17ac496845d1bb524b64a8868b008e453403693bb24020e7485d8e69241e00a449682c30b6e0a5c33152018d160e9c1c09200a77b0b0c01453bb885a11329d9cadf0b6e2b629cec33d067e2a3a916c285043144ce6b5863921cb439400749338326057a077c08f253e03ba266c30514cd03be023808f099a453403685eb226624cc1ce80ef1ad612448718e69241e4e5c5dd50e3823a4eda077c933226603bc286914d0bd648b4871811d1cd22edc267938788121ad2916c50d0bd611fc91650e38a1a17ac91640ef811e020c2f5825701de07bc9ce40ef8bd6095c499839d0a1a44cc023806d0ac2438c117827f275600a4007847f09e203bc7669386a1c71434041808f0c661134871800ea613319c19f8c20926744cc023808f229a17ac1d3802712664ecc12b9309046e35ac13f800ea7670a7410c8eeb0d694c26023808f074e009c04193b29abb46d44e0938e9a7314746ae4bb5a2ea34e2499c08f0a12065c16c89331cd2483c9cb8bb4a5e74c2497984d11a914ece12b939d8fd608da899c5eb2266095c9ce850d022248b691686b482eb05d40cd522d801e48b40cd539d8bd644cc12b829d008e023c8a683a7004e08647758d6b0d6a45340cb938719bf4e740af4cdd99be180c66e5133808e023c2f59133017602e49d98236a7730c1452f5133a26604442869387033603a409890e8a76f3aec16b82bd0051481e6ce8d819a3e0f7c6c05133808e023c04185eb074e009c11b827f001e35ac2264c1f983e180c60e4bbba40e2eea645d1331915325664d860319292ede5db8a6aa76b2f048da53178bc24c5a266c5eb276a095c317856f0cae156426653b58bd60a040b18237017210d49d9c0271b92003c266cb3f074d130626084cca7631a2c23282c30cc54ebe22d852121a14eb6540851915054eae28690510052042424253a9a74a4e9a97ad2f519c14e9e2db8aaca74b0c149d1c5b714d94e269cd92fb060a4bec56884c3176d4c169c484c926094e8663c839718dd4e7e659839719812f0608782d89327198417a4933978224cc4c94bc192ae33dc1838bc092670c14499539d89e64c0e09a84e8986b) (ReplayFast.packedGroup 6 0x1f543ee80f30ef21bec64589bd125a1ce2645c2bb19ba150c701851911363b2a63ac5eb24ee16ec2ab8687074e376c9008663004202b49f04c73821e2dc40d8819897e7434c4884b7f929625bc284850d032e17ac8ff8bf327362f044e08b7e97e714242878be70b6235745e089c1272a4ad460f492d97e624b462f4bf38a3231cc951915a97db02ac9a1494b92de065c284850f0a1a17ac4a586d924ee4d945f3d2010dd218e24a5c50d12de065c284850f01de17ac8ff93650bd647fc28785090a1a252c374920096ff4e349794b77809a15b25b9c4c9261d2dc6904810f057e4c1a4ffc0b7246924b65bd892c92df065c284850f0fd91b6602686d9074d208e9e789fe8fdb035c3f647278dd2208a122c0af0551065e07781970a1209120cbc0ef032e143412246eba22644ec11f83dc832f03bc0cb82448bb7078411a4245833a06848f1837083c7197c0f19318832f370428781970bb64c1435086eb25e640cc264872706ea0c8c33281f3051625bc5ab822304891c9e2678c748dd7176c974837106ea0a7c09a911e8bb7143c358819701de17ac2ed81fd040a1c9c279837106ea0a7c5b882d1020e2dcc1a586371bb61bac5bb83708dd715b42ac86eb211e04fc29c8ebc96ef08141d382f1070d2dce1b88375053e143c153934306ad2dc60cc90cf23f11c9e904810f057e2dc22edc50f032e17ac7cc8b5b16e6396c0868207247e009c2ad83f5074e49dc2b685b106e20ccc2ed8727191e352c5bf92071b3a4c341118fde96e7065c5ad80ef16e306648748b6783660dc25adc0231941065e07785eb032e1ad432b857316b306740d0806f222e038c8f1804b001e2cf61c1802895434bcc2678aa092934fac53a41978bd6065c1ba8637114524b63328ec3228e1f543bc832316ce2d6c3b38b708f570fd42ac83830ae5065e28785eb01de065c8ff837106661eac2d8894912951eae6888f99125a4c1497d87ab1b2e2a862648ac88f57133c3d584c31a7d24b67cc85db15ee1c9e5c3933915422c149ea8a5a8bb73e643938b7b125a366c6468b7d0bb62fca496c739228e322c59e8b768e4f34447cc8b59170a24b43d5872717d92d6676187390fa6414c86a851917ce2d6494b8b729b2f44cc6cd8c8d0bb74bf468e8d971afe088c15b85da967b0cb41908b3c99e3355473a8da297db2f645e58dcf17d925262f591ff0dd2143c2b785752402156484f829f074e252430d4c858032009c90c494b8a1e17ac2b785750c72156484f80d7089a0e9c4a4c0b900964c1a393cc851b160c847f2419785460972077c727032e03bc28491c1008a080467841978bd6143408e86b50cb2196c244933305ae0e7c1008e0681df1c9c077914d032e07f410080450bd64c8c35a865b06be08d490483dd09e61024979903312de088c0a9894b098a2522991c06d0a1e0254055936a832f1c9c0cb91c18bd61ad432d82d2832f065c16c4e759b6634ac98b8d928bb70f7c2ed47278bd639d428686b50cae47046ea925501de17ac28686b5001e195c2b980471baa1c9a8e0c0ef0bd639d428686b5229a01146e08375040e077c88d8eea9ceb03bc2f591c12646143c6e08375019e39d431b85748f572e14496851927160c8c3ac86450cea1eac6d2533997b64ce45f753eb860e2442991c5eb238203bc35a86570ae637043ba51c181de01148e0850f1b824c8a8e0c04501de47046e08cf0a38303bc2f586b5008a470492a800f0e4f1c9c6e08094a38303bc2f586b5008a453404782070046009c0ef9117238210249748371269a04d40db9124a38313a4279813506e20dd489291c11dd54fa613f823696ef0c8c58c492d96c22ddc5b5892d21812fa65688be9160508968898224a76b17441145117804e008c874912301721fc688a800e81df03bc3f8850d222e047424493418cc20b5288bc7f10a1a03bc93b806d0bd6445c8da8951276a122432e8573008a4d029dac50d022235ac32c8483095a4ed29a0c4891132122c329866108c2414427181df22930bd40db813ea22f46d45db87f101de49dc8a48111222d452673484cf2769445e3f8850d01de1224230819b036243a27f2c2b70f552f1e5be8329178d380e701830912f13b2e7f28eca978f34746a48d7f0bd22f1a7f2d3c5268126ce26492148fe326cc07785eb0fe215cc32b8d6a8fe326cc3f8804519e12eee52c85e3222e2bf25bad3dd17752dce5ba860316e53e66334914897ff44145ff4cf18886381a4d9c0ef00da17ac67889b31f324e224d9ccf101de01b42f589b31f333e6402293c6936725448da87f101de49dc8a685eb1fca15cc2ba855b0b6208d49da813513654f5e1418218a76b39a49ee9241a41e29827f2c951176e33c43f880ef24ee453403685eb008a081c92093810046156c0ef856d0b624fac4d9868b026a198c64ac4f3081126ce8da8bb709d214cc4d98cc317763f945a993d717f126ce27491b5176e4f747348ad113664fa419d93b518fa325435f53eb92a246d43298467026a0bd4734833327ba483c5dd8be70e714fa68da93dd15a22fe49f480f302bd4fa6333846d268a1bc492e53e7850e186a9ebc22318cd4f269e48b8aa79b328c19a8c54a73b199417f8a4314ee2a145438ffd86524f32765c2bb1d9533c601387f1003617ac07785590ae6081c2b69277229a08d467892e92736))) (q (ReplayFast.packedGroup 6 0x65c07792b90bad1b3e1fa800e853b156c0fd856e83df004c0cb80ef0bd625440f791ff0b76155c34481fb0d9e1bac14e82588dd748ec60f85a6853b2fcc93b41ef8d9e110c07781970026175c36789510bd61bac14e825904ba01c40f78203025a2f1c014429d832e254436786eb01de004c28785eb053a2dd4642825a96eb07bc11b46eb81de004c28785eb0c6e096412e8e7903c2158c2b482371b2e09fc90e46cf832e175c00980ef0bd61b3c12c825d03c231d45ba86ea8d9f065c2eb801301de17ac63a86cf16ea321601793890bae254409a84e9270d31d60cb8509176e4ee474e8305242a29a4537931714c5307e307823697e7143c5ac87ee824f012c0934be7977234e46bf4bc3a79a33da5bacd6b190206744b78101224602e44d9c3f3001d1b3e2f5825b0d9e26cc0f780f0936717ac12d80710ac232148d1494b8ab632123f5c46307251bae12c82370db302b43f546cf8bd6096c12e8573053a156c11b43918d162f0a11ad10525ed03c612d825d053a08da009c1970bd608d400980f124ee47fc2dd8557073a0e941c8811d033e4f1a1c8c9510bae081c34490bb256103c60098cf1002608d407785eb01e20e7c20c83910d9d175e2eb8e688d9f17ac1cf91ca81e303bc0cb8235002646d407892b91cd10f5628e876e81e30f545db80f10baf4904907939681e304442718551033203c424243d58bae490485d83d48baf133c3328e7487ab133c9d38ec30fba1bec6618542802708d40cb80ef002649dc1ea86eb0d9e175c1cd8be717e64e522ebc5eb23fe49dc02685570b76427c1d38ddb00420e042eb82d52412307c8f2939525e6102493746cf81de065c00983d524ee08d436786d907362f9c5f993928db31b3c18480ef032e004c1ea86eb0bd647fc93b804d0aae16ec1d38ddb00420e042eb82d52412307c07988fb1222241c4808e5b067638a448145d78cb6175a367c0ef032e004c1ea9277046a2ad4367839b17ce26ca367c19701de004c1ea86eb273617ac8ff9277009a16ec84f83a71bb600845ba90d3057649bc279864ba0da10222ebc65527c2183c2d243d58bd647fc93b804d0aae16ec4a886d903c6081c344821307360bd42d392ad0276183c1a94013846a065c07780130dd61b3c2eb894b16160f545f984f3272a33a486743d58d9e2e14077819700261bac96885d7129608d41ea84f3272a0aec4e090cf17ce03cc8f280210ab210247658c7515a20ca433387e90ef611c423693a10c96115c19d83371add0f5600982350bd60f524a5c94b21a64bca2ebc6cf032e32fc5a98cf70cce1a846778c670bc6175c1918dc6977708149e346cf81de065c00986eb0d9e2eec9cd46cf8d9e2eee184866500262eec86989091222242c47a8ffd11f52eee9ce939e8d9f03bc0cb80130d9e1bae2f58d6b0cb64ccc904906d06a21bac92d800e8d9f004c11a80ef0d9e2eec86990cf09e633a68f2840917ce15641cd8d9697cf27040fe82bb2666322a5ddc19716eb2ad44d9cbe7148d1b3e009823501de06840ce810717da43a21ead2090cb61ad2009c197236a25447cc86a100264e244d992851cd22b44221813519d1004e5ba84430bd6065c8da823500264a145688bf914b22b0457583df1775004e8da921527ba4e9c5518ec30fb61b3c35a839700260f52674ca59158217a430086f126422b7a5ddc6a11f3217a430086ef072e3b425bac197236a08d407785eb176e2dd46748aeb17f22b44942851914b22eec2f183d726ae498a674c19716ea3a722ebcce916a6319c30185550bad3a769ef8bb696eb065c7cc91b5242a4f7455491b527ba2edc33686a108b214645ba93c114c22a3c1918f85056e2ab42f18e9c9ceb4e9418292db1482298c2f49146991706840ce81071915396e34385eb23fe49dc02685570b760e9c6ed83b1095647ec3068e4b837214e2701c2bb1c951bae41186eb07c137ae264937c9b9f133c5354d978bd645726aec049040d34fe1f086eb06a133c62f58235023a067c69f8cdd19e134fe244865d19ba12242b9846120d133c61d293c721c533761ce845f091132862f485e319593236343916a991701bc0144c858bd6321263acb4316d62df45a9833b268931ce2f48e52983f48242794b3d80e62cf25f9c10f03412fa619d831a97cf2abc5528a8f1d3629e2112c3e1001e08941bb453b885a14ea154c0a901660aa25e3c55922a92dfe2db8afe96e309d411949bda6f24bb24b7d2270339091605d82448db317ac36c494ba71a4d42496c22306311b6693b86d923fd08d628785090a1a1ac40cb80ef0bd625bc4a58b7f040a08d49748c7517ce158c4968c7325e524b6286850927364ba43588309271a0aec86988011d9508d60cb85090a1e143411a8cf125ea2fa45e3423592962dfc0fe8235040a25bc28785090a1a1ac40cb80ef0bd6187449685b11bb6480431c8be7015202b405580af01aa4f3c93b855718ea4f849e38b710a7213a41c38e4b271e167c9c98e031fa924b64a58b7f03fa08d4102896f0a1e142428686b1032e03bc2f5817f125a49dc2dd8c75213e48042748533015602fc9e78fff1eca3efc7f3903b21d2405c0d480031f4d24b64a58509125a0c244de8bf3273d26f618492b521a6405419d88fa925b2dfc2f585090a1e25bc5f385631296065c28686b11bd6307c76190d3219e) (q (ReplayFast.packedGroup 6 0x9061208854833f14340cf48119e8a205c1918810901f203c25984c51179203e45884b91165203646188ba901302d4059861a900f115c259846c900703f47bb47ff80da01bc0cc880f1056220c420418b8316210a37ec5f127f1062e036818b002a007c01086fd1916143c28480b50152113237ec873031519268678e8e8483206c44f889b112e221c11187fe83171bf49f9801d002a062c09088128317062c2f586fd11921994756889510f609044018817103a2094408822307be0c8c40388210fc637743c586491d7220a2403c07100e63ab44088825102e088c73f88058bd6387a401c07300de2014524885b1006214c1ef81671c5e3e540e08e1f10b12016039806d100e202403c880d100a22441ef8f511c0a070470f888c901b01b403781670446480c79d880d0382387c46748099112088c454480780e201bc3ff8889100e059c7128f8d0382387c45347ff80e601b4038806f00f23d5479e83df02ce2242120c06d00e2202440f88a510ae01e44458f491bf20704519418b8dfa4fcc00e80150246204c756818b103e215c445881483171bf400a801d024601cc038818b0ffe205c40e882510220f7c1118f8702963eaa0c5c06d00de20540c5824110ca22d4454889110b603dc03c81671e3d21967b883df1491204e434881310ca21b41ef818a9e8b0cc41928ead10a51bf6464844310161a3c2f6844300da007400a806f27f2048c279880f0dfa3dd2120c809100e0f7c406418b80e601b403782411ee63e540c58f449ee701cc036806f04823dca9fcc50b073e34e29f9d3f311914fde190832d10a54fd634785d6a7e70c1c400489d840e4c6a43dc87b113a2922421c8c90b72210a3c8c3df0bc21e4427e53f18bea419a9f7c6550cbe16928fcc0790809232642491f90b621a5c34180b1003a0512445c88b044623227b8c22311160f7c4444ee59dca3dc2442c0a9110937362f88dcca7db17c42b650918a160e7c8488dd4a7d71a8c2f085fc8f6317cc1d287b0a7c3096c9efc0cf01254f762ad81fb1ba94f5619885fca4ff49fc14c53cd8db601629e3c41119054f1601d815ea78306ec2a853b9942a03e44eb4fed8c1e18e24bcc9791fda26329d2d219224e18e29d0c5af27420b9c33141e9842e07a4169449b893613d29d0c28300193b3617a81b727a23b3409f539f808602629cec2bd05a54d762f982011dcd33962f9856e990b142c1cf848298c3321401445878b6a161a5a6cb4d19ca088c63042258d5e095c11252fba5f649ea852c6710a2a429285cc67726ba42e29cbc4570cee160428e84af26b90336271848a807700ec066538f808a381a9c6c7f10706003a9c5c8990a0a13549bec04b090542ce7fb8457216521e622d8878a6d717c42ba53658a1a1222675c5ff0cea42aa4c9c653132530766758c61067e30729abc283042d4d461408236a68b10ac1dd463b8d4618ea7c8c6670bf93d36270869a9e833d040c381811e993d067a0818b1f213dc67b88f2ea687035499cd06b265b006c02f4f759e663dd40c18f829ee33dfc0c18f70a6473cb41df8f2e9d273a4c05e5319850e185a983c02302414bf60728120a5f749fc14952f7a25e0d0a97ac6b5081e1fbc06b844ea5e702ac05c844ea5db0ae418d52b5873a00a2959cf291e460a5479352a381a60dd294bc0d500c149be2ab85bd0add079e0f3827d042d45a607091690279499e13b82ae80b7050c0a080ab00b510c621883890779490615d804905a948fe005801106fd255e91f8ce312ae0704505523fa47e28c40df898ca47f071c0e288f283d707ac73b8572a46b109c2a1460b884e182a913c5ef04ad48760708140a4330a1410e520f836e050a903d20718260c145c8520785fe0bec5d75201822e0b628ffc213040d47ee9dd802902060b528fcc5b11fc547b62ae83b10b55453e22b84b3229e11b28e0c11d219d3ac619987c31d61468e8968e1aa3170d241b742c988ae0b228c4c6a1067145ae1a5836ca2bb29b48adc2fb150945562fd866d06e20ccc70d87f90da647b28a5c04d167944ee88f8b012267179455e511f8bbe178455f511180e201b412a882a83bb03540dd81dca21301c413e80bc8ebf1de43af51058bda1f9a2e3c1670b8d438e07e84708daf1b5c34a50338bde0a8c31c502f8be642442b95015a31646221a3c1ab068d3c663418f189ffb023c9964705a4ce1c127f2c5f5229537562f88dd4853b17cc14e4fdf8d0a4d9a762cec52222425c0074e65804e399274fc6a31d3d1d6e131875a9fab1c7436f8059000a082a1f8c44307e13efe01f90c69f5f0a8414d80bc9e37012c84f81229e33136c34d4f0f84020972783c0d706e93b4602583a69d3b0afc16a4e7589c64422734c3250bf91f2e27185508ef707142a242c98fd21dec2368e8305920e542a987ca9a8b13242678d449cb7097412d829b046d371e480830714c9365e28c872c9aff02dc05c8616992301bc6484d3980da01cc20c4cf19d5e3c1c7878f1a99d340ec81783c91e3132169c093c498eb0ecc30691fa819b033404a4c358ab20e742b64bff9f5e3fac1b48fb4800703140014b97a5662e5a5f9c5750ade15641d3480b899e134c4054bc78cda2ffa2cfc59f0cc51bae22c846e83df144c2a841978d1216aa077d2951869004e07785eb0026065c10082d3057a03c20cbc1ef0a1a) (ReplayFast.packedGroup 6 0x3cd27a8cf2504d23c9c12f8f4b804608da7a4c43522293d16160927925053ae60d38f20916709d475c48858872016413d85238f7e005483f42e39e42035c03088531e6a06a402c88851e7a3ce4213805f0036315c79691711e4618dc2bb82e31e4a074c13888b31e5e0b942158523076a09e429f848d04163cac38e86bd167122ce1df815b1e650b8e06b82e311653cf613d91ea9c5f3c9c0e88c0984da4ed2429c42d00b2214c8c98f3290a743ac991830b81aa129c99c426f80b2097c13387bf1e5106c67178f22834715dc30c40598346016476d80ab21d645bc90d80591db602ac02f801b002e45bc0d180b11b9a4bca0d1cf2106163c946f681b11e52098c06581a2836302e405580b70c6e0ab4228905d25e5068e0dc8f350412068c03381b11e3d0826211826f1e5d068e02c8edb22e23c8c1858f2500a6068c902911906163c940db8f2b05be082202cc0591e7909be213841f1e723024798405980b23cdc1858f25034602e4055826f036206e478f8f351e42019c0638e7f10a63ca431b83631e8a1c240e7853f08a13d161858f2500a6068c73887151e62109c2118f391e5e30261c490c290a739fc79080c703623c7c03381b91e6a016479b81a3017202ac1b28c09039e14fc228830b1e4a09bc02981a30c3a18b43a98f3910a61cc2604ce7f1e42031c0d88f1f00ce06e479a830b1e4a09bc02981a30e121ab438a8fd5084615dc6048f2e9d730924716405980b20fc60638f2080b31eec73f90971e6201ac1858f2503723cd41f881a31e8a0f3c93d80591e5a3c8c00290750aee0dfc7b582691d713d16035830b1e4a474c7378f3d836e3caa79dc1ed046d0fc605c80ab03723cd4211841f1e5e3cc41c483cf1e5a101c5f683f1089d302620f8c08917b02e405584509177098411d8f4a8eab3cb483a8f2e8d6f03241b0826525f608e445e430b86163b6c45d813101560182185cf21029e3cec79080c700a206e479a81b11e3e06dc79581a3015602dc02c86db0dbe1b848e991bd0d5a1adc368830b042e079c0e881df1e4e3c8c11580df0eaa3ca42138239055a18c479c430b9e4206e479a81b71e56068c16d813b0262240c1b1830d0616073c163851d12913cee05b80b11bda00c40198f231e5a077c10c82170d120bac09b88ce9d733ca491c8f26917702ac05b88ba9cff053c790449b884a109c2108f2f1e6a126c7984e4f8b221852717c5691e591eee1e48f2e8f13062c05e8e5104be0a0c13c8f271e4a3ca40eb878904161c8436483cf0f763cb42e88e2587de3cc2702c439077937e60db814499630f2476d42e385da0b8a64bc2eb0cc60e1c076905108cd312e91d8f26917b149c45e4c1da2de3c8a60dd32d20dd30267098f3097870f3c1db83811e591e260c5857d0af63cbc3c48f38975f01a40eb8f6a929b0bb479545a18b422532519c2ed028a25d607593d092cb12340a2421fa0ae087c4a6cf2f0b2223261e48f368f7f034c05e475b878e15347994535834e099438a426b828e02fc93d88c881bf01a41359190814b037c0af80df1db6027c052841b026a04c40a381dd1e5e108c29a8f3483bb0b6c6f687bf268a0ed479685770d122cec01982eb223a3c9206fc15b01bd06d613182691e52479c79340df826a37b406f8f2b05d20bc40da8f2f084a07741438f38836b2cec83540df81be03540af40df82be3c8409a812d0262051c16d80a308360d8c99c8f2f083a108c2128f311e6a3ce403980bd050a0a0413d8f251e4e3ca40eb875b01be05fc0da8f1e919f0e1c727402b9bda49ec02c8f230056077c0198029070e3cb2464c5691e45230e1b481ce917b08ec79341dd8846077479a48bb9eda017a45ac3c11e5922ce929805e916301a484448a9834606a48ea8f34800308342bf870b00024f32004c0cb035200220eec41d1e6201cc0ee47a5880e3cb2292c0cb1e4108ce84b8f30801318842bd852500d2002479387a504fe08e4119452584c6014c1bf910703a2075c11c85251e4d229e79a88a583523c8244fcf1f11370694790489786d23c82399c1b70e66050c09e849d002e3ccc1e3906d1db51cce3998edb111b056c799888b877e43ac7964733836e0f1c8ea8f328453075c11487291e5d08a60eb827122de3c8c11d820b0aee384c79885d1045246a43998f4b1e4122262f98756910f0b4c86780490245216642c8887060e0c0c6584887975e0c245e54883983a325c19a8c4a90e7307419e833b181121b69848bc290d3306c19f8c5e90cb20ac4ba48618952198a42dc327065a0c8459a485992ca2494182894c90af006c1db4853884e1c52428c04b0251210e09885d6907f2ab41828a6c907739e473b825a905745b492c89d8902f06fc40b482986760cf46034825867e3fca0dfc1bf038e07044ce41bf955606fc4d34817920e23f40e288e2902319a4760464989ce137c299418b9062062c41a818b0c92232441d8323016602c4039807100de21042f18223109e0d4c19d8fd91f3613e43a646499192062c41588251069062e421885f1056210c42f8e8f031620a48698649022e2044079883b0d4a23243328841106e178c22c88169053210c42f8829002a007c103931b107d20a62db88c8904b3ab4410c305105920760e280da90371174938419f823a067a40bc6931b9520569fb886106462142409c6170181)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4a149c30b1e6a002479586bd1e4206a421381531e6e062c137805901a64aac7938f130e3a1c8435c86c90c12182c30e85d108a23cc429f859d09e9002621381531e6e062c790805900123ca413c87be83a3014c0a98f370316004439a87311caa334c1058f691e6207447918389007e00a20e5c1cb1e3d054e0a98f3302b64a5a0a9c5b101be3ce414980d510a63cd4213834722e23c8c2468f2100b2054c2a0843108560b8c79483bd0e1e1c243688795117614ac79386bd1ca23caa171c42b05c6215c83f443191163cba1dec52511850d1e79081a9062f214c79a42938022016409f9343111a3cba11dc1af1299089e02c8ec684130f1c1e68754834741d479640df844e3cdc06f862d18b5037e794862d085e016406f8f33047602f40388f270346393c79241a39e6608ec316842f0346225c10441a383463c4a104c2630a4a082211dc52504be0a1c14082851e563c9c79282df06c20c5c104ce550e6a0a4c11d8f2322e23b6c1e683c71e5a3cbc1c090c281bf18b421784511e5214942a68f351e4208240d483bd1e4a014c1a385770c2a0a1c1408f2b1e4e0b7c3b180de877b016414285911dad0d1e2928059175e3c9c03882810179089e79b862d085e37b406b822705c6163c76d8f2f04520f0c97a8f2c8453113c2838450844f10bc79b862d20f9083e16d863705da45f4795835924a105ce8748f1e82df035c79e416b8b0a05963ae923f0759036602c82e4813f168c1db40118b3e036401280e91e3e019c04f83bd00223ce413d828705020a147948f2b1e4e3c94292831500a605940b58f2f068e3cd47a48f3102e6107c898416b813e004479c82851e4a0a1c79582811e4e1fcc04f80111e720a14792805301d23c7c13d8f290a4a0ef405d80670b3e009472a86052321059604f80111e720a1479282811e4e09ec7948525050e3cac05d80e91e3e03b40758ded0aee165c39b8f2e8023027c0088f2904f209d413b8f2b1e4e3c940b5871902ca15dc16f820e82cb05ac38c809f00223ca413b8f2504f23cac13a8f2702ca3cbc16f874e82cb027c05d816482d703a478f809f00223ca413c8f2b04ea3c9c18a82771e4a075c05d859f004a46a411685d10b3500460748f1f013e004479282831e5609f4793831505160d841b68a8e802314941de809f017603a478f80670b3e00940b78f35084e004476d816b1e5e1f3429288b11e4e09fc72b8f2a82d714942c2909922e23c8a008c3bd00a603a478f80670b3e46448c79205223201641138f2f0b0a1ca42bf8011000a0b6c1d6816b2205089e04f80bb01da03ac01280591bda089c2c987c71e6e127c1e88f32844f009409783b482df0094113842502de3cba113c0530a4a0ef404f80e91e3e019c07680eb0b3e00949029119044e3cac1de80e91e3e019c04f80bb004a1eb42d04227817602b413f8f2703ae08a43948edb044e3cba1dec0e9113d089e02c8ded0f12129c79b858b077905be253906a813f027c798816f2385027e02c809f1e56089c09c8356844f10c479784351e72108400e805902de02f405f809f1e56166479280e91e3e167c01283bd0aee089c7aa4431886a3ce42cc8f250b0a10c221ac16f013e3cac07680eb004a37b49f385770b2e3cbc2cd8431803a01640b780bd017e027c79585991e4a03a478f859f083a089c79a889b00ce15fc16d8732844f019c0d6857f05b60d5a0b7c16f1e963c9c20d80af013e3cac2cc8f2501d23c7c2cf801d085603742168f2f1e723cd42c281ad116105be2cc80e9044e05bc14cc3f11db505be78f84291e6210b479a84f908563ce479080cb1e5205bc17185a882df3c942158f2f0b0a2b9204fc0e91e3e0364011809f05321bfc0b7843b086a10c479a416f813e089c0748f1f0b323c9407680eb004637b429485770b2e3cbc0b787378356167c01288b10c0b10742cdd1151e6114a630d809e88633cc40b9831502dd0d1e2538e048533009407580ed013e03a478f81ab00ce167c2cc8f2500a6089c187801d00b2106c1a38f350e6e1c74011817d1e423ca41b282990c3a18642bb8f1302dd0d1e6f684231e5e165c4f54227803a016405f91ea813f03a478f81ab01b2007401180591e72089c05f80bd085610b42148f2f1e6a3cc435e84f9013e1da43a8816f846e3c9a04fc42d1e6a10a479884f9013e1bfc35c816f0a52070c79042279e7203a478f81ab0b323c9402980670b3e166c2189205232244648c78347091a18147978585075a00441134605804a41ba1a3c0e91e3e019c2cf81ab0b323c940298431240a446401283470b0a0ee479743478b323c9401182371e4e083c16d83468b433cbc2c28e568863109c21284211e6a3cbc79884a70861166e79c85770b361a241a3c0e91e3e1664792859f004608dc79382df068d166e07680eb1bda1d121a3c1ab00a6019c18a820f18161c7472a924d232218141a3459981d23c7c03380ed01d6167c6f68c4b05b60bb479581ab0b363cbc02a85a10b323ce491d84251e4e0c547a8920502920d041b18f209ea348ec793801d00b202fc05e84291e62174454d459b989603ac0768ded05e6198c011859b0431168e2cd85a30cc5312e01182168b43008c10c459f9ea2167c79c826d1895167e2178f5104be00740118059046e3c9c1308f290f7e3b6c2d082188b3316642cf4f558a7a) (ReplayFast.packedGroup 6 0x1af47a98f388147002476d81550d6d027e02c8011001a04f4175807f0d1600040578ded094a2cec04f400d80fe00040568ded026a028c79784a509520032051c07f026a051c00080bf015a002476d80a30db649ec8788f22814701fc09a8f29091a002476d80a31e6a029413382611e72087c79340a5800202b400585770439002e2119135000202fc0048edb00a20eb400588a50e29028e00480110efd01fe00080a900123b6c00880591bda051409f807f1e5e028c79480a51e4a0bb417982eb1e56036479181df119e074a06cc14700121adc76d40a580fe3cbc0b580a31e52098c0048edb00fe3cbc0088059028a04fc16d8001078608341e48f2d0e163cdc36d826a8147035c000407f8022016409f8147028a000405f80af00123b6c6f680d703ba3ca48359345036a09942ae868900fe3c92002c4b9098a32d2000c0a300023cbc06c81491e4a098c0048edb0a4a0164215800501be062c05e82811e4e02944588577079e068a052c00500023cbc215805901be062c05e828702ed00160008f2f014a15dc9a28005094e229a052c1531e623ce40008f2f0856016400281771ca23c9c2e881491e4a075c05180d904c6004478987190e4246a495786c9045a181c30e844f07f20fa40b48172800b054c798806b000a002476d80011e5e15dc9a282090149001605180d902923c9413180091db61494028801100b20dfc2bf800505b643dc88141779d723caa0a9c0011e5e0e240048edb20d60fbc79683cd014b127c79940a380023cbc0048edb0022016405280a3027d02960008f2f00123b6c0088059014a0514051c49f094e3ccc79a84271e720f4406f40018022016400080a302a6123409f80a5028900060048edb00020f1c79988a91e4100060a48f2502d6036413180091db61494008805902a612340a2813f05b6051c000416b8b0a05da0a9c16b083a108c79881531e6905ae06c81491e4a098c292816582ca05ac0bbc57d01be3ce20a9c42d00123b6c1e1875b0f4a11320a4c14904fa3c9c1428f3901b214940048edb02a63cdc31081771e4607542e8817d1e6105de0a981771e6d05f61f783cf1e5905de0ef80091db605240598011079e3cb4026802907021eea0a9c14904fa3c9c1418f2b050a3ce406c8ded02a63cbc2ca85cb20de384c1c68f310ba205dc89082eb072105de79385251e460d8414a415382a638940a4827d1e4e0a1479c85d102a60a0c79580d90a4a0a2c2b492b306ca3c820a9c00903a63b6a0a4c05922ce3cc40a981491e5d054e02c842b017a00840c58f370b2a41ba0a4c05902923cd42169109017a3c9c0c580df02a5052606c80091db60f2406f8f39114a099c1bd841d00d614940048edb00a2004402c9191240a463c0a48177075a259417682db1e560d84928417784ce14940048edb00a2334c36d857721e63c8c73f927a82a73ce42e8884081b33ca402c80d91e6e05f421581b11e4a05dc9558f2703ae18dc06f8f3902a60aac11c8f130e3246a46048232836309dc2ca8ed682ef036479b863702fa10ac2288c811bda07dc0bb417d81b23cdc6f6817d0c6e06c40e88f2508a207dc6408177855a09d479382791e560d64008805902ee072a0fbc44f045242020e8c0d901be3ce40be805904ee3a4c4fb92ab00de01cc7938f1f1e6217444488315129906c606c8f370c6e06c49338f248363036479b863702fa3cbc0048edb03623cc40e881d387863cb20e8c407089d06c60048edb07e201ac06c80df1e7209c479784251e6e18dc0be815300123b6c008805908a21d6c79a8f21035215fc0b282db12c905f606c8153017602d479b80091db6016406f863702fa10a479c82ad1e6a3cc40e88033006206c20e8c23903a63c940e88f2311663c9c2e8874883a7074c36d91bd0e9607dc10741d19ed21a7c0e8420fa42e079c71741f78476083c17682731e55074e0048edb1e863c820e8c23903a607da0a9c1531e4a15dc06c8f3703a2089c79c85851e5e384c31b8e3720ea10ac155822918b9089e317895483a3036479b863702a63c942bb80d91e6e074440c82ad1e7202ec2c28f2f0a6e384c71b82290be210620e8c29b03a1082e35d86e083a303640a98f250aee016406f8f390b0a3cbc21582e500420eda0a9c57701b23cdc13b8e771cf218dc5a282ac81b301640c580d902a63c94113842b1e5e15e40b78f3882a703640c580590af615f479c8f2f04f61e1a06cc1531e72062c2d8800900b2082c06c8f250b52074495580bd1e4e0a6413c80691e263cac72a80091db60f3c1e88f2d1e6610dc24d8e6f1e69036606c822b1e5d036613b818b01b108ae0048cb08417002476d81d10f7600245e18eda83a3062c0048edb00b202ec1e482e51e5d054e0c5805902dd00260048f2f02a6074479b407f94663caa004c0d500123ce44428f290872054c79b818b1e42016405e825f050a0a041438f251e4e3cac0eb826f0aee082c72a873504563072004c0d502a63cdc00485770af23cbc2bd8f2500be01fc42b426f81aa306a004c1531e6e002479781d1a1d622d2004c42b02a63cdc0c5805900123c940e88f2901a627da0e8c0091e4a0c5c0a98f370c42062c1378f2100b20744795828301aa02f20e8c4270d7a1d4c30487130e6100260a98f37031609bc790830b1e6a06a40048f2b05263ca4292862103a2)) (q (ReplayFast.packedGroup 6 0x4d7a2d1d1431a7d168615192268b3f055c8b4459d8d0e47b211ac68f0469166e22e938a8b33193c32b86110b5610e484b9319001d165e06893c68b2b008473242c385864f42078c5ef01e1164e33291468b1b0c7c5f442358cda08d218dc31b26e9162e17d937280f70b04941403580f61be401a45898092431a27ec1af0d7a1b0a0dec6510cbe195c0de421d88b2180493186f5043a13f22bfce470395157636985168aa714747f945478d064a2a2a0c5c113de41da29bc39520ed14ae3f191c925d914a610c8e770ab615ba292c5ff0689146e8858df08a2f179431141f1842607c2280c6671b9513fe088815e887710ec30b44a781e64d62251c5571ba912761b086d489371b04853862682d3199c0b4443789921d9a21ac3310bce1fa2218c4db2465108e8588496883b1a3c00944018a0a1f2a1fdc39f24ed0fc61ca927687df16f47f143e98bbe398a1f3cbf91f0a29ba1f2c3e51b52180c6d743e58bf617fc6d243bd974e30621d6cdad1b6a17e46d9437fa3f6044c867437b8aaa180c2c4436b866201e43978246868f17a49ea43458f82188a18dc4bd12d10c6699a933712da12fc697431780d24782185cb5b1f2d0bce2ab927085d7038444742e58b820b8e2f5856e85330b4c32a8dbc852b4dc4169429389c21a72137c5ff04dd0a0e15d8eca85030cfc5a1427d801a169a13ac2231b6d09be3e286c484d712dc28a876e84cb164490c425fa1aa08ee3fa87430f1a13fc18d4233846626e418f89b684670ca419189e8845b199c6fb400b8842002a115cb3b0769048e00c80230245089e01180271b9a4c4210fc0c91e860da493f421d87f61dba107c41f07c908360ce80430335063602882632205039e07391ac83130aec7019360830b301410080a2817f010c0494007800e2c2c05f850b000e06140c685e11362344423e8505095a139426b897f1ad2070410690cf03122f92106c97f187a082417c8be484130b540fbc2bf0281063669584d71a150616285818515850626334832f1ca506162568505136202fc0c2800703122bb40c6851515ed06f659d83b8831b116c43c878f0f1a1c7c3ce90d121b636620c4c4ad031206342728d931b5a0f7c28a845b267a43420c6c48d130e25e44c7845b10f24a748684185817e001c23d85050d6612b40c2818921164b3c6c941899b4613944c64185891a051c84584f0817f001c4d8847b0a0a1acc2568d9d1b1a36cc27284d7132235c40e0851508b6151c3cf871f21a2422c6d340079362344423e850b0a0a19940038d9d1b1a23740c28991038202fc3ce8703193a39a406d8b8701ea01dc5fd41859b1a14146ce847b095a13646b886710a2a429487085b71b6249dc6d340bf895a1522003c0070a160614359850508fa11ec6c080bf12ce0c041838189185d02fe68a84ad09b2342c05f90a4830b0f7c57640079362344423d847d0a16141435984ad000e345468f88af030a177c5c38d2900ee49dc05f8bcd24ea1a543ea878d208e342c26c92c4830b11ec23e84ad030906268678bcc830b142c68a86650d6602fc0c286011b721bd4321850302ce31c20c2c50b115e0cbc1988bcd00ee2d8a05fc5b10b6e15b42ab8d20800f1994688847b08fa12b42f080bf000e061472985d30fd218040e086dd0fae1bd44c3840121b213640c18d871abe49dc338919926a50616466832f06622fbc03b8b78817f141457b4077840202fa003cd1108f61acc25681850b62154c0c285b70b721784332807708021db436e86cd0f42174c2ea85d90a920cc4192923504da01a40de81c3000d01de2f0806500f201dc0c48e530ba637740de81830dce14042ea851704da1824364884b0ded0626032818d064a06242a485010f3a146c28b87af0baa176413680078c121ee436491a90dee001c91441858bc219940c2840103ee190c34a8db90fba06348ca41f78bc207dc7298183259507de0c681890a92457c82c41858bc219943b8876d0dba1f5c3c587a10ba61a542a481850c86416205fc6b3017e37f416b41dda7761fc433141d5972e27c20e9c33520921d041b541d197ce368a0e5c4c51b7106d62f6905a83634eec16b41a3874242a20bed241138105de2ae83b10b4905ce33287fc82d7179492f416981ee372a0b2c0250036048207cc16501ee03e44ea4165942603d45eb41558a2a35d20a9cd570a3a35e20a8cd7d26aa36420a4c0b70431037e2f785f5089d036622e8c84817f0e741d28481276d029619885e92129028e2f98572813f088c15c833f06460c6203fc1011bcd01661918ba4805707fc08f82d680230344048400d8cbe194417a400b86f20f9a004c1df119d000600080d700fe0034797849f1e663ca40058f2504c6002476d8001017e004479082090d5a05442bb8fd4802301fc0068f2f094e3cd424f8f331e52002476d8f2102a206a42a083bc801b002476d8f2900163c9403f848d001a3cd424e83c71e6500361318423114a000405f8164801701fc00080bf0152002476d801100b2003409e868b05d6002c36d8e7f0055002e04f8f2f00123b6c794800d11920164008813d05da3cac13282eb00fe1a2c2468ded014615dc2c6800b0cc6128c79a40a38e96002476d8059002204f41768f2b06c20994175807f0d160b6c00080bf015a01446f690f31e46028c79992491e6a08ec73883451e62) (q (ReplayFast.packedGroup 6 0x4dac34789e909d200fc5f0c04902bd2f669eb8bc39cee0dba4f4c18b0b6230d41cf87b90ada156c30349b789b20362223c447087e02f23b4c5b715dd1d9634785eb031616c434492772636155c0268765136e1da427892d713d230d4956821322e210244fe49e98eca1a3c2f59277263626dc3b492d709e227a4026818b0b62376c84f906d081206242eb4769809a155c344818b0b621da461a92ad1427084c9d94769809a155c344818b0b624c441d384e925d20e047c0917108121da24dbc7650d1e49dc98d804d0aae1a240c585b1073e0e6c27492e9255a084c8b88409192d1d9634789e924ee4c6c02685570d1217ac0c585b10b4a1d9409a89b7186a11749f2938d279e11324f4d277263601342ab86890bd6062c2d889e9142630d4956821313fa4894176938c9427284c93b931b009a1a242f5818b0b620e9c6ed909f09d24ba41c08f8122e2102468c818905ce36ec0f14a13a4ee4c6c1cf84e925d245c4204840d1b8527a693b931b009a155c34485eb031616c42d28765026a26dc61a845d27ca4e341a590af1426035406885a2936f1a241d38ddb09e605dc1d889e909551d962d886890aae169493b931b073e04d42798aa1136e10249c690ed0ec926de0c59277263601341cd93810aae16c43448d19276200244db4baf872e17a47414ba78bc20f7c9114ba5864e2c6a5d0c32f01fa14025cbc4570a3a42e25c3c3311d152de61828be0966b0d8c2a249eb8a3a071471845c78b8e1e346e84233846627ac192833116692d8e3368338968b29b41838908958718c41ba4a33a3e61132505ca0b065a0c845224a1786960dc22d2c60d07661692509c18b0b6242bc7f680bc92f325e418392e09417297c1918a40940f011c0d044858cc61ac42424a039dd6168a4fed05127c927e66f787f48b2b006c2ca49f3857604fc07082d4931b047c4c649f18a1627c424284830732181a4f8c50b08be414430383a10915065e34492ad032e117c1c08e1c93d70cac11949e9827647a24e1d37d090926e63598638936f1974252819693231624244497592ea0bd24c7c0e302f50dae2f4836a931b042c014416988ae05a213ec349042a09f41b649878a42116c17a8333217109f6344827904f609f24bfc24f1e7d25d61a5813e92db0b0c8a449698676147471842cf88ae03f4167846c92cb118c9b149558bf6145a11dc325067e365c28c816704752536282894c8da31354368494d89aa154212fc32504bd24b6284837506e2370471e81b3088606741068e068c27320430981b5271d2376047850f033923364318e0b1c4d2326284910f0335140e15c82230a051d1e056844c8a070f7c22d81670e8e140a461c1171bad22ee08b90ce8f5f044428684e303421dd43d740cf84ae096c06782ae8e3319743308718916b02f40688c809167033c04b48b184da1c52457c10f033522a615d822a914f17d4047825a914b0c8c496489f8d4a418a44dc39921bd225e08c93bc9123084c9b6488da33216e473085169117038409f488592ea04fa2c3c5550b0d21e631f86470dad219610085f31145215e2f8905a90a71e2c2e348419c7a0dc2415c3251f21144628886b49033406c7e6857d20211ff608e87ae8fe7178c74f449b8bca126a3f6c11d26824d923e6c5df0bf2188a3e5c4b31fed1f1e4e1832f163d1eee08b87bb06e2433c85b84d901d51f1608b8de48f83197c32a865b0cc216ac9a493ee8f77045c8678063022e0b6485b8661090e013415f87bb256909fe13f86ba8f7f18dc1ba47bb857a42da3dcc5f1073e142c849476d865e1db23d7c50d09151eb63f686388f4b039423c85888f2b156c0ef856e8f1f289450d852114611e268da8be725c20c146614787859a4b823bfcd9f0992351a3b8d153001d1db687180fd059d1da609a8c968ecf059c72e476381620d4a3afc2ff1485002e1fc800a8c2b19c430a475da0a212221c8c39118c11d6e53f8aa705fe2b7a3aac5f916091d4e30384868ea30cac1928a8e8e9f26644d782ff13390e3e1c78e028e972c1c52c828f15651d168be80bb0e411d0e23c90868e833e5c42885728e6b3f7c50090c513fa1cdc4fd874114061cd46e98a0a8e6b0e541cb87348e831d040958a068e833f7c50090c513fa1cdc4fd8a0b0bb21fec99547378d0a3a9239ad2a513f11cce20b8c828e630c9419089d68e5f149c88982f48e5b03e447780fd125d1ca60db837113fd066689181988e43035c22843ad87ca0eb21e9c4b121421d7c1e9471d8f36150a38cc22b0b5d1c4e642865d1ba91c3e2fb85d489971c3c26884cb17a51c3e49584c3124d1c2e26b80d88e0f1784116425f8a32097a37fc59704b91be614383528def132450b46f58bbe17845e446e79056219450b80f517b51b86012801b0251097e0b3825e8007061c00146d5a13e2142368c45d1c391b3636693b901ee03d45ec46cd92e623c407e89308d93199c3348bb0818b199c3348a6480af031402b46c5956224341818a708d872a8c35ec30514c50b3e38382ce8d77195432d86611e751ae65d08321065e27ca35bc4cf173103ae0758df88927116c29084928d3f0cfc39646158ce619b461e460ba6d219fc62a460997ce364a303c105022a00a2302c5e7264d0dee33a837a8bb312c492140078a1a001a2eac6772495000e0d5800282ef1a1c0bb45cb8a16) (ReplayFast.packedGroup 6 0x2ac156451181c204fc05b81b70a21210e10c827704ad204e13b87f181ae0ab23d6d04f14ad1dfe2dc85b715f51d4e2ab8689031616c42b7931d0d5e0e941ce92b113f9111e34483b50f5222a422344698aae0e944fe444781823e0410a8616876b155c34492ad076a085440944398aae1a243ca889108723e021c8c4cf0efd0dfe1038795026a4ab201ac55700121a3c2d880350be615b487585b10aae339410185f30ada0a74344818b117a112c1cf839b270200a409684f3154210241c88884806b00243478034831310ac21780c0806b155c344818b0b62112c2f893ed1dce0e7c1cd90eb006a41a41bf84f31542102407290ce806b112c2f88ee70aae4fb402682071122316c95b400da3621eb2004c009001a00d422185eb0a0a058c34780130892024c23485b1186a11040c4818b053a414422386ff8c0e39d2234c441089217ac2828163031616c414e9051186a4e042ab8d1908d21fc405e9143027618c41da80c083130a8c35a91430fe1058e00b83a501bb037460e40358012110c3478013221617ac2d8800d186a14140c5803516fe1a845b983950ada486c06e865d0ab62d6c4c6848881bb16c461a818b0ada197432b8651132100d622084490bd616c461a818b0d1249dc98d8557009a43ac23480bd02760ed495680c1042618c4828820713fa168c0ee400d8012037434780130b62110c01a85eb089211040068639031247d40b1825883131bfc2ba400d8012110406e868f1b82062c6e2800d0402210a006c0090882062c06e8dc50d1e004c2d88443006a17ac14e87530ade06dc00640358bd616c414e92770aae00d41c080c1183e06242cb8258831316c493b83810c62030206ec5b101ba156483b8395124e002434780130312302e5bf86a116e719942db8a5313523b0455d40dd8d1e004c0048189124e17ac0c585b1006a197c328855b0ea62dcc31c844901ba0bd25b9c68f002600240c489270b6200d42f5855b0ea6062c00682791533112422088a0924f110c0044189831616c493b931b009a249c012839b070a0e041c187a91d6603040c491710c1a003c2d18823069648c2493c5570b621f3e22180348f5b249c1848bb08ed3190c3378e831a9d1d967b18fa503063ef23a9c219245a4a22288c55b04320032234c6890c1e08542d34005800a33142598cb884bf07142a440358bd641dc3e7856e801300d43b28447001222ec01a87652751055e8fa825880131d9401a844700121a3c0c59303025a055c32b86510ab230142f585b11bb6062c12f921b0b12312a12fced108d1055e3478765006a0024981801302ae433c2f585b10ade1a3c0098765001200d46ed930302ae08045b9910108121ef412f8bff274d097e2f585b10e4e1eb20abc5b120ee2dcc36a8c0a806b17ac0c585b104be30d401a89c1219e042c83440358d1e004c3b28009006a055c12f8dc10b622dfc288865f0ed114462f590770ade0e940f18b5b024214445f6813e8a231a2c22e848484bf16c43478013001200d40ab85eb044e1a3c55084090a21055e2d885eb006a089c3b28b7f00121a3c00984f309e21a2c2f585b1186a062c6e08139183a41a40f18157009a15947598c3d219a4a7c50182f482af17ac2d88c35031630748348dc103c6097c2b6403582ae00d42f5868f0026002454c875321d6057a0abc68f0026002401a85eb025a2a6460e87530aca11e40ab83710f7a32c634984088ea716c461a818b0ada19742ad8752953304b42d885eb026a062c6ed92e9153205f48678c052202102464bc7bd06e12a662f585b11bb6370454c87a90616325c3e79076992f062c32b865118973efc0af4a998bd615d45f986d508d301040af40358bd6370409a814700121a3c00984e908d204b40ad815918c6307454c84730aca3acc1b887bd06860d7c1ae83510a664a7c0d2872500692a6634785b10bd61d946e0813509d21eec0968c1d03c62dfc009856d0ed3194412fc55b192e0ccc2db8769153226a412f8ae4983b062c2d885750ade0e94602447ba0ee11ec35a4c198cbe307201fc18b0b62312a004c03f0eca0024223c447026d2f660c585b1180a233c83b444786124e9a113d1df00ba15d209bc5b7121100262d88c190eca002401f818b1b822f641cd8137044e433c0709068844f16c43b2803f001230646e08bd9026e159496b805d0812062c1cd83a3270230f44b682f106e104de0c585b11b822f641cd83a3270217ac630856f1b9a089c3288137088e325e17a926b04312f662f5936b0ada156c5ec800d069604fc07090cf16b531861cf8e15190930f62f58795245a40cc1034009983200fc0048c3c989700a4602839b20ed30f634780d9154217ac0c58139187a477c20493f5183741a42ac8282801300fc3478c190eca004c06c85b10bd6306c3478aa10d16062c6e0813b027230f48ef81e30812312c00484470ec1312e2f58c3d031616c42b6855b17b20034223c349088d30f60c585b10aea0e6c6e64c1d83c615ba60dc2bb0272221a60cc03f0d1e17ac2d884f3073e15b432b9104981716dc3b48aad14da26a489b8aca807f062c01f839b026a1a3c2f589e90026302c2b2812d20d21d04875868f09d2057a605c18b0b6204b46e64bfb9ba62b621bfc1fd06fd00fe2d885eb0ada062c01f8bf9825a30125f4c51d0ef500fe09a85b10bd6)))) (q (q (ReplayFast.packedGroup 6 0x119620681e30012119428285b10bd630d498d9277031607f435a8b7f131a193c44c846088cb4c6c20685eb24ee16c40048465158616942e3460d8b460dca2e3c0090a07140c17d830111ed16960c58401089218c43db836c88cb17ac93b83a50b6230d498d818b0aae1a1c44c894d0b8e16943d285310c1e0d5c9c641e38d1e078c2069277072a16c42f58c350aae0e2c98d8013001219941198d110d2207f423286150f2a18343a385f7119e0bfc55a48cf8012199417f8c3d087246ca3a3c557137a1d1c10b460d8176183410b842b0b511e5652189991d8229ea348cd1103c61a3c0099277072a16c4206855707160024332869105f60bfc9038b111d82272a348c00903c629741828a7883c749dc1ca85b1081a155c1c5868f002619940f1879509a6133c48d895f13121a444d34795919e103493b83a50b6217ac61a931b03161e540fe88d3a776263416a47958f2a00249094795a63616c42068557071649dc2f5800911a6279c20680090b621e52467c1e3081a49dc1ca85b10aae0e2c34780130012199446786a115062a1c5218999275a23e40e085e3170d1e562ab838b17da49dc1d286870b8e169430783571465140e89f8a5c83c749dc1ca840d0b62155c1c5868f0026002433287bb1a22078c26789a70a060bec53545c7a63617ac2ab93790f2a081a281cb2b1d82309a0f1c5c70d1e004c2d8840d0aae0e2c5a087bb03c6282c17d8a6f175a27645e68be51646140c5f74b41a63610343dd85b10aae0e2c46992770bd600240f189e7958617dc50586a10cca0bec97092ba8b8f10343dd9277072a16c42ab838b0d1e004c00485c7119f199461789e716661a4462745c7881a1a3c009800903c62a0c4cc8a8114ee171c53f41e3a63649dc2f585570b621a1c22e84d9119e078c24248cf8b6217ac61a818b0f4a43ac20446918d463b02206c40d119e16c49ae8690919f233c20685b9159d275681f8ab0919f10342dc800914ae2a245808a9d1d362c223e7cd7f06ad1f2e1ca931c8f8f13744664693a1362faa0cbc7c7032e0cc44ea4691801216e42e4ca8905f64b62206c0090b6210342e4935d129d172620685c900124b722e4c6930b91119698d81fd24ee01340c585570b621a1c5a085a5069e4e343318465119d191e323846a8b934c6c650840d24ee0e5434780130bd600242d886910e9e30742e487cf0eb62b0c22b87cb0bee1ddc8298d111d0630f466247cf8b6217ac98d81fd16fe155c2ce87ce983b0cc41958a468b930024206868f26361a4493b83951a220d3c2ed8c1d09d21d6c22b87cb1d061ddc8298cc5251a30f47ed85810b922bc2662d0e514b530f694686c0983b3444004931b194249dc02683951682307461e8a87196b178c5214cb1860a2c72650c40d16e700244a74ac38c724834548d0dd0b5110366e08009081a19945698a7d159a292c74a8a90881b370420642cf865e0b3a469c2fb163910362648ca1263649dc026868f0bd600242d890eb16e607f45bf8461081a193c82d83a707022b0c2d4440d89d2102435a840d074e0e042d4860f0c622fb44694b7fa41a3fb410b4b73801249dc1ca8b7f16e532866e085b10aae1a1c2d2931b24ee01341ca800916e630746508b41088628dc1d3938d21f21672650c7a90f9d3076688931b24ee01341ca868f002600245bf8b41183a2c145788a9b135608ec5734c1d983a316c61e85e314b62654528823b149d316e1928323132930f6998822c983b29144cd8a950bc60cc49314b7f85f629bc5208a751d36297a5b9ca87148629dc2f1832324c62a02309d209021e2f0432d86129683062c2d887c107624eea421c39d27550ed62ab818b0b6230d42b692ad04260ed201dc03b03411d4e1cd93ec8e3339e442146f58dea29ba234c04500920682230c5571f020e049564447933a2a3c0b38aa88873328452485e1169d0ed61ce846887170e7c9f6427da0a2120a0cbc2c7065a1f1a0c4c55908be428a0b1c6a10d4636c201ac32d06422d02004c0090efe002401a818904fa058c0c581970d5e0e2c15d8d1908be11848348752871700240c4803504fa058c60e41978aae1a240c585b11dce30d42b68227255a084c234838b26ba30720b1c8bb09c6058c2f985570a0a16c43a981970ad648dc24541638a0a062c2d88c3502c60ed421c837fa0a21bfa13ec18b08ba135444c859b0efe38742ab839d27ca04d48f28cb0831300243bf827d00120dfc35785b126ba155c0c589c105060624223437f8d1209f42d88ee703fa0aec0c585570ada0dfc9ae8009044e0e2c68c80ed119d0e2e2ed83dd0b7245cc52b437f8d1209f415d8009031616c44e081fd040a0dfc3578d1923f60e2c060c0c11f020a140c4861686ff16e42d885570ada0e5413e89c121a64d74163800914ae26b45748acf06621a9422c8b73209a3a0a13ec0090efe002496c8b7f06fe17cc00492d90b624e0c1ba827d0fe10dfe38c85b10aae15b4026868906fe0a7461e83a707023e0400492d92706312e1768370987b062c0268c1f87364eca1bfc5570ada013434487a906fd1c6638c8009183b4b645bfc30725dd2dce2dc84c9159d1c662d88ee70d5e155c672800925b24e0c13e837506e20ab40578c5b0d1204d43de82ed0e3100d600480350efd26462f98f0e924f15642ad898c91534fb428887b8910b) (q (ReplayFast.packedGroup 6 0xc742d280050e2210dc35184470bc22a8a223c6650c9a16e438688a3088e1cfa002c437000a1a8c339803f0d1e46bc90384c9181910de21b868f0ea21d3a21bc5a5063a10dc388c10f119110de0028673007e1a3c00984370e221a5221bc6ab007e1f543bc89ed0e5a32cc660843719b527b665e8caf086e335a396c7db0da64c4a388c4c9235d001618e80050da217cc1ce83f51c3e0d3c007431d85fe27b43968c430e2208cc2678a0116961a8c332864d0e1a0c72621c2ff0e22169400290bb25fd27b617f89ed0e221a3c9cd87c50b4927b6388868f099e0752388c2ff0d4619cc01f87110e5a27b41198db8951f183c6dc49ed8e221cb400286a30ce6169401f90bb151d1c462d2894f0f8a1c44339803f0cca1a544f687d48e23169460e8710987b329484d8ca88e2316940028c3d0d1e075490393170e2130f685d9196981b17846dc400585fe00125e7c5f105a62d4632f82bf057a15cc1cd83a300512c3626484bd179d27c62f185df163d21568a68c5704b920ae37e93dd13e1001642a85a5129e37ac00286a30ce600fc33286950faa27b452385e31055215642a894e957b30d41bf485590aa2af42d24855800a19cc2d2803f129e215482086650d2a1f545a889ed8ef23ab41008f9d05a60b641ca82bf057a03cc089802908e20e6c4f693eb194921564a780050d4619cc2d2803f022e01dc42a82331619215603b85e30e5a21542e5407780ee3ab41008b591bd233741d293ba96e71a8c5b940058b4a0014284894f021e4bc25d9c57f20d227a2446c5fb11192ec62f8875726d5065e2848196800b1a8c33985a5007e1a3c606800515561a543ea877917662ec455281cb0bc6254416c8201148d2ece3398c0d0d4616943478bb312a230760878de497671aac01f8a8e976303cc08782fb176238d45d941a383460b52606c68f175a2542605c5e30bc2244a600c4bd12b52ff625e88e88b97172c16a4be5a7760b4a5ddc7570ae9223e279888e951f2aac5528a47151e0c8c0e54bad8fda067c1ce87de90572674547882b154913ee12d84fb04b92d463518665133a2dcc5234a49873a4eea35dc5e1149117be08d810918090a962f780ad054a1aec12b4b47954a201c55349c786560c9c4e349718bc6177c5a8472d8bc617845a340f98e5a03e44b84ba98bc232ba18eccd1063a317a5bfcead0be615bc32f8b7e974b17846154b8d8bc617845944b8786560ca44dd4b7fa6664efa4edc32b063e276a4dac32b065226d25b9c5e327a905d60a081750285249e6ea86fd124e42425accebb030a028c32f802a834719840d144ff89c613fa305c6710c15124e33b849293d315fc6e648918be227a23a1c55f11210e161c28742806300c47a147538d622d622bfc5590ea503ae17480ea869b1a8c1a644c5898a15fa135c6a504d52d560289102831b03240c648878576221a444d277111114a63328d2284ef09dc29441d3863e074a29ac0cb0a6901de7568076830b3ab40c245878cf6161a3efcbbb0e8d082602587de823b487410440ff823a03fa40dc55710352cde59b8b490646316259bc329063e2cda5a0c9dd06622c9a592cc01064a27724fdcb49066227ea591d00f1dfe0f0c8034b1b8cbe19543308393230e16ba588c42f089d2c3e331838708f23b42586d0451b710e4634783908ec702cc3b146f98df216ba561c4bd099234da55ec117268239d22e5c6610b96068e15e898d03464eea3c9cfe70f263f5a312c5fb0f861fd48d186249577117c4c64a3394e20c8454e49e798b6266c1988a4493c72e949478b1a917317dc45c4035806a2ea41918b1e93b327646328bbc93b30c7c1938ba89397045c44c446988d20ac612782b093930dc44dec1b7221926a62f88c609313177c899495f8382152248dc5fb2579220e070815e8b43435c4e441578bde055c2d0487390e6220a467c07902ce3962451c5b714ed054e0a9851922c90f2e1e58897865e0cb44ca485b93320cc452147b7933e17844d543cb8796265a3d2d0eb0b451e563ca832306422c323cacb25065a2e323bfd3db16a91d1e16982d902324eea37fd3bb112e0b52348c69106520c7c592469198020c8c593460f90b64b6a2dcd1ab156913f621384fc8b6f0bfc54743cb86620c9458741638d421a8c62741378bc62af201fc03f02c61dfa01fc5b9026e107401f41378b62219201fc03f0b6e16e40b18009150a0bfc1808aad0f7604da01fc03f0b6e058c9878a5315760f2c30783970bd2498c572460f94a60cc44d4403f8c1e17b42dc8163031616c41808137114608140fe803f004a47ea307c5b702c6183a1e5c3cb1815183e0048a848b93055c12b45b982c64e8c0b180090b6e456a18ec2b90446059c18e44658bea1f9a0f1c5570715058e0f185b9001216c40b1935d0b91058e0b181e30b7200244ea416382c6078c2dc800915120c04977440d873a0af44c6427597360c1c4a14163881a1eec0f185b1081a155c1c585b90012058c28690bb032f0444978416382c62d7433281970fc6472413a866502c61f8c8e482fb14de2c7c5d4809f17f909d66268b2f1736278c606827502ce310a1e2c3c51df5078e0f180090b624d74232894e8b8f03448fa44659b82078e2068009031616c42f59277263630d41d281e308ca2dcc0fe90510dfe16962d29393060229e22d2d39111f9) (ReplayFast.packedGroup 6 0x1abc2b6475184fe1a42318d19b06e9062608e818913820b4c16c8e8f081a0624169811d0c62197c3308743023a0b4c32f87bb05ca13c23a1c4830d6615ca318c18904fe14464e0851683131d0c08e87bb0a2213c425f8409031201346e181fd073a12043a841898c621d0c08e87bb0a2213c425f840924ee0622318c7bf0e8514463a18dff0e86047428886970caa194416a847f20ed14462e087428733170c4d4844a83131eec1cc811f05a207f428881890c61144628890a30ca6414476680b321e51d4686786308e8709fc31dc7510c2918c674788d28b5301340fe839d11a50af605480b3055909fe08e82010be60b4c15e8e5b0b52095c13f836c8b530b4c16c811f0cbe37549ef44bfa5ae12fa1ccd341090d082e285841883eb082c0fa42ef803a221a08ec11d13922cec31d82ef05a6197c17142ef85de0bc64be837085df0b4408180491676051c31d83591b820dd41b8909d054e0a7c17789b50e5216a41788c6b0d3a4d1459592e91532459c0c58399078e2212178c2f1058e10243c981fd17b116a617882ed0c62169c32b85a90e8608aa177c63b06ea2e0459d837105de18d622186350a9e495477542ef854e0b44024920d1cee0bbc1a59277088628dc7689225004227da5c0cb8109d12e365778acb17f62bfa5c0c63b06ea2cec7f1829f06e2040c1ab8e8f17662fb259dcb3b06e92d0633185590b112cee31b863a919312b463f8f4f1191076e0ed82d893973a1c4e54b2b9a6635bc2588d50964b080428b4a01a53236e24f0c65f19c9277e90690f906dd27562fa88bd21f611424e4ce8705b2044c4e449bd85b2044c16982bd138227523c9c2db213a0bb43c949b5937a26d41b649db8b262b4a08ec11d0fe30aec2a4463b8c762194348c37506e209e43f8463b8c761a444e5c2d9007a2726951805e8d233a1c31dc63b0d2227044e589c893ab2ec41cd8e8f23f5272e169865b138213a41ba837110ae035c4e3c5f5089d1a46348837484572cec847822a936b1ca48864691840238b413c83708413082428b463b8c760b4c14a865b0d220824275885713171d741ba469185a6270432d83750d22145a3e7c2870f9d25f607582d48c77080431d83710e7f1cfc28b463b86ea18ec100837104f20ab405786149297031c0e748c99de63c2c2e88f049147012c02682d8910b3c5c77a85d11e3920be7578f088f8b10b42a8475d81ae2e021ccd037205617447f043458bf60d120d1c47f0732068a25fc4bf09a212dc4be44bf931612fc6b3475ba3ca477c16c4751817602bc74641558bf617e46b6415182aa054239fc34b13e51cce32f83928e5b2b041ef8aea8e2316d457e47078cee4912348cf9d0be608040c282a11c221ccc9888e5a8c770dd47ef84e7052a00bc4e446158e420dd20a8cd651b4214840a84155a6aa05540a846138b5e4e849068ea28beb02ec8e245b9a67e18aa2a4c2d305aa012484142099f3a080410482d88a2f0dd41b88e3d04f22212262c39707a512e61cb831d87560f4a116c22d21210a969228caa845b1bf41cf850b0be233748e580450eba4f7400840f18cde19c466340778ce212e46dc4005800a2a1c00280f10b4a00fc4a78077045a061422392bf054908b603b800501e200fc2db822d088e0a9618e8549000a4a52116c00501e216dc03b894f0a921a8c33282011f3a0b6416983950a2e03cc15987e323921314264822c80ef253c03b87110b4903c6347807700261524002803f01e2110c2238b8d14fa132418e40f18b4a253c34780130a9208040c2894b05b20b4c08982a5012603c22a4c0770d4600142d2803f0d1e065c2a4894f086e1f144e58b8d0c2a36e425e875a8b6f177c5d24197a176065a262cc1513be300c6188c3702ce16321dec6fd212237540828115180901de03b80050b4a1a3c4a7843701de169403b894f030a00141de803f196a0c762c985b883ab0c748174077800a1a3c03b80ef0b6e01dc00286a3007e19940ea8b8d0c0236e43788643098a30cc61385f508d5131600280770b6e1a8c0ea8b8d098a29ec2fac005072e29f20eac03f000a01dc2db81d50d4608047ce82d9072a03cc2fa8c330e0e309a2facf9d072a1a8c00284c50bc229ea262c005007e131453e41d58d461a3c0ea9207235e17841cb84c48b6f00142d2894f077b145c60e869080ef00142d2803f00ee0ef43e28bad171a16dc26789e1184e2cac61f8c0707be059c111863a8b6f00142d2803f00ee0ef43e28b8d022e1a8c6dc85b709b237841ce83a505aa20bc9dd45b78ce21a3c3ad43bd8d1e075490385e1099e1a3c2c983bc80ef00142d2868f0a920444348807712a1152622387c5138e2e3c19789dc8a2f276c5924447936a2d0221bc6fd022e172a002c2ff000a2aba1f8c5e50a2e15242a1862b246a099c0d49054863b080c3ae400585fe00120d8c07100da096a002c665000a291c2db82b9066e0cfc2dc40058b4a00144a781859d5a08040d88113020606141cd8be4836308042fa82d70362197c98541b184023ab416b81b10cbe3f92052c201179d001617f8aa3007e02940028b5d0d460c7433285d30da62ad44aa89d4863b0c744a785a5000a1c4411940a585fe169418e8005129e184c21b86a30d1e199455485b90e9e291c55183df174e02941f88aac886f0c742d2894f000a184c119400585fe))) (q (ReplayFast.packedGroup 6 0x16949ca47738206044c014475f949a201c5254747806e0012158c04505611cfe59785e918551ca65228a9b16e6266a0fcc729120500ae01582d303f2234a399cb6f00f23422394c4b3120118c656a89a315b62adc4678a928c5f1d7c523460981ae1132192c60914120c94633461989c2432a2bcc5790ae5184e14591fc8c130cac18f89f48bb7426c67e45cb873a26322bcc3871e8d1496004846c881f19943008db90dda1bc4321866f081d11b66dc866f0ce203c4184897a881f11b45088d3b197631dc40e8d428767103c4148868857b0af45a982bd0765013e046804e879f15e429243c987922c8a0a5c14b1dd2053c7bd414b829a052c77743c9879e3be41e49002879f0f3c1e08efa84fb12b450284be823f047c13e45ab837244322d4c3a5149115ee8f884188af30c8c1948c668a93145468a452596860c7c5a94511a03640441e48f00887f15ec2bc8fc688671984399440f991e338c19a8c48881b02b4057861881ff1a843b940e781fe039a1d9c32b13890e4e273829487074f8412b42bf970e27ea15ec3310652282213dcfdd1fde08fc7ac4209a0263f6c2e8901883cb197c330840d0e8507469348500839b203c45b88d1095e23020a9cb6f16fa2cc45c5867f0aa5046633a852481ff054c6c385151ad9039e0a98d9881870fb41c9408597ce074430485151aed00de4e58037018627040be808510c614241ba837106960d244b784450561021604280c3006e470486980ff01ce04ac06189c1010a00dc86991c101fe039c7f190cf06ea1a2c15d82010b7a0e0c3df82f51dd60d2c1a491e319320fca07fc0c3006e03fc095801281ff030c4e08201006e030c8678107010a27040f28c1a81cf13cc07f40c3806e039c1008bc101860b62073c037010a145c82f801281871e641b8403781ce196c16982010232039c32d82d3006e0214740827b0c62176c1a8860d07ba0e0c061909710263baa061d12f0f4e4bdc29f83eb00aa0d641af83710e8e030c0c19319039a124438484251161039e1ba8119006e021407381350fe1039e28286d101ce103c35a411986ea0464747829f006e2a641b84119964a0dd428b829b06e206dc08c40e789aa141439f4037810a039c32d8037218a14b42a44037806e039c32d82d30412080413dc65b05a618c4306865b05a6176c1ee863106a24bdc1af818304f615a414b80091472271411189f484f7195c35786370ad90826073865b05a6080431d403781ce196c16982d5010a0af4104863110fa193c32c8037212e2214219827a857b039c32d82d306ea466c104887d006e144421f827b84f61832104c0e70cb62c941694037801e0fdc2d1920d006d039e04280e7218a14b43f880e70ffa0822153c84106e908260738085218a14b410440e7810a039c86789c1054e1a2c15d81350a92117408586fd1681079615e837481cf0dd40f282bf054e039c31b857f20dd079615f82a31d1e039c04283b303c90afe2d480e786ea3a3c073875b04f70a8c0f2c729215d039e74780e70b860a9c13d81e505a909ee74780e70b860a9c0708bb283cb0afc5d940e7810a1a1c2e5827b0c260b54169804913be039c01181e50fda16ac31783748c27021434387c10cbe0dd41b8862f0c2509ee04285cb054e1f6413d82d5009207f4073427b854e172c3ec80850cc2197c15f820520d209ec0428687111e4e841b6488f8f9e0db213dc7c10ad248343f6827b16351f66042868705a6198415f89bd111d039e34382d101ce4d8c08184f305d5172e1538e8f0b960a9c4518e8f0a161f642e1810b1765228e04289271146378a4b2c2bb1035229e2f285b8854f0a9c22548a385a2206a442c159095520be8348c350d6633723fed05f01091d6e2fa8370854f02141ba82a70eb6270486782bb0ffa04d42a447fd8d160aec22e810b168202d422647ed8d0e439c2d7475b86ea2fb44204747834a443c1a140ff81fe2a84204473f8aa2035c3f78635885a113a288d1bf004a0fd2234cde9040227821c1c0bb015e0ab2178c72d1605068e6788eaf204620ba001cfff1f4e3f9c80b8f8b00063d92000cee51dba0f0c7a080010346060c7b74251991a259401441a39efa0f0c7bf419f81721e5a08ec11d121e133c483411d89a6134457a408585e2021408e810f23c904664e08356810b047431a83830232067c27583710a220214100873e810b0dc41ba827910c627043a3802727d2229c89e80850559067e0cf81a30fd9046608e85110eb60464100898a823311a408c89c104a111a61ba850905b211a4640425186e20dd4169865b1ad6094489e8e908eb704741c18635175a13aa31ac511023a18d434c88cd0c9e185231ac511023a18d43ad88cd07363a143ef475b823a1444466844a8ea30c0453d4635823a233408e87fd25d210242888615918e112a2d4c42b0c29144608e83830a2217ac2e08bad0d2e4cbc3278d6a8a23004c08e4383821e0bc20c4c5c10025047608e87bb0eb6062213fc8a300e60e0c4694189823a06242d482d30a0a196c6e1827f0a2216a64428e8f023a16a40c48751023a141431a8e1d0cb2370a31ac751031222144ef8634910b1d4408e81890a0a433c08588851b8615a41ce8297031641a2442c11d219e042c15d8751031214143dd8dc324ee193c3df89748c6b18d41ba47bfa1ea2f0a3c9c5571a32) (q (ReplayFast.packedGroup 6 0x17cc5dd82a118220a6c12d82750b862dd20d0c50d023606820e4c50d2571065e1ba80a30392143403081970be61ad43d5873e83931a3c051801306ea0a2c3a3803f032e17cc1508bbb18220e5498881c91cb601d4688913b08d6176c3558641064231ec6438c8f262e31c2320c641179a2fd498b8bee8d5729bc1908c9c8bb73b0c3ea871b0ef2176c1f486aa839317cc6b5875303921cfe0078e231dd5065e1ba868f0146004c3ae40a386ea00d40cb85570e7e0a840518c8318221edc13ac5f304b6155c05186891cb648ec3d58eeb04ea07b23dbc73f0be6065c2ab80a306ea1e561508c8304b60a6c98882368f1b04d44a4463581ae18d239fc03f0e8e065c98d8b5d0796164c4a48d1126362d7401a8375007e0a2c33281351b7238248b0419786ea1a3c0cb85f305460a8414d8bbb0b86320c3db41978f1a1d1c01f873f0796065a39fc7950e7d1e363a38035007e04d43c647e3826a04c43b447b796ea096a3c6c2350d2a1f5468883cb0f1a36e2235c6650b2618046dc86f10c8611ac56941f1858207c23cacb1d0bc645623c6c665026d1da693984008ea311746ec89c30b6d1cfe58e830710611ade3d5800e8ce722642cd85b782720482269c5930ed236e2253d23b27d20bd223bc66516c50fc600985c2853f12f46b4427588ee1ad20e5caa1026a4ba20cbc5931291058e2698bfc81df134c60040598992371a01ac747129e03bc02c829f0e8e00d435b816281df1d1c4a780590d1e00d407781638e8e1a3c14f801300b222345438a7b007e129c4ba8a8c806b0164347829f006a004c2db85f30e8e00fc284837506e223346b5828b227a38f425687ab111a066c0dd87b70fc6057439d4059853e1d1c01f868f0ce60bec53780130dea223453a8a5f067e0d1201ac29f0e8e00fc3478197006a016400986b70f2a058c5b4800503960c1c1ac817f0cca174c30085930da61bec13a41cb94de24945cd4059832e00d434780ef0cca065c14f8747006a1e540b18b690396180437d85d30da600fc0028059060e0d640bf859304eb1cfc4678c2f110221fc1f841cb807e1d1c0cb80350f2a058c5b4931b25ce2a0c0e58a7c80b31e540b18b6917322e4c81381ca806b0a7c0cb8747007e1a3c18082fb0ea2004c13a82fb060219cc002817f0cca1a543ea8059203e2c7401a85fc8ea31d1c0cb82fb203e2c74339803f0ea1016680f8b1d06b236e434a805912fa1f543ed87dd0e361b4c37d8d89114621c41f8475194d6299450581ca8d6f1adc82190bb099e4a9a39fc73f0f19129e3368a8c84eb22c485d84cf1255065e14f8747007e26a40028b5d06ea233414584ad0ea2129c0cb82750fc7230448f83e92591129e01f8747053e26a4002875102c623342568509000a2d74332878d0f6e26ec48f897b065a28042c987e30c0230dc3c586f1094d1e365cd8c53165e0cb42c94751800a2334256837505162d74339830105f61d440cb892f26761a523a8c2fb0ce6001446684ad0a122d7434a87d50ef21e343a889b4924b1adc492497b9852455461747b798824554622473f8f6e1cfa492c97b172116de2db89251899247e48f8a6e93772cb48aa8b328d571aac5378405064231b22edc391080a176a451ca6f12aa25f2421c7b110851d4653788a30ea245542538bcc936b2fac5e48bd7094e29ba4d4c41d053d264e28680a30bde40ba2edc5db1a25262e2f9855b180a022472d46938d262f5a4becb1306462e8a451cbd722aa2f6a253d315094e21da3a8cbeb22aa2fba02cc05916311aee35d8b1f0bd22f2214fc29f0ea2228c53e497ba04e2e7c4bac6951cc2255248fd155173d228e3a88747007e26645438a7b14ba0cbc2f0891e8ea3228c3a3803f05f61d444468a6f1312455453a4751853e1d1c17d8a65132e298c451875106623704520475185f613243a38a6f0bc200fc3a84927897a2b12492c5df0bca30a248fc4c912491ede2f385e51651184e264891e853f228c3db8dc1053e1edc3a3842d112e184c5448a5d14f626642f2832f0a522a32309c68f0be62eec1ca8747007e19cc17d869514c629c43ea87db0bca1c6c36984050c2618aa44bd30114d51ede14f87470f6e10b66e782fb08591ede01f87b705f6225c53d8a430bd224962c98a8c8f6f1d1c5208747007e2c744cb83310ea3164c53a46bb8bca179c58946a9949a2adc1a389a2826f1edc09b86bb14a904de3548347026d10b62678a82853f10b445187470ea22234281829f08023a3c0dc8d828ea30dd445140618a0a034c0308c1100be138c3a8488d95120bec5384751822a122a216c8a30ea21874200842d089e02a470647518ea21d1c8a284d311ed1d463a3914514de1d44813888d11811d468a287511249247e48f832f065a26ea48fcb1506622732469c4cf11a626fc19689d091a70cc41978b1891a3426c51648cfa5522fd2460c68f21924732458c4cf17bd228e3a3894e8c8f37ac1828b0c8423191c2fe40cf9cf20844067488f870602fc0568236910b170c8f28297161d21f610981f1132621a60988dc8908313245ab48319816247a3a3c9c10e8d20a69e58ab4903b132484d481389762e0a407c901100e240a3ffcd77144231f411d8c3a8af317c42bc47fd872e42ca3f6c7ff10611f66109896c8f83007401084668f4f13646f04799935e2b0403c8a588b4b) (ReplayFast.packedGroup 6 0x28a410c971169e179c67644cb8996130c410463b825618ea45fc50f12dd22ce092835d1d921b9c07c85fb014d222e887888b03351eb63d685e70bbe2952458c39b07464e02455c685074a11cc1ce93e290a733846668a09197e319c71a877710a633621b1cdb31aa235bc67783631b3522a65a98b7d17162dbc1b18b6a91472bd45598b0b15a20d8c56f489b902e2bd45598b0b0f6e12fc56f8969153d223e308888e8c6b1a2431a488f875a4002444c3df1ebd22164878af5161626bc4098ade910339ec943487f91ea29041818a4690e32a8c47f830314c521664828aa9060629a2420c82114c920c60ac869886c738a41b18e32864f1a8419383388ebb1d745564821954a0c0c48047e38fc6299a043c0870179202e90593ae8fc7240c1818aa68f6f19d433b8ad88f5f4e6455a47958a66123a3c4ca17011e25ba3afc51d0cee48443ac475d92120c0c536413fa29243cc05b813e8ea324a43a88303096e240a3a8c4d111f91d364838a6b06062aaa091c123029305249eb863482930bd40a4888a8af715ec22547478cea19dc698449989321ef239fc31f06422efa398c9731a92070450a46f5810a3e22365c65b167d19ce32b8eeb212e461c8ed43a189aa2334339411b85464eac1d0811b09151af625892ea8d771cc45d5832f13e90c8e35d8b2106462eaa35dc32d06422d0a311d3290c450f5635083d48d5727e42ea45878b0e1f3224ec04500210ce633a85ff0ba6127419c45818d4217fc43544f58a3a2cd42c0441989ea437420c45878d96161a0f6c1ed07051a4e008820a855b0dd41b8834906960ab2323ca41060e23d2320c75f149603f44ca463f94ae294431f8a4c855b035c05e8441055918fe33890e08c6b03848a444c98992249a27fca5b149a29445f4899480771414088803b09fd18c609883528c27018426483e88343196c9f8408981120682305c01d016204fa157d3cf055d17be05e8faf2315176e336867115c1157e43b880715a9154e486830714e113f605b80b90c35049e047850f1bce049c0ce41018a1e42b40ce81012245049e071812682df46dc09391ca821b35fc0b7408b821a022a269d1d714dd0fa676187d320a619b470d912d07d112d680785851f9511de28e8a188087010c27d447195460c2447f445f933a0c24471441d80f20f7c7b041cb836e072a202c5bd111107c62af81f0872308045bf436784022d62165c48d0c150a8e22f889a84eb0e7c454424b8f122eda0b4c4b502d1084613984fc82af0a8c0ab41cb93e6483a0b1c6c31581042633b855281e30cbc190899a81df0ad415b8a76806b2b6c8a78acc801b1d1c02c800d26361b0c34785d7006a00fc8da866d07ce072c09a84cd097a3b0c3ed86d312aa276423b400d8d1e058c006863101de00340b190bb00b21d1c01f868f07ce1a8c3d7860f04e9003600680590e8e0844084800d80b21d1c34785d7001a058c34780f1002617cc5dd40f18e8e01641c88035007e1a3c1f386a3026a03c4547400d80b21d1c0068211001a042602c80350e8e04d4323400d80b21d1c34785d70d1e01641258163001a004c3a381cb0be60e5401f810909a610743ea82cb0e361de4145836704ba30f403a8404883b1a5476a8ec324ea361c6d38d99262e353a165c7d50fb61de4369862b0c25092e0b1800d0be61a3c28480130bde170c5f941739fee11c484d82cb17b900363a38059006a00fc20e800d0496191a006c60f02120e441ca800d026a05ca20ec41d02c505ce0788db8801b00342ed81728c63143400985f30b86377a309c693060a27b2067c0cf0e3117be0868a0682c701643a3868f02c6175a2edc68f10b21aec2f2895288ef36e42c986a3233e407a13ac68f07ce13345db827500ed11ae82083051161058e01a813500b21d1c01f85a11a22058a21cc8211069058e21c80f11b7203c434786950fb60f9c8da86e50bc21af40b14439897a13321c8ccb108710a96338866f117d0a7e18888aa8087010c44741638bc20a940b142758bc21b0a125c1350423132400641cb8dea0c140e58ba919d9072e2f285df195905ce33281730faa1a5431f8e46839304d42eb41738ef208420b1ccc90bc2329a078c6710cde2de40784109a03e0c1466a40ef80b21d1c9fa40a38cba17bc9b24061a2b229ba02cc0a3095a00d4347837500b2004c03080ef0be62eec0e583a5073a09d4036824b2756008c23540ef814612b41ba80590d1e004c0308035007e2d745b880ef0a1a072440592d704fa1a2c6ec83a5073a04249c093ab180a07c444240ef8d1e0e446a291552609018631a8e2680b30dd402c82a10d1e0a8c2f98bbb190600d413a837500b20a8c34785f30f2a2eea02cc0a300c20164347811c80c3028c02c85db0e8e234c1ba828b006a00fc0308135053e1a843208173099e2bca030c0350146016498d81351a22176c3a388d3053e484423b405980b20dd43ae80610e8e00d43f185051166028c25685eb0ea2058c9bf80ef00f20d4435a405981461d1c02c80a30e8e00d41ba813516ca184c42088b30c6105ce2fd81728c63028c01a8135158604c4332837126f605e492a8333239e18c20e4c111278a072214fc4cf053d19062678af088ef1d3423b80e70c06358a2edc4cf16f5065e2ef91548147028c3478013032e112a235c98b005233940f885c284eb))))) (q (q (q (ReplayFast.packedGroup 6 0x2db4182828b095a16c43f386b5000e2b747db89890b710c161b88333095a0b3435a8109000d0b363088533091e12440a8851501ce17e46ac41eda11a07b2164cdf3217e21da146c6a10671033639f91b9175501361cf89928077013409a803b0d1e0334009828c855b0eac3fe428d855a00ec146868f236a1c149e186c30bd2133400484bd0b250a3616680cd855a00ec00480cc84172aa41828a68819b1a3c8da86a1099a12f49e181370bce19c454740778a0a138c1bf9051073a120a026c03b055a4fd201dc2ad00ee00ec74081c880770134156807704163f7c009928514b246d456f8b070d42179c066803b02c63e6456886010de24c82066c07704163f7c156804d019a2b447cc8a5900262c1c2f391b50d421d2c56f9285051a155c2588aeb24c638241ca85b127d903362848111073e0332146c5f114b22c1c2f391b515be19dc350874b250a170c0e18f9915a212c470482c917ed082e15680770bae1ebc43f86850d321a5c30c812b095a16c42de88410d8a1d7410587e3048f148442c420b8bfe45fc3fb87f90e3e1b4c8398605154d031639683e6809b0ab403b80c5026a0a34026828d055a01dc0628fdf236a1a844d78a590e0a0aac3a58b070416058c03c85e7221637ec1b58e091d8207cc2d887ca84170ab403b80c51fbe296458385e70e962b7c1468557236a1a8438285f1069a2ec49f681f30f5216c421e862b0f861c5c7c8824715a201d488a820a869b0e541cf86bd15a10a3603b82ad018a04d41568077018a3f7c56f89af14b20a3422181630bd20d345688397264233ec8fc434d888214142718551026214f2146d1b5178e1a844d78a590e0a0aac3a58b070bce0a340b1910b00f237ec2fe87c3075a189a146ca59160e179c3a582ab15be1c142f885c303863e6456884b105922fdc14640c58e0a175c3d7887f0d0a1a5c30c812b0b6216f406288c10d890ab61568076861b29cc4d78ba115a10b36221807685231354368845d20ea3af2139c4d501b101861f4806082db15543c8411d89da42f409286cd1c6a1cc47c140db8c06178c07f40af9b664f2408e8dac80ef036c057826b026a01dc06d80af15e60024026816d15de09cc34a87db0dca2b5c57b924515e109ce25e8ad684d729ac1838906826f2ac41828a70815f036c057878d015e036c35086650012133c76187d5026e09ac00983cb0bfa04d4148413781b60024267807716123b0c3ea86a10cca282c3d685fc806b1de4320830d0bc600d2057c26b015e13a41398013009a036c26780090cca08d434a87d5079634442fe87d320a6331409b81f3059a0c363bc86650c821ca42f182b7159a2b6c16789aa826f14cc11a86950fa6414c3ea8779026e0b3653792e10bc6454476f41378c823edc2f18fc3006b0b3401a40af81b600242678273009a08d434a87d504d6004c33283cb1a2236e409b80db04e609ac0098d11009a08d42678009079636e42f5850b073e08b414883bd022a1ea434991cb222a02bc94942918c8e178c030427380ee036c00484cf22c21a543ee86fb02a24a820e1c4f50ab60e2a06dc0db04d62bd208ec5550699013634492770b764c6c230804d23fd03f636681250de903d625b85e907a9036e1358a7300ee09ac9688b0714b22bac5858013135e036c2eb8ab3023a071428c832d0cd21dec639879d15821de407a8ad101fa21da07ac39f136e49dc56f829115f9036e00989af16162bac28c82db06b2036c0a3830d0e7a03d408ec4b7023903d65858aeb25a203d408ec13515bd03d619688450cd203d42f18b0281eb116c33b851923ee1d6407f889f034e070c1398cd281b7047448790db038203d43ce870301b62a7a27ac57f0c0e1ee2148d3af0de613d2146ce991d2e382203bc07704d62bd45358a51060e179c1968907051a04d456b428d801212f42c98af682db19c43378d6080ef09ac03b860f0b664f0c2f38529236901de30e87ad0b6601dc30e816d0c76112a0b6cd1100120d6450584cf0cca14a470485fd10d6394c3b78db9129229d4426884b14b62b4c14682910f3a48d40d48643028e1c545d0816c8c7726dc4a48a0b0a5101de2d9861d00ee179c52d8a4d0a3a18fa03bc5b30012133c688863b14ea296c570832d00ed18ee7db84528c5325244bc84528b6709ac5398a59065a179c3348b0b0b662b7c96881350cd204743b7851915d516ce25b83d51615161e2da8586851f3b0c3ed86d30b6617fc199912b0c5109ae135828f02562bca147c26b051e233c09583ef218a2b7456785d396122bec193c4c30a3a3de2135c63b04d62bdc1f788cf24fa29442f3832715dd09ae14790c5119e18ec1f785d304d6179c36445d3898612dc562426b8ba609aa364c91f1499174e3078d11018a174c729876f0da60da407385b50c5509ae364826a923f296c52988d38a3a238a135c8d316be333c1358cda864f16d419386670b010c9e5e98cb90cd20c9a47ac1bd26de15b2471c5431c5645fa469c6a111c616d44f188d291c7238c4f192df19d5238e350858111a7039c3b7437d8bfe0df227ac7fb0e3e1e7c27a48cf8e6e0a3e31d8685051e14b490f80c510fe04ac36287af0c1e23042da875c9183179c2c0875c851f18ec095860f0e9a1d44362887f0f5e1a8434286970b620a3c28e87e2851f179c2dc876f051e19a453040a38ac2) (ReplayFast.packedGroup 6 0x17fc33a849b1a01086645388e31a0902268ba87471fe501ee86584eb167e0224836861100f612440a880e70bf217fc58241c9811e22fa03dc795167d013e03d804f0256175c09a807b009e04ac08e8bb70496086410581c90d1249dc2dd8557236a0e5428e86770d5622e4859421980f6013c09585d70076072498d927703f6080c10c41c980f6013c0958bb7023a46d428e81310496150c3cd905324ca0f9a08ec4cd15bd013e027803b00f604740e4868b05820a740fd85f30b7a033c96a82f5045e04ec1a9411d8076013c16081fb004601ec08e8689042607c48a482f5045e18c208ec04f00760a742e186850d3200ec027829d0b860dac2ad801900f60474988873711561d3483682cd0fc5047601d804f053a0dac16081fb0ab6008c00c93dd0252170c34284eb0be62154324828f0af1013e02781350239082e90a8ad08303082c575404f889601ec027868904d64b040c0811d00760acc182c57f06990ace8da86a1176e04dc7cc85b107ce177c2fd886b202a246c266426b8302013c1f784e88303047401d81810671092e5db846b096e2b7a0c0c03b0be6013c2ab811d0f6208642b685b1095a01ec39b8bb7026e46d40c081630bca09ac80a824b08a509ae09b852915be0f543348a7284330e749d941818e6e01ec8da8bb71122092c1f385430bbe17ec311415b8be615b42ac8304826320fc57e404f823a04d401d807b023a09ac02792e909d2170c2f988f5026243ac8b88bba826f04dc5834131826214ec1258ce8817717cc27d404f8896432c7f1807b023a00ec135804f1fca4ecc186815b0dc212b432480bb06ba4bdc247835f030205441bb878e81771a1463186e101760864174934508660fb488d872100021cd43c78fb084333f9401286e10be608ac2538e110826096400081eb076902ee63181310be615cc05d82e90e8a0acc37081f304324d14219911b00021cd47d8837786ee0e6451a421982a23ec46658735177a0b3c65e40bb8be61a1470880bb05ea48ac6e4841304b102ee10c80ad01761142027c30d0ab2158c096815b02b2013c014430d87360e8c9d9426b8be61cdc2e180a7186a4eca08ec11d00f60fbc2eb411d80f61d3408e825189961b143d7875d11c6146442c40ed8e9a132c07687e2823b01ec3ae86c50e9a175c29687e30ea203b646987ae80f700ec6e0807a81870eb42a98b450bfe252203dc07b089502162ac80f080f703b4042803b023a0fbc09a803b0aae3f9455084f320da102406181fb03e201ec11784a5047a49e2061c55727620944014866111620ec4061883d027614e208ec135023a170c2bf8139063104762f990cb011a41b407e855b03f60b041b5811d04ba20ec92388b3093104762058417210222cc00740fd811a04ec09c8029180a0e6c07e849f0fd503f61f685ef23423912076c44b023a155c34483ef010a00ec2f992e909d203b409680fd03f60b041b58855081215e207ec085023a03b41f784e9007617cc2ab812d0e823f94014839b0afe10148b8815e81db0fbc27492e90aae00ec7f2868920da102407e93810fb203b207ec26b0afe16c4299862901f903b61f784e925d2155c01d8fe520da10249f280ed00510c162f9857504064eca0aacac1160e1794186411d823a021401d81550ab21b8418285c319ca3a1c66f4305860a112a1e5c7bf0e310c16342803b0be605542ac839b0ae61efc08e80850dc2432c7f185b106e20ccc012817b095a056c174837506fe0a2c127842b00020ed41828a3d0212287a1daca251462261c50d4305860a039c1bb83999446161c51d43778a3211da182c5b90a86177c3cd8a1d1452125451d4155823a021401d815506ee0c14023c5c3053a17cc101804717750dde2e1834d825a0c6614e8029040627a20aac11d010a05542254047808e13ea182c3a70609055601d808d02aa04b4094408d8be60064101808d1cb5055601d938102aa0c161b593b282ab14cc7f185f30ad221540aa828f86ba123c3c3837682ab3f8c2b085690d0a4f442bc411d810a13ac18c90cb02aa09ac56f811d0ef21e7444241558012154c5a2828f1291021601d8085026a14b405385b71bc6112a078c1390051029e2f98203074a2eea042c15500760c142ab8085014e0dac1a683990905029e41585570f6217cc94f80a720a211e40fd885502bd029e2ab87b1073a4e0434485f3090a4f9430381fb04260dd442a8eea810b00ec18285570f621a2429980a70be603c401181fb05824f741b5800d10aa11cc87f8085091d03c60538155060a00ec2998d110be60d341da847f08fa0574082860701ba0f2c1ba828b01e2123c35a40f1810a4b840a8866501e2262470443cb8aae030c1bf4087a2d60db48a08349010d030e1d780c2876b0d342ab87b1276633741ccc6b1192d0dfe1b8837506963eba1b5c5f30ab607ec2b9434d8cba1ec482843399056112a182c0a702aa170c0e1844a82ab029c01d85f30a660554182868909e212fc76783b520760ce4251844a8673155c3d8856903f627f40b28700860b029c182839884d709ac57a4305814e13c20aac9790109029e34283ef1d4a05541ba8b6d0c220c142489177014d0c1601d85f30fce112a0aac03b07de0dd430890cb0d0a3a945b685f30a660c1419c848f092205440aa80a6867300ec2f983ef21961a147528fe306ea)) (q (ReplayFast.packedGroup 6 0x8c1b8813500861a242ab80470ada0bb423040478076013c01183710be6010c02385570d120dd4150829b06fe37047068fdf00ba0dac3ab8203025a0bb405d802880bb17cc2b49311190613ea023c37106960dd414d8444808717cc1ba82a106e237047068fdf0b8609dc02380d3053a2fe402f8ce5049e0c346ed8e0114061ef2011c04f0076017403d8e810bae17cc0118ee700fe013c03d8e81007617cc02e80231dce080c2eb8dc1044e0a742ab804301e2118c1d8859d02ee0854030843b1d7901860928e810bae0224030835d00121b32021c5f31dce080c2db8898804700ec03d804f1d02175c2f9805d0b76008c1ba83711ad60a6c5b682ed0ce5008e02e804f00f63a042dd85b10bae00ec2f98d110aae008c021808706d61d5c10191df01e2118c1d880611d7a14bc1bf4061824a3a042eb84ad01120d7407c86cd00c21b9a044c49906e1021e7cc85b10bae0e542b4800d160e2b043668b0b0d76179430085fd0de22b44237864308b218946c54043824a175c2f98507011a1ad4836835d01f21b3437386131b8d008e2f982730da222642cd85690242008c021407f86ea285c4bf407b809e01ec7f1805d0d1200ec2f985570ada118477382030bae089c03f831b09de021c2048a3705ce0dc203fc5f30aae15b470f81e3253e0bb4007407b80ba013c2de85d700f601742de85d70076013c2f98d110b76155c344807f063613bc043808906d61d5c10191df0812028c161837100520d241bf80bb875e08f42d740a39896175a044c569001a38fc0aa40878be6141c046864b0d6901fe2f985bb0d12141470f80a70cb2021c04483830ad201fc24440898cb648ec25380232291021e116807f81c2048202ec04f007617cc02e8e810bae0e8403f829d044e3704023813b0272021401490e908c6021c284934c810f0e841b888b30f7901fe740807e80bb00ec2f9804f00ba089c47a8fe30bae37040238087011213bc0d182271fc60c6c277840917e6376c2eb8565192d022670f80c30c221242043cfe30bae37042f9850704ea1ad418d84ef01861844769405d807601742eb807f9b82170a02ec03b009e04ac02e8e390c2201ec3f1875d0d8a1ebc1d585ff1d8901ee2848a171115017602e87e3009e186442084570eba04ac36286850d3212b43d785ff0fc6091c35f405d809e18643428699025600ec2f9805d06d60f2c1b8807b00fe477c459854e80ff0dac2f98573017601fc32f93df002e452203dc12b0c32141c840808d21de22ca02ec5f30c321a14095805d00f64c4484f83cb06e20ba48a4407b8c32141c84088b306e1013e03d81350076021c04485d71b82013c051844b0be6155c2b681e3024d028e043803b053a02242eb8dc100f6011c09c80290afe112a043c03b0112175c2f9804f0026028c225808f0a1e3ff42bd84290542021a051c089009e00ec00985c30ad2017422585f30a1e128c2798aa1270d022603d868b0d2e01ec86285bd00f614b4095808904a21d32044c08900f600ec1b5812b219603f42254089809e01ec296803b01121d34420812710e2216486085190f5d022603d804f0a5a00ec50b8089213e43a48658561269a0dc435884988113143c3c4407b8146155c01d85f3021a15b41ca8ee704060a7403d80ed023a2edc044804f0236210c1058dd32369046e2ab856d0d1211842748c351425043605185bb089600ec076810d00f62edc125811d009e3ff41eb92c70301043605185bb011200ec027844b0ad2155c04784a307360e8c3a993e5025a119a076c3ef0145033e6618ab48147022401d804f01460a7406980cf061a004c22540d3853a056a067cfe30147013c1f886850d3204ac067807b01a6028a073c1d704d20c5a051c04f0112033c09680a3229a05740cc40a38076013c051808f0b46231a069c279055d033e02783f10076013c067812b0d0a034c17a81a10895034e09585f31cf207ac75b844a819f04ac342807b007617cc2b480cf05ea22c4051c12b0895022603d85d70d0a487c03d874d0bae04ac36286850fc61d74044869b0f5e12b4469408980f61d742eb812b0d8a1a143f1803b0be6013c1d580ed01461ec4836808926de15a41ce83eb019e4e044b6408986d61a142f9850d03aa1b2c0a4407f86d617cc9f4825680f7013c03d803b002601fc04484e925d2039c22580130be6023c045810d00be034c08d410d8be6143c04784190812043408dd14106d90436045850f011e17cc150810d1e8a307c2bd40e780f60224027803b0026112c97484e9011a41b420488c68113013c044910f0b990226027807b0076004c278844b0a1a4f7408d407f809e01ec01d80130b860224073844b0afe01fc18c40e7a5d213a400985c30be6089c20486148113004c2e1829d008e17cc61a903c80f700ec2f9804f07de04ac7f190cb0b6212b450b8d1100f64b941ba837103920a2c199808901ce35a46cc8d4b261a0c72073c0e70cce05cc68d81511b2a359433a82ac82e705cc2f281191ac22fc46448d790642473a0b9cd171a0634344058e6c81cf350c5da8cf91a8e179413740898112039c0b98d291b5612e46ba41738cce086413585e50c560e5c70487c30ef205ca135c5491a1508664538d211ef2342a073cd371a8233fc6a98515114d02260448b9701ce05446ad90c11a0d039e10c80e70a32) (q (ReplayFast.packedGroup 6 0x7f4027807b006e1fc43ef83b10276002437c82f48013008c15d803b0d16010c4e0865705aa011c09a91710d6207f4027807b006e487c02e82ab07c21d2c00482970fe2041c3ef83b1027643a41a185690fd6471c1f580550e5e0f74130806905b608542c8835309220c4c21283610356493c1a0407b8b96135408f404f804600ec02380430d16270409a921f22e2013c5508c94809f008c01d804700861a2c15d82d5138204d40fe8037243e01748b886b10d5e470408585cb04fa0374119927706be0aac4ab83e10e960da44108592808f00ec09a802300ba00ec867804305761a2c3978037138245c4023812b03fa1ac409c8013110e172c08f84d5102e0d7a023c2ab0c220f741f08491008e0da41af40478efe2d342ff8ce68087008c01d89c102fa07f404282828077008c023803b0086017493b85bb009e48949c688230eea1e92027c04700460aec02192771a320e1416a4043808600ec011805d008e1a2403d804f243e270408b82ab22e20f843a5815909921022027c0470d12008c15d807b008600ec68c80810226040c115804f018102062ab82bb03fa21f2027c5b10076008c0238689008601ec08181170576487c08990d301e601742ab877304560e1c1c7808105ea16bc19985f7009e19942ed84c90e721a543eb8b091362296c6888434809f0af49bb8b89009d02064e085670b62045c86980f300ba0aac10a85910a4e45c411980810c62029c2ed84c917fe208405140a784663444155874b1712029c4648b2a814f2ffc0e88cbe8103045c2a784e880f7011c01180430076017415591e507de01ec040829707c200243a54081808e1a242ab80230576010c31a821300f62704024808123ca3464072822b070a068a03dc0810046011c15d80430c6a084c1f791e500760174155807b0cb21ac42048771063609fc241407b80460aec02380430c6a16c4040821307de00ec68c84551576072c688831b01e601741558bff1042029c2ed807b0dae2cda053c3cf009d020601d8023008e0aec021863504260fbc8f2805d055612b427791c1131a172c23a85950f2634441f085b10e96176c053407f918a3ada023c07f0046011c86989c10576433c083813f0d0a470401d808109820c240fc40819382434c15d90cf020e04fc004866b01e6470434a87d50ef2203c1848b4680ff008c02390d313820aec8678107027e1a140098023008e434c4e082bb219e041c09f868500760174061404fa5a2074456840478046017403f804301e600dc023804f0cca002411a84c9010221e434a87d50ef2201c3544081857e2d5c4ed404f808e008c01b805d00fe013c15e92d10119011e011803700ba011c03f922f008608140fe804f0576045c4c690510b96052432780bb08e220a40408e1d095a201435085c3186a17741198524810300dc08b8829001212fc2788ec30fba1bec29986a108be08cc4c7846d0eca17a404084ff169502ee0fe82bb022e0524327803700ba02ec40280c38b860aac3a58b070e22223a05dc037022e226a053c6950fae19944f387ad0fd101fe0218023008e07f402780bb0fe2040c5d985c30886008c02381fd0086017402780bb00fe00dc2ed800901e64ba434a87d50fba1de437d82331a22103c2af8acd0bc613fc5a4407f8046013c021804703fa02ec01b80f300ba01fc0818bb30b8638fc22192d1057a22a4974885306c6029c2f1850080ff00dc15e80f30576048c32788a3036a01fa05dc5f10576045c28591a5029102369bb808c814f35346aa8d491a6a285465b867513d5028e6dc85930d4e31a2046cac115a22b7c52c8457175d022668882330f5a01ea043c23300ff2e245688ab3160e2c2c57e86670b6a0a3203dc5db1b7101de29983db019e2aaa02ec2011381013e01180430d0a013c15d88310245013e34282bb1176433c0a481fd1381011e4e080228087433c011403b806e008e0118135009e008c7ef8043007601748da8013026e047433b804700f6082c258807702c64c842f283970efa1bc436e87dd07fe466406240778a12023c887819c808f010c02780231fbe00ec02e8013026e04c42e180470b6a034c1058395063901760118135009e008c7ef804300ba00ec08e807f263646d40fd8203088601dc0b1820b26421ddc1f3878b23a2060203fc04f00463f7c021811d00ba04dc03d820b08ae12c48da86a100fe021c0b185a102d5021e0118305007501fe02780231fbe010c8da86a1023a017409b807b0416115c2588557007617cc2d0816b02c63f9403f812d0e8241c40af407f8086013c0118fdf026e017408e807b041612c422b91b50d4216840b58163007617cc03f875722e20604290905d0a9a123a03fc04f00463f7c021811d00f6082c258839507ce06042ef926280f7013c01180430aae1a2401d87b100ee07ec160821303e221a417a405d804604d402780231fbe010c098803b023a0eac33d805d041612c422b807b0b62002406989af14e60e5421190e280f701ec02780231fbe010c08e805d041604c41d58443098a058a03dc043009e008c7ef805d041604c408e803b026e170c069839500c316d418e405d809e008c7ef803b0a0a138c0238551088206e429e40478be6170c053829d1579010e01d85f3009e0dc41a5837500863cfc6b581c9229a093c3d582ed1dd5010e01d85f3009e) (ReplayFast.packedGroup 6 0x6410b80ad004e095412180bf05b1009e3178a588033444400c802681f34e7490b4027804e2f92071d2c3224d037e9619120814b000c890409d8cde03e2047c5ff0bf62be2045c41501be381a03ec18300f901fe1688f9680af215c004c6571fca17cc0048ce50ada104402b805f18ae02b40b8825880af101c02ac00f1406000c87c40098d6201341fc8239001248ec02a81fb049215a412693e926a231746df83d7212e45c427b918d07c64bdc1f083510922109401c86c700ad0156004923b0cb6195c32786590be603ec42a841104ba101c77540098cae3f9402685f30012096c2088e4280131ac432b864f009a17cc2b48d3900aa002412c8c5d0c6e027484b842901ae45c424883eb017a3b1c97b83dd04f20f642d783130b0a0c546494009809a08e48cd911b22e2003c97b83dd07c20d7c1fb91ef034a032c24891530ba2108400483d880ab17cc35885691a72015405c80ab016e446c450800e80ab15a4358804d07f217cc12c8c5d013a0f5c8b8849106a213dc1f192f707ba0154212803904da16b41af404d8be6023c02688dd27e222fc32b8753222e02dc2b6823700fd0136026811f11ba04742b491711ffa10a4047850f0be61ad43068b671f5d0136052811f0a1e023c2f9804d1bce23740718123011630142b987532101029608f80a48247379c46e80e3011e143c2f9816e823b047408fc0a9016a218c42f8450823b15fc18c8de701c62372025c20117e611a40258f8e823726cc35a40c183820302085c679067e4a4206ec39f0be2142c2d880dd003a042c5ad41138bd20642086c00314ea0be454640fd81a6039c17e8037154d03ee2b986af0cc503e633e867518a903c60c3840281db14743b585d481cf299c17c890281a7000c53f40cf95be0bec533407d86f20ff410786e300f9031600c930680d3220473d89d68017006c010802720e2031403483d9019e003c1fb8eeb069e43f42fa93e9006e0f7411281d70f52002c14388a0801708e41ee86af092218e460485690b821cac1f1801303b2002c0ab40cf87b2195c327801b004a009c1eb9097167a13dc1f183c122360a5c31b862d0b4612442d783130b0a0dcc43940698c3a48ec10d9357242e085c1ee85770626003c1f08429016e0a1403483d724aa471c24884f70886015429c8211091d031600d9071004e031410d9357242e0c4c1b78005230221b2062c01b20e20f6406280d3019e3baa069c01b20e20f640628491004e0f84067800f07ee0ccc1a793e9006e0f7411285d10f522c0458282390c42187c08c8748819f12441ec86570c9e0f5c84b8cf509ed031601280270f9e4d446bf831307ba43a416f929b0685030e2f38ba08183131c16440bb80060d3a053c5e12441028e545937314e5022610181fb0051021e100808580062542040c281166101ee53382f714fd01de19f810880e72acc54f833b161501762f5917121d615ca027c0030b49011e001868c8087000c002403b88ae12c40b540358b1e39aa011d28d27b100761cf936a8013014c0734003801201cc05880b30006003c1a98037003a04d401d401d801202c4059800300e6003c1a980b5015201b400e801500e201bc29e8023006a218c3b4837502520274707926100be1c9440f40358012000c054801500be02d4058853d00e601bc247873b1019000e0238135001200d415d800300861f0468c4043800600d400480a90086011c869804f1fbe3ab411988950ec60aec0c580b5016602c476b82f50cd60174221887b109213246dc405d8316021c26480888007010c01a8009008e013c7ef8ead05521d8c869818b00da01c403788c3022e10dc27185050482122c2b4800300ba12f441c405d831601b403888e11126217419d827a809f00d415d804f001234643e08035001202a402380b5086e1132027c009016a02c401a80430ec6011c15d80b301520b6c76b82f50d0a3ab415480b5016602c40548ed70ec60054038805f009e0734274845117fe187403b404f9d5a045c3f64043806e00d601a80470012013c7ef8042809f00d4004805d0256010e21c8848806b011c09a8009006a013c02e88630102010c1f7818b010a20e4427807b0b2612cc41b4085816a02cc30b801d002a04a4036806f10de236c46f882711c222dc2fd88028103013c05a80a90dfa113a027c015003e217c44e4035808e04d40048015003e013c42f812b040e00d42218080806b002400a801f10be081c042812b0026073440a818b10920a9442786950b261f5401a80fa810b04ac00486fd01030034424404f8012011c44a818b016201747ef88630ed2013c427807b0102010e2ee905b00850206152818b09921a543ea8f990bf901ee35c819713a501767428008809f007400a8129016a02cc30d806d00de21bc47088b707ca200c41340478012008401d808100da005400f80471d5a0aa4027805d0ec60aec305881b0aae128441a807b0a12322a040c009008e00ec02782bb0c16206c177407b95422ffa02ec3ef009f0aec00480b5016602c4054801d1dae1d8c3b04047806e00ee004803b004600240958e811d09010e188829f0bc2235a01dc82d10020c1c42440238c16002601182bb00761a2c02380430d620b544e08135243e07f4027807b001249dc00984431e350026011803b00861ac434582bb0cae0b5402381351382)))) (q (q (ReplayFast.packedGroup 6 0x5400f85bb263649dc0188131040e0e9c4b2800480b3004c054807102ae005400f8037040e016442440b1816a02c429e4137827202c405a81370a7904ee31c854b0c6504de09c80b5015217dc2218bd50bd604ec31c854b026d04ee036813b006204fa09dc431002a007c221813b001a010c01b8fa282772354470860311b504e609c813b027f152c3f7413b88862f543f2800e827317dc2f586390886152c5ea8449088204de31981358bd618e42e086570ee2003c009805d0376280c885811b823639442e441318316217441388db115a10744654129a0de41d41c68572824f15642b9408d857a0232091c0370006008a08fc11f07a20f1c807411f878a3bfa08ec3750109044e33a80da821f2bf41d58ade81cf078407340fb8b82021207cc6970109039e11892cd2271038e0018a8a81bf051c068c04f006e028a056d21d02e9014e029800300c22a0a037c00314f9014e037803700a60184051932f0a8e02b205fc6970ca2193c030932f0d3a17ac23d40ad80c2000c055cbed0285014e0308053014501be00180ab011601bc2bf850f270a32443ef408b80062a32037c0bf0156000c03786670cd2022c60a8bad171d022e04580bf00de19a433380ab009e018400181c701a22e4c2a380e70a3a02b2068c00301a102fe0018a7a80df022c06f81c700de000c05f406f81562eb403740df8156013c04580df01c60c0c03780e78006151c5d68b9480df01bc02740e3809e01840018c170a8e4cba06fc0ab011612ec28e85450f3a1de4001932101be30545d680be81bf12ec28e85450f3a1de499086771c621a84001830306b647dc2f08a6f01a32eb453e40ab800602ac9c240ad9c922fb429d40ab811603440e3804f015a151c055800310ca266453d8a8d10b6290c53f80790a3603d2068c04f015a151c055808b0006304c4ee8c23182e070435088130976147433b879d0f3e1c6c38f80b3171e219459385e9068e47e431e935b1c9902ce00192d2815b02ac0458003015a304c60a89dd1846199c07b81c10d4202cc43280bfa5a62e3a059c9dd088e044c59340ad8156022c00180ad10ca29f44cc8a7b151a216c521866701ee1a842f480790c021bb48c240ab809e01bc055804e8117022c05f40ab93de0e2a045c00301161a74256894700c224f42a389390a3a150c076879b20a6250400185fb24ca250c2df893e811702fc037d32f00c3000c04580ab00c2251478c869d05261a5c3408947127212b449b86510cd624fc1d5806f2166148449d406f872a0e5c9f6893480c3022c03780ab016623c434b865101a24fb41ca868111da3c64474829311ce018422188ee81a3022c03780b3015623c434b868111da3c6447483ab0cd60a4c473869d095a23cc47283972166148447540b3811602cc06f8f1905261a5c34080e312c2259c4ad89590cce115c06889130662258c73982dd0fe5034606880de81c7037c28386970c9e0a22059c0b301bf022c05fc04f006e02fa059c0b301a31a5c327869d0be6153a059c0ab011602cc4908f190d3a0a4c34b86811246245c25689150cd624741d583972166148448c40b381be1a8406880b281bf022c48840d18156022c333890f05262402059c5e9066202ac04586010de2243c78c829312064c8448040ab8d1e013c01b868f017e022e0458f190156028e0018503014502ae0458f19006e013a045c0ab0116000c0598503151502ce01b80b28157022c05982f9060200dc539408b80de000c04589990526022c85a869d095a000c0558a7e817b000c521408b80de0a4c05980370d2e19ac34e84ad216a0be44cb8a6d01ce022c53240b380de013c34e82930d2e1a04256866b01660bf44ce8aa7155a022c55240b3800629fc4cc80ab950a29f4546878107561ddc3c184931501022e22b87810756108a037c0df009e01bc78c8003016e050a037c0b301be013c34b8509234a022c03780bd01563b6445a40bd8a1202cc06f804f0d2e4694045806f0c9e02f46e185f125e5022e0ce820d01a2022a05fc0030a0602fc49840df86e20dd413c88630166000c06b80bd125a145c0d988dd089d02fe2c58944816702cc001875a816702e4001804f1e32050a056c00327090256001888c8123472c04891dd0d25023e537804d13e1014e34b869d0ca21a0c1c584ea806349dc98d90eb00a900b632e856509110066011834f0b3e3bf47da814f0032043c0838095009d00661a780230032167c77e4019869e00640118fc900a600b47f5826301922ffc7da8a79156a20cc4ce82e118c63e7c43381a500621b6c36f87150d5a073c28f8ff280633d0c0198597200900b61a7801900463f241638fb5006200b4347874f18c6219a016c023069e0b1c00c8fc91f6a00c4011834f1eae318c433808f005a37d411c89ff0fa100c68cd92811f8208e40fa8030812b37d40a0408f869e1d3c4368866804f023c75a4019869e00640138295004e006407181e722f2008c9e980950d321a7434082652032023c9138eb4812b290452182f7148d009e06f801983ce2544027834f0046006487881df22e202cc1428efd004e07fc8fd800516060094104914b071240141e1900a804f079c4a8834f004600649068feb21e202b405981df1fb63a9c013823f1eae011404880950dfe15fc2b39066803325440278bc103ce0d3c01180f927a6) (q (ReplayFast.packedGroup 6 0x116c0588e9f1601030602a804b14e20be4971890c80ab012c02a80648163447c58040a980960252053c04b00fa29c2052c2f912190156567805515ba115c00b804b14e219a45798b090d4219dc2ec87fb0baa2c045198a9d0c020adc2e285ce80ab4314028c90d00060144544404b80062a2401b8ab1014a2a7400b8af300aa26b401b8ab100062a2419a82b9009603cc08b8acf0cce02a455f8185014d02a6261825f072e41e2025c04b160e0b6416a86551d4a2b3c333800315120ae401b8ab1066a0b1c82580a794ae0cdc5804055802e112c02a890d2412196c46340678a1e066c856914d1266137c7204055806e0152025c067006e2ac200bc04b00062ac4544801705fe2c1a052c2fd1219005e00b8a9c814317c45a8409981ee030204bc0032425024e2da87cc811b000c8ec407f800645e203ec00322f501c637e81c280db000c9ca406b85a2079201ec5df0689005e5748017135a059c0018a8916123a0401e8adc802f005c486804b00ab2ac417e8054802f142400b806b160d005e740801680d7012c5588067800640fa025c04b121a019c8628fdf26ce139c9618add0ca62bec584806b159e115c00b8507157e2ba42908b011d6a05b200bc4e71fbe15442d59071002e06e40a2406b8a0a10044e190710b55019e01b8065812a2c1a030c4e71199012e025805580062a22025c2f90095014617e82f91562012e01b8a708017002c36740438006225a020c00315064d2c535403d867e397201cceb5004e1d52019c733144100c6000844e804317ec076400f8b824cba000c0330086000c000803714de475c01940018072110c019800d0082171c0078637089200841d4804b007a17ac0188051000207ec9f485c8800300342b48b5b061605ec000405180be00ca018c00f0c6e00c401940418312003a01cc04b001e170400989a1001e170400984430066012c2dd85b100721bc43ee9257146a1bdc76a403980720e5c4cf40398082014401c881d1419014637b88d0808320745134039934a0f7c02840338096003c2dd85c108862bf40198013007228e45078a15145601041cb8051814e1ed437780248073003c2e084430b76012c57e803300722c0c56883970bc2180c2aa82f115d6029c6bd805101e21ed2028c3df0dd6397c0534039801e17042218ac08067003c2e08b0a804b17849a740218042003c2dd8e130096170401e84430bd611249a2812920de158c012801b08c6004c04980550a9e03440af807f10c100860078021088600cc20d83f30c5a0192019c00f0c5a003c2e080330886496c31b803905e23fd201cd25b0066003c2e08021088600e4178902880730184028803d001e18dc01c925b0096110c2e080330b762bf42d8853f012e0bc4816826715a2211c5818ac1072e0f4c18786031671018601e800f0c6e00e492d803300c2051c2e08021088614fc7788f111e2a3c3477b809704ce1cb40358f1111b2362c3d184f902fe01c201cc0671de2032c77b4033801e008401c925b0c5a18dc032803300cf03240638fac80cb019420f8427205901968148421206900ce221803d07d6003492d8065001e18dc01c805100c2051c2dd80210a7e00cc03e8fbb1fa23fe487a900d034e0d9429a8709129500ce221803d07d6003492d8065007214fc0108061028e003c2b4862d0c6e01b4019861d011a028404b8fbb043e3fe2032c06500d6019c7ad8fa10b8e4e3c0ca8252811b051c0c6808d04e23fea04bc1a9035a06bc7c98fb301d2448a046c14716a901f629f8443004201840a3800d001e15a401c925b0c5a18dc03685bb014a00cc7e78fa91f8a3f4c03581a904ce2d52036c051203a40847f88fb9204a032c0d4826719a61c241b4894a8073496c0078637007a3bdc221800d007a3c3477880cb00720fac0364039807a3bc40108f11001e15a478184430aa2112428491f51dc200e403e807198c63bb2030c00f0b820342025c00f0b820084282855109c60342020ca3914560f7c507400f80c2000c02084e30886139c26e85eb001e19442b7856d00b20e9c04b800525a2004c042804b0119003e22185eb0082138c038856f0ada01641d3800f012f00dc6e087a8801f17ac03884430082138c7008097001e01b204bc5eb00e2110c02084e300b238042b78ddb09ba139c01e80850096004c04c805501d6198a038c657008201b62f5854e80bb000c6fc40418082008400d85510a0a00f4221805d24363b440af405d808200f45f0405996ee15ba020c4430bd600842a885050a1200f4020856d0d3a016402e805f806e010a02ec5eb088600842a88505007a1424020856d00b200dc1d383810006057c1a7886d023e006202cc6d502bd01060108551088614142f58bf3007a15642ab856520de068a01ec021088617ac94b803d00b215bc90d86570cbe19440208401146d00f601e8059889245ba01ed07100ba00f432f82d70b8218dc08e403186da010a010c54b088600845ea92730376003c6e1402188862f5429785eb0892152c010862d0c6e04d483d40218bd6008432b907a804311242218021006210c4009809717aa17ac2b7916f00aa41ea018c449086214bc2988dc50026110c2f5854b0235008622180b1086201640108ead010900862218bd5016210c402c8013002a02a402f81370bd60aa40108809092204ea010c06d0042) (ReplayFast.packedGroup 6 0x40c0bc818f014101961ba85c100c9006e00d87a9186a15fc5f940f7801a27bc00685f30ade08046e0806580021874001804101f21a740328683010e2a9c17b8114814304444d14087800218740868a6a801b17046e080870be600340d880a101ed03ee6e0808481ef370407d40cb89d20ef4278400d801a03dc2e08dc1000202140718ab3014e264475480cb051608840e98a9e81ef03dc2e08dc1010a029c2cb40f78b8237047ce808480570d9c07e85a9005502860508e18805f00bc07b411b971a046621f84b4822b000430e8a7f00ca2a0a088c0010c3a01944d3410d80ca299a084c001159218740328ac481fb0e7409340f798ae15d202ac9a700aa268a079cd2516c2088c6374031976600c422640f1a1e207a2004c5f300121ada075cea5022e388201dc6a10075035e272809a817b1f1c04d8001017a14c429780d702be220c783844f136e21447cb8bb081af0dc41ba82790a4502f600087c7013625342a886b306ea035c0978229085646743a0815f21d602f2074c01f15d9037e0018a8081a7000c17d8a80819f25ac17c8c308183309417c895c817f1a1c7c040bd805e2eea059c00322b902b606780d281574bcc79f40a39796275c03c8b208133193c32b82970b3200fc2d383ad0921024e2ef931e811f17cc100926e80a74314007405180a60be406f8147015601440478a67230229b42c38a6e811f02640a380ab00a2024c02982f901be1a0c34b85b1230229b40478a630bca028a047c08f0147030453a409380a60be44cb809901be051c53780ab00a202fc3d086d30126028a055c0df01d2026c04c853f028e170402a932f0a8e03f204cc05305f2037c04c80a3a30229b204cc05305f2037c5358e8114ce03a404d84e114ca115c256867f0006051c1d584970f0a1de43c089970a1202b2029c0530146000c8c08a8480a7051c07580a3013202cc74080ab00a616c4001810d14fe29f43c0877d0dca1c1c54340b389c2026c059409981d6051c05980a30006026c04c852d1506043453f801f00c9026605580031506043453e8099150102ae051814700a6000c4cc85c101d6051c074810d0cea000c53b83210aee19a402985b100a217fc07880bd0bce02aa078c37106663b2436093f10ff2157453d40a3828e028a075c00314b903a600181472709036e29680d081b314b485d80d081972acc4d781c515e9031e9b482cb1aed02fe268895e815302fc05440c18cf217fc855851914d102fe0b2819f076d02a605481248163103458840ab8d4246242fe8eb08137432c1b8809b06e9024628582a3045a0e7c2f88115012102a622e82ea803f12dc4694015803e005410340a783120e42007c00f014e23dc19088fa814f003c01b88fd063e23ea007c0d1122202a447f80a7120602ac2de8909268a0eac2f8800f0a0e4a5c83040aba302240c00785f10002005c48488f5075616d42ff8611206d02a60078001002e1a840538903015200ec48040a9801e000400b85e50cee1384054837d12121a042de8f4c8153003c28281ee814f003c0008017014e135406c88ff12221794054890f1e3216c42de89090bfe19d408c88fb21560cfc289829111f102a634780d0814f03444808667001e000400b80a9001e3c642de89090b62000405380168153177c48540a78b022442007c00f120e034405385bd121202a42d884ad12161f343e486fb0a86241428c8910814f029c99780d0801f029c068800f002d02a6053890101a2241c05480170bd648cc2e089030d36115c2578651122237442b687791c2d02a6054890301a24b0c48480a71202241c25788d3122102a66fa80d0814f0344053890309ae1c2c919844a814f241c48880d10a3a02a43408909014e242a054c0d1120e02a400b806510e902a648880a9120e008448540a99222034448384b712061c2c47f84ad2466005c2f292c3121219d41be85191209029e483891124ca1fec37d84b70a8502964f782e480cb005c052806500aa17042568ad3156a199c03f86970ca2219483b8a5b072a3fdc378925d1609029624684e50256150404ac39f015501960018055095a008c08440558b8212b401b85bf00aa147433b806514da0eac04684e50d2e2994328853721650196032808d8b8202fa032c66900aa19dc28e85bf0b8212b427286971b8219446e890770ef20e548508acb14960cb406d8acc80ab17042f5812b006e12b45468a75056a015427286971b822b4c327865120ee0b8c02c81f30f520b3c1d387e11361015601b8a7505f2244200bc0c900a2005c57990c515ba015456791810ba501560648051218a2b7402a8a57009629c403e89ad065e005c579866909ca3a945848653190a03d455f405580fa26b4025801715e601540e0890d011a2b748628064811b2c2403e89ad014e0dc457483331cba059c54e4055814e012c538807d135a0cbc00b8af30cd2000c0468a89160e0be448690c515ba01547528b090c9e1194058875e80ab431456e801715e601540798acf1c6a12bc3bc879d22ae2c2203ec04b14e2000c54480a5009629c402a80f3002e2bcc0888acf012a2c1c03e8371218a0ccc56e8e29161101560018a8900aa031c0548b070a1a0302064c0a9160d031e0258065135a01540018a890a5a012c53882b5065e01543348add05f224342728ea52586194c57d8ae90f66))) (q (ReplayFast.packedGroup 6 0x14b400281fd018a02be0428133054d02ae001845d0d0e206c072908d05a20b12002c0051ab90286287804b0141029e05785e50155012e04785e90bca021402580a701050286050850d0a12007c0bc817702323e6410586a502da2eda08cc0a10a1e058a050c50f011e007c284850d02ee05e4050811901de0cec0bd4119819e2a9408c86670216057c07c40a182f205dc00f850d0a1e02fc05780a10cce05d40af813e82f705d4333805e82eb1d64321817482f3142400f80ef0a3203da0bbc097063e01d20bad06500b103ce1ef80f282e700dc03e41718aa21f1429e416f896e46ea0b6d3890439057e86980d0813b005c2ff80ee80f3027403c8110804b0094894815e82d7077497e40df81de1a840b440818102037a0b4c08f010601f4408810281db12dc07641658b6a005a09bc1370166145405e415f8bbe4c4a032c01b00c900e62bb803882bb006c009415b8d4e14aa07dc01b01f500ae15b82b501490016015800480db00ac036415780561ffa079c02b01e5028e01580a2818f00ac0634033805600ca071c02b01c5043e015810e810300ac040415580562bf2039c02b00e5054e0158798819b00ac066415180560c8a034c02b00d1053e0158324829300ac0a9414380561d2a0a0c02b075904fe015886c827700ac968413980562e1209bc02b177104d601588ac826300ac46f412b80562382094c02b1ae504960158c3a823f00ac63e411d8056359a08dc02b17c504660158ce0822b00ac6794111805630b2086c02b1a1104260158d1c820700ac4d74101805628ba07fc02b173903e60158c2081ef00ac57a40ef80562c2a074c02b16f9037e0158b8a81af00ac6cf40d38056311a067c02b19ed030e0158db4818300ac69540bf8056328a05ec02b1aed02ce0158da2815f00ac63740ab8056327a052c02b181d02860158c78813b00ac598409b8056314204bc02b153d02460158a3e811f00ac560408d80562dba043c02b15bd020e0158a5880fb00ac539407580562aca033c02b1515018601589e480bf00ac5684059960600ae001802a8013370402680ab0012020c00189c680af1a8444f858301fd014626c8a048087003c54182fd155500fe4158090807704bc25490c6805700fc02f84d300be39f434780850056025c01d83e9002d00ee02f84d300561a3c04b866d007e1a543e990530fb61b943ea866501f600040098043007602cc301837b0e720b7c5218b73133100ee2f58557263616ec93b87a916b6016460c90eb00520a5c0ef803b015a1c3c548403b8f522d6c01481df05e6129405f402b8d1e017c04284bd085a02b40438030803f00ec554807500a2019c01b802b003e00c4563807d218a460456a8ae5075616d42624051806e0144015809b003e4b9426b80610056026c256805715d90186015801f00c20232033c0370056007c0018075157200c41b880670202145c0c988dc811b00dc0184075803600aa02bc02b003626044bb89850042260a01dc03b15da007c06f82fd175a003c5638bc10cce080402b403b807629a202bca4f152a3a54573403b85ee037a015caeb0056034c01b8a688057000c9928aea803f037c01582f71552000c01d801f15d500ee069802b805629a200fc03b0136007c27380750036261201dc03b0136007c27384e109b62bb461c808e8077026c00f84e709c2136c576808f019e007c576808d0076115c04d84ad09ce138426d808f0d42030402b807511d6030c48c408f8d4200ac04689cf11ee2f445ee81690076179c5e28057162d007e571808f218a027400f801b2302356c57683271b09007e576808f15c643148c08ad5003e2b9204ed0c501ae34b400d91811a7a03a469d408f801e01d6028802b814208042f98ead0056028404e8075011e01546c7408f80ea006c0254075814208047568bcf0142000c01b808f014a01d456340a58bca2ae2047c5b10b6a4d7457240758cce2bb4350808d0bfa1fd405080a5011e01d46878c25206232a203ac667072e4be475f828b00ea2642052c09d15d5028601b800301420274576808d15d6293c0258a811552179c33c833d05fa003c0758ac70cce46242fd8ae68143027400d8aea813b00dc0019324811b0234554832b1349023601b89a5065e29a2043c4dd017900160018037156600142e1406d9946327c2fd8c9a8013015c71c837305620022032c00d10ca03ea02ac00d10c900be17e8aa4800b00141ac8084800b0004545800503122bac4d78b0b15ea08ec54f400590ca0d6400d8003000a2acc01786670036004c0018005057a2bf45858b03151649b452c402f8bd6000c00293a5003601b4568801b0006001457e809d00260af42f58c3500e241bc5c2834f10da04640179189015d00be7558e670afa3a8200dc0f70b8200042f5802f013604ac256808d247a349c34b80370036193c328805905ca15b40f98395074e1f84084808701de1db402a403180a2003a017c003006203dc2e085eb00ca48f42df87271bfe13949a2802f274a27fc1aa800100460f2428883950235025608c881880cb17042f591830b82029401880f7048a17040008565265e0e2c30440318b821a740188001000601942a0809509d501962e0800109ae4cba018c06501ee17042f586391fc648f42df8809085e1a5c32a82990d3a482401b849d00460d3c27e86e90062) (q (ReplayFast.packedGroup 6 0x2dc00ec1450fa23a7200cc037069d00560918001006e000c00a8e81003a139c9b38e3b0caa1a04009834f003615a4012803505aa008400c8f01079a4022012c025004e3bec1e6900a804f0efc1e18efc804b401477c83c720050086013803915fd0076001834f00060004740800f801e487402d814a802b000400a80031d0200740fb82d6803b000400a80031d02487200ac3930001004e06a916f03b500360018037069e0ecc0c789a6801716f4000400980360002003d0850003001c0008084800f001c5d68008800f0004077809700e6007c0048005010e1d9c081400180120004282800501a2138c02a83708003009400480050002000c00f8013000e046c08e8129017a04940ab86690642042c00685e7009a0232003c0130012007c00380b302de05840b380d10b9a0242003c0130012001400f81370276000c0638001004a005433483210016001c06b80d3067e1a7c3b387f50202012c2fe4007896e001c04d802100b1005653580ff096e2092005c003004a0544009801f000219a400580d701a603a42f3833f239d002e015866908b600240028137018e12dc00a800b00b10056004800501020522009c009000a000454b811f017e01b4076400d8012001401d80a7001a17940618129000e026a006c009000a04340608111000f12dc03b4001800200241fd8dc1004a004c034800c800300046e085f3001200142e188f5009d0006012801d00020574034800d005a001c012804916b6002400e815d024200fc004802d004a0054003917116b600143d483b902aa11d401983ab07d6011a019c02500120014056402d803a00040048005005a032c389402d804a0074009806900020036004800500fa020c0778087011e03dc33480f4800f007c004801d000e00042f5802d01fa4244012818902aa0fd4885800c805b002400e8001000e007c01287a90312055411683f5245e00360018059027200240028533026e0034444808e801b01a400480050066028c006845b0e45001e012801d00123444003802d072a1ee40098168805b00243dc85eb186a0004002921b003e039c02c83f5026e14cc81c80f31fd1001e0008155001200142d8815d00d201443dc8057243641dc00f865d005a016409b8487000e01f4041866902250146004815d0b62037402880c51aba486c02bc39502d1014600480dd031605742f585b1186a181c2ad853702d1011e0238588803b002400285c300ae007402881bd26de15c202bc009000a00943d483b90b86013e027805182aa05942e18009000a027408780b1206d013e004807101a1009600487bb01a100260278173001204ec012832f020500960018669004a17f43fa804f00a20dc40778067066619e470d80588013015c02780090cd2009407b80ef012e0c8400180670216007a02bc04f00a218743484055a78205c2028c0511f32013c00b8dc1004a01f407780830d420cb404b864d0e1a000c033809f00b1014601b804f80aa032403a804f0206017c02c866700ae03bc027814f01261fd48d38051004a1a8c326870d06764624322858d02ce007a02bc5fb01dd013e001813f00aa013c16380cd0cd2009402b811501f2033c33c91890bf6016202bc04f05ee019a027c09700ea019c03e834f027e01540128057183a013a02bc31f0142050c1558e8902b60584457804e80ab01d40328083065203bc350805f0cce038c19e80250c9a1c3404b82b9114a0162012c02500ae015416380fa80ab015c03e80550049015e02b801680971874026803b0012012a02bc5df00b1014600180a48077035c2f28108805302ec00180230625009604185e300b1002e2f18056800b001444c8de30016112a006c07900c1002e00280db003e1a94005800d0a5a004c6f180250ad20e549008168804b00143d380da80170014296800b0f4e0342005c52d00161364068400b874a17ac61a8005113214b4068800b0aca00943438c751c96001444c85eb186a376400586b108ba000c25580630075009600288990bd630d41d28dd90a5a378c068800b025e009436c86090c3626e2012c01f002617ac61a86a5072a02d4417808902d1002e98d82e320de156c097919d211e04cc29c40058a5a034400580050a5a26dc0828051072a0e74014806b011204ac0c5813502620164012801e80d7002c02490710016001402885690ad6045c22e852d217626dc1ce8029183248dc91784d901320bcc0aa816502a63b8c7b283c720de3d72014c52d005237044db806a805314b4014406b800a01441ca80d9022e037a014c1170109002e001806301c214b422e80a9073e0e941ce802900d602ac16980af217604cc072939f00160bcc0aa85c302ca050430881531ecd002e892800a81cb14b400185f307060a7411785c306ae002c40d40af81c2036409040ab8a5a004c054800301c20e9403582d3015e0482035c45d01520e7c1d2800300c603841ce80290cb6195460280ab0f2e42ec03585f303d901ae054847f0006018c03583a5073a038460280ab0f2e14b41cf90bb072a037a055c6550cb6117405c81b7026603640b540a9800a14b402880d0800b000c22e86b30a1a120423e80050e86049c328855b0aae018c303898d0151001607084810d66000c02480050ada018c60240058ac61ac429680ab000a00342e140058d62158c055850d0006) (ReplayFast.packedGroup 4 0x600040028007003600c2003c009000e004c00084ad000a00c400780270032115c00a88bd0056147400889d50a763ec40104007800200a40064001800600240118005002a000400387b7002e00942d8803d14de458c00e40078016001a00cc019003d003e00780408047003c011402b801e1d12000cdf5000100a62738000804f137c00040258d3a0002010c00f14f1007e0078aa6803b003c557401b89ca000200cc00300f50046008851d0e390056007800500fd004e037800f154a0bdc0028a6480231e0c28e9346801f0014018800106e243140db805d025a0a9a006c031000b000c000800d00a600dc1a7800d000a048c00a8147001e010c263801b002206fc0098eef029a0b2400f4011802a0044083801880372ad417e808a803300040a3813d003622f2008c013006e0d3c091814a801f00bc037400d80320004013800f01d6390401b8123002a004c0148021003a02e41dd802502b20b6445e8bed0bda419c00680450826094c008400d824600540c7800d134626c49cb89a0804300040138021001e03ac0918015072a4dbc01587d105b2006c2b48611012a2e32015c0010036005445e4027a3020002007c123001d008601082d90fa202dc0784021a1e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38862 : (runProg 6 (evenMask 217) (s38862,get4 s38862 0) p38862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h64 h75 h80 h84 h93 h94 h100 h104 h109 h114 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s38862 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3980 u20 20) u84 84),Z7732,(R u1 Z4 1)⟩,⟨(R u114 Z908 114),Z4984,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5418 u93 93),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2833,Z6072,Z2833,Z2833⟩⟩,⟨⟨Z271,(R Z4367 u127 127),Z271,Z271⟩,⟨(R u71 Z1171 71),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,(R (R Z5561 u93 93) u109 109),Z2180,Z2180⟩,⟨(R u121 Z3046 121),Z6480,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z467,(R (R Z4758 u20 20) u84 84),Z467,Z467⟩,⟨(R u28 Z1404 28),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2319 u46 46),(R Z5717 u109 109),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3447,Z6855,Z3447,Z3447⟩⟩,⟨⟨Z653,(R Z4876 u109 109),Z653,Z653⟩,⟨(R u65 Z1689 65),Z5305,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,(R (R Z5822 u109 109) u127 127),Z2629,Z2629⟩,⟨Z3715,(R Z7076 u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4096,Z7800,(R u65 Z30 65)⟩,⟨Z1023,Z5027,Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z5441,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2885,Z6240,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z314 7),(R Z4467 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1222,(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),Z1222,Z1222⟩,⟨(R u75 Z2225 75),(R (R Z5585 u93 93) u127 127),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6573,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z487,Z4782,Z487,Z487⟩,⟨(R u62 Z1507 62),Z5206,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2413,(R Z5746 u127 127),Z2413,Z2413⟩,⟨Z3506,(R Z6886 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4911 u20 20) u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1756,(R Z5327 u93 93),Z1756,Z1756⟩,⟨Z2658,(R Z5851 u127 127),Z2658,Z2658⟩,⟨Z3761,Z7377,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R (R Z5057 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u104 Z2064 104),(R (R Z5484 u109 109) u117 117),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u57 Z2939 57),(R Z6316 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4616,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R (R Z5146 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2252,(R Z5616 u127 127),Z2252,Z2252⟩,⟨(R Z3233 u64 64),Z6644,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R Z4809 u117 117),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨Z1574,(R Z5232 u93 93),Z1574,Z1574⟩,⟨Z2461,(R (R Z5767 u109 109) u127 127),Z2461,Z2461⟩,⟨Z3589,Z6924,Z3589,Z3589⟩⟩,⟨⟨Z771,(R Z4933 u117 117),Z771,Z771⟩,⟨(R u36 Z1821 36),(R Z5351 u127 127),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u114 Z2703 114),Z5906,(R u114 Z2703 114),(R u114 Z2703 114)⟩,⟨Z3826,Z7535,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),(R Z4260 u93 93),(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,⟨(R u7 Z1132 7),(R (R Z5075 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R Z5516 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z6400,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4732 u127 127),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u28 Z1350 28),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2280,Z5636,Z2280,Z2280⟩,⟨Z3357,Z6724,Z3357,Z3357⟩⟩,⟨⟨Z599,Z4854,Z599,Z599⟩,⟨(R u28 Z1611 28),Z5266,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u114 Z2589 114),Z5797,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3656,Z7025,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z843 65),Z4959,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,Z5385,Z1885,Z1885⟩,⟨(R u62 Z2780 62),Z6004,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3868,Z7671,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4020 u109 109),Z7775,(R u1 Z13 1)⟩,⟨(R Z938 u20 20),Z4989,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1954 104),(R Z5426 u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2850,Z6096,Z2850,Z2850⟩⟩,⟨⟨Z290,(R Z4380 u93 93),Z290,Z290⟩,⟨Z1177,(R (R Z5099 u20 20) u84 84),Z1177,Z1177⟩,⟨(R Z2187 u122 122),(R Z5567 u93 93),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3059 121),Z6497,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z473,(R (R Z4763 u20 20) u84 84),Z473,Z473⟩,⟨(R u28 Z1413 28),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u126 Z2390 126),Z5723,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3469,Z6861,Z3469,Z3469⟩⟩,⟨⟨Z660,(R Z4885 u117 117),Z660,Z660⟩,⟨(R u65 Z1698 65),Z5310,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,(R (R Z5832 u109 109) u117 117),Z2635,Z2635⟩,⟨Z3722,Z7167,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4120 u127 127),Z7820,(R (R u65 Z34 65) u67 67)⟩,⟨Z1046,(R (R Z5032 u109 109) u117 117),Z1046,Z1046⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5460 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R Z2903 u40 40) u64 64),Z6260,(R (R Z2903 u40 40) u64 64),(R (R Z2903 u40 40) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4540 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5119 u20 20) u84 84) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u75 Z2235 75),(R Z5600 u109 109),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u62 Z3181 62),Z6592,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z491,Z4790,Z491,Z491⟩,⟨(R u62 Z1515 62),Z5211,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2425,(R Z5751 u127 127),Z2425,Z2425⟩,⟨Z3524,Z6890,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4916 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,(R Z5337 u93 93),Z1765,Z1765⟩,⟨Z2662,Z5866,Z2662,Z2662⟩,⟨Z3787,(R Z7416 u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4184 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R (R Z5062 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u104 Z2076 104),(R Z5493 u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z2945 57),(R Z6337 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4636 u109 109) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1291 28),(R (R Z5150 u20 20) u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u36 Z2256 36),(R Z5621 u117 117),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3319,Z6664,Z3319,Z3319⟩⟩,⟨⟨Z557,(R Z4816 u93 93),Z557,Z557⟩,⟨Z1584,Z5237,Z1584,Z1584⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5772,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3596,(R Z6934 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z779,(R Z4938 u93 93),Z779,Z779⟩,⟨(R u36 Z1828 36),Z5370,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2723,Z5942,Z2723,Z2723⟩,⟨Z3831,Z7601,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4284 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5080 u20 20) u84 84) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,(R (R Z5520 u93 93) u127 127),Z2136,Z2136⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6416,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4742,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u75 Z1379 75),(R (R (R Z5169 u20 20) u84 84) u109 109),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R Z2289 u100 100),Z5645,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3376,Z6739,Z3376,Z3376⟩⟩,⟨⟨Z615,Z4859,Z615,Z615⟩,⟨(R u28 Z1623 28),(R Z5273 u117 117),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u114 Z2602 114),(R Z5801 u127 127),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3666,(R Z7053 u80 80),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z851 65),(R Z4966 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,(R (R Z5393 u109 109) u117 117),Z1895,Z1895⟩,⟨(R u62 Z2792 62),Z6024,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3876,Z7685,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4056,Z7781,(R u1 Z17 1)⟩,⟨Z954,Z5016,Z954,Z954⟩,⟨(R u104 Z1963 104),(R (R Z5430 u93 93) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6120,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z294,(R (R Z4408 u93 93) u117 117),Z294,Z294⟩,⟨Z1198,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1198,Z1198⟩,⟨Z2206,(R (R Z5577 u93 93) u117 117),Z2206,Z2206⟩,⟨(R u28 Z3080 28),Z6512,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z479,(R (R (R Z4767 u20 20) u84 84) u127 127),Z479,Z479⟩,⟨Z1455,Z5195,Z1455,Z1455⟩,⟨(R Z2396 u109 109),(R (R Z5728 u109 109) u117 117),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3488,Z6866,Z3488,Z3488⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4900 u117 117) u127 127),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1704 65),Z5316,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,(R (R Z5836 u109 109) u127 127),Z2646,Z2646⟩,⟨Z3738,(R Z7299 u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4136 u20 20) u84 84) u93 93),Z7828,(R u1 Z38 1)⟩,⟨(R Z1072 u117 117),(R Z5041 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2016 71),(R Z5465 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u104 Z2914 104),Z6280,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z324 71),Z4556,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1234 u84 84),(R (R Z5124 u20 20) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u36 Z2244 36),Z5606,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u126 Z3198 126),Z6604,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u75 Z525 75),Z4797,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R u62 Z1520 62),Z5220,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2434,Z5756,Z2434,Z2434⟩,⟨Z3545,Z6895,Z3545,Z3545⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1805,Z5342,Z1805,Z1805⟩,⟨Z2666,(R (R Z5870 u117 117) u127 127),Z2666,Z2666⟩,⟨Z3805,(R Z7441 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4192,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R (R Z5066 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5506,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u121 Z2955 121),(R Z6348 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4668,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1322,(R (R Z5155 u20 20) u84 84),Z1322,Z1322⟩,⟨(R u36 Z2260 36),(R Z5625 u109 109),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3326,Z6696,Z3326,Z3326⟩⟩,⟨⟨Z564,Z4829,Z564,Z564⟩,⟨(R (R Z1602 u93 93) u127 127),Z5244,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5784 u117 117),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3611,(R Z6940 u80 80),Z3611,Z3611⟩⟩,⟨⟨Z811,Z4945,Z811,Z811⟩,⟨(R u36 Z1838 36),(R Z5374 u109 109),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2735,Z5968,Z2735,Z2735⟩,⟨Z3854,Z7615,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4309 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5085 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u46 46),(R (R Z5541 u93 93) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3021 57),Z6436,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4749,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u75 Z1386 75),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R Z2293 u100 100),(R (R Z5649 u117 117) u127 127),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3385,(R Z6786 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z623,Z4865,Z623,Z623⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5285 u109 109),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R u114 Z2610 114) u122 122),(R (R Z5813 u117 117) u127 127),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3674,Z7061,Z3674,Z3674⟩⟩,⟨⟨Z859,(R (R Z4975 u93 93) u117 117),Z859,Z859⟩,⟨(R Z1920 u117 117),Z5398,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z6041 u80 80),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨Z3880,Z7705,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4069,Z7793,(R u65 Z22 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5021 u109 109),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1975,(R Z5435 u109 109),Z1975,Z1975⟩,⟨(R Z2876 u127 127),Z6144,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z298,Z4432,Z298,Z298⟩,⟨(R Z1207 u20 20),(R (R (R Z5110 u20 20) u84 84) u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u75 Z2219 75),(R (R Z5581 u93 93) u117 117),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6527,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z483,(R Z4776 u109 109),Z483,Z483⟩,⟨Z1469,Z5201,Z1469,Z1469⟩,⟨Z2404,(R Z5734 u117 117),Z2404,Z2404⟩,⟨Z3500,Z6878,Z3500,Z3500⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4906 u20 20) u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1743,Z5320,Z1743,Z1743⟩,⟨Z2652,(R Z5846 u127 127),Z2652,Z2652⟩,⟨Z3756,(R Z7304 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4156 u20 20) u84 84),Z7840,(R u1 Z42 1)⟩,⟨Z1076,(R Z5052 u117 117),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R Z5473 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2926 u128 128),(R Z6296 u80 80),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4588 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,Z5610,Z2248,Z2248⟩,⟨Z3229,Z6624,Z3229,Z3229⟩⟩,⟨⟨(R u75 Z535 75),Z4804,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨Z1556,(R Z5226 u93 93),Z1556,Z1556⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5761 u109 109),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3550,Z6900,Z3550,Z3550⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4924,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5347,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u36 Z2683 36),Z5890,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3820,(R Z7461 u80 80),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4228,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1126 u94 94),(R (R Z5071 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5511 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2959 121),Z6368,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z387,(R Z4713 u117 117),Z387,Z387⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5160 u20 20) u84 84),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2272,(R Z5630 u109 109),Z2272,Z2272⟩,⟨Z3341,Z6712,Z3341,Z3341⟩⟩,⟨⟨(R u75 Z576 75),Z4849,(R u75 Z576 75),(R u75 Z576 75)⟩,⟨Z1606,(R Z5260 u109 109),Z1606,Z1606⟩,⟨(R u121 (R u114 Z2541 114) 121),(R (R Z5792 u109 109) u117 117),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3642,Z7007,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z827 1),(R Z4951 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1873,Z5380,Z1873,Z1873⟩,⟨Z2744,Z5984,Z2744,Z2744⟩,⟨Z3861,Z7654,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z267,(R Z4340 u109 109),Z267,Z267⟩,⟨(R u71 Z1163 71),(R (R Z5089 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,(R Z5549 u93 93),Z2171,Z2171⟩,⟨(R u57 Z3031 57),Z6460,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z456,(R (R Z4753 u20 20) u84 84),Z456,Z456⟩,⟨(R u28 Z1397 28),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2310,Z5710,Z2310,Z2310⟩,⟨Z3415,Z6848,Z3415,Z3415⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4869,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u1 Z1666 1),(R (R Z5291 u109 109) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,(R Z5818 u109 109),Z2619,Z2619⟩,⟨Z3708,(R Z7070 u80 80),Z3708,Z3708⟩⟩,⟨⟨Z895,Z4980,Z895,Z895⟩,⟨Z1924,(R Z5413 u117 117),Z1924,Z1924⟩,⟨Z2826,Z6056,Z2826,Z2826⟩,⟨Z3884,Z7715,Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3984,Z7769,(R u1 Z5 1)⟩,⟨(R u114 Z909 114),Z4986,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1949 u46 46),(R Z5421 u93 93),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2836,Z6076,Z2836,Z2836⟩⟩,⟨⟨Z287,(R Z4368 u127 127),Z287,Z287⟩,⟨(R u71 Z1172 71),(R (R Z5095 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2183 u122 122),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z3047 121),Z6484,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z469,(R (R Z4759 u20 20) u84 84),Z469,Z469⟩,⟨(R u28 Z1406 28),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2320 u46 46),Z5718,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3452,Z6856,Z3452,Z3452⟩⟩,⟨⟨Z654,(R (R Z4879 u109 109) u117 117),Z654,Z654⟩,⟨(R u65 Z1692 65),(R Z5307 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2631,(R (R Z5828 u109 109) u117 117),Z2631,Z2631⟩,⟨Z3716,(R Z7078 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4104,Z7801,(R u65 Z31 65)⟩,⟨Z1032,(R Z5028 u127 127),Z1032,Z1032⟩,⟨(R u7 Z1995 7),(R Z5442 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2899 u40 40) u64 64),Z6244,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4468 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1223,(R (R Z5116 u20 20) u84 84),Z1223,Z1223⟩,⟨(R u75 Z2228 75),(R (R Z5586 u93 93) u127 127),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6576,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z488,(R Z4783 u127 127),Z488,Z488⟩,⟨(R u62 Z1509 62),(R Z5207 u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2415,(R Z5747 u117 117),Z2415,Z2415⟩,⟨Z3517,Z6887,Z3517,Z3517⟩⟩,⟨⟨Z705,(R (R Z4912 u20 20) u84 84),Z705,Z705⟩,⟨(R u114 Z1757 114),(R Z5329 u93 93),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2659,(R Z5852 u127 127),Z2659,Z2659⟩,⟨Z3762,Z7384,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4180 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1089,(R (R Z5058 u20 20) u84 84),Z1089,Z1089⟩,⟨(R u104 Z2070 104),(R Z5485 u109 109),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z2940 57),(R Z6320 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4624 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2253 36),(R Z5617 u109 109),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R Z3234 u64 64),Z6648,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u75 (R Z544 u67 67) 75),Z4810,(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨Z1577,(R Z5233 u93 93),Z1577,Z1577⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5769,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3591,Z6925,Z3591,Z3591⟩⟩,⟨⟨Z773,Z4934,Z773,Z773⟩,⟨(R u36 Z1822 36),Z5363,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2717 u84 84) u100 100),Z5910,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3827,Z7561,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z194,Z4264,Z194,Z194⟩,⟨(R u7 Z1135 7),(R (R Z5077 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),(R (R Z5517 u93 93) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6404,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4733 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1352,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1352,Z1352⟩,⟨Z2281,(R Z5637 u127 127),Z2281,Z2281⟩,⟨Z3372,Z6729,Z3372,Z3372⟩⟩,⟨⟨Z603,(R Z4855 u117 117),Z603,Z603⟩,⟨(R u28 Z1612 28),(R Z5267 u127 127),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u114 Z2590 114),(R Z5798 u117 117),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3661,Z7031,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z845 65),Z4963,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,Z5388,Z1888,Z1888⟩,⟨(R u62 Z2781 62),Z6008,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3873,Z7674,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4024,Z7778,(R u1 Z14 1)⟩,⟨(R Z940 u20 20),(R Z4990 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1957,(R (R Z5427 u93 93) u117 117),Z1957,Z1957⟩,⟨Z2851,Z6100,Z2851,Z2851⟩⟩,⟨⟨Z291,(R (R Z4392 u93 93) u109 109),Z291,Z291⟩,⟨Z1182,(R (R Z5100 u20 20) u84 84),Z1182,Z1182⟩,⟨(R Z2188 u122 122),(R (R Z5568 u93 93) u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z3060 121),Z6500,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z476,(R (R (R Z4764 u20 20) u84 84) u117 117),Z476,Z476⟩,⟨(R u28 (R Z1415 u20 20) 28),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R u126 Z2391 126),(R Z5724 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3470,Z6862,Z3470,Z3470⟩⟩,⟨⟨Z663,Z4887,Z663,Z663⟩,⟨(R u65 Z1700 65),(R Z5312 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2642,(R (R Z5833 u109 109) u117 117),Z2642,Z2642⟩,⟨Z3733,Z7168,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4124 u20 20) u84 84),Z7821,Z35⟩,⟨Z1047,(R Z5034 u109 109),Z1047,Z1047⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5461,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R Z2904 u40 40) u64 64),Z6264,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4544,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1230 u84 84),(R (R Z5120 u20 20) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2236,Z5603,Z2236,Z2236⟩,⟨(R u62 Z3192 62),Z6593,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z492,Z4792,Z492,Z492⟩,⟨(R u62 Z1516 62),Z5215,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2426,(R Z5752 u127 127),Z2426,Z2426⟩,⟨Z3525,Z6892,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1773 36),(R Z5338 u93 93),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2663,(R Z5867 u127 127),Z2663,Z2663⟩,⟨Z3789,(R Z7428 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4185 u20 20) u84 84) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R (R Z5063 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u104 (R Z2077 u100 100) 104),(R Z5502 u127 127),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨(R u57 Z2947 57),(R Z6340 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4644 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1300 28),(R (R Z5152 u20 20) u84 84),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u36 Z2257 36),Z5622,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3320,Z6668,Z3320,Z3320⟩⟩,⟨⟨(R u28 Z558 28),(R Z4819 u93 93),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1585,Z5240,Z1585,Z1585⟩,⟨(R u104 Z2482 104),(R Z5773 u127 127),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3606,(R Z6937 u80 80),Z3606,Z3606⟩⟩,⟨⟨Z780,Z4939,Z780,Z780⟩,⟨(R u36 Z1832 36),Z5371,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2729,Z5950,Z2729,Z2729⟩,⟨Z3833,Z7603,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4288,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5081 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u46 46),(R (R Z5534 u93 93) u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3018,Z6420,Z3018,Z3018⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4743 u109 109),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u75 Z1381 75),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R Z2290 u100 100),(R Z5646 u127 127),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3378,(R Z6764 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z618,(R Z4860 u109 109),Z618,Z618⟩,⟨(R Z1630 u64 64),Z5275,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u114 Z2605 114),Z5809,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3670,Z7056,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z853 65),(R Z4968 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,(R Z5394 u109 109),Z1897,Z1897⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6028,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,⟨Z3877,Z7701,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4060,Z7783,(R u1 Z18 1)⟩,⟨Z958,Z5018,Z958,Z958⟩,⟨(R u104 Z1965 104),Z5432,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6124,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z295,(R Z4416 u93 93),Z295,Z295⟩,⟨(R Z1203 u20 20),(R (R (R Z5106 u20 20) u84 84) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2210,(R Z5578 u93 93),Z2210,Z2210⟩,⟨(R u28 Z3091 28),Z6520,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z480,Z4773,Z480,Z480⟩,⟨Z1459,Z5197,Z1459,Z1459⟩,⟨Z2401,(R Z5729 u109 109),Z2401,Z2401⟩,⟨Z3489,Z6867,Z3489,Z3489⟩⟩,⟨⟨Z683,(R Z4903 u127 127),Z683,Z683⟩,⟨Z1706,Z5317,Z1706,Z1706⟩,⟨Z2647,(R (R Z5837 u109 109) u127 127),Z2647,Z2647⟩,⟨Z3739,(R Z7300 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4139 u20 20) u84 84),Z7829,(R u1 Z39 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5047 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2018 71),Z5466,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u104 Z2916 104),Z6284,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u71 Z325 71),Z4564,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,(R (R Z5125 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2245,(R Z5607 u127 127),Z2245,Z2245⟩,⟨(R u126 Z3207 126),Z6608,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u75 Z526 75),(R Z4798 u127 127),(R u75 Z526 75),(R u75 Z526 75)⟩,⟨Z1553,(R Z5221 u127 127),Z1553,Z1553⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5757 u117 117),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3546,Z6897,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z745 71),Z4921,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1808,Z5343,Z1808,Z1808⟩,⟨Z2671,(R (R Z5871 u117 117) u127 127),Z2671,Z2671⟩,⟨Z3806,(R Z7454 u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4200 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,(R (R Z5068 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u104 (R Z2082 u100 100) 104),(R Z5507 u127 127),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R u121 Z2956 121),Z6352,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4672 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z5156 u20 20) u84 84) u127 127),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2262 36),(R Z5627 u109 109),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3333,Z6700,Z3333,Z3333⟩⟩,⟨⟨(R u28 Z565 28),Z4835,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5245,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2507,(R Z5787 u127 127),Z2507,Z2507⟩,⟨Z3613,(R Z6942 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z814 1),(R Z4948 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u36 Z1839 36) u40 40),Z5375,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨Z2738,(R Z5972 u80 80),Z2738,Z2738⟩,⟨Z3858,Z7617,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4320,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5086 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,(R (R Z5543 u93 93) u109 109),Z2164,Z2164⟩,⟨(R u57 Z3022 57),Z6440,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,(R Z4750 u127 127),Z440,Z440⟩,⟨(R u75 Z1387 75),(R (R Z5175 u20 20) u84 84),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R Z2294 u100 100),Z5650,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3386,Z6821,Z3386,Z3386⟩⟩,⟨⟨Z625,Z4866,Z625,Z625⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5287 u109 109),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R u114 Z2611 114) u122 122),Z5814,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3675,Z7062,Z3675,Z3675⟩⟩,⟨⟨Z864,(R Z4976 u93 93),Z864,Z864⟩,⟨(R (R Z1921 u109 109) u117 117),Z5401,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z6044 u80 80),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨Z3881,Z7708,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4072,Z7796,(R u65 Z23 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z5022,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1977,Z5436,Z1977,Z1977⟩,⟨(R (R Z2877 u117 117) u127 127),Z6160,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4440 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1210,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z1210,Z1210⟩,⟨Z2220,(R (R Z5582 u93 93) u117 117),Z2220,Z2220⟩,⟨(R (R Z3121 u92 92) u122 122),Z6528,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z484,Z4777,Z484,Z484⟩,⟨Z1470,Z5203,Z1470,Z1470⟩,⟨Z2405,Z5735,Z2405,Z2405⟩,⟨Z3501,Z6879,Z3501,Z3501⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R (R Z4907 u20 20) u84 84) u93 93),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u114 Z1744 114),Z5324,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2655,(R Z5848 u117 117),Z2655,Z2655⟩,⟨Z3758,Z7334,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4160 u20 20) u84 84) u109 109),Z7849,(R u65 Z62 65)⟩,⟨Z1077,(R (R Z5053 u117 117) u127 127),Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z5479,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2935 57),(R Z6300 u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4592 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1265 121),(R (R Z5143 u20 20) u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2249,Z5612,Z2249,Z2249⟩,⟨Z3230,Z6628,Z3230,Z3230⟩⟩,⟨⟨(R u75 Z538 75),(R Z4805 u109 109),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨Z1557,(R (R Z5227 u93 93) u109 109),Z1557,Z1557⟩,⟨(R Z2452 u127 127),(R Z5763 u109 109),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3570,(R Z6917 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z751 71),Z4927,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z5348 u117 117),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R u114 Z2693 114),(R Z5894 u80 80),(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3823,(R Z7471 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z4240 u117 117),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R Z1127 u94 94),(R (R (R Z5072 u20 20) u84 84) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2095 57),(R Z5512 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2960 121),Z6376,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4716 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R (R (R Z5161 u20 20) u84 84) u117 117),Z1341,Z1341⟩,⟨Z2274,(R (R Z5631 u109 109) u127 127),Z2274,Z2274⟩,⟨Z3351,Z6713,Z3351,Z3351⟩⟩,⟨⟨(R u75 Z581 75),Z4850,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R u28 Z1607 28),Z5261,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z5793 u109 109),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3645,Z7016,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z828 1),(R Z4952 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1874,(R Z5381 u127 127),Z1874,Z1874⟩,⟨Z2745,Z5988,Z2745,Z2745⟩,⟨Z3862,Z7656,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z268,Z4344,Z268,Z268⟩,⟨(R u71 Z1165 71),(R (R Z5091 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2173,(R (R Z5550 u93 93) u127 127),Z2173,Z2173⟩,⟨(R u57 Z3032 57),Z6464,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z458,(R (R (R Z4754 u20 20) u84 84) u93 93),Z458,Z458⟩,⟨(R u28 Z1398 28),(R (R Z5184 u20 20) u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2313,(R Z5713 u117 117),Z2313,Z2313⟩,⟨Z3443,Z6849,Z3443,Z3443⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4871,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u1 Z1672 1),(R Z5294 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,(R (R Z5819 u109 109) u117 117),Z2620,Z2620⟩,⟨Z3710,(R Z7073 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u114 Z897 114),Z4981,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1930,(R (R Z5414 u117 117) u127 127),Z1930,Z1930⟩,⟨Z2827,Z6057,Z2827,Z2827⟩,⟨Z3885,Z7717,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3996 u93 93),Z7772,(R u1 Z6 1)⟩,⟨(R u114 Z910 114),(R Z4987 u117 117),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z5423 u93 93) u109 109),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z2839,Z6080,Z2839,Z2839⟩⟩,⟨⟨Z288,(R Z4369 u93 93),Z288,Z288⟩,⟨(R u71 Z1174 71),(R (R Z5097 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2185 u122 122),(R (R Z5564 u93 93) u109 109),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z3048 121),Z6488,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z470,(R (R (R Z4760 u20 20) u84 84) u109 109),Z470,Z470⟩,⟨(R u28 Z1407 28),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2386 126),Z5720,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3456,Z6857,Z3456,Z3456⟩⟩,⟨⟨Z655,(R Z4880 u109 109),Z655,Z655⟩,⟨(R u65 Z1694 65),(R Z5308 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z5829 u109 109),Z2632,Z2632⟩,⟨Z3718,(R Z7081 u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4108 u117 117),Z7802,(R u65 Z32 65)⟩,⟨Z1034,(R Z5029 u109 109),Z1034,Z1034⟩,⟨(R u7 Z1996 7),(R Z5456 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2900 u64 64),Z6248,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4524 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1224,(R (R Z5117 u20 20) u84 84),Z1224,Z1224⟩,⟨(R u75 Z2230 75),Z5598,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6580,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z489,Z4788,Z489,Z489⟩,⟨(R u62 Z1510 62),(R Z5208 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2417,(R Z5748 u117 117),Z2417,Z2417⟩,⟨Z3519,Z6888,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u114 Z1758 114),(R Z5333 u93 93),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2660,(R Z5864 u117 117),Z2660,Z2660⟩,⟨Z3763,Z7392,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4181 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1098,(R (R (R Z5059 u20 20) u84 84) u93 93),Z1098,Z1098⟩,⟨(R u104 Z2071 104),(R (R Z5487 u109 109) u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z2941 57),(R Z6324 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4632 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1282 u93 93),(R (R Z5148 u20 20) u84 84),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2254,Z5618,Z2254,Z2254⟩,⟨(R Z3235 u64 64),Z6652,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z4811,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1578,(R (R Z5234 u93 93) u127 127),Z1578,Z1578⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5770 u117 117),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3593,Z6926,Z3593,Z3593⟩⟩,⟨⟨Z774,Z4935,Z774,Z774⟩,⟨(R u36 Z1826 36),(R Z5365 u109 109),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2720,Z5918,Z2720,Z2720⟩,⟨Z3829,Z7581,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4272,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5078 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),(R Z5518 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6408,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4740,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1359,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1359,Z1359⟩,⟨Z2284,(R Z5643 u117 117),Z2284,Z2284⟩,⟨Z3373,Z6732,Z3373,Z3373⟩⟩,⟨⟨Z606,Z4857,Z606,Z606⟩,⟨Z1614,Z5268,Z1614,Z1614⟩,⟨(R u114 Z2596 114),Z5799,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3663,Z7032,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),Z4964,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R Z5389 u127 127),Z1893,Z1893⟩,⟨(R u62 Z2786 62),Z6016,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3874,Z7682,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4036 u117 117),Z7779,(R u1 Z15 1)⟩,⟨(R Z942 u20 20),(R Z5004 u109 109),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z1961 104),(R Z5428 u93 93),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2857,Z6108,Z2857,Z2857⟩⟩,⟨⟨Z292,(R Z4396 u93 93),Z292,Z292⟩,⟨Z1186,(R (R (R Z5101 u20 20) u84 84) u127 127),Z1186,Z1186⟩,⟨Z2189,(R Z5570 u93 93),Z2189,Z2189⟩,⟨(R Z3069 u127 127),Z6504,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z477,(R (R Z4765 u20 20) u84 84),Z477,Z477⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5193,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R u126 Z2393 126),(R Z5725 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3472,Z6863,Z3472,Z3472⟩⟩,⟨⟨Z666,(R Z4888 u127 127),Z666,Z666⟩,⟨(R u65 Z1701 65),(R Z5313 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2643,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2643,Z2643⟩,⟨Z3735,(R Z7295 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4128 u20 20) u84 84),Z7822,(R u1 Z36 1)⟩,⟨Z1049,(R (R Z5035 u109 109) u127 127),Z1049,Z1049⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5462,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u104 Z2910 104),Z6268,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u71 Z321 71),Z4548,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1231 u84 84),(R (R Z5122 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2242,(R Z5604 u117 117),Z2242,Z2242⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z6596,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨(R u75 Z522 75),Z4794,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u62 Z1518 62),(R Z5218 u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2427,(R Z5753 u109 109),Z2427,Z2427⟩,⟨Z3528,Z6893,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4918 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,(R (R Z5339 u93 93) u127 127),Z1791,Z1791⟩,⟨Z2664,(R Z5868 u127 127),Z2664,Z2664⟩,⟨Z3801,(R Z7437 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4187 u20 20) u84 84) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R (R Z5064 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z5503 u117 117),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R u57 Z2948 57),(R Z6341 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4648 u109 109) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1302 28),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2258,Z5623,Z2258,Z2258⟩,⟨Z3321,Z6672,Z3321,Z3321⟩⟩,⟨⟨(R u28 Z560 28),Z4827,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1600 u93 93),Z5242,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u104 Z2485 104),Z5781,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3609,(R Z6938 u80 80),Z3609,Z3609⟩⟩,⟨⟨Z782,Z4942,Z782,Z782⟩,⟨(R u36 Z1833 36),(R Z5372 u127 127),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2731,Z5956,Z2731,Z2731⟩,⟨Z3837,Z7604,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4300 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5083 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2159 u46 46),(R (R Z5538 u93 93) u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3019 57),Z6424,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4746,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u75 Z1384 75),(R (R (R (R Z5171 u20 20) u84 84) u109 109) u127 127),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2291,(R Z5647 u117 117),Z2291,Z2291⟩,⟨Z3382,Z6772,Z3382,Z3382⟩⟩,⟨⟨Z620,Z4861,Z620,Z620⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5277 u109 109),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z5810 u127 127),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3671,Z7059,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z854 65),(R Z4969 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,(R Z5395 u109 109),Z1898,Z1898⟩,⟨(R u126 Z2812 126),Z6032,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3878,Z7702,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4064,Z7791,(R u65 Z20 65)⟩,⟨Z961,Z5019,Z961,Z961⟩,⟨(R u104 Z1966 104),Z5433,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2874 u117 117),Z6128,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z296,(R (R Z4420 u93 93) u127 127),Z296,Z296⟩,⟨(R Z1205 u20 20),(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2212 u11 11),(R Z5579 u93 93),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z3092 u64 64),Z6524,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z481,Z4774,Z481,Z481⟩,⟨Z1461,Z5198,Z1461,Z1461⟩,⟨Z2402,(R (R Z5731 u109 109) u127 127),Z2402,Z2402⟩,⟨Z3495,Z6868,Z3495,Z3495⟩⟩,⟨⟨Z687,(R (R Z4904 u20 20) u84 84),Z687,Z687⟩,⟨Z1712,Z5318,Z1712,Z1712⟩,⟨Z2649,Z5844,Z2649,Z2649⟩,⟨Z3750,(R Z7301 u80 80),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4140 u20 20) u84 84),Z7831,(R u1 Z40 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5050 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2019 71),Z5471,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u104 Z2920 104),Z6288,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4576 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2246,Z5608,Z2246,Z2246⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z6616,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u75 Z529 75),Z4802,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨Z1554,(R Z5222 u93 93),Z1554,Z1554⟩,⟨(R Z2449 u109 109),Z5759,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3547,Z6898,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z746 71),Z4922,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z5344 u109 109),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R u36 Z2672 36),(R Z5872 u127 127),(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3808,(R Z7457 u80 80),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4204,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,(R Z5508 u127 127),Z2083,Z2083⟩,⟨(R u121 Z2957 121),Z6356,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4704,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z5157 u20 20) u84 84) u109 109),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2269,(R (R Z5628 u109 109) u117 117),Z2269,Z2269⟩,⟨Z3335,Z6704,Z3335,Z3335⟩⟩,⟨⟨(R u28 Z566 28),Z4836,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1604 u127 127),(R Z5246 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2518 57),(R Z5788 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,Z6976,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z817 1),Z4949,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u36 Z1844 36) u40 40),(R Z5378 u117 117),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨Z2740,Z5976,Z2740,Z2740⟩,⟨Z3859,Z7627,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z247,Z4328,Z247,Z247⟩,⟨(R u71 Z1158 71),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2166,(R Z5544 u93 93),Z2166,Z2166⟩,⟨(R u57 Z3029 57),Z6448,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z452,(R (R Z4751 u20 20) u84 84),Z452,Z452⟩,⟨(R Z1389 u92 92),(R (R Z5176 u20 20) u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2306,(R Z5651 u127 127),Z2306,Z2306⟩,⟨Z3388,Z6827,Z3388,Z3388⟩⟩,⟨⟨Z626,(R Z4867 u127 127),Z626,Z626⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R Z5288 u109 109) u117 117),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z5815 u127 127),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3677,Z7064,Z3677,Z3677⟩⟩,⟨⟨(R Z885 u20 20),(R Z4977 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5402 u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z2818 126),Z6048,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3882,Z7712,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4080,Z7797,(R u65 Z28 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5025 u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1990 7),Z5438,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,Z6168,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z305 7),Z4444,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1212,(R (R (R Z5112 u20 20) u84 84) u93 93),Z1212,Z1212⟩,⟨(R u75 Z2222 75),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6532,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z485,Z4779,Z485,Z485⟩,⟨Z1472,(R Z5204 u117 117),Z1472,Z1472⟩,⟨Z2407,Z5736,Z2407,Z2407⟩,⟨Z3503,Z6883,Z3503,Z3503⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4908 u20 20) u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u114 Z1746 114),Z5325,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2656,(R (R Z5849 u117 117) u127 127),Z2656,Z2656⟩,⟨Z3759,Z7364,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4171 u20 20) u84 84),Z7851,(R u65 Z63 65)⟩,⟨Z1078,(R Z5055 u127 127),Z1078,Z1078⟩,⟨(R u104 Z2058 104),(R Z5480 u127 127),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z2936 57),(R Z6304 u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4596,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 Z1270 121),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2250 36),Z5614,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3231,Z6632,Z3231,Z3231⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z4806,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1560,(R Z5228 u93 93),Z1560,Z1560⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5765 u109 109),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3581,Z6920,Z3581,Z3581⟩⟩,⟨⟨Z762,Z4928,Z762,Z762⟩,⟨(R Z1817 u67 67),Z5349,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u114 Z2694 114),Z5898,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3824,(R Z7483 u80 80),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z4248,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R Z1128 u94 94),(R (R Z5073 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2112 121),(R (R Z5513 u93 93) u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2961 121),Z6380,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4720 u117 117) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1342 28),(R (R Z5162 u20 20) u84 84),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2275,Z5633,Z2275,Z2275⟩,⟨Z3353,Z6715,Z3353,Z3353⟩⟩,⟨⟨Z587,(R Z4851 u109 109),Z587,Z587⟩,⟨Z1608,(R Z5264 u117 117),Z1608,Z1608⟩,⟨(R u121 Z2547 121),(R Z5794 u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,Z7020,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z830 1),Z4953,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1876,(R Z5382 u109 109),Z1876,Z1876⟩,⟨Z2772,Z5996,Z2772,Z2772⟩,⟨Z3863,Z7658,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z269,(R Z4356 u117 117),Z269,Z269⟩,⟨(R u71 Z1167 71),(R (R Z5092 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2175,(R Z5557 u93 93),Z2175,Z2175⟩,⟨(R u57 Z3033 57),Z6468,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z459,(R (R Z4755 u20 20) u84 84),Z459,Z459⟩,⟨(R u28 Z1400 28),(R (R Z5185 u20 20) u84 84),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R Z2316 u46 46),Z5714,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3445,Z6852,Z3445,Z3445⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4874,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u1 Z1677 1),Z5296,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2623,(R Z5820 u109 109),Z2623,Z2623⟩,⟨Z3712,(R Z7074 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u114 Z899 114),Z4982,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1931,(R Z5416 u127 127),Z1931,Z1931⟩,⟨Z2828,Z6060,Z2828,Z2828⟩,⟨Z3914,Z7727,Z3914,Z3914⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4008,Z7774,(R u1 Z10 1)⟩,⟨(R Z911 u84 84),Z4988,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u104 Z1951 104),(R Z5424 u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2848,Z6092,Z2848,Z2848⟩⟩,⟨⟨Z289,(R Z4372 u93 93),Z289,Z289⟩,⟨(R u71 Z1175 71),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2186 u122 122),(R (R (R Z5565 u93 93) u109 109) u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3058 121),Z6492,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z472,(R (R Z4761 u20 20) u84 84),Z472,Z472⟩,⟨(R u28 Z1410 28),(R (R Z5190 u20 20) u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u126 Z2388 126),Z5722,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3458,Z6859,Z3458,Z3458⟩⟩,⟨⟨Z657,(R (R Z4882 u109 109) u127 127),Z657,Z657⟩,⟨(R u65 Z1695 65),(R (R Z5309 u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2634,(R (R Z5831 u109 109) u127 127),Z2634,Z2634⟩,⟨Z3719,Z7112,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4116,Z7813,(R u65 Z33 65)⟩,⟨Z1044,(R Z5031 u109 109),Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z5457,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2902 u40 40) u64 64),Z6252,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4528,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1228,(R (R Z5118 u20 20) u84 84),Z1228,Z1228⟩,⟨(R u75 Z2233 75),Z5599,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6588,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z490,Z4789,Z490,Z490⟩,⟨(R u62 Z1513 62),Z5209,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2423,(R (R Z5749 u117 117) u127 127),Z2423,Z2423⟩,⟨Z3521,Z6889,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4914 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u100 100),(R (R Z5336 u93 93) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2661,(R (R Z5865 u117 117) u127 127),Z2661,Z2661⟩,⟨Z3784,Z7393,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4183 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1102,(R (R Z5060 u20 20) u84 84),Z1102,Z1102⟩,⟨(R u104 Z2072 104),Z5492,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z2943 57),(R Z6328 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4633 u109 109) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1288,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1288,Z1288⟩,⟨Z2255,Z5620,Z2255,Z2255⟩,⟨Z3318,Z6660,Z3318,Z3318⟩⟩,⟨⟨Z546,(R Z4812 u127 127),Z546,Z546⟩,⟨Z1579,Z5236,Z1579,Z1579⟩,⟨(R (R Z2479 u40 40) u64 64),Z5771,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3595,Z6928,Z3595,Z3595⟩⟩,⟨⟨Z777,Z4937,Z777,Z777⟩,⟨(R u36 Z1827 36),(R Z5369 u117 117),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2722,Z5930,Z2722,Z2722⟩,⟨Z3830,Z7598,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4276,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5079 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2131 u109 109),(R Z5519 u93 93),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6413,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4741,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1378,Z1378⟩,⟨Z2287,Z5644,Z2287,Z2287⟩,⟨Z3375,(R Z6733 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z609,(R Z4858 u127 127),Z609,Z609⟩,⟨(R u28 Z1617 28),Z5270,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u114 Z2599 114),Z5800,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3665,Z7036,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z849 65),(R Z4965 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R Z5392 u109 109),Z1894,Z1894⟩,⟨(R u62 Z2787 62),Z6020,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3875,Z7683,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4052 u20 20) u84 84),Z7780,(R u1 Z16 1)⟩,⟨Z943,Z5010,Z943,Z943⟩,⟨(R u104 Z1962 104),(R Z5429 u93 93),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2858,(R Z6112 u80 80),Z2858,Z2858⟩⟩,⟨⟨Z293,(R (R Z4405 u93 93) u117 117),Z293,Z293⟩,⟨Z1197,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1197,Z1197⟩,⟨Z2200,(R (R Z5571 u93 93) u127 127),Z2200,Z2200⟩,⟨Z3071,Z6508,Z3071,Z3071⟩⟩,⟨⟨Z478,(R (R Z4766 u20 20) u84 84),Z478,Z478⟩,⟨Z1450,(R Z5194 u93 93),Z1450,Z1450⟩,⟨(R u126 Z2394 126),(R Z5727 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3473,Z6865,Z3473,Z3473⟩⟩,⟨⟨(R Z675 u46 46),(R Z4897 u127 127),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1703 65),Z5314,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,(R Z5835 u109 109),Z2645,Z2645⟩,⟨Z3737,(R Z7298 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4132 u20 20) u84 84),Z7827,(R u1 Z37 1)⟩,⟨Z1050,Z5040,Z1050,Z1050⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5463 u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2911,Z6272,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z322 71),(R Z4552 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1233 u84 84),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2243,Z5605,Z2243,Z2243⟩,⟨(R u126 Z3197 126),Z6600,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u75 Z523 75),Z4796,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R u62 Z1519 62),Z5219,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2432,Z5754,Z2432,Z2432⟩,⟨Z3531,Z6894,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4919 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1803,Z5341,Z1803,Z1803⟩,⟨Z2665,(R Z5869 u117 117),Z2665,Z2665⟩,⟨Z3803,(R Z7440 u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4188 u20 20) u84 84) u127 127),Z87,Z87⟩,⟨Z1114,(R (R (R Z5065 u20 20) u84 84) u109 109),Z1114,Z1114⟩,⟨(R u104 (R Z2079 u100 100) 104),(R (R Z5505 u117 117) u127 127),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u121 Z2954 121),(R Z6344 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4660 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1313,(R (R Z5154 u20 20) u84 84),Z1313,Z1313⟩,⟨(R u36 Z2259 36),(R Z5624 u127 127),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3322,Z6692,Z3322,Z3322⟩⟩,⟨⟨(R u28 Z563 28),Z4828,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5243 u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u104 Z2491 104),(R Z5782 u127 127),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3610,(R Z6939 u80 80),Z3610,Z3610⟩⟩,⟨⟨Z783,(R Z4944 u109 109),Z783,Z783⟩,⟨(R u36 Z1834 36),Z5373,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2732,Z5960,Z2732,Z2732⟩,⟨Z3840,Z7612,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4308,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5084 u20 20) u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2161 u46 46),(R Z5540 u93 93),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3020 57),Z6428,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4748,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,(R (R Z5173 u20 20) u84 84),Z1385,Z1385⟩,⟨(R Z2292 u100 100),(R Z5648 u117 117),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3384,(R Z6784 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z621,(R Z4864 u117 117),Z621,Z621⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5283,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z5812 u117 117),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3672,Z7060,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4971 u93 93) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1919 u109 109),(R (R Z5396 u109 109) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z2813 126),Z6040,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3879,Z7703,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4068 u93 93),Z7792,(R u65 Z21 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5020 u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1968,Z5434,Z1968,Z1968⟩,⟨(R (R Z2875 u117 117) u127 127),Z6136,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z297,Z4428,Z297,Z297⟩,⟨Z1206,(R (R (R Z5108 u20 20) u84 84) u93 93),Z1206,Z1206⟩,⟨(R Z2213 u11 11),(R (R Z5580 u93 93) u127 127),(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6525,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z482,Z4775,Z482,Z482⟩,⟨Z1464,(R Z5200 u109 109),Z1464,Z1464⟩,⟨Z2403,Z5733,Z2403,Z2403⟩,⟨Z3498,Z6872,Z3498,Z3498⟩⟩,⟨⟨Z696,(R (R Z4905 u20 20) u84 84),Z696,Z696⟩,⟨(R u36 Z1723 36),(R Z5319 u109 109),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2651,Z5845,Z2651,Z2651⟩,⟨Z3754,(R Z7303 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4152 u20 20) u84 84),Z7832,(R u1 Z41 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5051 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2021 71),(R Z5472 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u104 Z2923 104),Z6292,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u71 Z330 71),Z4584,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),(R (R Z5139 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2247 36),(R Z5609 u109 109),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3228,Z6620,Z3228,Z3228⟩⟩,⟨⟨(R u75 Z531 75),Z4803,(R u75 Z531 75),(R u75 Z531 75)⟩,⟨Z1555,(R Z5225 u93 93),Z1555,Z1555⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5760 u127 127),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3548,Z6899,Z3548,Z3548⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z4923 u93 93),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R (R Z1814 u67 67) u100 100),Z5345,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u36 Z2674 36),Z5878,(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3818,(R Z7458 u80 80),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z141,(R Z4224 u109 109),Z141,Z141⟩,⟨(R Z1124 u94 94),(R (R Z5070 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2086 57),(R Z5510 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2958 121),Z6360,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4712 u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5158 u20 20) u84 84),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2271,(R Z5629 u109 109),Z2271,Z2271⟩,⟨Z3337,Z6708,Z3337,Z3337⟩⟩,⟨⟨(R u75 Z574 75),(R Z4837 u127 127),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5258,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z5791 u109 109),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3620,Z7005,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z823 1),Z4950,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z5379,Z1871,Z1871⟩,⟨Z2741,Z5980,Z2741,Z2741⟩,⟨Z3860,Z7628,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z262,Z4332,Z262,Z262⟩,⟨(R u71 Z1161 71),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2167,(R Z5546 u93 93),Z2167,Z2167⟩,⟨(R u57 Z3030 57),Z6452,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z453,(R (R Z4752 u20 20) u84 84),Z453,Z453⟩,⟨(R u28 Z1395 28),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2308,(R Z5652 u127 127),Z2308,Z2308⟩,⟨Z3390,Z6832,Z3390,Z3390⟩⟩,⟨⟨(R Z646 u93 93),(R Z4868 u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1659,(R Z5290 u109 109),Z1659,Z1659⟩,⟨Z2613,(R Z5816 u127 127),Z2613,Z2613⟩,⟨Z3707,Z7067,Z3707,Z3707⟩⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R (R Z4978 u93 93) u127 127),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5410,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2825,Z6052,Z2825,Z2825⟩,⟨Z3883,Z7714,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4092 u109 109),Z7799,(R u65 Z29 65)⟩,⟨(R Z969 u67 67),Z5026,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1992 7),(R Z5439 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2882,(R Z6236 u80 80),Z2882,Z2882⟩⟩,⟨⟨(R u7 Z306 7),(R Z4456 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1217,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1217,Z1217⟩,⟨(R u75 Z2224 75),(R Z5584 u93 93),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3124,Z6572,Z3124,Z3124⟩⟩,⟨⟨Z486,(R Z4780 u117 117),Z486,Z486⟩,⟨(R u62 Z1504 62),Z5205,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2409,(R Z5737 u127 127),Z2409,Z2409⟩,⟨Z3505,Z6885,Z3505,Z3505⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4910 u20 20) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u114 Z1755 114),(R Z5326 u127 127),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2657,Z5850,Z2657,Z2657⟩,⟨Z3760,Z7366,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4172 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R Z5056 u127 127),Z1079,Z1079⟩,⟨(R u104 Z2059 104),(R Z5481 u109 109),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 Z2938 57),(R Z6308 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z334,Z4604,Z334,Z334⟩,⟨(R u121 Z1271 121),(R (R Z5145 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2251 36),Z5615,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R Z3232 u64 64),Z6640,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z4808,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨Z1566,(R (R Z5231 u93 93) u117 117),Z1566,Z1566⟩,⟨Z2454,(R Z5766 u109 109),Z2454,Z2454⟩,⟨Z3585,Z6923,Z3585,Z3585⟩⟩,⟨⟨Z770,Z4930,Z770,Z770⟩,⟨(R u36 Z1820 36),Z5350,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2697,Z5902,Z2697,Z2697⟩,⟨Z3825,(R Z7484 u80 80),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z4256,(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨Z1129,(R (R (R Z5074 u20 20) u84 84) u93 93),Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R Z5514 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),Z6392,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4724,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 Z1346 28),(R (R Z5163 u20 20) u84 84),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2278,(R Z5634 u117 117),Z2278,Z2278⟩,⟨Z3355,(R Z6716 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4852,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1609,Z5265,Z1609,Z1609⟩,⟨(R u121 Z2548 121),(R (R Z5795 u109 109) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3653,Z7024,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z840 65),Z4956,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z5383,Z1879,Z1879⟩,⟨(R u62 Z2774 62),Z6000,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3866,Z7661,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z270,(R Z4365 u127 127),Z270,Z270⟩,⟨(R u71 Z1169 71),(R (R Z5093 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,(R (R Z5558 u93 93) u127 127),Z2177,Z2177⟩,⟨(R u57 Z3034 57),Z6472,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z462,(R (R Z4757 u20 20) u84 84),Z462,Z462⟩,⟨(R u28 Z1401 28),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2318 u46 46),(R Z5716 u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3446,Z6854,Z3446,Z3446⟩⟩,⟨⟨Z652,(R Z4875 u127 127),Z652,Z652⟩,⟨(R u1 Z1678 1),(R Z5297 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2626,(R Z5821 u109 109),Z2626,Z2626⟩,⟨Z3713,(R Z7075 u80 80),Z3713,Z3713⟩⟩,⟨⟨Z907,(R Z4983 u109 109),Z907,Z907⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5417 u127 127),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨Z2830,Z6068,Z2830,Z2830⟩,⟨Z3976,Z7728,Z3976,Z3976⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38862 ok38862)
