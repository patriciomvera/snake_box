import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s32530 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 11208532131) (lf 126456320278586) (lf 11208532131) (lf 11208532131)) (node (lf 15503777987) (lf 118759604944984) (lf 15503777987) (lf 15503777987)) (node (lf 7047274569) (lf 8781650069469870669862) (lf 7047274569) (lf 7047274569))) (node (node (lf 80999653353768227677749252) (lf 15033491552) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 9150566945342316298294) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730831) (lf 8781343810401557757964) (lf 16040730831) (lf 16040730831)) (lf 2023655)) (node (node (lf 12013723795) (lf 119857237147676) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 82472499847190) (lf 101717107859607) (lf 101717107859607)) (node (lf 14966907031) (lf 6494001592850987663380) (lf 14966907031) (lf 14966907031)) (lf 3227927)) (node (node (lf 86322065875085) (lf 1008911876090232872) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144299327662) (lf 882787999464062998) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123710025195679) (lf 7969849208440028119066) (lf 123710025195679) (lf 123710025195679)) (lf 3227975))) (node (node (node (lf 1204363) (lf 100064618266635) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 16643981384) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 1044942874817134660) (lf 1663051) (lf 1663051)) (node (lf 893005) (lf 1044936280431722544) (lf 893005) (lf 893005))) (node (node (lf 139275) (lf 1008906378532012043) (lf 139275) (lf 139275)) (node (lf 7449600047) (lf 8265096210403906191418) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 8560036924712169029644) (lf 123709085556881) (lf 123709085556881)) (lf 136904835801273)) (node (node (lf 954848892909928580) (lf 864776898818342940) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 101166881873968) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510288969) (lf 999900282278887444) (lf 6510288969) (lf 6510288969)) (lf 3178785)) (node (node (lf 1302559) (lf 100067101294636) (lf 1302559) (lf 1302559)) (node (lf 141300197744817) (lf 738678308946083872) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025179345) (lf 8560036935707285307424) (lf 123710025179345) (lf 123710025179345)) (lf 3178833))) (node (node (node (lf 13221568645) (lf 1008892084880637963) (lf 13221568645) (lf 13221568645)) (node (lf 1333122667527872550) (lf 14630764634) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 42336231399437) (lf 1071984263790706792) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047094321) (lf 936857586492899398) (lf 7047094321) (lf 7047094321))) (node (node (lf 1695879) (lf 126452897726536) (lf 1695879) (lf 1695879)) (node (lf 4362477613) (lf 9150566950839874437184) (lf 4362477613) (lf 4362477613)) (node (lf 14698569923) (lf 7969849200743446724620) (lf 14698569923) (lf 14698569923)) (lf 14093884496544902529118)) (node (node (lf 32437539397651) (lf 918828887084204072) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911211163) (lf 792710509358350348) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733439131) (lf 6272631657866327261206) (lf 121510733439131) (lf 121510733439131)) (lf 3162411)) (node (node (lf 14966579355) (lf 7084387488397454164012) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 891802895300214820) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397716005126304) (lf 7969876233336327274528) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3162463))) (node (node (node (lf 79174032212100) (lf 1008900883591462956) (lf 79174032212100) (lf 79174032212100)) (node (lf 1417261) (lf 7822284278442500816950) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 8559955859918876213260) (lf 990906280989769868) (lf 990906280989769868)) (lf 2023635)) (node (node (lf 10805715081) (lf 1117019160485757030) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 126452293746760) (lf 12282388627) (lf 12282388627)) (node (lf 972894631594852500) (lf 7305604288900155785236) (lf 972894631594852500) (lf 972894631594852500)) (lf 3482023)) (node (node (lf 8043618172539944263818) (lf 16643981352) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 69823350956091) (lf 882786899952435220) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305037) (lf 7010483408616565243930) (lf 15101305037) (lf 15101305037)) (lf 3473723)) (node (node (lf 106113677910173) (lf 102266795671606) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747289283) (lf 936842190108885034) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726957799) (lf 7969786164642314584102) (lf 135805726957799) (lf 135805726957799)) (lf 3441009)))) (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 112163071557696) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964805) (lf 882809989696618558) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032777) (lf 936849888971980842) (lf 8121032777) (lf 8121032777))) (node (node (lf 86321394720901) (lf 15435874315) (lf 86321394720901) (lf 86321394720901)) (node (lf 846773498580123788) (lf 1116992771602710582) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14966972615) (lf 7010483400919983849484) (lf 14966972615) (lf 14966972615)) (lf 13872496543863466164312)) (node (node (lf 7748434236364146507923) (lf 10470015004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 108860778913862) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108007568621060246) (lf 7674593213570546450452) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3490073)) (node (node (lf 121506572230797) (lf 126450682888232) (lf 121506572230797) (lf 121506572230797)) (node (lf 860289795624386718) (lf 972859992011636758) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967070879) (lf 7969903251635556663322) (lf 14967070879) (lf 14967070879)) (lf 3408201))) (node (node (node (lf 1597587) (lf 136348502523915) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 123158993305676) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 1044943974328762438) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523735143) (lf 7969885249331675054128) (lf 8523735143) (lf 8523735143))) (node (node (lf 647179) (lf 918836587625283642) (lf 647179) (lf 647179)) (node (lf 11745452199) (lf 1035930177333149754) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322190992) (lf 7453250294686092181516) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1121531562716496056)) (node (node (lf 12282159251) (lf 7822338307344378200092) (lf 12282159251) (lf 12282159251)) (node (lf 16644571321) (lf 104465953628222) (lf 16644571321) (lf 16644571321)) (node (lf 16711885013) (lf 7674737328758622568468) (lf 16711885013) (lf 16711885013)) (lf 3195173)) (node (node (lf 6375612447) (lf 112161729380396) (lf 6375612447) (lf 6375612447)) (node (lf 106115557105825) (lf 855771899257929760) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025113761) (lf 7231916398394055458848) (lf 123710025113761) (lf 123710025113761)) (lf 3342673))) (node (node (node (lf 11074183301) (lf 327691) (lf 11074183301) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 136354877866086) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12249124497688531386380) (lf 6051198665889813790732) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1657385142991847472) (lf 972891881070067792) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 7600842271574581133446) (lf 1008918473160097803) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 1008911878103760960) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308436063486623764) (lf 7674755338759085572108) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17249018081)) (node (node (lf 85232590957989897410068490) (lf 1035922479140667432) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844155546) (lf 909804099670196236) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245001371) (lf 828759098526138390) (lf 122610245001371) (lf 122610245001371)) (lf 3391789)) (node (node (lf 8191210140627843104918) (lf 8043645201829859950636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5570617411) (lf 792724803009511462) (lf 5570617411) (lf 5570617411)) (node (lf 1900740) (lf 8560226086891635212320) (lf 1900740) (lf 1900740)) (lf 3375457))) (node (node (node (lf 9664798852) (lf 12482723851) (lf 9664798852) (lf 9664798852)) (node (lf 26941055082509) (lf 9150449851752004452406) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 6493929530858903093260) (lf 5436465227) (lf 5436465227)) (lf 991349)) (node (node (lf 14027071633) (lf 1008892084880736284) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 9150593979034708475980) (lf 1499191) (lf 1499191)) (node (lf 14564352199) (lf 828750302298767380) (lf 14564352199) (lf 14564352199)) (lf 3178765)) (node (node (lf 18143888236565) (lf 100060390408232) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148527) (lf 972858892500008980) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832738461) (lf 7969714100451206758426) (lf 14832738461) (lf 14832738461)) (lf 3277119)) (node (node (lf 123708011454621) (lf 116560447045686) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289221) (lf 855780695350951984) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608413863) (lf 909828290939273254) (lf 128108608413863) (lf 128108608413863)) (lf 3539313)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 10773096719422698307588) (lf 126456722931776) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57730333745223) (lf 999903580008464446) (lf 57730333745223) (lf 57730333745223)) (node (lf 16712016103) (lf 8560262121186212380714) (lf 16712016103) (lf 16712016103))) (node (node (lf 95118293049477) (lf 16644137080) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 8043645209526441345082) (lf 3288719403) (lf 3288719403)) (node (lf 5436465225) (lf 7674566187574735667212) (lf 5436465225) (lf 5436465225)) (lf 141303956300009)) (node (node (lf 5704491029) (lf 8264979100320919928860) (lf 5704491029) (lf 5704491029)) (node (lf 7010591510958326464662) (lf 909808496441638932) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 7969759133148945661972) (lf 1777753) (lf 1777753)) (lf 3244315)) (node (node (lf 121506840682637) (lf 112158642372648) (lf 121506840682637) (lf 121506840682637)) (node (lf 175926223028256) (lf 101165405634586) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332287299617) (lf 8191327230915257237530) (lf 53332287299617) (lf 53332287299617)) (lf 3195211))) (node (node (node (lf 2483134469) (lf 10469212171) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 119860995244116) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698520779) (lf 972891877848842320) (lf 14698520779) (lf 14698520779)) (node (lf 7449976937) (lf 8781623053369664536624) (lf 7449976937) (lf 7449976937))) (node (node (lf 1302673) (lf 102263037575179) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 1116998268757803072) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 7453277316283856453644) (lf 6107603027) (lf 6107603027)) (lf 1007725)) (node (node (lf 5972877333) (lf 8486511165991677591580) (lf 5972877333) (lf 5972877333)) (node (lf 11585104751532957909018) (lf 1044949470611832912) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794139) (lf 8191291198819703324692) (lf 1794139) (lf 1794139)) (lf 3227943)) (node (node (lf 4228112407) (lf 126455380754476) (lf 4228112407) (lf 4228112407)) (node (lf 141300197630113) (lf 936836692550746144) (lf 141300197630113) (lf 141300197630113)) (node (lf 123709890896033) (lf 8560081971703559094304) (lf 123709890896033) (lf 123709890896033)) (lf 3473749))) (node (node (node (lf 188423) (lf 116553870016523) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 7527109351664846848054) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082829) (lf 828743704692031500) (lf 114912724082829) (lf 114912724082829)) (node (lf 958515) (lf 1071975470918910040) (lf 958515) (lf 958515))) (node (node (lf 5435957261) (lf 1117009264881107028) (lf 5435957261) (lf 5435957261)) (node (lf 97318457409680) (lf 981896874993221704) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307530389) (lf 7969930265536739541004) (lf 119311307530389) (lf 119311307530389)) (lf 3162371)) (node (node (lf 102814874558611) (lf 12482723880) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107357) (lf 675621317093015572) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253801626) (lf 7969786155846221561878) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211569)) (node (node (lf 4362346527) (lf 864785694911365164) (lf 4362346527) (lf 4362346527)) (node (lf 14161584323) (lf 891803994811842598) (lf 14161584323) (lf 14161584323)) (node (lf 15570862244) (lf 828759099465662500) (lf 15570862244) (lf 15570862244)) (lf 3490145))) (node (node (node (lf 352267) (lf 1138760) (lf 352267) (lf 352267)) (node (lf 11068532857727317475340) (lf 100064014434358) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5302214727) (lf 828747003226963980) (lf 5302214727) (lf 5302214727)) (lf 8121147495)) (node (node (lf 1543675923) (lf 7822194192156302082076) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 981901275455766612) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967054487) (lf 7674566191972782178324) (lf 14967054487) (lf 14967054487)) (lf 3326221)) (node (node (lf 1279039888305635348) (lf 1116992771199516712) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691405495) (lf 693636815114158102) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825498701915) (lf 7969759136447480545306) (lf 69825498701915) (lf 69825498701915)) (lf 3440961)) (node (node (lf 1008911880453079184) (lf 136351656640566) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1630279) (lf 972874285662797872) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 1044936279760633894) (lf 135805189808295) (lf 135805189808295)) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 94569074278532) (lf 14227767368) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333810761) (lf 909834885995774020) (lf 57730333810761) (lf 57730333810761)) (node (lf 1949866) (lf 909828291610361904) (lf 1949866) (lf 1949866))) (node (node (lf 6346382602072256233604) (lf 1138814) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 954865381221662778) (lf 3154468903) (lf 3154468903)) (node (lf 6510223433) (lf 6272640659568023879692) (lf 6510223433) (lf 6510223433)) (lf 136905775325369)) (node (node (lf 85771907383428) (lf 7822284264148849655836) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 792721503199559712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 8560081965106489327636) (lf 66526426865737) (lf 66526426865737)) (lf 3440925)) (node (node (lf 8117414157133615939732) (lf 119855223881768) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691421881) (lf 936833394015862810) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401054597152) (lf 8560027928508030550048) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3375437))) (node (node (node (lf 4630814725) (lf 864776894657298443) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 14228111444) (lf 57727112241189) (lf 57727112241189)) (node (lf 8043708269824413548682) (lf 999917873659625560) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449747505) (lf 972881985465417790) (lf 7449747505) (lf 7449747505))) (node (node (lf 1433739) (lf 981890281211904064) (lf 1433739) (lf 1433739)) (node (lf 35737416622125) (lf 8043735284817523802176) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 936849886958714892) (lf 14295916691) (lf 14295916691)) (lf 1810621)) (node (node (lf 153937533730838) (lf 819749693805658152) (lf 153937533730838) (lf 153937533730838)) (node (lf 103916399648923) (lf 720652915320291340) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696389844702937114) (lf 8781623037976501747732) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3408169)) (node (node (lf 12819112095) (lf 7084369473998944649260) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595480224) (lf 747687707224096804) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141302345375905) (lf 972878685319921696) (lf 141302345375905) (lf 141302345375905)) (lf 3440987))) (node (node (node (lf 1237127) (lf 136348502523944) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 9150422830154240180278) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 7453151215494289850380) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007699) (lf 8781650087062056714310) (lf 1007699) (lf 1007699))) (node (node (lf 9731940489) (lf 119855223881739) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 116556688949320) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 7969669061156398088212) (lf 119311307415701) (lf 119311307415701)) (lf 3318163)) (node (node (lf 120409073901723) (lf 14227767336) (lf 120409073901723) (lf 120409073901723)) (node (lf 864795044787617948) (lf 747678911131074580) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 14832853205) (lf 8191291199919214952470) (lf 14832853205) (lf 14832853205)) (lf 3522871)) (node (node (lf 53330676293661) (lf 8265060173910305767468) (lf 53330676293661) (lf 53330676293661)) (node (lf 945866985711370435) (lf 1044926382142717990) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 57731273252903) (lf 7969930278730879074340) (lf 57731273252903) (lf 57731273252903)) (lf 3457383))) (node (node (node (lf 1400971) (lf 14228217940) (lf 1400971) (lf 1400971)) (node (lf 103915460059301) (lf 918834387998048310) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 7453178237092054122508) (lf 7449862223) (lf 7449862223)) (lf 7986798647)) (node (node (lf 10403094675) (lf 105563585773596) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 1117012562812010586) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967005383) (lf 6272631656766815633428) (lf 14967005383) (lf 14967005383)) (lf 3260687)) (node (node (lf 88521223397525) (lf 1008908577555300392) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691372703) (lf 765694409152217110) (lf 106115691372703) (lf 106115691372703)) (node (lf 105785658228184424664121374) (lf 909828290133966874) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3547567)) (node (node (lf 2885984291) (lf 112162668904506) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 107764488667204) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108013067185733798) (lf 8191246172719034187814) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3473785))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 136351925076026) (lf 11476967587) (lf 11476967587)) (node (lf 15503843527) (lf 122058139828318) (lf 15503843527) (lf 15503843527)) (node (lf 7047274537) (lf 828759099868315690) (lf 7047274537) (lf 7047274537))) (node (node (lf 81000833945388945089052676) (lf 15033171979) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 981884782781349942) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 6272613637970259607564) (lf 13893198023) (lf 13893198023)) (lf 16577781943)) (node (node (lf 14161207443) (lf 123155772080156) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 82472499896342) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716375) (lf 828753600833699860) (lf 16577716375) (lf 16577716375)) (lf 3277079)) (node (node (lf 103914386186389) (lf 1035933474257109032) (lf 103914386186389) (lf 103914386186389)) (node (lf 864796144299327646) (lf 891795198718820374) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101321423) (lf 8781505947684724785178) (lf 15101321423) (lf 15101321423)) (lf 3260743))) (node (node (node (lf 1335435) (lf 105562176487435) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1032264) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 936857583271673926) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 892973) (lf 7231979457584931782704) (lf 892973) (lf 892973))) (node (node (lf 90119) (lf 1035927978913873974) (lf 90119) (lf 90119)) (node (lf 11879702699) (lf 954865384040333370) (lf 11879702699) (lf 11879702699)) (node (lf 123159329751244) (lf 8781397853597086302220) (lf 123159329751244) (lf 123159329751244)) (lf 1153058410315186392)) (node (node (lf 116558702747780) (lf 981870486714122268) (lf 116558702747780) (lf 116558702747780)) (node (lf 136352328261814) (lf 101166881923120) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120967257) (lf 7969849205141493235732) (lf 8120967257) (lf 8120967257)) (lf 3277089)) (node (node (lf 2214846491) (lf 102266124582956) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744801) (lf 747685508200841248) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490649) (lf 828755800662294560) (lf 141302345490649) (lf 141302345490649)) (lf 3211601))) (node (node (node (lf 10000375941) (lf 85770362912779) (lf 10000375941) (lf 10000375941)) (node (lf 1333122667527872548) (lf 126458870415456) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 44535388872717) (lf 5534689831825006821388) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657385143260479568) (lf 972886383511928902) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1433759) (lf 136348502523976) (lf 1433759) (lf 1433759)) (node (lf 4362477609) (lf 981890280339488832) (lf 4362477609) (lf 4362477609)) (node (lf 14698569875) (lf 7453376395475658784780) (lf 14698569875) (lf 14698569875)) (lf 14093884496544902529086)) (node (node (lf 50031738724379) (lf 954857684640038952) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816351084699) (lf 101164466110476) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733373595) (lf 6493992586751244533782) (lf 121510733373595) (lf 121510733373595)) (lf 3195179)) (node (node (lf 12819095703) (lf 7822257251347178405932) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 936838891574001700) (lf 5033730115) (lf 5033730115)) (node (lf 9445746397715736690848) (lf 7969903254934091546656) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3277151))) (node (node (node (lf 79174032212100) (lf 1008900880973791243) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131685) (lf 8043645207327418089526) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 8781316788803793485836) (lf 990904631520952460) (lf 990904631520952460)) (lf 2023603)) (node (node (lf 11879456905) (lf 136348502573176) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 136347898544200) (lf 12550824099) (lf 12550824099)) (node (lf 990909030104334484) (lf 7969687075554907602964) (lf 990909030104334484) (lf 990909030104334484)) (lf 3514795)) (node (node (lf 8043618171440365453450) (lf 1032232) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823350956087) (lf 891794099207192596) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101304989) (lf 7231844337501482516506) (lf 15101304989) (lf 15101304989)) (lf 3506491)) (node (node (lf 123705863954589) (lf 105565330604086) (lf 123705863954589) (lf 123705863954589)) (node (lf 13758931139) (lf 972870987127914538) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777095) (lf 855785095410728998) (lf 131407277777095) (lf 131407277777095)) (lf 3457393)))) (node (node (node (node (lf 548883) (lf 3473789) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 116561118134336) (lf 12013887651) (lf 12013887651)) (node (lf 57729259987013) (lf 891817188951375934) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032745) (lf 972878685991010346) (lf 8121032745) (lf 8121032745))) (node (node (lf 95118293082253) (lf 15436177510) (lf 95118293082253) (lf 95118293082253)) (node (lf 846771849111306380) (lf 864793387868880954) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040714439) (lf 7231844329804901122060) (lf 16040714439) (lf 16040714439)) (lf 1693419988264583272)) (node (node (lf 1220629) (lf 7822239228152575868956) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 909804098395127820) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108004269683425430) (lf 7969741118750436147220) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3522841)) (node (node (lf 103914654638229) (lf 136347495497768) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 999881589775908886) (lf 1581121) (lf 1581121)) (node (lf 1008928926708908190) (lf 7969930273233320935450) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457353))) (node (node (node (lf 1597603) (lf 9060728843) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 126457528238156) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893214411) (lf 1071965572093034566) (lf 13893214411) (lf 13893214411)) (node (lf 16040911055) (lf 7969930285327948841008) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370723245044590002182) (lf 918836583665713163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 1116994970625966138) (lf 12819226795) (lf 12819226795)) (node (lf 123159329751184) (lf 7969759128750899150860) (lf 123159329751184) (lf 123159329751184)) (lf 1040507)) (node (node (lf 12282224791) (lf 918820094346887196) (lf 12282224791) (lf 12282224791)) (node (lf 1531963) (lf 104465953677374) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 7969885233938512265236) (lf 16711950553) (lf 16711950553)) (lf 3227941)) (node (node (lf 2080595991) (lf 116559775957036) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 882793497022201888) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345490593) (lf 7305703374689027883040) (lf 141302345490593) (lf 141302345490593)) (lf 3375445))) (node (node (node (lf 13221666949) (lf 1138728) (lf 13221666949) (lf 13221666949)) (node (lf 10994520702001000833034) (lf 15436071014) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12249124497688531337228) (lf 6124985642184786214924) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1657384043480219696) (lf 999913478834339920) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1187857) (lf 1117004866834595916) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 1035933475868033088) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308434414017740820) (lf 8191264172823892541452) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17249018049)) (node (node (lf 87421711769747) (lf 1116987273641295912) (lf 87421711769747) (lf 87421711769747)) (node (lf 846779546229620890) (lf 936825697434468364) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 120410684874907) (lf 7231916392896497319958) (lf 120410684874907) (lf 120410684874907)) (lf 3457325)) (node (node (lf 1318945) (lf 8265006130714777223212) (lf 1318945) (lf 1318945)) (node (lf 6644359235) (lf 101166210940966) (lf 6644359235) (lf 6644359235)) (node (lf 1900708) (lf 828753601907441700) (lf 1900708) (lf 1900708)) (lf 3408225))) (node (node (node (lf 1138699) (lf 12885426187) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 864791192469504054) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465223) (lf 7453160222693544607756) (lf 5436465223) (lf 5436465223)) (lf 958549)) (node (node (lf 14027202705) (lf 85770363011100) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 1008918475173527628) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564352151) (lf 7010483405318030360596) (lf 14564352151) (lf 14564352151)) (lf 3195149)) (node (node (lf 18143888236557) (lf 954863182198259752) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705591) (lf 999880490264281108) (lf 69823216705591) (lf 69823216705591)) (node (lf 8265136760400524181660) (lf 7969732114849716273178) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3350935)) (node (node (lf 864779649745649808) (lf 119858981978166) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13758931077) (lf 882802293115224112) (lf 13758931077) (lf 13758931077)) (node (lf 135805726941383) (lf 936849888703545382) (lf 135805726941383) (lf 135805726941383)) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 1315073083908046852) (lf 136352327729216) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 48933703852101) (lf 1044939576282251326) (lf 48933703852101) (lf 48933703852101)) (node (lf 16644907238) (lf 855785096081817648) (lf 16644907238) (lf 16644907238))) (node (node (lf 112710479093893) (lf 1032199) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 8265006138411358617658) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 7969714092754625363980) (lf 53331750395977) (lf 53331750395977)) (lf 141303956299961)) (node (node (lf 46731190509573) (lf 9150422815860589019164) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651925158) (lf 909809595953266710) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 828759098391920660) (lf 53332287332425) (lf 53332287332425)) (lf 3277083)) (node (node (lf 103914386137229) (lf 116556688949288) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441187619047604256) (lf 882790198487318554) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457315920) (lf 6125057710773940551712) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244363))) (node (node (node (lf 4630618117) (lf 10470121500) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652230) (lf 123159530176596) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893198019) (lf 999913475613114448) (lf 13893198019) (lf 13893198019)) (node (lf 7449976881) (lf 891817192172601406) (lf 7449976881) (lf 7449976881))) (node (node (lf 1433745) (lf 105562176553024) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 105561572573248) (lf 16040583343) (lf 16040583343)) (node (lf 1745107) (lf 7969786150348663422988) (lf 1745107) (lf 1745107)) (lf 208915397509228)) (node (node (lf 5972959255) (lf 9150593952646429409308) (lf 5972959255) (lf 5972959255)) (node (lf 11585104751532957843482) (lf 666609719791747084) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232909840411) (lf 8560226080294565445652) (lf 52232909840411) (lf 52232909840411)) (lf 3260711)) (node (node (lf 6375596055) (lf 136350985551916) (lf 6375596055) (lf 6375596055)) (node (lf 7121298999747529801888) (lf 972865489569775648) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345441489) (lf 855785095008075808) (lf 141302345441489) (lf 141302345441489)) (lf 3490133))) (node (node (node (lf 319495) (lf 123154362794024) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 7822257256844736544822) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849541) (lf 7010429357724455305228) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007735) (lf 7969930293024530235454) (lf 1007735) (lf 1007735))) (node (node (lf 3288604689) (lf 116556688949259) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 1117004865827602504) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 117112149942421) (lf 8560226075896518934540) (lf 117112149942421) (lf 117112149942421)) (lf 3195139)) (node (node (lf 120407060603027) (lf 12885426216) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559213) (lf 693635715602530324) (lf 12953559213) (lf 12953559213)) (node (lf 990912328639266970) (lf 855785094336987158) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244337)) (node (node (lf 4362346525) (lf 918828887084433452) (lf 4362346525) (lf 4362346525)) (node (lf 13624729795) (lf 936839991085629478) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 7969786163542802956324) (lf 1892455) (lf 1892455)) (lf 3514795))) (node (node (node (lf 614411) (lf 13690830859) (lf 614411) (lf 614411)) (node (lf 11068532859376786243596) (lf 7822338321638029361206) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989323) (lf 7010456379322219577356) (lf 6375989323) (lf 6375989323)) (lf 8121147447)) (node (node (lf 1812111379) (lf 774704906270769180) (lf 1812111379) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 1008922873220038740) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577667271) (lf 7969714097152671875092) (lf 16577667271) (lf 16577667271)) (lf 3162383)) (node (node (lf 1279039888305635340) (lf 100064014286888) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691405487) (lf 720658412878430230) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034719) (lf 828759098794573850) (lf 53332690034719) (lf 53332690034719)) (lf 3473729)) (node (node (lf 1008911880453062800) (lf 12214845494) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 56629748359235) (lf 1044931879700856880) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108016365787996358) (lf 1071957877524906022) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 14630469704) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 936856483760046148) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15973564586) (lf 936849889374634032) (lf 15973564586) (lf 15973564586))) (node (node (lf 7526974222789667537028) (lf 837769590141796363) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 1008908577555415098) (lf 4228243499) (lf 4228243499)) (node (lf 5436416017) (lf 828753600296828940) (lf 5436416017) (lf 5436416017)) (lf 141303956185305)) (node (node (lf 954848892909928580) (lf 8265006121918684200988) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 792721503602212896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 855785094202769428) (lf 5973385289) (lf 5973385289)) (lf 3473693)) (node (node (lf 8117414157133615939724) (lf 1117015860944044072) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691389105) (lf 972862191034892314) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212121) (lf 6494001599448057430048) (lf 123710025212121) (lf 123710025212121)) (lf 3391821))) (node (node (node (lf 9463472261) (lf 954848888546885643) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128487) (lf 123159932829786) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 1044953869933412440) (lf 1679437) (lf 1679437)) (node (lf 7315726417) (lf 1071961177267748926) (lf 7315726417) (lf 7315726417))) (node (node (lf 1695883) (lf 1008911876090232843) (lf 1695883) (lf 1695883)) (node (lf 4362477615) (lf 8265096213702441074752) (lf 4362477615) (lf 4362477615)) (node (lf 1794259) (lf 972878683977744396) (lf 1794259) (lf 1794259)) (lf 17181671612)) (node (node (lf 153937533730836) (lf 837764092583575592) (lf 153937533730836) (lf 153937533730836)) (node (lf 103916399583387) (lf 738667313829806092) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696388194831515674) (lf 7969687076654419230742) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3424553)) (node (node (lf 14966595743) (lf 7527091331768779194412) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933327044768) (lf 765702105733611556) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9445746397716005191888) (lf 1044936279357980704) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3473755))) (node (node (node (lf 1368199) (lf 9060728872) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 837769594705231926) (lf 12550791339) (lf 12550791339)) (node (lf 121509793800333) (lf 7674512144379207122956) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 8191327260602071187536) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 1035951068658057312) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 119855223881800) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 828747003763834900) (lf 121510330671253) (lf 121510330671253)) (lf 3326211)) (node (node (lf 120409073868947) (lf 14630469672) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 792714907404861460) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 8560262110191096102934) (lf 14832853197) (lf 14832853197)) (lf 3359035)) (node (node (lf 4362346513) (lf 9150503889449974857772) (lf 4362346513) (lf 4362346513)) (node (lf 1613893) (lf 1071947979906990118) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 8560226089090658467876) (lf 61029808136231) (lf 61029808136231)) (lf 3285391))) (node (node (node (lf 1663115) (lf 14630469643) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 8043735279319965663286) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 7674539165976971395084) (lf 14027448523) (lf 14027448523)) (lf 16712130791)) (node (node (lf 12013707411) (lf 10469572636) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 1117015861346893920) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967005335) (lf 6493992585651732906004) (lf 14967005335) (lf 14967005335)) (lf 3293455)) (node (node (lf 88521223397517) (lf 102263037575208) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911309487) (lf 792716006916489238) (lf 105015911309487) (lf 105015911309487)) (node (lf 12913288357932668928030) (lf 936849887898239002) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3195205)) (node (node (lf 2886000675) (lf 116560715481146) (lf 2886000675) (lf 2886000675)) (node (lf 12027736542807803314182) (lf 108864000294982) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1108016365720617126) (lf 7969930279830390702118) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506553))))) (node (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 12483280954) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177349128326) (lf 127555697967208) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500754985) (lf 7969786166841337839658) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81000834017446539126980612) (lf 15033524320) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846773498580123812) (lf 1008906380545622070) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966972619) (lf 6493974566855176880140) (lf 14966972619) (lf 14966972619)) (lf 2023607)) (node (node (lf 12013756563) (lf 126454307012636) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 96766151008304) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568621060294) (lf 7231871355800711905300) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3424537)) (node (node (lf 121506572230805) (lf 1116998268757737512) (lf 121506572230805) (lf 121506572230805)) (node (lf 864796144299262110) (lf 909809597228335126) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101321375) (lf 7969885237237047148570) (lf 15101321375) (lf 15101321375)) (lf 3293511))) (node (node (node (lf 1597579) (lf 112159246352395) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 116561923440716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175202411205714526218) (lf 972886380290703430) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7315497005) (lf 7674701315354766327856) (lf 7315497005) (lf 7315497005))) (node (node (lf 253963) (lf 1116992772206690358) (lf 253963) (lf 253963)) (node (lf 11879702695) (lf 981886981804605498) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 828755799320117260) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1153058410315186360)) (node (node (lf 1237015) (lf 1008892084880998428) (lf 1237015) (lf 1237015)) (node (lf 16644513974) (lf 936845487771353136) (lf 16644513974) (lf 16644513974)) (node (lf 8120901705) (lf 7674728321559367811092) (lf 8120901705) (lf 8120901705)) (lf 3326241)) (node (node (lf 2214846487) (lf 105564659515436) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171377) (lf 792721504474628128) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025179297) (lf 828759099197227040) (lf 123710025179297) (lf 123710025179297)) (lf 3244369))) (node (node (node (lf 11074117765) (lf 327687) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 136354475212896) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 5682263784414951669772) (lf 59928820162573) (lf 59928820162573)) (node (lf 1657385143260479536) (lf 1044943977549987910) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1695903) (lf 9060728904) (lf 1695903) (lf 1695903)) (node (lf 3288670225) (lf 8486511185782886891584) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 8560181039900245147660) (lf 1744981) (lf 1744981)) (lf 14093884496544902398014)) (node (node (lf 85231410240267290920763402) (lf 981879282806915112) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844221098) (lf 882782501905924108) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245066955) (lf 828753600967917590) (lf 122610245066955) (lf 122610245066955)) (lf 3260715)) (node (node (lf 14966579351) (lf 837764097147093036) (lf 14966579351) (lf 14966579351)) (node (lf 6644342851) (lf 972867688593031204) (lf 6644342851) (lf 6644342851)) (node (lf 9445746396616225063072) (lf 7969930276531855818784) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3318163))) (node (node (node (lf 9195012228) (lf 1116987274916986924) (lf 9195012228) (lf 9195012228)) (node (lf 26941055131661) (lf 8265006136212335362102) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989720716) (lf 6051207673089068548108) (lf 990906280989720716) (lf 990906280989720716)) (lf 1728691)) (node (node (lf 14026940553) (lf 10469310492) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 954875279644983372) (lf 12550824083) (lf 12550824083)) (node (lf 990910679573102740) (lf 6051252713483388846100) (lf 990910679573102740) (lf 990910679573102740)) (lf 3547567)) (node (node (lf 8043618172539877081226) (lf 837769590141796392) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823350956079) (lf 909808497716707348) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832804045) (lf 7305631313796454940698) (lf 14832804045) (lf 14832804045)) (lf 3522875)) (node (node (lf 106113677893777) (lf 12214403126) (lf 106113677893777) (lf 106113677893777)) (node (lf 14295802051) (lf 1044928581165973546) (lf 14295802051) (lf 14295802051)) (node (lf 131407277777063) (lf 882806693175001126) (lf 131407277777063) (lf 131407277777063)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 801734203301724323) (lf 119859653066816) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 48933703852103) (lf 936853185225162814) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047028777) (lf 999900283755282474) (lf 7047028777) (lf 7047028777))) (node (node (lf 112710479126669) (lf 16644104312) (lf 112710479126669) (lf 112710479126669)) (node (lf 846773498580074636) (lf 7527136375461634375738) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040845519) (lf 7305631306099873546252) (lf 16040845519) (lf 16040845519)) (lf 1693419988264583256)) (node (node (lf 1946329107) (lf 8264961085922410414108) (lf 1946329107) (lf 1946329107)) (node (lf 105015642742935) (lf 909804098797781004) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568620961942) (lf 8560036929110215540756) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3162395)) (node (node (lf 121506840682645) (lf 8456306728) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738356162593) (lf 1044917586049695766) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 8560226083593100328986) (lf 1843297) (lf 1843297)) (lf 3490121))) (node (node (node (lf 7158066364012550996100) (lf 10469212167) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 136353133035596) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410282221763) (lf 936859782294929482) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911023) (lf 8191291214212866113584) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187979) (lf 954865381221548043) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 954868679756546112) (lf 16040452267) (lf 16040452267)) (node (lf 123159329734800) (lf 8560054939110678544396) (lf 123159329734800) (lf 123159329734800)) (lf 1007707)) (node (node (lf 819742003734659206) (lf 8265096193911231774748) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576050203) (lf 114361558327376) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930389) (lf 7969903248337021779988) (lf 136904298930389) (lf 136904298930389)) (lf 3162407)) (node (node (lf 4228112411) (lf 119858310889516) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695665) (lf 891800696276959264) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709890961617) (lf 7674638256163890004000) (lf 123709890961617) (lf 123709890961617)) (lf 3391829))) (node (node (node (lf 13221798021) (lf 9060286504) (lf 13221798021) (lf 13221798021)) (node (lf 10994520702000933650442) (lf 16644030584) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724082885) (lf 6272559594774731063308) (lf 114912724082885) (lf 114912724082885)) (node (lf 974965) (lf 1044949475108126800) (lf 974965) (lf 974965))) (node (node (lf 2214731789) (lf 112158642372619) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 1116998269160849472) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308436063486509076) (lf 8560199054298754662412) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 17248821441)) (node (node (lf 102815008792731) (lf 94566456066088) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953559227) (lf 972854494453497868) (lf 12953559227) (lf 12953559227)) (node (lf 999920078253867210) (lf 7305703369191469744150) (lf 999920078253867210) (lf 999920078253867210)) (lf 3506477)) (node (node (lf 2214846493) (lf 8486367059599694495788) (lf 2214846493) (lf 2214846493)) (node (lf 13356277955) (lf 855775197792813094) (lf 13356277955) (lf 13356277955)) (node (lf 15570862244) (lf 828755800930730020) (lf 15570862244) (lf 15570862244)) (lf 3440993))) (node (node (node (lf 106507) (lf 1105992) (lf 106507) (lf 106507)) (node (lf 11068532859376786292772) (lf 918834384642572342) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6376005711) (lf 6125012663782550487052) (lf 6376005711) (lf 6376005711)) (lf 2023543)) (node (node (lf 7674638256168252833928) (lf 94568469331996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 65424633159703) (lf 1035940072937799756) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967054535) (lf 7231844334202947633172) (lf 14967054535) (lf 14967054535)) (lf 3244301)) (node (node (lf 15944730714125) (lf 981884780365135912) (lf 15944730714125) (lf 15944730714125)) (node (lf 96111964126363120197550110) (lf 1044916486538067988) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 828753601236353050) (lf 1826911) (lf 1826911)) (lf 3375425)) (node (node (lf 1008894837821505680) (lf 123157516910646) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14295801989) (lf 891809492369981488) (lf 14295801989) (lf 14295801989)) (node (lf 135805726941351) (lf 972878685722574886) (lf 135805726941351) (lf 135805726941351)) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 12885934144) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874309) (lf 1071961174046523454) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040681643) (lf 882806693846089776) (lf 16040681643) (lf 16040681643))) (node (node (lf 112711552835717) (lf 1106046) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 8486367067296275890234) (lf 4228259887) (lf 4228259887)) (node (lf 5436448841) (lf 828752500785184780) (lf 5436448841) (lf 5436448841)) (lf 136905775456473)) (node (node (lf 117108525670547) (lf 837755301054070812) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 765696606900404250) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 7674638249566820237332) (lf 66526963769429) (lf 66526963769429)) (lf 3375389)) (node (node (lf 6936696433977169445004) (lf 1008926169741606952) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1441187619047604256) (lf 891797397742075930) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457315872) (lf 6493992592248802672672) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3260747))) (node (node (node (lf 2483200005) (lf 819740897712504843) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 126458065109076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698537163) (lf 1044949471886901328) (lf 14698537163) (lf 14698537163)) (node (lf 7449944145) (lf 909831590682116158) (lf 7449944145) (lf 7449944145))) (node (node (lf 1695889) (lf 918839882200645643) (lf 1695889) (lf 1695889)) (node (lf 8781505959783715651750) (lf 8265060184905422045248) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698586323) (lf 882806691430170636) (lf 14698586323) (lf 14698586323)) (lf 2105565)) (node (node (lf 5972959253) (lf 1008892086894460956) (lf 5972959253) (lf 5972959253)) (node (lf 11585104749883086422042) (lf 675616919046504460) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12765696389844703002698) (lf 8781587009179482718228) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3309863)) (node (node (lf 10805829787) (lf 11543756844) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595545776) (lf 999887087334047776) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123709622460577) (lf 909828290536620064) (lf 123709622460577) (lf 123709622460577)) (lf 3359067))) (node (node (node (lf 581639) (lf 123151745089547) (lf 581639) (lf 581639)) (node (lf 12550774955) (lf 8264979114614571089974) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 7231790286609372577804) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 7969930297422576746566) (lf 974931) (lf 974931))) (node (node (lf 5436088337) (lf 1008926169741606923) (lf 5436088337) (lf 5436088337)) (node (lf 105564995960976) (lf 112158642372680) (lf 105564995960976) (lf 105564995960976)) (node (lf 121510599237829) (lf 8781695091172493295628) (lf 121510599237829) (lf 121510599237829)) (lf 3252619)) (node (node (lf 120409073885339) (lf 589864) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559197) (lf 720657313366802452) (lf 12953559197) (lf 12953559197)) (node (lf 999919527894007962) (lf 936849887629803542) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359031)) (node (node (lf 6509830173) (lf 954857684640268332) (lf 6509830173) (lf 6509830173)) (node (lf 14161600707) (lf 972868788104658982) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616135) (lf 936849888569327652) (lf 61029942616135) (lf 61029942616135)) (lf 3539297))) (node (node (node (lf 1155211) (lf 14228185172) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 8043699250522946633782) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 7231817308207136849932) (lf 6375989319) (lf 6375989319)) (lf 8523800679)) (node (node (lf 1812127763) (lf 100066027552796) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091763) (lf 1117009264277127252) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564253847) (lf 8560009907512451268628) (lf 14564253847) (lf 14564253847)) (lf 3211535)) (node (node (lf 1279038238836817932) (lf 864793387331960872) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691405471) (lf 738672811387944982) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825364451407) (lf 7674638252865355120666) (lf 69825364451407) (lf 69825364451407)) (lf 3506497)) (node (node (lf 1335331) (lf 105565599039546) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 1071953477465129008) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108016365787996326) (lf 7674737338654227218470) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 15033172040) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101532535098593321030) (lf 972885280779075652) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1654954) (lf 972878686393663536) (lf 1654954) (lf 1654954))) (node (node (lf 7527046280383705464964) (lf 100064618414134) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 102263037689914) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 7305658327697637818380) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 141303956185273)) (node (node (lf 116558702747794) (lf 8486367050803601473564) (lf 116558702747794) (lf 116558702747794)) (node (lf 136902151184567) (lf 855771897982861344) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901717) (lf 936849887495585812) (lf 8120901717) (lf 8120901717)) (lf 3490077)) (node (node (lf 8117414155484147122316) (lf 123153758814248) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691389089) (lf 999883788799164442) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025212113) (lf 828753601639006240) (lf 123710025212113) (lf 123710025212113)) (lf 3457357))) (node (node (node (lf 10000343173) (lf 981870486713761803) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128485) (lf 126458467762266) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921925) (lf 1071975467697684568) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315726385) (lf 909834889216999492) (lf 7315726385) (lf 7315726385))) (node (node (lf 1302663) (lf 112155286896651) (lf 1302663) (lf 1302663)) (node (lf 35737416605737) (lf 9150539929242110165056) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728707) (lf 1071957875780075532) (lf 1728707) (lf 1728707)) (lf 69826975096895)) (node (node (lf 1269787) (lf 864785690750451752) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 747674513084563468) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610379350219) (lf 7674566193072293806102) (lf 122610379350219) (lf 122610379350219)) (lf 3457321)) (node (node (lf 10671579287) (lf 7822239236948668891180) (lf 10671579287) (lf 10671579287)) (node (lf 9445602263833815416992) (lf 792723703497883684) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8302034753247350751392) (lf 7674701306558673305632) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3490139))) (node (node (node (lf 1630343) (lf 11543085067) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 864791188845625398) (lf 12550758563) (lf 12550758563)) (node (lf 990906280989769924) (lf 7969660049559096819724) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 679987) (lf 8781623070961850581072) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 1117015861950873696) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 1117015860944044104) (lf 12550856883) (lf 12550856883)) (node (lf 990910679573217476) (lf 7010456383720266088468) (lf 990910679573217476) (lf 990910679573217476)) (lf 3350935)) (node (node (lf 6862900449933387776138) (lf 15033172008) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244535) (lf 101165002981396) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853149) (lf 6493974574551758274586) (lf 14832853149) (lf 14832853149)) (lf 3391803)) (node (node (lf 6510092321) (lf 954857687458938924) (lf 6510092321) (lf 6510092321)) (node (lf 46734412161093) (lf 101166479376426) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798886) (lf 828755801064947750) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375473))) (node (node (node (lf 1155085) (lf 14630871130) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 8486457137089800208438) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448519) (lf 7969687071156861091852) (lf 14027448519) (lf 14027448519)) (lf 2040055)) (node (node (lf 14161191059) (lf 112160655638556) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 81372988219412) (lf 105015777091735) (lf 105015777091735)) (node (lf 14161600663) (lf 7674584206371291693076) (lf 14161600663) (lf 14161600663)) (lf 3326223)) (node (node (lf 103914654638235) (lf 954868679756480552) (lf 103914654638235) (lf 103914654638235)) (node (lf 105015911309471) (lf 101165137199126) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321435) (lf 972878684917268506) (lf 15101321435) (lf 15101321435)) (lf 3342661)) (node (node (lf 3422904355) (lf 119859250413626) (lf 3422904355) (lf 3422904355)) (node (lf 12027736546106338197510) (lf 111063023550538) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 8560262118987189125158) (lf 1908841) (lf 1908841)) (lf 3539321))))) (node (node (node (node (node (lf 286731) (lf 3416479) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 12885491776) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 130854232850542) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273269289) (lf 909828291207708714) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 81000834017453136398098442) (lf 15436144742) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 792728653582860428) (lf 1035927978309894198) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 828750301761896460) (lf 16040714443) (lf 16040714443)) (lf 2039929)) (node (node (lf 14161240211) (lf 136349911810076) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 12349145211) (lf 105015642841255) (lf 105015642841255)) (node (lf 999917878626533526) (lf 7305658332095684329492) (lf 999917878626533526) (lf 999917878626533526)) (lf 3473689)) (node (node (lf 103914386186381) (lf 105561572507688) (lf 103914386186381) (lf 103914386186381)) (node (lf 864796144030826654) (lf 936831194992607254) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967070927) (lf 7674755346455666966554) (lf 14967070927) (lf 14967070927)) (lf 3342663))) (node (node (node (lf 1335443) (lf 123154362793995) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 119860458373196) (lf 100617059360931) (lf 100617059360931)) (node (lf 12175256455500754599946) (lf 999907978054975558) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1957999) (lf 7674728336952530599984) (lf 1957999) (lf 1957999))) (node (node (lf 385035) (lf 102263641669690) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 1008908579568877626) (lf 16040468655) (lf 16040468655)) (node (lf 114912791199888) (lf 7305676342096147333132) (lf 114912791199888) (lf 114912791199888)) (lf 1153058410315055288)) (node (node (lf 10256632915856606773254) (lf 85770363273244) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 1044931878425788464) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272277) (lf 7969876226739257507860) (lf 15101272277) (lf 15101272277)) (lf 3178789)) (node (node (lf 4228128799) (lf 11543314476) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171361) (lf 101165808287776) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345490641) (lf 7010555469509138186272) (lf 141302345490641) (lf 141302345490641)) (lf 3260753))) (node (node (node (lf 13221601413) (lf 1105960) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 15033417824) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124497688531386436) (lf 5903624713299868942348) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1657385143260282928) (lf 936859785516154954) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1695919) (lf 981896874993221643) (lf 1695919) (lf 1695919)) (node (lf 91880723694654925561987088) (lf 9150593972437638709312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544308436063486623812) (lf 8781541968785162420236) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 14093884496544365527102)) (node (node (lf 85232590831888008332066826) (lf 1008900880973791272) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855787295844221082) (lf 891789701160681484) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066907) (lf 6494019608349008805910) (lf 122610245066907) (lf 122610245066907)) (lf 3309867)) (node (node (lf 14966841503) (lf 864785691287486508) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 1044925282631090212) (lf 5033746499) (lf 5033746499)) (node (lf 15637979301) (lf 8191291205416773091360) (lf 15637979301) (lf 15637979301)) (lf 3342687))) (node (node (node (lf 9664798854) (lf 12214255627) (lf 9664798854) (lf 9664798854)) (node (lf 24741897609229) (lf 8486367065097252634678) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 6272568601973985820684) (lf 1695823) (lf 1695823)) (lf 16510501042)) (node (node (lf 11879587985) (lf 864776894657396764) (lf 11879587985) (lf 11879587985)) (node (lf 837769598262853778) (lf 8486511192379956658252) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14967054547) (lf 6493974571253223391252) (lf 14967054547) (lf 14967054547)) (lf 3383707)) (node (node (lf 1286173) (lf 864791188308672552) (lf 1286173) (lf 1286173)) (node (lf 69823350956063) (lf 936830095480979476) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832803997) (lf 7674566195271317061658) (lf 14832803997) (lf 14832803997)) (lf 3244351)) (node (node (lf 123705863938193) (lf 112162400469046) (lf 123705863938193) (lf 123705863938193)) (node (lf 14295867589) (lf 101166882029616) (lf 14295867589) (lf 14295867589)) (node (lf 135805324288199) (lf 891813892429758502) (lf 135805324288199) (lf 135805324288199)) (lf 3506545)))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 972881982244192318) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 7969930282029413957674) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112711552868493) (lf 16643981323) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 7822284280641524072506) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 7453205258689818394636) (lf 1712209) (lf 1712209)) (lf 1693419988130267224)) (node (node (lf 46731190509587) (lf 7822257242551085383708) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802505322647) (lf 936825696159399948) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568218308758) (lf 6494019607249497178132) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3195163)) (node (node (lf 103914654638221) (lf 1008918473160097832) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028272) (lf 720660611901685786) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332689952801) (lf 8781587012478017601562) (lf 53332689952801) (lf 53332689952801)) (lf 3162443))) (node (node (node (lf 1409392645) (lf 10470088732) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 13691240524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980291) (lf 1044946173352017994) (lf 13758980291) (lf 13758980291)) (node (lf 131407076245678) (lf 8560226095687728234544) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187975) (lf 981886979388424203) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 1008911876090298432) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 828759097855049740) (lf 1728595) (lf 1728595)) (lf 1007675)) (node (node (lf 2214780949) (lf 954848891365916700) (lf 2214780949) (lf 2214780949)) (node (lf 11585104751532957909034) (lf 118759604838488) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136354476007636) (lf 7969930269934786052116) (lf 136354476007636) (lf 136354476007636)) (lf 3211559)) (node (node (lf 6375596059) (lf 123156845821996) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695649) (lf 909815094786474016) (lf 141300197695649) (lf 141300197695649)) (node (lf 123709890961569) (lf 7969786161343779700768) (lf 123709890961569) (lf 123709890961569)) (lf 3424597))) (node (node (node (lf 1105927) (lf 4832165899) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 837769591081353270) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301387) (lf 6493920523659648335884) (lf 121510062301387) (lf 121510062301387)) (node (lf 958547) (lf 1044953873154637912) (lf 958547) (lf 958547))) (node (node (lf 3288473613) (lf 1008922873824018516) (lf 3288473613) (lf 3288473613)) (node (lf 105564995961004) (lf 954875276826345544) (lf 105564995961004) (lf 105564995961004)) (node (lf 119311307530437) (lf 8781559983183671934988) (lf 119311307530437) (lf 119311307530437)) (lf 141303889002688)) (node (node (lf 120407194837147) (lf 12214255656) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107373) (lf 1044912088491556876) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867162) (lf 7674638250666331865110) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178801)) (node (node (lf 53328528793629) (lf 9150449846254446313516) (lf 53328528793629) (lf 53328528793629)) (node (lf 13624713411) (lf 882796795557085222) (lf 13624713411) (lf 13624713411)) (node (lf 1605796) (lf 7969759141945038684196) (lf 1605796) (lf 1605796)) (lf 3473761))) (node (node (node (lf 221195) (lf 589835) (lf 221195) (lf 221195)) (node (lf 11068532859376786292748) (lf 1008906378532159542) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449747535) (lf 6272586616372495335436) (lf 7449747535) (lf 7449747535)) (lf 8523817079)) (node (node (lf 1204243) (lf 7084324429206577840156) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 1117004866230616140) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716441) (lf 7305631310497920057364) (lf 16577716441) (lf 16577716441)) (lf 3260685)) (node (node (lf 18143888187405) (lf 1035927976698888232) (lf 18143888187405) (lf 18143888187405)) (node (lf 96114251527134608588390430) (lf 1071938084302340116) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690034767) (lf 7674611231267590848538) (lf 53332690034767) (lf 53332690034767)) (lf 3408193)) (node (node (lf 1008911880453079196) (lf 126456051843126) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 954875284410613892) (lf 936845488643768368) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143297191) (lf 999900283486847014) (lf 131407143297191) (lf 131407143297191)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 13690830920) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745221) (lf 891820487486259268) (lf 57730333745221) (lf 57730333745221)) (node (lf 1949898) (lf 891813893100847152) (lf 1949898) (lf 1949898))) (node (node (lf 112711552966797) (lf 1032203) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 9150449853951027707962) (lf 7449485359) (lf 7449485359)) (node (lf 6510223437) (lf 7969732107153134878732) (lf 6510223437) (lf 6510223437)) (lf 136905775456441)) (node (node (lf 117108525670533) (lf 7527136358968959959068) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 909811794976522266) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288981) (lf 7969786154746709934100) (lf 6510288981) (lf 6510288981)) (lf 3391773)) (node (node (lf 8117288054694580748428) (lf 1117012562409111592) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 175926222913568) (lf 909811796251590682) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457250336) (lf 7969732118148251156512) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342667))) (node (node (node (lf 4630683653) (lf 837755296490422283) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 136353669906516) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698504387) (lf 1071971069651173456) (lf 14698504387) (lf 14698504387)) (node (lf 7449944113) (lf 936853188446388286) (lf 7449944113) (lf 7449944113))) (node (node (lf 1302667) (lf 981890277923356683) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 918839885556187200) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 909828289194442764) (lf 14295916739) (lf 14295916739)) (lf 2105533)) (node (node (lf 1261056276323024916) (lf 11543085096) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 105016045559979) (lf 693631317556019212) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765696389844703002650) (lf 8191327227616722354196) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3326247)) (node (node (lf 10805829783) (lf 6863008545114027376684) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595545760) (lf 1044923083607834656) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345441441) (lf 936849888300892192) (lf 141302345441441) (lf 141302345441441)) (lf 3391835))) (node (node (node (lf 1122439) (lf 126452897726504) (lf 1122439) (lf 1122439)) (node (lf 102816082649251) (lf 8486340043499488362550) (lf 102816082649251) (lf 102816082649251)) (node (lf 121510062301381) (lf 7305577262904345001996) (lf 121510062301381) (lf 121510062301381)) (node (lf 974899) (lf 8560289158177139441734) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 1008926172627337306) (lf 5436219409) (lf 5436219409)) (node (lf 105564995944592) (lf 981901273039798344) (lf 105564995944592) (lf 105564995944592)) (node (lf 121510599237781) (lf 6051207677487115059220) (lf 121510599237781) (lf 121510599237781)) (lf 3293443)) (node (node (lf 120407194820755) (lf 13690830888) (lf 120407194820755) (lf 120407194820755)) (node (lf 12684992669) (lf 738671711876317204) (lf 12684992669) (lf 12684992669)) (node (lf 15101305051) (lf 1044936278686892054) (lf 15101305051) (lf 15101305051)) (lf 3424567)) (node (node (lf 53328528777233) (lf 7822338316140471222316) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161633475) (lf 999890385868931110) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 972878685588357156) (lf 61029942616103) (lf 61029942616103)) (lf 3424615))) (node (node (node (lf 1269899) (lf 14227767307) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 8265060179407863906358) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 7305604284502109274124) (lf 7449731143) (lf 7449731143)) (lf 8523800631)) (node (node (lf 10134659219) (lf 102265050841116) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 9150621008329054142554) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577667223) (lf 6125057704176870785044) (lf 16577667223) (lf 16577667223)) (lf 3244303)) (node (node (lf 1279039888305586188) (lf 918836583665713192) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691372719) (lf 747680010642702358) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913153249393756454942) (lf 7969786158045244817434) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522881)) (node (node (lf 2617548835) (lf 12482838586) (lf 2617548835) (lf 2617548835)) (node (lf 12027628456416746422278) (lf 104465953783870) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1071984270166769830) (lf 7969885243834116915238) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 94567060045835) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 15435874376) (lf 56628540153895) (lf 56628540153895)) (node (lf 12101532535098593321028) (lf 999906878543347780) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15973564586) (lf 999900284157935664) (lf 15973564586) (lf 15973564586))) (node (node (lf 7527046286980775231620) (lf 1008906381149601846) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 918836587021303866) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 7453232280287582666764) (lf 123709085573325) (lf 123709085573325)) (lf 141303956054201)) (node (node (lf 116558232961156) (lf 9150449837458353291292) (lf 116558232961156) (lf 116558232961156)) (node (lf 12886417590) (lf 909815093511405600) (lf 12886417590) (lf 12886417590)) (node (lf 66526963769417) (lf 972878684514615316) (lf 66526963769417) (lf 66526963769417)) (lf 3522845)) (node (node (lf 8117414157133615890572) (lf 136347898544168) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197744825) (lf 1044919785072951322) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025212065) (lf 7969741125347505913888) (lf 123710025212065) (lf 123710025212065)) (lf 3490125))) (node (node (node (lf 11074084997) (lf 1008892087498440732) (lf 11074084997) (lf 11074084997)) (node (lf 10920940892388331929636) (lf 136354072559706) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 44535388921869) (lf 1044957168468295774) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315529777) (lf 936856486981271620) (lf 7315529777) (lf 7315529777))) (node (node (lf 1433735) (lf 123151745351687) (lf 1433735) (lf 1433735)) (node (lf 3288703017) (lf 954868682575216704) (lf 3288703017) (lf 3288703017)) (node (lf 1728659) (lf 7453340366678639755276) (lf 1728659) (lf 1728659)) (lf 69826438225983)) (node (node (lf 32437673631771) (lf 94562832187432) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276699) (lf 765688911594078220) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350171) (lf 7969714098252183502870) (lf 122610379350171) (lf 122610379350171)) (lf 3522857)) (node (node (lf 12819095707) (lf 819749698637578284) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 101166076723236) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005191840) (lf 7969849211738563002400) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3539291))) (node (node (node (lf 79174032212100) (lf 918828891043889196) (lf 79174032212100) (lf 79174032212100)) (node (lf 6862972516324592599178) (lf 7527136373262611120182) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 936861435992506508) (lf 8191020978444014092300) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 111830139851395718072385586) (lf 8781695136252470034526) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940557) (lf 123153758814219) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 123153758814280) (lf 12282388643) (lf 12282388643)) (node (lf 990910679573217428) (lf 7231817312605183361044) (lf 990910679573217428) (lf 990910679573217428)) (lf 3449251)) (node (node (lf 8043492070650799079562) (lf 15435874344) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244511) (lf 855765302188163092) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305045) (lf 828750302701420570) (lf 15101305045) (lf 15101305045)) (lf 3440955)) (node (node (lf 87046201075363972919820304) (lf 8265123224305089069100) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926090784102505085681668) (lf 891806193835098154) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118569510) (lf 828759099599880230) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3408241))) (node (node (node (lf 42334217805837) (lf 15033171975) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 954863185017077814) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 8191048000041778364428) (lf 14966989007) (lf 14966989007)) (lf 16712130743)) (node (node (lf 10403111059) (lf 116558702215196) (lf 10403111059) (lf 10403111059)) (node (lf 135802505339063) (lf 81372988268564) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577716423) (lf 7969732111551181389844) (lf 16577716423) (lf 16577716423)) (lf 3211543)) (node (node (lf 121506840682651) (lf 981890277923356712) (lf 121506840682651) (lf 121506840682651)) (node (lf 7084410014100092207262) (lf 855766401699790870) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025195727) (lf 7674701303260138422298) (lf 123710025195727) (lf 123710025195727)) (lf 3211591)) (node (node (lf 6644129827) (lf 123157785346106) (lf 6644129827) (lf 6644129827)) (node (lf 13893165251) (lf 114361558433872) (lf 13893165251) (lf 13893165251)) (node (lf 8121032807) (lf 8560289140584953397286) (lf 8121032807) (lf 8121032807)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p32530 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cc602c8f308ea31164253474b8fca1d2a126c6cd1cf1065e02c81b7025906560cb86b9032906b614a80d3071a0b1a0a2c071035a0cb412681448e871d443a14f878d9a0d4c73c47c3803600a42024713837616940f6424d8e2609323b3c58b0e6312ec2a947139f0e1c4a1ddc7310fde1d9a1d9c3bb0d6e0eca3cbc76b0f2d1c363ff870c8e6b1fbc39582108daf003436b87348df30a2c2bbc0dd05a902ae05586f90fb61f0c2bb4063807e018a7dcc6f901553cce01d80571e653ede23f80c880bf007400a805e9e933d240424069808201a27dac2a705a924ee49e893b06c225327d9c7e90ef21ddc1cb4fb181ea06ac36a4faf891a143a7d6c77f0f2320043c84fab80f20a8c064430d861a0e227d3c1ad00de3e9a7d4c0b5018e0b427d3c0f505d61b527d2c0b505a91bf637e80aa9f4713642974fa18162030c1684f9f87c6173a379c6f301553e7679682228fdb201c3f6865e92cb0d844b24f9b8b6a12aa3b4c7db0ed13cd605880c305a91f1600680ab1e6a1b4a3a3c7c50e8d3e6606384aa9f2f080c14447878ed61e1a7cac39b05a93d267a480aa9f27011413d8f918406086237ac6f501551c3e19680ab0e1e05127c7c0dd0599091e03882469ee319a47b84f8d857a0e5a7c5c361071d3e2640a875d900e1d727c3c7db0e893e1630886a49e7f015c79f4f8381ce0b527c0c7a90ed61bc27bfc2a505a93df633785710eb13d4603a80dd04fe3d427bdc7f50ee11b5e3e286d69ef30a941164f778d163dd635987f3100e201239ec7e50e791a3633484b10a3a1a32371c6e30f653dce2fe820f0b953dc6337868a9edf20543dbc8070f6d3db630885ca9e030b0c1c7475b9e021d6a3fac7f70fe91bee37d80aa8f5b201c3d64f3f81c63cfa7b5c52709bd3c1e1c78f070eb53da60df83889ecf0b6c1b583309023204c4088f109ecb12040644f63891a162a797c05903863cba7b0c24901563cd43a147418ffe1d027afc03f00c93d763f787309eb70ba436ac0510da93d66409875a9eaf03a42da81f09eab00f475646eb90021baa362c6e70d893d4e33486e71e213d4602280989e8b01c402981fb1e8a09243978f4f90021d0a7a6c0531e893d2e0d1816b0156020c7a4c6f30ffe1ba236ec78701561b7437e46f78dee02aa3c0c7ef0f013d1e2c585049e8b07ec1114f43878e0ff27a0c03f1d4d1d4640087509e7f00f402f4f3d80f63cee23d80c88e031fbc38046d581561bdc36a8701024d3ce63ed87129e6f0abc18b472d8ffe1cb2387c70f1e6b200437a47958e261f6c3ca416180ee0582799c0d900bd3cc607b812c8e071c0c3ed87328db31b6439a4f2f85fa04b2796c73501561b6437d416580ee03fc0b2474f858e02ac3a787ff0de53cae05880b307113ca626c811e8fc71914370c6e10fc53c9e33786c31e4b39cc3444f23802e3c8601582189e3f01040304f1d8d861b9e40886e71007200c3594e7580ee05921c1c66f1ce90e061c180c307013b7606283848eb3147c24c86091db91b9637287589e3714a43534f198412199a773c3550ad23b9a346c4c90f661a34371c6e30ff53c5e04684649e2b0f6c2324f13828605c2788c66f1ded3c3e2b684990b253bae775875a9df31acc2cb8ef910093c3633f86cb063a1a9a785c7d10dc61dd41c84f099d7a00b2783c6e70ed93c1633b86c49e0707741c84f018dce1db41c84eff87220bc43b6875590261d5277ec5931df71eb477cc8070f953bde35586c49deb10041ec4ef38cd21a32778c7190f5f1fdc3d747098dc61c22777c7bd0fa61d8a3d5c7ab0f6b204c3da4eed8f6a3bae40987f09dd307a42e246df8dbe1d5c1784ee783ca02340cd4ee586aa1aea771c2ab04bd3b862ad843108b93b7e35586c10c86204440987dc9dbb1a2476dc593095b1fd43fb87cc8947128c05a84ac9db3004c01483ee9daf0814101834a84f3080c13c825e80cb015c0324ed581f6046274fc3d31d3d3b4e07b81189da33b44618840f18493b467628c350822308a767c34f06953b3605880b50b153b2e33e86a89d930d4c35d4ec7816a03140f64ec5883210346144ec380ba1a042024ec18fb61c0a2f3c4050bce199a75fc0bb018200b275ec2050ccd141e340850700ba120c2024ebb8cfa1a8a75cc6a10a5d3ade07081b703d53ad624680c89d6715842304eb18cf61aa2757c1b703d93ab60708ea68f831ffc3e041f38ac211920f7c1f3016207ba755c5a91d5311fc255406380ae038c0314ea780ae018a752c0e705a53a8e07383ab05a93a86153862e9d3f01ec24184388a1b143433085069d3b16e42d886ba8b3b169c2ce86ba8b3f06ec0f581ed0d9a167c35d4e9b8a12141c3408e989d1f01ec1e78e8e9d3311f474bc05d079a101274ac47d09553a4e0dd85a908fe162a748c05708fa1012030c05701ca0182747c44d08f610e2746c6b3071e2014403876e9d1715a4744c3570d753a1e1aa8e858ad21aea741c5351d031acc3da8813100539fe103825e9cfb09b473dc6b30e961f944054e798ac21aea73bc6690cde1aac2fc85fb0bfa189c73ac68b0d8639ce3f88e7190262042737c10702bd39b6334860f0a3e1a3a735c6690ce61a3225cc4b7097200b2734c6230582192a733c6af05b60d741974e65840e0aa411a4e638c42111a730c2c10c4609b2344c6690d112ba624a849915d1) (ReplayFast.packedGroup 6 0xb1c3a18246a1970a440fc82630491017e06380b500be08ba855c483215543261a08ee2a18f195434442d78a4e0fba167c2d701660b3a862c37105ba0d12861c569012e067a860ce710d8142fe24b8edea17b10dc2aa50bb8fa2206a85cc7af102d42de36586baa16b157c26e468d8cde1a32091c0f902b904760918013023942ce38b87caa1630aac1c350af896a1372856c2ad04f142ae1e98404a153114425150a78fd61b8432550a581be0272851c04708aa42861e783eea13f1ecc404509d8ae2165284dc559096a137a7b5c4b31ed5426625d9086a12f12d4271509586c20cca849c6210db541263109048a10f156c33784310a9a421c30b509187ce138a847c6850a1d42363428314a11712cc27050898d9a16ea843c6270ada1b02842c5cb0b9201341e883eea10712cc26f508187ce173a83fc431206541f62be854ea0f7095476750798f5e1d7a83bc55b0862153283ac71d101118d631a86c0a0e715c429c507180de01cc7b484b10f721ebc264506f8cba0cd2836c66f1de541ae1558384a0d3156c35d50678fea132432a8ef2a0cb07742cc4449892e18842245063896a1532830c15520bf12ec2a7505d869e1aea82dcf7b0721078e0f381e301914166160826ea0af3d6438a505584aa1862829c7bd0a7541467ba8688a09f1ed47b4504d84aa0d12824c07300da4122825cf751de5412624b844882e701bc03681d902e5411e36686ba9ed312c429d478585560d047b446d980a61e143c086d90dee001c111504580ea036c064504380260862820c6b908b930562ad855297eb011c04d42a1982a2fa41508bf49f6f06ec0748fb6a07f05bc040436d852a0e341b64c15852e0a5460a503d8ac6067a81dc5870976153281cc1bd01fe05722e1c5471cdd16f62e186b50b7940de0718068a06b06f409650338976155c2be854ca06303e40da817902b940be068803308860212816c15d02c2041c2a6502b85a2031c25350298d3e1aea813c18f0d7540960dc81f0a04703ac16845eb8bd6199a810c4eb0ccd407e0c8818f1fa140762b386baa0373ccc0ca50198d921aea182c2f9060a0f561ea86668e1f01c414d870ea02f3d4c1f743b187620ea61d486baa02b11f42025013823e159c0cd501181d60b52807c46d0de5403602c81c30191402e3f29009804e0462803c3a50d7540160e2812c9ff30e141c383511ff1400e15382d0a003030c0f54fff85021aea7fec5650d753fee39482109ff30b741a54ff786ea03227fac1c71d693fce2c8849c9fe30f041fb4fef809a0fba7e0c1c300b23f027f6c48d1fa90c3e18783090ccd3ad61598eb49fd719f43334fe98886020a666c2e906fd330e66185d919993f9e06d81ea9fcb0a0c35d4fbd820604047de4fe38ba6184a7f0cf5910053f7e1e683ee9fbb0e7c35d400380060fda7edc7370f0e0fea7ecced704313f5e0b381209fab0acc3174319835603d418c4fd3803a08627e8c5b70d753f3e2458e969f9b0f041fc4fcb83863cc27e4c2b307093f1e02280db0506063c04c4fa785fa0c7a7cec6b31ecf1ddc1c84f5387a2199a7a5c2b3070d3d2637386c09e8b00f47534f4390123c9e3e885929e0b03a42524ec18f3e2022399c7331d82049a768c6a10c25398e342831286331c0409343118622198c18c481381ea049a407c06d1e9120360298f9c8d8b1aac362480b819a3d2a2f3c05d0bcd141e2838508828b0a6c0a24807853a3e9a402c4731e8520063558f5287071aac1c147ff8bfa3b423fbc2991e891fbe3578f668fcb012410c47db8d563c9a3ecc6ab1e0914e635685388a6b1ab429a422180a60882042c06d010909260388248828f01bc0a3414980de05221fdc05507f50fe602a83f8810301b4040442580e610921fbc05507ed0ff602a83fc844b014c112422380a6088a093c051024d108e0398422810701b4041408780da021a3ebc4971cc5133633584cc899719ac26544c98cd61322213c073084d1a2e334868a8d831aac360432f8d5e0cba29dc6ad0a7514de3568536866b1abc19a43338d5e0cca198c6af06611a3e334868e898f19ac26346c38d561b0a363c6ab0d8d092e038824a8fa71fdc3eb47578fee1d5a39dc7f70e751c163fb87048f37201c402478f900e1e6a3a4c8070e911c5e40387168e571fbc39546f38ffe1bca368c7ff0da11de63ff878e8eef1de43bb47658ef21d9239fc7790e7d1c7e3bc871e8e171de438547d18fa61f423dec7d30f791ece3e987b28f3f1f4c3cf478d8fa61e3238ec7d30e391f1e3f287d88f3b1f943ce478b8fca1e2a32fc8130cbd1dae3b587c68f531dac3d4477d8ed61df2391c7db0e451b4e40086d28ef720043bd472990021ca2359c80f0d65202640686b2900b201435947eb90161aca36dc8090d65197e3f5865e801b1b6c00646d38da60032368c6d100193de602d8f789e3719f478d4ee380f23b8a76ac0491da909e603c82789d5703a4755443980f610e204fc075013d027603a809c845b016c116423580b608d2118c05b046108be02d822e8467016c119425f80f2097a73fc0791cfd101602e8404825b0164096406780ae019a04dc0750135026603a80989cdf01dc737415f80ee057a0aec07702b9058e03b81629f8b03947a04fc380823ab2732c05b1cc93f061598f649f7f13641ec802c9f7b13dc3334fbb836e)) (q (ReplayFast.packedGroup 6 0xd441c251f7878e108a8e3c0bd0036057c8d08e74a38702fc05e8399070d2e3e5c78b55166605ac5a94b8fa3862ce40b68b8ea38705bc0b48b36914702f405781f11181209602b806d00e620945a1845517f91a6645191c30d3247dc43686a100ae02f4057801b001e07c446091c7080e3ca45fc489f8932227a8fbc6992386228c29491f6a3f3017402b8bfb081e30128e2c05d00ae47128fbc0bd015e07c402e80570036003c08f886d109a214c09791c596da103c5b1485380ba016402b8b8d081e2e0a426c05d00ae2edc2078bac8d331b2c8e180c1017a02bc02e805b00b2006c00786990d421a5442683170cca214c08f850f0b16471446051f580ae2fe28f9c05d00ae47c65b1840716c1230602b88c0a38b07b460891ca90a714a48e1484d8d32228c8f891c5109a214a8f8d1c30d321a8402d805717951a6634c88db8cfe0c748ae46998d96470c451886d23e2211c34c91c100ae47cc207805b11b62f628f9c05d00ae30a43068846a3e319f435251ef881e30fa426c499109947b61618396a38b18448e288db8932236a8f5c05d00b6015c8f4c40d17a1471630891c4a3cf08dc5f84f279e4e1f9a8f0c0c1017a017402c91e0a3cb2dec0988b5aa3c7017402c84b30a15236e44f821f11b5478628584bb0b15228e45191c3a1ba030405e805d00b2162c33e84bb0a15397e36591189cb330040998b7c918323045ae805900ae395e0978b7c9183015c5d348a39182228a399c733044938065d88b87025e2d9a6ffc01b001e047a460c4ef237e470c35088c1108d228e29488a2982302f405781f106aa07b2451c8a3237e392a451c67d00ba016c35085f91146006c007811f17af016402b8b8b1bfe2ed2451cbd7017a02bc02e805703e20e7418e8c27187e30442ec88a29bff04bc5b54c1180b2015c5c582eb18212f5e02d805717ad37e672b8dff1bf217547004e579cbe395c2eb8e589cbf17642ed8e5ea3bf19d48ef50c1a1821f228edd1db1ded477e2c987c91ce2477631486c0a3b73c9c40d51d986c61f648ebc38f23ab1ddc40e51d3846e2fca861c3572185230602e805b00ae47046118c3517a6176430688c0a3a31aec2b3856907dd473e05f80af05a947361a683b8a397157435d51c985ba0c6a8e3c05d00ae2fea8e2c89d043e23028e1c05717fd470602e805b0bf146fe06080af09550db60d3836ca37b041407d8198a37715740cf51b9878210241fb51b783ee0a7c11151b5823e04648d9c56709b946c60208064a35f005c00f8025005612e42704ebf9d7e10128d6c48b080946ae06280b503e146a631585f2861b0abc18651a788aa46961e784388a8f151c73a51a39e3208b28d0c3511d09204e0d58812a33f12f4333519d815e02b41e7804b0059466e0d88126a333156c214903aa32f0fb48cac0490b9d464e1ab819b207a464607c8e74a31f078c8c150c5869a431243ac82f022221d28c6c34d0d75462e25991898d0a199a8c3c6cd1d91461601e8064a307158c2e0518189761534855850ea2ff19bc344517d83360664021809ca2f71874856d0ad0c2d45e62188462a143172c2e4804d214145de1278618a2eb189403f91738fd61e7422551718d0a14128b7c6b5085611828b6c115207945ae01684b909be04540f551698ae214d2760cec10fad459e1ab8097051145961b18390a2c7011c04f5161876a0adc322515f8cf6457636586a49a9335246ef82eb1c25456e334851f209545661348ca4a2af1254321515580f601dc2ae8550a2a70a643795151878e1f12890c0bb015a01ec03a9120a29f43642ca514d8a5644628a5c5fd0b95452673886c2a28f15a423051458c5e187a8a1c6230f35450631386c2a27f33a466d816b18a144f603a8079051144c61aa807500ee44c27b5c55f1ed544ee334836b070544e633991378cd23dd489951358a4e1712899c60b0d1544c62b181e90335419e40486db0f66419a43cc4b1099120ce419811110f1404e03a8021002201dc8098194a25f12d42a9512d8022008c10c512b85aa0a1a894c7eb0dc2190a3f1c7e30fd5449e14480b9015a0b5266ec6af0f3532266448cdca24b110426551118ce644926b0cd2302da3302644d11119d605b464446df8dbe205a66eccdd1ac144961788ef30dcb1b943fe512380f601e430e51218956118288fc5710a6d447603d80770e613bfe33982db06ba3bfa88dc6e30991446633e86a6a22f1b843f55115a13e131a889ccbb02d636e266eccdd02de31ca888c16902d6314a887c16d192544361548207045d442e023809ca213082c33351078f6e1f2c2ca46fb80e20a4437d5105840208ba881d0a506ae026a880c471078e0ff47d68426a1ff0f4425983eea1fb03ac25446d180a607dc36850fb819e034c59c50f9837e0d040ae50f78cea1b0a87ac0e703760322879c2a305a143c670782a31c5543be101825e902320443f850ed896214da86ec05921b943ae86b80c900ee0d2a874c43f087a315286fd0df064d439e1608e8ca1cb1914871c6e10ff1437e33e81b903e214ac36490dea1c31b2433e852b21bf0c7c35350dd80ba143286dc049023d1bbe79c86ef010543663e88808a1af01e415580c8a1ab0abc11650d3820a39d2868c76f0721433e026802c87771a0c333436f853607ec175822507760dba866c2cb06a6023c14447438522) (ReplayFast.packedGroup 6 0x15c027801b00da033401986fd053a0a642538bf717ba10ec041816702d643e45c8457b80ae01745fd8475018202fc3c383fd0ba6176c3178c06828b0bb442d800b00ba015c6ff857b182e2d8c0a284cf18513d362d986ba9acb208c6b2414580ae017420a8c230b66051435d457b90b60bb46ff857a9e531a042fc4dff8036003c2d6855f0ac6046c4024c3780b2015c5c08b6f880e2e1a405c40f243d15ee176885b0af61aec2d9880b100b015c8f98b668af7201402b840b16c205160a2857b1bfd201602b85cf100a1ae4007801d0d4208648c38328900b202c5b6476b90b6016c02b880b16b115ee296921289a33f8c7e8408584d20212267c56d1da2017402c86810a1e13446ff449b8a5e134428786811da10bb642d82ed0936015c00f800f07de136406080af238a2d9c16b84a48937003c00f82ed10b630dc35083ef099e002c2b6805d00b2143c342832485db216c00d800f1e520bb21e5c05900ae06a40d98b7285db002c1e5849b05da10ec23a805b00ae013c5b38b5916da11342ec8b65100a0f1c3bf879108490bb600583cb10b630dc24d876b0b1a11d402b8b670af611642da8b3316aa033417685c716ad1dae24d876a90af473c406c3ad200d1dae02b88568937002c1e58475186e216c02b840f16da0f9c24d858d1d71126e02b857b0b8e2d5c24d82ec8af701b40398b3308aa2d92176c05700b62d640fb82ed00b22d440d9804f0dee1bf47ae876b0af62dbc4068225046e0bac5ad8f4d16bd2dbe06080bf00ae174c314862f16dd3e560fb82209e9b0e6c8e746e38dc61a3a413c62906c643da1e5c85b104e0f2a796c5b5237d30de42d8057186e13645ae4c3780ae37fc5ae4b098cca2bf6331850e91032fec2048bf890b7002c2b690dc9057104420b8c1690531b3435d83a70b7d208e00d800f186d139e14c8f4c828b006c0078118801722040a2800b00ba016402b90dd15fa1ffc4148c2509ce308c5c18c290826305c2e38bc103ee472436686c90b56473c5d68bed01aa08dc4158491104520ae02b805d239e2fb4584885b10b218e41c1482980ba015c3ff90dd23fe30c461d840708d630747ca85c7178a440402d805717aa07dc02c8b89017e02f402786cd0d9216ac8e78bb317e2069406a8293046e208c607838705d208847ae86f7105220ac31c87da90470a4c0d2804f05d60e3411088231e5947fe02b90dd00b210342048b87183647242d58133176147ae4088f70a3933e54880c5c50d763f8e00d800f031604627cac01f001e136c6fbc56107dd2bf606080af15fa129a6fac34f02b92eee614840918412bf60a2800b1102437457e8bba87eb0a4c0fb826907e93596057800f1ac90fd6407808507ea1bb47ae8222986f0d5c08c4bbb8b9e006c007801d0fca16741ab812116a712cc85a4aff817e015c00e826104be2bfc59d8263167d2bf600581451102437400d800f0b3a2bf41a883e702412bf60058145110243742268afd0b392bfe132826917752bf61f380bf0036003c00e812106ae238612f861c911b055416e83469103002c4058144904f13646ff480b8a4e37fa32fc35710c1169e34291c8828b051444044e780ba016c6fb91eb1be9002e00583cb80ba015c5b1400b80ae2d745b5800b0d3219f429586c916d21a8c206840905da2d9c1e58b608017015c5b5814500ae2d74005840d082210245b38b6d16c20bb41e5852511b90f2e02b804f003e003c2be8f6b111a169c74785c707de2d545b28b57087611648e3807308e22ccc4058b528017015c02d8b5900b22d445ae801f001e2da427384ef001615f4446859b0b42168c5aa8b67034a03548f9846b05ae0bb48e386bb16a601bc07a88070daa2d7c17491c28017015c5ae88dd237e2d9c8e2846b081e0f2c32f8fe3104e002a32fc0bd015e015c06a80d716aa2d6c1d581f08797016402b8b51017a02bc0d881a516be47fc5aa400b80ae2d741768aff00b62d6402c8b5115fa013c00582d90ccd0bb602b805b16b202fc057829d05262d7c7ca8b5a80171bdc3c083fd00160f2c1e486d505da1a2432f87f0911b16942d48b69081a2d9a0a2c0570b1a12640a28857a37e2d9a0a2c58d09320304057805d00ae05142558c22828b1a64446921109321a6490d814510ae48742ed920a90af189c02e805b0bfa17542fb88e10c1e215a0a2c699018202f4057805b00b2015c00d800f095630cc5e98b87178630c461b90db1f46134408c8c1b09de059c2058c35064a184c2e986670b160bd42988c0d220230b42a4861517322f8407a81fb0289487e2058c1aa43b0304057805b00ae12ac5e9520b8c4e1a6424c80c1015e017402d8057241612ac6198c310c2613bc2fd520b8c4e1a6424c805d00b617dc905521b818202bc02b849909562ffa908c0c1015e12ac908480b8062202a8e9d1d317b148663c687faa423126434c80c1017e016c02b8bd3243230c428f921111c2176c3178c36a433083c34c8fa30b9d485e2a4858aa42b01bc405521386aa0ca2446c51f1119484628f851311a21a048f1520ba4162382907c5652105483605e80af03e1482e76d868e9acb064c04c4c8da41635940b68c8ca41705bc0b48c769fff116c7ff52098966159484852078d024702902c66f0d81480e2188616a403025c23246dd8dba0ff28ffc39d03e147f61b08f10a3f7))) (q (q (ReplayFast.packedGroup 6 0x1b444268b390d42208442b852f174a035c904805700b62e8c14980af001e02742e38261174200d40fb823704221c9c395872d0ea6088416382e907160c8a368c0bd015e007c00781ed1822217c74283ef07eb135435d400d87e6124420784cf006e002c02b8d65001a16dc36883f5169d1b462e386a108d602f4057805b00ae1aec3cb83a703d62d1c1ab835102fa2cf45a0832315fe2cdc06b829305d2207c7d843f59fa207a45a3400d803e003c16b80571672115402d800d17450fce267800b092200dc1fa83e71696133c0058491006e0fd426a802f01e214a41f986bb0da2217e1d7920c8da301f402b884d0b8e215c5d0828d174a09a4430849310bd0fce036805b00ae30445d1884d0b8e1e5c5d08ba503ee0a4c11b826904221c9c39686d107e6088a5a5c00b092200dc26783f511a3042c7b54797901a0ca21fac0d1005e01f424780f100b6015c027801f001e0fbc21d879708a623445a586a10b8e2d345d18ba1172a168c42b8bb5174a06cc11b83f4972b114c08585c10afa471c0ca8874969b10ec05e80af00ae16dc2d28e79074e07ac0b3817d01060c8c37682e90e02204c09381b317392d2e00f807d0f2e003c1f7845311a210ec068806d081e11ac05f80bd015e016c02b804f003a21345ec85b70b4a39e48f783a7036607ac0b3835706a2020c12f86e922a62f92468c52f0d421a7c4268c110d751e5e00f800f07de123c05e80af0f2e3acc2b4852f03da1a844264797803e003c23083ee801b10ec23580f100ae013c5d7884d00e60f1c2e38ba1006a07dc00687970849233e86c85988e8f15240af46fb80de01b403880bf017a015c00d801d0df62cdc59f833b04be0d5c0ae46fb80de01cc0578057001e061c8818451172d091e12387470df51bf602d80570dfa2f3a460c0c1017e02bc7e948a3818202fc0579011095616b4406489f82de05a463e4825818202f402e8059003e003c286882507de426c2c544cf801604c4267482580ba0164286920f0ada1a6446785130a322372387c3970b3216c63e88774899f015c248800b017a02bc0978bb3099e30742038c310b6237d40f845b1821646fc2d884e51729133e02b800b025e2ecc01b80bd015e007c00784cf03da07c460883af23a1133e005803700ae04bc5d98d65099e0ebc1d386ba899f35942488057001604bc5d98df7186202f405781eb099e234435d44cf82ce11ac02d805717aa03c405f80bd009e00740c7817d06ae0d445a68b9b04be01b406881ab17c60a643878fb1199a303a01bc00b00ae00dc26781311801133e02c805716f900de02b805916fa00dc02b800b0216230424891f5080e3cb45ff4037806e015c005810b1182124405e80af1e5a2ffc23584cf114607ac6b285b70b4a300c0d9889f0876209435d816700b6015c5e580bf009e00740c7835706a22d0c12f80d101062d2c5ee489f803e003c16b44cf80ae002c08588c11e5a2ffc00f800f099e3f8c1f784d5113d133e1c580570016042c4608f2d17fe3f1c5df849108d6016c5e58d650b6e16940f48c031fa206cc5a183b1231a2f9c11b84ce9fc7002c08588c1017a02bc0f68569113d3f1e2e391f8913f016c02b800b1796042c46080591822227c35d403780b6015c0058bcb0216230405e80af00b200bc01b803516862fe45df88211f8e1d4435d8bff0b6e07c444fc3a306222fdc175889e8ea3030405787509043007c007845b10413f4e1689011095616b48c34fd1817a02bc00781eb03da02642d791869e9b09a40404dff85820e5a6fbd1bf1beb16a486e4b9583d221d25a3c0bd015e483480f81ea904313541f74807893220fa0c3c0bd015e006c00781871bea02623b5c5ad1e991c4e0078fd28923015c02e80591706002c5fd8491025e2eb22d3c16f019a020a248c05d00ae37dc6128059170603c43898491237e308a248d20d00ae017402c8b83073a302c0d8805b17a20eac5f6829305d6169c06b84910daa201c0368b9502f62d1a389c05d00ae37dc61285b500b22e0c2d28c2703661dac07885a703d20ca22d3c05b00ba015c5e88059170602f4057801b0e2607ac0f68c2707560e742da81b317da302c611829301ae0bac23688070daa2e5441085a702b937de02b805d00b204c45c148d18b564372467c8cf0a3e23426b2c01f001e157c6fb476b80ae017461185a5184e11b42db85af00b62f4405f80bd015e013c00f800f003a1a84296876b07de1aec21d83a703d6059c0c7835106ae2d1c12f806d005e03440418bdf1697454c3744145801e00747f282188017030405781450956002a5a2c52f0aca0bb625984e280170bb402e80570016216e5fd8bf9080e2ffa005c2ed00161daa405c05d00ae20165d58bb1080e2eb23b5c05d00ae126c60b8c23082a30a224dc80b1842101c61a400b801615b402c82ed100a216c0a2805d0d42126a37ec40717a515ee5a58407168913465f5840717dd133e036804f0526033c57f874e828b0bb442d800b00ba015c0a2857b1bfe133c5d684d116c5133e6ff8057099e2d842688baa899f015c37e85b516aa102c2678bb68dfb101c6ff8057100a13445d8457b828a0bb442d805d00ae2fec5fc8ba7080e16d45ff41458ed60bb442d800b00ba015c0d4814516ba2fec5fc8475080e0f045ff85ad0af61bf45a18d651e991bf637880c1015e) (ReplayFast.packedGroup 6 0x46fe81885bea327002c46248c38016230a8c1c3631ac945e61559153837e0e128a6c029002e047a887c1cb0721440e25e802ca20319dc1b186c2a1f71a0428250f98d0217ea56dc51915b5437e33e8504a1bb3bbc7b450d99d023da2830c3cf0b9140fe10185caa06b17fc7e38ccd999a205a817c6090d111f6e31485ff0fb5407e0de80ff02bd401e1ed85ce9fd303a42554bd78d562f5a7f1c6111f6105de83a81769fa718442e44fd18d422e9a7e3c67523b93ec633d85f29eb70f5c014867d0a1e467c16e812c9e9b12c48b44eb9896245a43378eb89e5b00b417287ff897e199a32fc7ff0cbd1eae25887ab1ed13c96288850c8f571eac2634eed81fe143a084c129097e0422762c7b50f913ae6776868a9d6b06d41dc4e7f85960a326fbc0c303e112b62cc84ad0d1d20464088ef29beb01342324d65a0b639aa6b0c3eb1a43085c2e74ccd8fea3dc263ec6690cd628da61bc62921ed30460da80c897cb0fac2324bd78f361fcc7b84bb58d561e6c3f9917e90db002c4364baf85460b525d4c6810c252e7668e8ce90b1e34825cac675043e084a5c5ccf31a5e163c69b4b878d5619bc8254b859eea1a3a5bcc67313e52dce0de850e96e3158c8c9408181a602021b7c1b106dd16ce03a85b2810b00c40424b4d8ab645e25a5c0d11fd12d1e017903e870719a41c148a38aba228a211c4690845126e0e0849a968307043a345a7805e169a59cc56924010c360e1830c966b0d8c3ec4b03838e3d2a580c55d20c12bfe07f90348a8f07042a349898d9245322e1c1c10b8523061548e7e914705542a8489f82aa221e2a7866506952186246885f855a032242cc4970b25215e35587ea90a71aac35688d8909b198c1a248478bfe1a2a41fc7f50d1520960f4918290430804116481f85ba0c4a405c79f0fcd201e15282328f2f0804118479587aa40523bfc64b21c61a3a3bdc665062d1d461ce90de87f70f041fd41ad84c606b239ac48d038e162a396c7ad09911cae6b08d808e53227c8878d688e2703ac07385bc8dfb1a0c2f946fb8bfe182c4c446d181c60b5232fcc351d8a30ea2a3c1070a8d16ce02b80d91d6908860fb829d044116be25a854e8247070409145ad8cde3c943604423878610f421145a587120e1c1a6834a8af7178c8d644d1820e152c73a44cf81c2019a24dc485242d1246217861687eb03dc17c812c87e71a042f943cb83860e1a163c2550509084e31486c3102e1d5c3e982ef0cb61772108c1f70442084c394872e828b011c04c40c18826110c01980d108d60f048dc877f0f021dec3d283df0a2e127205ec3c108d640bc376878107ed00de0f6918703d5003607180668017002c248800d006e016402b810b171210342048b871702209486e805900ae2e242d4804f826a2dca01bc05900ae003401b8491009e02f40608b731e5a217c61b8b8710a60fd475c40c1839602f4027800d0922002c08580c1015e016402b801f001e051459a816f0422129461b8b8707de201c26a819e8423002c006805900ae051459a816f039602f4027810b018202bc0c3880709562e1a0c3c569033d051602b800d00b22c04581804f0a2200dc24891bf186e2e1c410840f10a61264350885711ba2dec34787f30c7e1e6a05ec04f001a124406080af017a0f6c2558c36817b013c608805900ae0034248800b018202bc5b98b81017a2e1c25287510876113459a8b85005e11c41e385a70dd21de421240bd80ae003402c805b16ee00dc248800b08d6214c24c80d50b8e2dd401a81f7017a2dec1498211166a061c0a28b7106ae05a441f42118932002c0b782690cbe201a05ec6b910ad02060b78f4c809f02f42d085b500b2015c006849100162dcc5c583cb0ed6020437d804f1669020623a805900ae02bc00787512206061c5c0843b08a22dc41e08b8501e605a429984230f2a051a027c05900ae003405e84910b6a16845c583cb08ea2dcc005802f019a05bc02b805900b62ddc02788c116f60a4c37a86eb1e9a02045ba82610e25063e39a86ec828b0514057805900ae013c0078187013a02645b88455031e03cc5c28b73078e068c3e24145817e016402b801d00e201b40378b79166a2dc413e833b04bd02f6006805900ae2e1c4298491186e02f42e38b74817b01640068057006e124461b8d6510ae2dec02d8b77046e211a006c00d099e002c07880370922042c02b812f017a08442da85b30b5a228c5d282c7028a173a163c0570b6a0b1a108c05709220034267800b006e04bc05e880b0b4a126c2d785b701e208441f9449b983e101c61943f388ea06cc37e80570d761e5c1d384d1168e0a4c2bd832300da033c7ad42c7967243ec1f940bd8216030405e80af042214bc25984e30ace15940f684a51015084602b86a10936123c163400d801604bc267803704220034248800b0da200dc10884cf0b8e3cb435085fd001a0f6c28880bf00b6015c20f8bd317861e2c3fc8ea30d1e2fbc11b88588e4f12c426346d18d4203c408580c1015e015c5d8875111822ce45d290fb07e614bc1f384a487e7015c02d8ba3052601b43b585a117ae06cc23a86d505d20bac8e18ba884230034267849104220b1e903805b00ae0b1c44385d917a63cb45d142c780ae30d47968bb6842304bc00540d78d8239cc779400d801604bc267800b006e042c02b83f3001a)) (q (ReplayFast.packedGroup 6 0x4d4689497192e219dc282856d0d823dbc29c4ac194260b0c4b04ab58d5a2bd4577866b1ed218847404a8195822bdc4cb8a81172a2be23dcc8a504aa187403d861906ae025c2b48d6122ce10bc14582a7042a0b5405780e7005a05440cd43cb914a095430c861d090e01ec210862706ae10e400f8029079e0f5c2e785c90bfa238c1e58563156a09fc15382d503c640f40cd813d0f72237629390da8f730adc26e87130ada2b6c46e85390f721fd45bc868a91bb2b5446e4adb999a481256acadb15e12ad612a86190c3a121c21c83d7079e172447183570796158c35d8029003e3a7c03d828901162b542db852706ae2ad2705c3571d9e0d140a68f4a956b158c9568687029a03243a0c62d0c25092e1958e1d1c162ad412587410e413fde1598ff503c6129c2de4ad595aa18b406481e3094e2bae2c285bc95ab3f541a2866325a12ad60b383491c7205ec6dc838d01a6069c0ef48e384aa0d5c16e83bb1faa0d121e5c2550c3a18642438439079e22942e483d7003e3a7c21083cb06ae022c14482b7016202cc2fe8627259e162c1a4813d109a144446e88e30c8a2ad4310864915aa12645754ab5a2fe16b42b887f11ce2188455a48e38fbe1f843db87f5218e14ea46ec8dd0c42289a46ed2c914810f2e34388a504aa186430e848700f61b3c82e88cb1d9e198c34383570d9e4174465834905663fd41e5850e91970d5c0a6818901920a9c14448a584aa186430e848700f6189c1ab90c525b24b6c33192dd23264b840aa855d110e47841a491c30ada3fd47f691c10bfa22942888ff6914b238c46588a511ba19dc85f52e1a326095430e8619090e4b641ab90c500f610e400f83730692053406482c9051206240bd91c325bf0c941d950bf8c4242fa8c9d2dd04aa187430c848725b24b6c331807b06ae025c2b48d6122ce10bc14592551d4247042e384ab08c93fde96c862706ae05542ae8887069215b47fa8fed238217f42d6919286e70dcc7fb51e1a5b20d5c0aa855d110e0d248f08ff4a5bb158c8c352db80f60d5c7678345029a05541b980c9003e10e48d083a122cd4b661ab808b05960a2296bc52514314b5628e852513a94b4e34085f4a5a3142c8028504a59f02cc0588386a59b1a0c2fa52cb86c60e3a964d0e522fd4b1e18f86a4a58b4754361449f8942127c06452c38ace137a77ac3e11de94b061f084e2a57f197429b48118cde204295ec4bd23a13e067c0849c848f0a441235149a2921f7295dc093030d4ae62949082a56f125c46750c1a18216527d9cfb30c954ad638587d4a56703840cf45dd843e1772897c56702aa44ba92fc15524bd4ac6284850b0912162a957c495088d4ab60cc819b0086047a8d1c2b123454aae2e4804d043139ce7798e730d854aa63708772a54f146c50e52a581d207c4951c0c5095125f616082bf12f9271e16189c6970f19a45c3497f85820afc4bf520783ba481c35952a1857e191294fc497253b182c94dc2bf0efd4a6600a8027023d4a5e1ee84930a263bf439352958fa21f9a949c2c3128949fe93f9291808e0672947c3db0e4d4a361ee91149e433c841f7528b85f60d12858c34b21620d1a944c2c10c89272e94389cb0586251a943c2c1057e2602942c4bb0ccd4a0e305895aa50307741cb4edb9db63bca93fc199033a036c04e524586e2491293ec01500560fba93dc4fb0ccd447e258911ea4f3188c8284be58ad2024c5f252778cee1b0a579c52315e509b615f826c842719dc10952759f763a6a556caad157549ce3388a4a857b0af41c75271a4e228845228513146d49c693885170a3e2862938ca1d0a3228ca556c51f1559006603b801924b149be4ee82bf132549b692a8344a4d703a478b52698cde19cc3388a86a4cf125c24c8a16a4cb149450e5263892e190a930cba90ccd497e1a89251068e06e40cc525d8c12182c4aa525b8c1228725c2c669170949661a3834900f2495292bc07700f20d22809c0ad016e07c4809525585c60b94016525383e2066a928c199033a036c0f8497192e20b0c534524f88c6037c255524d85820e3a925c4971e85492630886a8a48f07941dc52458d0a207a921d1d70d852ad655a910114ed202e4058642a483159c916c4b3245948fe31485ff0c8548f6880836323ad48ee75e8218a47304f429d52378a3e18245da52178d5a485a91ac79b0ede0e5a919c2e30ccd437e25990dea46307642ca522f83aa05c286fc52921bd48b629484dc95832a04560836315f148a63309228a45719a48255229845217ea828c66920a1489e16e918aa44b0944145522385ba0dec1a25221809a0124271521f86c63a3290ec2dd0cfe199a90dcedb22fd3c5e2b48f16a42f12c488a521381b60262908c5151485483616e920b8d060c5a903c7771f19480625d91708a97152c33351158cd6445244fc55d06a2227a8ffc34d05ba0dc41a351f99cf609c28fac045013547ce0ec8f9c95fb0adc142484da2e22bf428283871099427e09e905e9ecf427c2664b739ece207257ecafd16e547be16e837d06892bf60df81c315fa0d2a5b9c3450692198c5b951dd9d9e0d140df815e98ef1c5c3b74095812a0a22636c06d00de320463b8fe300de01b4444910d0bb631b28e8c6810ccd473e23d84aaa39301ec25c84dd09be0f3c08a802ca38f03141c351c583a6460a8e1c353216d) (q (ReplayFast.packedGroup 6 0x14bc8b8504b8a5e4b42534c6831c3e199a52cca5914d140661b08a4e9d7f0f3475f500d92e625ec1ae898692cb25d44b28966999b33345df4a998a3e2a627fbc3170206199a7c4c1c70a193d1e05980b107093ae617c850a9d03103c5fd4e738d0a1ffa716c61d1f22172a713c66924d2412a70fc2df1c3d3896062840489ef13dc8104e23897602fa666cccd17cd006e00d86189c3f0b84016497586c60dac4ba4e0b856208ba54bc66f1ce5035e33780d69017202c9284a69952e0dac5344da5892616626b9c3611dee3e241994ccd846e2f2a5cac685097e0b843334afb8ace12e4016811509bd2bce2b68ada95c72b8c56f8af295eb025c8a34abda2e21a143328312956314545294aad955a2ac455e8513158d2ab65568aaf8a3214545574ae395c62bd42898afa95bf146428a8ade95ef0d841974a8f85ce3d4a540c04b023d2986547836b14c129661b1836114b1238e53f8aa31cce2afa46ec12b211d232e3ab8816914f158c80c48a581f603f4333488783720e12426c8dd17cd202e0dd81988e8315a423140bf8aba1532057c4bd07b1007e0f881948037007c2e582150b92013430e83cf0036121c03d8357015e157446586bb0d9e1d0431780bf018600b40a9867d0cce03ec92847418aba19ec31691c10cce00b407d91bd020a06742a781bb20891a4616191d8815f0f3c243807b06ae10e48d3856922ce0a9c16a80af01ce00b486183cb81f2066a00fc8870bfa006c30e848700f610841258357042a171c00f8fd30c5a17842f186cf0d7615742b38569087200a41eb866705ce189c93883cb0ada1a421e5c35710160a241e5808b0e81202e13f82d50162039c73a90db03290f2e251828900fa0f2a00fc61d090e007c3174741a01a423a348c6910e822b6c5108a37145a4a5c51f474194462904517929714711a4652285ad148d007e10b821500361874243807b0c4e0d5c05f80b301860a9c15882b3003e157421b86bb005a1b3c34d84c30d2215ec254c6670202142a00fc3570512459c254861d0842092c21c858b00520f5c00f87408797229c47183cb114a202c933857112ae0b0c716401f8c3a459c74f83570512171c10b85fd0842092c00f8ea71099202e24b8621101611224cfc361186d25c624a8ad0909b21342b388a711c60f2c45292670ae230ca452c9ff12ba28cc5148a1d06c20b0c1ee8e22879728ec5138a1b12b628c41e588a491c7283c5038a0d1412282c459c571252d229e5238a23145e258c50a8a3924ce229616183dd1c4d213635d869b22e1007e3678fe50ace007c4b88a031582284c5168a4506c2125c712401f9502007c57b87f305861edc4ae895b12c63d344ac47419cea08542fe82e70cce19f43678fe50ace0c844268ac1003e0b0c4ae895b12c63ae44ac401f941e28545068eb91415006e30e848700f6092c4438215042e238c00d801f0b920f3c21c87410d0618b48e08b948e8317241e784870872232c2b188a4803f187424388870496238c00d8217042a189c2fe87410c5e178c1ab8563203201ec00f88c3114e10dc5ca48a791861a0c03d8ccd0871007e03d801f086e2e5400588c51166267c4534b958ac60d5c0f1802d172a054c689c08b0335007e341807b0872007c666c3d715de2dc60f180c901162dc25cac5630192053c2c0802d16f3130c2a74af98a3228e257bc7f90ffa1b843bb86450c420e3c517836113f12bbe2c2812b0a1d1d061ab856320321d0256ac36112a12b4631090a692e32be43568970956b18848284a818d163dc4939499f86c20e0a471c09722ce10c415382d50162079c5b8488786ae0a2c142808b1f69006e12583570ac6406430e848700f6085410b801b0b920f3c21c88871197121c03d8661098600b405f91c10c5d221e465862d0d02221a46ec23b179522764f1836b13e9221e2b1866723820b9c0f191bc8037121c03d8887086e006c33084c3005a016c02e80bf001618bc46188c5113a229c1b58e76803710dc2b1848700f6232c31685e10cce0b9c8de801b03c5232e2b18487114b01ec31780bf005a054c83e4887890e10e401483d705ce199c2f08612909b380c6ef8e131ae60cb450089510f73087c4f045b78c4244da125c35704aa1864452824b02aa157444383490566071c7fc43cb8932125c568424b8496095430c861d090e1ee421c83d7079e007c74f88a500f60f2c2b3884d1fa614bc2db484d86ae18bc7ea80b311960d222dbc3570b6e0a2415382d50162162c42645b786ae022c0c48ecf0692198c7fa85048797092c45282550c32187424387b908720f5c1e785c911c63a7c1ab86bb1c161b3c3318fd30d3618bc0618f468497095430c861d090e1ee421c83d7079e172447185fd0b9e00a400f83cb114a01ec210862706ae158c80c824b04fe0a9c16a81e3207a066c09e88dd147e1ab426e87130ada25c429c87bd10361b0433b89f0849722943dc83cb04aa187430c848708720f3c1eb85c911c60d5c2b190190d76382c33183bf003e00ac74f807b08420984144808b04961dac2db85a306422b046d28e151c2e380c70d8e1f03520154038840708d603541fb87810dee0a3c14c822d1bbd25c657a8aef159a267c33586210fc70b0c3f1424b8642158c2c685fd0c4e13747fb8349027a0534064828f0c5a2a0455a8971069206040bd824b1b4a) (ReplayFast.packedGroup 6 0x357631190e699cf339c642816d1ab94546238915082831e049a4413f827e05043e253d385ba4562615c5d91855338603c807705ba3b3a646cc8d19c14f462ab8552a28b02ec05c807b00f245129e7c4b30a4e142a9e6c34d06914f2e855901508c14f26015802905cd305601484c1182a4dec2a64429885215fc2a6415b8052095417290550c3a3b3c243815b087134861f68d20858f09541a782c7278f0a2c9e2c0dd01354f0e10a9080a58b0d84962917ea7830acc30c53bf890e3f529dec56d20ed4eee0dc908c83d307a42df53b984aa43129dbc29304454ed622c8bf4a76719cc82d53b181ba067a9d7c68306354eb62b290b68bbb19e42ee4afd86ba399c1c7824515f94eae3578e8ca7530d5c80e53a7824615329d2c2511d9d3fee7fd9082a7471ab436d53a181c207b29cfc4950c9513762b283e709b939ce739802c914710c445146e586d619cc30291d30dca3dc26e7c1c11b9d4cf625d91c0a3a7087c99e4bc7a3a62f1a9cec58f03bd00760158023003a00541a8926ca737156435d52058ae248129ccc5570ac6057a9aec56726b94c3e01d930ea72f12cc84184dd00963b4a9c8cf6b0abe149c7fdc04b09b90cbe1b582db065d152e2a5834a990f19cc8994a95952a4e44643472f9ff61cba9cac0f901fa153a9c9c56709c52a560b78c8694cf2b2c54a836b14cd3c1e733835d1e0d47568ea91649ac716ec07485be991719ac3cd4c7598ea05b40b48c8a98eb31d40b78d6299c3338462b4cef8bf218ba676cc5d19c605ac6794cdf99be05ac6764ce199de05ac6704c87990e05a4638539182da357a99cd3390c95063e0188269031e0212181c233045e0c0c78c538f81ea051a9c6c62d04b218629c5c35503354e26884825ea70f12148d25385840e179411753838a62057a9c0c8a502314dfe05880c5094d4df616d8330a6f707040ae4a8f80e201bc637474383f2098c3a14931805600a4547477d825e3142378c77d0de1249e0728066924b0d5c453491d9262077448e4923924e24942b88922a6f303942558f33094611ec23153778d921712486c90d11d2087c49842a9840e0aa4116534fa69e08cc08180c302593dfe0718f7ea6eb00f408f537381c207c28ebc4b30a1124d661b82c323ad248649a8ac903aa248249ac1dd03a624d29b8c2a71f4a3a827f9c40d1fe511be23c846f0b254dbe028805305e54db62188c14a6d70ac41195369869a153c2a98485079e0dcc92c53678a3a48aa995c6c926554d9620085f8a6c7121421c53618cca198c284535f8c5217fc89d516186b61f7c8b0535d897213729adc4370a994d6625f850a97af19a45eb5357809a2a8231ac7cb102a18d42c953559dde14da36fc6770dbe1f629a9cefb098d3cee0da807701d23cea813c1b502b906460c89026a6a306040af534f9e3208c29a6c0e10b894d2e03c82a901914d2623883c707ed2d0607f8b40a68f037c23d84510136005c21c4ef9892e3be22d7c5590b5d4d163d687889d8318847605343a3aa45fa719ce3b0bb638ca92fc55d24bd4d060aa933f86a20d1a99ec2db05dd4cee09e87ee9dcb159c7725339a1c61a2a99bc12f176d446e5e585db17f51a2688d8688a66b0b6c1ae82eea09b0d3c82653338636199428546d78bde382a110c1f70dae0882040c02f01014cae33e932a8e83025c3a048258d9a20922d9c1c70b650b1e1a782c6810b033c0424b47819a2d1a97bc55725ed2de62ae8b78a5df1aac97750af8ab242ba7b3c66b1ecd4cc616582c901914cbe0258ed902354cb60e98ef0a65714ac351532985863a32993c04b07dd4c960748f64a0b7416c3454ab58bfe2ad2778c4b1022213247788f12a64715c43ec4e7f811639fa990c619118217ea98fd2ab05a1381603b80751c094c7603a807b08c54c6e03b807b0aa542fe60e90bf18754c6609493178a16464c2844e739c3e39ca98ac2ff0ccd007e03b8075015a02dc00f53138cca4232988c66325610c6618c871080330d4403b8079016e02e47fc8018a61f036404e530d87ca172205fc55d017d4c2e1b089f68bdb17b433344cb8962132a984c56d0b7d4c1e0e38384817f02fc2a9903b03820322982c6830bf14c0e83581b9037e066a980c2150b9537de0598df6a5ff06d473a4acd833e066c07c90da95132a2456652fd805a054492c52fba546162a97cc685233d05f62be92f702fa16fa97bc57d20bd4bd64aa851f12b94bce5d38e5716b94bc63578a04a5df1ab43578aa4a5db0f9425b84e2a5d7195c77b52e9a5b62942973c6810ffd494e0dc8f4703e1456603b80790695380e35b819e857b0d8415e4dcd9c0645646e64e05815a02dc9294aa180f62a826e9c58b0936373e0e38346992f325c7028cb304ce374a64bcc9704c609a46554c97992e09946e749b786c60d844db52e586c20cc2971c32906254b861ae89f2a5b7387c9644b7982a62de2964c4bb23114ab63b38550859b031c16652ab85460a9c30c52a381624a8a716c5cb1c5a4a5e02685c8859b02d41664b4b80662d2a939c205255549460df8e74a087009c8214aa1879e00b254dc439090a143254cca99153614645504a998a2a2a625dac66917692e265b48b8923c304bc5d951c187ae10e28dec2af045d464e244840495132aac1ae8a88a2ff0d841c850c7886e185a85fc40b184941f60a7854ea0a3))))) (q (q (q (ReplayFast.packedGroup 6 0x368e07c815e98c703e40da815e98c324840f78db88b5b17ec2fc86270bfa16b262fc5712181317676285348a6f15c48838536974b18741458487234d2e8e2c0907c974300ac12f82ad09211bbe5d08ba5046e2e8a066c033019a05ac377814698b709541a7828a98b318845eb40ffa3fe43141b880ff221a0c6a62bc4bd0802142a2f9c4010be531563378a4098a716142864c518052005c08c4c4f8222240a626ca3102222402625c5e9215531260e08e74988f382c30c4c2594ce3092622c67f1e1a408418a433f80b60cfa621c0eb1d512d0672c8ba689bb12cc26e4b338c4a01fc8fc484f8c4e18623c3c2550c390bfe17f839f070d1e0e218861c8efb026406f8ee08ed3037c04c43e98ace024c1f484628ea70d4480e4737823a4bca399c0f926a1069606981a48def0d541dc461f8d6a380a29fc0d5201d139e0238aa0835b06b431743f980ea0d441fc442781ba09dc87943f981264bf21fbc42b0c2d0db622a910a867f08043c9432b8a7e057a153c4210c3d001e0038b32844b129c8c384aa835b121c30e41418c4e185a004cf19045d001e00485d30656001c1538c4e800f0cac00485d3000e315c1128c630282318489180570e6e06b462d84811e3e032462a82b1055a102c1e08c4b189a08ec7ed84e6835b05042134009828231840d6800718ae0504630833f189617641128c632246015c39b82a7189e190411d8c5b09023c7c0648c55055a102c626800909cd0a9e0038c57044a318c0a08c612246133c62380570e6e3d94153836d18b6032462c878708d6103c24683c718be0fe42c787810f4a127403490e8867f0894631814118c2448c02b87370562382c19580c90902316c7bf86410e650cae0a08c61035b038c0728da2800f0504630822518c63e2462781ad01ca001a0d6c22518c63e24627848b0282318489184cf188e015c39b80c9051e0ac415682b318963134629823b03f60cac2e982231eba1d4c0d693fa865708946318f89189e05046308ab1000d017e753805f27cd069614b86f682830894631814118ae15ec00b806482830894631800d189e4e144938c5b0f0e133c623814118860694028846b026631743be91b11ebe3154624840706561bdc3c094071f9a3b44625432b80e2213c6268237189617948864225801a313c49393f2828308942678c4728021cdc19581a9034e068c62f8c53188a14042818c57028231642428b410a9210e473a833f233d0db624382a727ed0cae89f94010e6e0cac62b8c5100ce04b403280b509fa0be400b85e686574fd42359385099e311c3c3840707820db42788c5f0b1e0caa1b6c3c1080e133c623846b270a1e1c62e85910657314402a84cf188e500439b812d1e5e0ba462983f7071a1e0c3c087230ed21bdc0ef836d00de059c1954fcd88d6101c7e6540788d6019c8d880650166315400a8407078208bc2e983f8a80b178c74b85ce9f3703a42408f9aa8070f342bd44a7894e15842554f6581d63d92a00cb33002601929ffc2a90c314ff6241848b0c2d040e08192298202199a2f8c5f10ccd46e616f922907753fc688686189f13122c39b82a722464fda768c5d30bb23b446304f65854e3d92002c29d00091e1e06a87869d23101c7f847378e6e2cca3c3cc47099e2cca39bc0b100cd1cce1688c4e8387070c7c4442588d20f0c21243fb88d61e943c091b8844b249c62d40098e6e1e1c1fd40078c82316a002c1b100a20bac00286f70daa3d740048224800b00140038732902707ec1758703844a1c0c4094da39b46316a558cab11d214fee7a08c48a7f317a402f8404a7ef015c07180c8a19f069c14a86f286573114195815c8f273d4c86744278c8231820a0d3f701aa072c1e3805508d201cc0068c4f270a05043c986f70342069c0d481a50346314c62f8c43188a11a431c8c63084e14c480f81650e6a0d4481e5385851e0a441498297189a312c9c28c62a7ef101c9fad1b118a93dfe10382011efe0d4c1454f7f840e08047bf8286a7e718e462d513f801a313a767c0131d59368e3208c4e968306840e581a50346310c62280ff0a922d0473a8351030d2ac600b80609553176c1e0847707f92a562f08666950f0d5c045819e94cf30742038c3094af163c6d149c5952a44fa4e0ca6715520d7454349bf94ce0d8c1b08a56937313cc2748666936f26dc4dc89c106d627424dbc9b7137e0d744e24a8994b22a22549ca5915260d84474836315612a4e530851514cb29941b58a929a870d3c7674c6598ca099c1318c6898cb31941328d42a7e3387c84653ef82564fb63428508a7d723b408889aaa0fb157483e53e98ad211729f3c017080904860218120a7cb0ca48464ecf9d9e06fc1a253e3909a30129f0c111121123a61b0836314a9239e47481dd03aa239a474c98103a623a29edc58b255a03225decb5b177a2db25e3c10502b92ef611d8b5897732f1c9ed8bb927b62ef29efc8a5150140661b19018954729fc551835d157d4f7633e85290d454f6e5e3823d04722f225dcc23b177109c63128270a17342e439353d988a614f49c353ab86c24eaa775c4b323a139ae24b8598899312c408884c899db39ac7758e668e531ca4676531d8aca0f9c98e53d78cde3c728ead1d516694ab605d80b700f601dc9564e058d6a1adc7024cfb84ce099467d53d5869a4562873ceef0a75) (ReplayFast.packedGroup 6 0xd5c1c0839328761884831836b23aa4ba48cc842d05b612ec20291650cfa1414285856d024a1b7a974c3530d6e1a049f9916586422ab471c50638976509455b4d738a1214341e984831d850e4ea1d835d0d720d3c1ab862106a635cc1c98a2f11fa418c0ec856d22ca417c3b7813d28290e4e1a9834f06ae1884a1d8d7309764ef41ae84bb07264ba49be43938ec61d943ae87d1103a1dbc59a890903b20e4c2cb4d738d7212eca1f91d5148e19dc83b936d0f0615b409e8d72a87f1ae435b8a2925ee15f46b185bf036a07aaa1ec6810cce04146a3543b869e0d5c31089e70976509683b919909761624218936d0c2e45ec8d38bc7152a172a974c13d26d947562168507a06615f428350afa072142284fc56d213d418e59a91d5102a28a43ae933b25ed0c5e2f883169b670d4c1944d73848a35ca6a9cd1b1b6604bc6a94c258cfa4e5c285429d853a0a6c6ee48a98d6e1ae41a78357215e0fb472c83531152426c8df8c2503de03dc5ca832300ca2d02454c3530c4242bc1f386b70d720d3c1ab8e5907ca0fb425d931b0a22418c2b68a2f145a2044504836106c622a497450638d72417c831834f06ae50ac85783e507da12eca1d850f0cce0414a12543b8d720d5c29390af09b20d3ca1586b71cb21a141a9832306ae07bc9cad1b125e542be25d83570d7242bc271943b09de4e52a1dc6b90976138c1ab8d2127014e5669093950231141e25d905f2072141aa1cc6630a15396625d867d245a4ae49ee852907da0f9472c8ed30c22141c8c9850aa86f0bd41c0543586c22042a19c1bf178d50c64ff8a0f23fa291aa17d37f02b950b697b857d204e1702a15c4f12072417aa14c6b906ae509e9ca8c24a37f4bdc2be91bea84b017455082050416172ca11c57b0c31351e6a38552a76b04140b1539186d61f6260ac62325110c1e0ee830681ff0b8407f442d885a3052923c355248d39fe1aa8e7e82fb158c0be51f788e247da212c43d0849137e2af84dea6cb03ac93a41e98d9a07a2748c46b1d2117ce34085f2a583159496044298aae10a29a5c68126c9016e02d934a8023009400850638ab2418a631c17918c52a3e0368a8e837b12cc9c84165837a059297ec0df276902f620380bc9ba712146e9529f86a24bf205fc4bb017d3fde1708ff6a53b189494f4f5b87a63d6a0bec6b702f94786311929ca393159c8e4401982624782008c01100312bbe3428aee87770b7c1dd485f8c2e1874245885ea843036c5fa541f8cd228fa784c0491e11309608c811d009642ba195c1bf21ad06160e080f9030a0caa3bdc6610ef5299e6128a67081a102460d4c25984a305c2098c22a83b0abc1194307a2fe3dec183541b891e10849f44ab58ce22ad2a0cc1d90e1d003e00787d4a82f42ec91854158eba4df23edc36b0fb5474e33c91d2812b0d0c04a9254a82715c48ed54118c52190aa07c67b1fc617e4410c5cb05622082a06cdc90d4236da8eac1d923a9502e88683448b87170c28552638c42498a296c2290419137e29684dea1cb43943454ee98ac63ba2a04c62907054e9e3379133274e1ff2a03c1d322fd50061ab809727f72b34146468982221a229fbc62317ad07a62b181e8a7eb19ec9f9c6110d454e9e3bb92caa71718cc1c743938c7e0e4a9c2c6230db54d468a890b4a57f3dec8bf52b78c22236a136c62304d93efe50f8a0713ca3efc4aa5275890212aa928c2dd020a409a397c23703ee09a4018872ea3f71a0428551f9817e10d4064907d8b1241f2139c07f1cf609ca8eec67d267a199a8d3c61d231b185c7b0c2ad0c5d190e8a486429a8301c47b04c659a82319463351518b7649d42df41f181ce07c28a0d3c907a944fe28580f725a1441e12e820ca0af012c26c8ed9023d3fe60a181d306ba3c4c82b937c9fdb188495b4fbf86c624d27bbc67319df19a47bb4b03892e2b42378c5170de127561018ee28fdb1abc16d87ec918b12ec83b48c38fc21f4c2ee46f18a4227521efc03307be1bc404143a1a2821862183c52320d9003e3bb917e80170acc0e39107227e003c005838902aa3f6c39a400b8566071c883913f001e0d540cf80f906e2494400580770d0a0e847f692c9060e4d9496d80490b950e8634282b3038e441c89f800f06aa067c07c837124a215f42a4854700163fe403b8fed0bc62a5418482df0a16230c9ba8a81169a128c07683a10d75230e08b8fbe8017003c1ad8627118617f40058355220e42da461cfed0566123402e805b0d0233ba007c2b3038e441c89f8b03070a0d440aa8151033e1cd43429151001e016402e93cf023d002e00588c3070623128a8c2b3038e441c89f838502aa1cd4581848d06a2067c1a0815105ba01dc8c5861d22a2127c5408464a2a3453421c513f83364e2c8fd51078aba158c39a4ff9838e0acc2468ff521ae01dc7fc938b226215747b151039ac24b6a3bec7830b9e2d34022827b0ef943a636686c9064543062f2936aa0eb3c44810c815203b1d743db92bf0661351e0ae8163038215326a0c07d18ca35041348d4684cb01f41328dcca00302cc800500f920a044451a4fdb8d9a4632559c35d06d62aca3a1c0d3071a0cb43a14fcd88f610e27c4c19b008606627bfc049008a06727b2c07322a13c6607e91029da3160c2de847d0a193b161a7825502b6092c8ee4e59a74e1cc2701d0751e25)) (q (ReplayFast.packedGroup 6 0x28e223cc317001e18d428886df0d6e1ae41a7812318fa0d5c2c6805d0a621b9c0e8c90911ee20c4416906d06c250d48bd87fd152e11e40e881db0eee02ac14b8f8a8dcf1adc35c81230d32281451c86af20cd1a660e986ab22f619bc9b389fa862f0d5c36f86b70d720d3c007812325ee40e42be83530976293434c8685211e460419483168d8b241c0888a36862f047481c8317178e4944058806725e51a6608e83810646296481c8d53204e3b3c5fb4635869e003c1ab92f7207215f481984bb1ae5048e29391bf1ed5003e1a9834f06ae1b7c02e800f0d0a0e0434c89210c6a048c3348b870a3e23ec373866d86c60d844f0412392420d4c1a7835700ba1b7c007868502461a64334866d170e27d44f1851106d61b1484d856d285118d64908353069e0d5c02e86df001e1a1434c86810c6924865238353142a0d4c1a7835700ba1b7c00786850d322484549d2e114092486334838112122854373d1f306462caa34cca4d148a296435583810d32241c8f98a128d330c8c5944123801e1a1434086df06a60d3c1ab805d0d32048c3558c7d0dce24848f98a5915262e1a490c9071c6e145447f46e794262e1c28a8a0a8d330d4c1a7835700ba1b7c00786810d0a048c5228635948627fc9af89ec8247291c5268c7d25e2285448481d91c4e3e7428a8aa2801f18d435c84bb001e153c36f8353069e0d5c02e8a4d124219a42b68a47140a1abc0914635801e1b7c1a9863514261a64522852114411a6635c84bb0a9e15b436f834f06ae017450183610d32193477b8a45282e241a34cc6ab148a07748a746358d32148c34c866f0cd21aac35c84bb001e153c2b6805d0f3618d45da46998d320d4c50746998cd21aac35c84bb001e153c2b68353069e017434c86e728611a6635c84bb001e153c2b6834f06ae017434c836110011a6633486ab11ee0764091c523229d003e1a9834f06ae017409e86990ada048c00786691c761aac3cd87cb102a3964625943111ee48c42888515213627ea72cc05d001e19a41a9834f06ae38ec35586990ada048c3cd881528622e1c28885152136282a71dc34f140a0d4c50a805d001e19a41a783570d5e1e6c3e58699024615b452389092462144428a909b1471003e36f8a4d069e0d5c34c81230ada04f436f835300ba003a625c3610d56200c3628f590cae4b92007cc4b213614445018a13148a241c91881d9001d312e3558c7d0f36200c40a8f591406284c1b08b1da5d64b9234cc69909761ae42a68357069e40e428783d309061424288805d1c7617f46258b1d0d1e1fcc3348b8719ba281258ec353069e12ec2f38357286e494436f805d148a241c5098a4d140607641b086ab163a3e7271dd0630d3138de4838b871211312e1e984832072312c2f3943306211a6625d8357069e40e4287850906a61a6406180b102ae23144dc82e7002a442475e809b225535f61ae937c8d3312ec1ab834f0d311b7e1ab834f0dbe19f425d92f70afa14ac85746df8d6e1ae41a783570dbe396402e83531afa27d447b8a0513f627fc3558c8b03b21dbc1cb82c312a135f635b86b90d5e396471b88ff19161dbc6be4e378d5e38dc71d8c8b0ede501c5178a231b72291a71dc6af147228cc1b081d922fe3e743b7876d0c9a19443ae8e711dee427c9724e379412283c5058a071b73322c3e5866b07ba124c2898f670b3205bc8b94d7d9212240c47c8d1f86c23c0a675c1d922fd22a671b8e130c7238ea36fc67d09760d5c1a7907726da162434ccbc70ccd0e4e335895880bb01742c4839306ae0d3c36f869900ba15f41ab83930d0a22a431084bb06a61ae435b87311a3e33ac88c86a30c224b248558eb89a3f1ae41ab834f072621b425d931b085a440a675c1ef023a0ca493888fd1afa36e40b48d1e8d3301742be88a90a5e1ae41a78357285601742be88a909760d4c08e81ef0d3200a400b842d1a8e4284350806525e51a6602e857d0ada1a6435c839309764c6c96d821706a601742be835703de22a408e86b9069e50ac2e585cf0d424e52408c2c30932506202ec3930d0a12ec35c931b06ae0d3c82f854d2072423c02e83d3102246048c48ceb1ed9204640884bb0d7215341c98357069e417c81c908f06a6418c62583290621418e25d86b90a9a0d5c1a7905f2072423c1e9805d263646242e58ceb842e387a2f8c5f1063520461c9834f0d72417c1ab81bf0dbf2f1c964439399d60d4c1a7835711520e4c36f8381102227cc47a836122ca27b40ec9062a2f74afc836506391ea418c4f4516591ea27a4295811d22f520466758353069e0d5c45483930dbe14441ae91651aca20440e98908a2cb33ac1a9834f06ae22a41c986df06ba0e0408e91650a56241c8bd8a36a2cb0d5c1a981ef06ae22a408e8ceb06a60d3c1c986df07021ae4a15835d22c933ae1a9834f06ae22a41c986df070228544f188f914160dac8cc8a130a5604740f78a0f02220754675519986a6278c50a834f06ae22a41c986df0a22204633b836b0d722044779856d0fe6417c3ae933aa2f70c8c0888d1aa2cb0c7c6a946df93ea0e0436f8a0511ee27fc4fd89e106c60764831c11d03de044467546df8a2214ac4f08a0511ee471450143938c420d5c1a7839313f2466425d843126da480c8d3917b207247eca0285ca87270d4c3108393141222a41a783530d72) (ReplayFast.packedGroup 6 0x27c428e89e8854f0d844f588f513e2050c789866f0e2a39c43da8f590d860cc484a86270cba0914153853a82e3074c0b843c7806e0d4c87043c38b0a4fba1afc13316a10a3e1c88f7b1ee1018651f8f13120d00de02b835700c220b401b8a390a3a2932140d3e1147100de1ab813f006e018441682810d8a0a3c2b683611e2220743bb8f8b23d618f4400429b82863132147c35700ae14441a986b90d6e0a3a140c037027e0d5c1a9800f00ae018441685110d721adc140856d051f16fc52c812b03724d849f242818502147414788fe850328fc48381d305010a3e1b081d3050228fc9a18f1085030d840a18f130e2a39c47ac8b1c80c3015c28883570d720a040de8f6b00c2008408c4281801e0d5c01b813f050228e44b1890914824f8416181d31e2631dc1cb428180ae00dc09f836105060a0428d8955126a287a141c61126550a064ac8935146900de1ab834f0d72015c2888037224601844fd851b13ed09f6308862e848f0f4ca114061a6561a1425981bd1ed6478c9cb8509184a31442c18e1f0bcd00ee4fd851913ed00de6d980570a221ae435b80370b0a04ac2df9361277500de1ab882d06ae015c1a7811d048e11e45ae8357023a0d3c007816108f2336c01b80610076001c0b58ce880c3015c28886b90d6e01842e24247921e1474489403786ae1ae40708036827f0d4c1ab86b900ae144409f82471426285413e8609140d09f662c84dd1411091e7b581bd096619f4346932a839b16fc0db8a58834318b430b413f80ae0d4c505851b140d04360a184b126aa4df202ec14320e9016605c8e1f0d0a3cdc9f8405786ae0d4c35c86b700ba015c0de8f6b16a604644118c51004e008407c8059021a3c7c5cd410d837a16ec2e2858522d603845cd405980ae3dac1ab81bd023203ec07b8021004e3144411805d088a003c1a986b90d6e016408685bb0b0a45ac0708eeb0b76160c7b581bd023203dc5a984b31d2e30949e7868506463002086ce930d3101667b581bd02321ae435b85bf00b213fc452405996a6171497e8f6b037a046407b84b3184a4f3c34283232225015e1af844500ba003c1ab834f0d721adc130811d034216142c1816100ae0164280810d19c634ac0378055039a17143948cf3268e09f4141828125fa068c6968d1119fe345c6938471078e0a440fc803901a604fc12341cd86ae0d4c75b8b68821b0d3c1ab8161023a0d4c23c8c4d0286361408681cb2002411414d83850e55043602a834f06ae11e462681431066058408e86b90d6e1714394934704fa0a0c14080df01920a3c6b48d891aee35c46b580d3006a07e40e6810d1ec9015e1a7800f06ae06842c28161023a111402e83530d721adc02b8f47070a41ac0f582b30b8a1ca49a3861a80af0d3c0078357034216140b08583023a0d7c222805d06a61ae435b80570b8a072c01b80e101b61cac5b4829b88f20d84110ca0d1de2282a0e8c43f08d1015e1a7800f06ae058408e8e930e5201d49a3827d05060a0497e80df00ae03240e882b10c3507460e882211ad204bc69d422180de05a40798d3f1b7e370c6cb8daf1b82367c02883c3006a0bac11b822083a333cc6718d2319fe344468b8d0b046e1d0a02bc11d00ae21d45b441a186ae0d7c222805d001e0d3c1a981d10d721adc2df8a590372072c08e81a11b22360467186bd0d7e044423c92c51415068635c86b70b7e29640db93610a1a06e40d085bb023a0a6c0a18c4d1a4634dc1b0836b065a1afc5318d111a721a1418d82070dad0a6e23c8d2319b20a6c07a8a9102920d8c18c4479822227ea14dcd3719b21afc2998d391a5a185474f842f268e34449e5829b0ba617bc4098d0a88d311a4407435f888a01740078357069e0d4c35c84790ada16142c18161142a290444c8a05112e22540e98ef1028628e46b481bd1ed640042d480370232042c76990f5070a362c06580ef1ff23c4c69d8d771b021c5414a835f0f6a1b54234853888f3111402e800f06ae0d3c1a986b90d6e07442df8a59039606dc0dc9361142a29045028ef1028628e46c0918b1525111602e800f06ae0d3c1a989090d6e23dc47c86b908f2241c33e932b088a047425981bd0d1b30949cb868c888b23dc47c836112021ab44178f6b11fe19ac36f85bb0b8a16142c181cb200241141c2917f1f3a3304729876f088a1eb447e8f150e4d1b7e36f892088f31ae435b84788dbf23dc47c836113120c7c17e86de94b3358c0f585be924323dc47c836112420e0418f8e38924323e43428921039616a4074917b0a1a4d840f5890708fa0f540dc932b063617a42024921924e2e22416c1bd1ed61b9e5ca81188dbf249c607469989663a6c85a468d8a12314408c848901f6179a31ac4210c3911e68bd94350247072c984405d86ae0d3c295812308f20174355890711ee19bc9158ef306c21ff454b87770c663e2a02ec479024614ac293800f069e074c31a868d140601744fe468d83a63bc48bd8a3e8c6b28dc8bd89fa88f3048c293800f069e11e451c8a05265a290223cc35712110c5e3048b848247149c295800f06a628541a9835711f228345058a1300bb0444346400f86a6017436f800f25ee15f409181d10a2228545c38a1283a30d5c35c86b71ac616fc0da80368247003c31a85110d6e1ae41a781230b1a0d5c02e8531062e11e40e881110d32))) (q (q (ReplayFast.packedGroup 6 0x3ed236bc0b1018a12aa36ac4bb0a111af667d80068d330e0492a90b08d1b387c98a465d832a46ec0b2461b81d612aa2f8c07100da329a2b9d1f71f5a4d222b7cb73186d13fe33185f4878b11840a2845c84431884401410d84a6083202ec245109d00de1f386130b91003e0868037001e0d5c1a783530d7201741e282211416283447c8a0f13ea075427f42218d720d3c1ab810d00ba0f1401b800f06a617c4110895d12b625444ac88e709ff145c77844ad89fe4a9c5194221844227fc4fd81d913ee144c25642218586074c1cb876f0e2e08821e2c4b30a524ae4612857318a2464a110c1d3044228ec1e28f128443074c2b78a1b1432145c11045f186ae23941ab8037120607741a788f7021a241416183970eda39c44cf89088ae719f425985290ae513fe290851714310c8e0b18161203e041c01480c5080a143a030c3cd1d71017601b800f06ae01741a783530d7213fc4838a13148a076403087cb0b2e126451040619406241c51f8143142629140ec87170eba1edc0308d7d21da042c1918a3689ff00dc02e800f147e17c4522410d80ba00dc007810d148a28fc27f85f18ae2293227fc05d021a0d3c50184ff001e28fc0a18353142600dc52281d90be240748684605838205822f8ca0314260d8452645bf9dde41ca2b9d3970a1111c614b846f0e9d043627f8681006e0d3c1a986b7021a27fc30289f503b227dc25689508443287450c81d91de104362b984ff028600dc0078357069e0d4c35c8221143a281c0ec85bf13ca04340f785f10a2e11c450c45f1828635a477885291431088627f8681006e003c1a986b70be2283c30893dd0d4614440ea82208be30d4c1ab803709fe1adc2f886111eda4f7408e8f5f03de0f140e98b548be30d4c1a78357001e00dc27f86b70ae617c434086058a224fca2f8c811028625740ec85bf129e04340f78d691de214a44ac45bf86ba1d6c6be4573801e0d4c50684ff006e003c51d81d912b6286c2b7c521095913fe01b835709fe240a29cc2c3048513fe1ab835311f223ec472852103ba12b616184990e1d11c695c922d00961b9a222c4970c950c1e7b4912502e9044e1e69192821f406454e405d869e00dc02e89ff0a460d4c08789f480bb044c01b800f06a601741838a0f1476074c789871d0eea45fc52343078226003c1a9805d088a28341838a40888b075429186af0cd23c4c70187190e3e1fd43ea868f0c7616621e3c51510f1044e01b83571206148c1ab800f120200dc481834f11ee0d4c08943319e3e4de2086c163020e00a4198405d80ba003c1ab810d078e3132086c357006e01741e2810d06a6282c1838a38878f0d5c01b805d078a145c08683530222044e47c811312110f166278a3280bb1ae41a9834f06ae003c01b868702160174191810c86631a149da8161203e03140e088dd037e17c4202432390da12cc27192ed24120fb41919123054d0c8e0f789ed13ca27ac4f3832311ea278c0ec84930286357c6db92a302c10a9e70f918a8537091430e41ff8ce2181434541d183b247b209fcdd71c3a08dc6f641238c26172a089c5712869034606881d0821b0d3c1a989f5021a043e1a78357006e27fc47b89f703b2126430484ac821b0d3c08586b90a22420c01b8a9880bb00dc1a7805d021e043428a89fe821b0d4c1a7805d13ea00dc089810d13fd044e1a7835711ed043e35c8353069e0d5c02e89f5006e042c0878911121e420c28881dd23062452087c6b906a60d3c02e89f505d2042c01b89ff13f6076484185111aca460c549410d83b2460c502405d86a600dc086805d155e003c16d86730cd23bcc3f987f10ff61d743d687550fa24dbc091810f0226283c506886b140e050c25887270eb212649be83350fda0f142b785730b320da40ff81d70f89048e1ab835311f1017601b800f06a60d5c08686af0ce6042c1a786b9053648ac310805d096604fc091405d85d22aec55c891900ba285214dc6b906a61a1c01b851121062ab202eca610ae2017209fc6731de61fcc3ae813f0fde2852124ce8f0c2d04fe0a18a0c824724648488916821b0b6c1ae810d1aca04bc888410d826a04c477f4057853207ec1244037801e0d5c02b813f078e0a9c01b81230662042c7b5835d0a221ae435b829b1212290451c8143021a4df42b6875d0b7e1dbc887429b86ba1444222875d26fa0a6c47f851911f511a624384388663042c7b586c482470a9c09f80370d6e1ae402b8511078e003c1ab8331149a28fc48381430fde1d8c3b2871d103a01840918b3486630a9c09f8037001e1adc35c80570a220d5c92e8330888b1ae435b876f102a0e4409191fc866319cc1ae93b30d16072c3f987f10b7e1d74738856d26fa47f44848143148100de153834f0d6e1ae402b8511006e0f1c09f8a03066228147b584b316a645442b6836323d618244fb4331827e0a9c1a78357006e111408e8330888b0d8c5494331878e0d3c1988353006e0e041908d1a86630d3c09f8057078e0a9c00792ef02163dac5028c7d06c619dc50183310d860e0c40a881d0f361ddc31e92ca86630d8c198856d23b218dc8f543318a221ae435b85bf0662072c7ce43318a221ae435b85bf039618c49d942a7827e00dc1a78357001e015c1e389e113e60d84153856d13d623d402e89f0854f1adc35c85110b7e072c153810b1ed6) (ReplayFast.packedGroup 6 0x33ba928c51918f148e61b58c36a24f01e403a9126a46f14542cc5233a1020f9c9e18217105d2a2e43c872702162a2a918c35d1e0148ae7999037051948463099300a40318cc5eb51fd848a0cba8fcc49923c1478e86191d9970e2ebc59451d58d9e4ea28e4c0671e66461495951c5843e284257acb3915422bd28c0c07f230146fe97b852ea30312542255079a0f2291a8b9c11111f53fce0e991729ad3030c6b44fad8cc63eb2595c35316551db6295876c81ab03547f94ee981aa4602269c6cd1dd103f626980fc992306fc648442d8ab610b244ac06f112938de25b92c0974b2e9430c4c45863a311219cd31b1c6d025619c8094a377122ca0251a38d924b1a8ccc669246d463e308940e9ddf12ec7774265856e0992867c0d3219d14fe0d4853e9fe711ac7f9518183524e72636cc6d151d396692b8e58a2e707744814e69892a39a28b5c401015d3d4e3338f5309a64c9a892c029080244928b2c2c11f152a2e1ed8a8aa2af054c97b515183aa16624e0c1bf1e9505660ac89c10aa219946e749c182b2154a4dfc9bf13812ade9088a34953f2adc1ae8a9ea25f00a4892c4bd25a1444e542851514fd409e813828496a71a042598527037a2d4c1f28a989d033a045ff51118cde1b0a887cd632207196426350f592ca1b0a876c4bb23a143ae2ab8d46a1c70f9457d50d79aba24da868c3e30b910a9688682a4a16b0114024819ea08f12fc8234fb787ca3eda857c8110a99427e0d686189fbb436c54085cc81fb03f454042a5845e0a9414246fb8c121bea1ccc3991fb9425e1f28eeb05be3ede1f68fb6a1230f8c79b507d8bfa172283cc9ff06c2283a623d10d188d41d62438618a0cf08bc7059176a0c71adca0550478d0a4c62822c1d3123940be31289a6a05b06fc7e45027a3ea0a22810c3ed054d17467af91b10ba1407693985caa033155c35d5003a62600227fcc4bb20f93fd625a86669f6f12e45344fb586f60df40644fad8cca0c2c2874fab801e0a2a76dc66f0ae23b6a7cec4fd260921d609488749ef715f490042738c4a09ca7b3c62127453d9611493048e1f18ec31e870e9e7b1aac78e4f3b86f2032279bcdc310453cb64008e489e330adc99c46898a3a1a2278acdc11dd518c631e863124793c4e1b593230ae2050c8104f118a4e2d4a785c55f09663dac29393508dab15f436a4f098ac2171277fc0970ad2066a77bc8150eba1fba6afc36b1ce23d643ec856d26fa04f42d74ab385864b2a545c5691abd2976315862d0191043e0878a5d021e2acc5454e3d8c5646a42418616821f043c1ae901914e134ee1ea85e6996f02d406281ea996b32dc21f843d196932de71e8443196d329e653819c96530d5c69d46f98df20a12436c86d16512a5e4368a96905f21b441746e790da1b9a489c86d122521d64368874902721b4409481190da2042411c86d10452a664368a98854f21b41534ef190da3c22346c86d0d19016643680588d3321b434c485f90da217a777c86d23f10cae436832a812b21b404a4ecf90da3c621fcc86d07f13ade4368f3c89cf21b4273479390da1e4a74dc86d26ad29a64368a689d2721b49ed4e8390da3cb2739c86d26b93966436926c9ca321b49984e3b90da4c9271bc86d26d1389e4368f3a9c3f21b494f40bf90da02fa550c86d1541380e43692da86e721b41b94afb90da2bea24fc86d093d370e4368e1e96e321b45b84dc190da49526dfc86d24b136ce43691c89b3f21b47d54d9790da435a6c8c86d21d53626436904483c721b40f14d8590da3eda6c0c86d1fe9032643680c8805b21b401644b990da12e26bbc1d3072d35c60ec8fec9ad740b42a84d6990da03149bf918e9acb344c5c24d63a22a19549154d5f86ae025c3a0819d084248e26a9c3550ad242da69fc143099241e49be4d3b812e0a2a69cc1011e5d34de1a983bc95770d3c55d4d2d90da0d440aa912f086e4962695c3ed232e138a693c0450b9d348e9558f8e9a3712343b34d138d56288a688c86d10224d6c0164cfb85ca0462674cdff25523052671d29524c533667858598994f4bfc0cf4c958d5a3a0a648c34102c12ebe0738bae98f340bc30490e3153931de332943886d317f493142db97a62f0c11b8bee8427087c3018212843b0b6c10e836905dd30962b18355208d30463399338978f156484b4b7596ee08dc5ba488d86a222325cdc53108712e1e1ab8097051916c62d8839496e713645404b2b83ca344a594c66510222c9612e834a963b012c9484abb84aa41ec1a482dd038e3d2c82a43438cce0d0c9c443f38cc619942fc91a307e52ae630b861d055a4e22557c2db13d92ab659290a695570f9c2e44a9d8c42455a54cd2331e592a5e45284d31e11298e79183e50b9d278610085ca924315a42324915922a05b40b58cf0922b001c0b48c90922701dc608491189064cf2473c26319292266007828c912b01b40398c788a8b151424291c090eb1a14285866510452186038806d00e632a2417c4b909c5208e97c8e729027199c408c4c3098200b2400ce510c7238723f6c94b058226123e2d011018e186a3b6c5570d9212ec33e857d039a14223adc5c5037616ea3acc1a1234d1d3e22d8bf48e871e1c24390548e571aac3578aaa8e33094c30c439f873e3d1a02fd3f90bd200ac02f80b3045d1b9e03c88608dbf03ac8018481044a)) (q (ReplayFast.packedGroup 6 0xf9401684d591d612cc30986cf1cd23bac35d810109aa47ea475cf6b17522292312c6b90519141e16382d7808e316a111c5cf0b964fc4475822307c60fac21892030bc20b5c25d8ab885af448c6e093a31025088e9f885cb170223ac16786870642173c891914b044649f476c82d70a22264c666804107de20445508a65079a189c87d90330ada2b6c57142d78b9e172c9f882231db24cbc93e9163170223ac167868706420f6c891914b05ae333403480411d5a02cc4088aa125d629942f083430aaa4f442a989c515b223bc312891717090b5e34787f30f5a4acc96042238b962e0416786870642173c4a2822284d74e6c28386ce844723ac2ac85cf07ca4fc4891914b2566088ca028b530a22141a111c68722964acc4c583210446128c4c78b2d1709088e2e7822307da0f9416b42238d0e4fc42e58b810b9e0fb48b182cf0642174c6eb8ded04d6387465d81f722ea1cbc111493f8d023a0a475c5cb17021a1c19082cf2296173c1ed88eb21022514a078af1127e14644a1940b12d524fe49f93f71319503e334868f0fe61fd43d693c3280e188c4a1540b8c463dda9f0d3f317ad45d62e783e50b96448c6e093a309722a52475c5cb0b9e2e043438321059e452c1ed88eb128b46c466648eb8d0e19a4959898b17ae0b3c4c8894d11d6251424a9174a7470b8c9f04999a7462662a03c72712b5264e34392b317ae262c28c8992a80b1a1c4c58bd70a3e2672960d10f25812bc657893f98a32344a4a2c6ad164625fc4a253f393ae188c310851913a50f162189203234e4da424083c4957f131c4eb8bb5157d440e881879aa7e3172c9f7c6870c251f5e3eb8b2fa4c61be6210814084d70e042e7916322962cbc6eb8cbb1c7226dc1358b84844f443411386f8a7cb094c00d4e698bc63a7c30b4afd8116024452e8a6495b315b429e814115b52b0e35785b695472a8c0874aa58ffa1ddc3f9875d12e625ec57e898695071ff43bb87f30eba2a0c5528afd15852afe55f89dd15ca39a456c53e18b962e04883528ba21a4a2a9edd10d213d24ae8868c47044e427a479c5250a3a2b62312c92b0c4a23ca80cc6cd20312a46393836b06c6131c54884af210d4f3e28c8726a78f186430b825f018e469294ec25317491fb694e87eca25701e403a80ad017244aa98ad31518252f465e8823717d94a76161929ca6bf10ac06450e58c46439237bc8070ded275e311862113ad4a7615f89ce923708c45c089e0922f0b0c59148ef922e246c94e88eea1cb0afc87249db8c4618844ed4ce399c639aa959c6230c42250294ad2b317dd431e94a864899db127c7594cdf87d6173a63acc7519be001a48cc25326b9243e0168ecf01ee1422021c2c70086316a485c90b121e33b448c4cf98d7a33e2563c81126bd299630c8079218e00b2474c48d234d0d761ae88e914c924ce0ee8cd8923f2b1c48f81dd12654ef625d93bca7871b6c8878af0a777147c4ec491f958e247a9dac20d25d54ece1f1802ca73b189c901539783c640f27e7c619118217d21c3c345070e06fe1a281bf069516868558fcf0c2d15be0e9856e839316842da81c9093d4e562ab85069c6338c45b64a8d818a4c9252fca5f06d60d8c5464a5f94a20d8452f51cfa39e118a9c4c3ff234d45568aa8dbb9022153a6abce4f1b7604cc6ab537d8afa34429bcc1550aba130421b8552a6df06e49b951c7818e471a5d0c4bd1fd52b2633283d8954f2e8499d435d954e2b241ae8a84a6d302cc05a862ea6cf3d7c7404f498d563d22578c6ab0d5a2bc29afc43707b14d769e3828495472a2428c8a619546294e530836106c6294a574c61d055a185a569cae915a52b1e0ea81d3158d4d6e36486a6a6af00a42ac84371a8d4d562f28618a6a310b42ad92ad00594d1e33a9410a28b45144115345a61e066a81dc4352075197e7e7865ea687160c2de533b885e187299cd12326594cde7d4861a94df29bc536531fa326101498cd3190a114b8620083f2a17f4b845ea4c2f838214325ddc5c50b7a16149cc4add8a6630ba20bd31f15ba105c20c8c1a905742fc4158bbaa6134c2460451f1a3e22dba998c9b90bf147c6402812f23e14cb697392bd005946b685591ad0c2d4c968d291a6a3e347c45b34b5796ae08dc5ac531f95ba30842098c34a633031479851b783763d8a4c7c499092a263a4cdc5250a42266a60ec08d09552b7660e8c31082a30ea569cad3092e2b72718d3371719262e4c58bd71319088e8db8223052638c298acb8d05d62f62984cc0b080e30325c1d2a918012e0615490c10c3129be24b8a6e96df2e045b78b829857157c8c34881910230025e7cbd108122f3a5edcc2b17a217545ed52eb8b9e2a8430e52e9890217da970cbd308262f3a86ac0e7263d0ab6156825e9ef33de486a83b8a3cf2f548f38bc49857175c61552db8b8e216a8f4d1e917a54b2e2a08666a58f02cc06181eca5832ed44c952bf88fa186a95acbd3179e101c5e852b397d6101c5f6502b81d640aa740ce8118094aa65ff840d17f54a9e1f384a2a2bf18448af4f279e4e192a266c49509994a7e7638fe8a52312640ea811124db166495a813a9187230c93144cd87ba044420f9345099949665db8fd19fa22eca92bd40d1b892b5e1f68117178d2b3e5678f6715ad3f9e3ad8fe68dbb078c7c443c980aa0f2436e52558c46) (q (ReplayFast.packedGroup 6 0xec2b191870036093c9f2824b0b9e448c0eb86730d161fc473883570ac62a944ba90f523d6189c2b6861716f2344421a84e700964e5a48bd14b122e075c339868b0fea19a49598bd71331245e0eb803b184a448c2e787d7229619cc34587fd0eee254c49b895122ca258a436d13b0fb7017419747d7984a158c1a8815526f22c746df886d17461a623c5c4991db5196661286588eff0d5c0ca827707710f262b183c8884f3fe473f855d06ae40ec7778e51049e0a121e4d187084d0ea661283a883af00ec34381d7079219648ea878a8cb3172c2e783ed07ca2e04891877f059e4aac16a835727ca079c045916d00590f2634381d70b9e0f6c339914b0fae0f2434587f30f5a49c434385cf07b6172c01d84c7095e19643ed824b122d1f6e8a588ef17091f5e343842700751e2e34383a8884f0c842e58b810b9e0ea41ab824b2456184c76c927d05ce333400d92ab175e109c16a903d1ea646742f086168753172c5c085cf059e1dfa0ebc5cf07b6448c2e586730076452c3438c2503ae0f242b383e507da184c1d4851115f6420c25986812212508c89f43a9a29619cc01d85cf07b630940eb83c90d161fcc3c783550fae0ea45148a1d128a1f6a1d4c7f90f16173c1ed914b08e20ea450b47db938a28723ebd14b0ce61a2c3f885cf184a0f6c4cd88ef049611c49338a2f13f23b6c6af8a268793289451984712265075e01d8c250b9e0f6c339914b079244cc3f987ad03ad11c63fc86e10fe61e3c3eb43c98076131461285cf07b6452c4cd851511de39fc1e4441b8c4225a21e4c8ef0ce61a2c3f987ad0496448c31087db12d23bbc316917684d740bc50b42238cb22e1210ec6230c4226ea0ebcbd715be443a0e7c68f125e1fca01dc03b2296279c62c89f280771a1c01d826b24e2173c1118507229619cc34587f90f16172c30985d307b6073c8a58d6517ae0ea452341cf8d0e49c4339868b0ff61f443f887550ff21e2c3f987ad133618849338a2512ae23f44398a1713f248dc20d8593098e08740eb81cf08ea0f22111c26b0b9e0f6c8a586730d161fcc3fc878b00761a1c938914b11de35944c683a9138900ee8a586730d161fcc3ae85cf04d6088c334847106a6141c80c8ba512d600ec4a18cdc92d7088c1a985cf174a141c977914b0ce61a2c3f9875d12862e124b4ca250e4e289a4a2c49513a5250e3108a6e88e3088c13585cf07b6452c34587f308e224bc9f9913717ae2be4689492f91de24ba3bfc325128911c63d6878f12b225544ab8519280e188480c800f12d5111631084448897038c14643a98932107a135c471044609ac1a983a91286279c4f689e51cda147c24987f30f1e452c310844b0efd250e1d4822304d60d4c8a586730d161fcc3c789691286452c548862113a5112e15b844a92d309ac11183530b9e0fb49ae914b0ce61a2c3f9875d12d229be122825513f20cbc517496984d625a48a58673044618846b2914b0d161fcc3c783530926274e78c844b851a01f42254969a29619cc34583a904d628a450e87f90dc21fcc8a586691336337454e89ff108b189c82a444b8b9e0f6c2254471875209ac13082230716452c97a895d108a21244aa88e5129e255c34786730ff61f446d281cf03ae1a3c3fd87d1092618843bf847118f109ae1d4896915060adc8a5866913a6147c689826b14da29bc568426b8a3e344c1358f7693a70ea44b48a83056e452c4a1899b13da2a4460849698752274c4b44a8392d20ea454184a3229619a44e9894315222ab415f89a70a3e26ba548c49524ce2872541c3a904d625a42e585cf07da2e04541806523cd2a0e1d48a8312d12766310862313b12a0e28889d3a2961a3c47787f90f1635944e285cf07b6452c933841e938b26bc51484952535266e3108a2892d3452c1d48968931b1e3c803896a92d34acc3438325131a266c6898f7712d1263695984a3170a35944c78b2c93171a049c043a98abe088c3668ec9131a14442af82230d9a262c81583a90b89262e3438325132626348a585cb17021a1c66692b30a4a262a4c9d1b10b9d26362af82230d9a30ac4c690d5205644d24c6d14b044630ac34385cb0abe3f6c47785cf23622e041928ccd17ae2e144bdc6af12f525ae4ab893712aa460447247db945e279c4fc87db1455250e514851f142d24be3d6878f0cd21e6c5da86591a26131c4ee892f23022b92477c6210c4626a2135c6210c464eec4e942238d0e173c111826b07ce0c84007922b12861354477838115462fda4a1c00f20fe1b3c83448ef8d0e088c19085cf001e48ac8a584d507021a3c5fb85cf044613543f88e710fe61eb413583e707b629843938a83152227aa475c4312406156c3c391a7091a03146b544d5869e09545d2426b8446172c2e791230d0e23ac13583210a0e0e0493e8ed915460b9c309932d00822fda135c223001e23ac28885cf0a0e172c89186871a420f949ae8253005a0f9426a855904d523ae2e782230a0e172c34388ef097623ac48bd27d1db20b9c93048eb8446003c47786870b9e172c8918d2107ca4e6c9ae8253005a23ac367490b9e6640dc14348ef8d0e0c842e782230a0e23bc76c8163001e4a74173932f174a09141ed85cb2246452c309868f265a1a043f980470cce1eb414684af175e131c4e2890a91df173c111800f253a1a1c2e591231a42) (ReplayFast.packedGroup 6 0x29fe2158617085612049f44a75885e45aa538d36924e929be08b92ba94b7124430c825d0059295630c861704b64d7a528c5690862480c451815502b2346a4cdc99b1c3d293e2b381551a5a045c58e8bc693af2a041b6861e93a72bfc09682e5267d27160a1911e937732842ed8cc4933b4e74880499b84ba39624ccd2050df245a24c8c4310f0d263612a904d0e8643341b94979878e447c0b4909c870f095482a862d070d0b1e29382c692ef0b8c88342c78afa0b1a4bac5311d3d25ae35586da8a3b147496b49698aba4552497c4b526ad24b601490469253188492549178aae50b2479c38b208923861118d108eb3031c3ac46d582ce313204ac077012903360d180cc858f1564a13909a80870b1c2838043002e2f1c3c387430871106e3398a7e85af49745eb42478c522a72111c07700f615420e7c355239500ee01d81cf27e2088c1238d210b9e0f948958dc31dd5091e16b93f10446173c93e8ed9039e44ac2e5803b22961a1c20d8511048e39a41948a8111e649c44708249234a185c31385e515b60e0c2b6835b1579091e288912b0b96173c341868709762a04938903325ee3dec36a83c3048e40e4127891691c30d5c7348ed90ac6329c04890a3011643fc30b8aef14b9106e8a588e10d1e1fcc3d687f50835245e2ae835715fa067c7c1828c91c34fc411185cf1db22a0493e81cf22561a1c00788e10aba006c8e58ff92076093c3678afd272d238611185cf1db246c434381cf06520b5c2e5803b11c24aac16a80b102ba46fc60048e18976003c8a58687051a428c30b90eb1a8e46ec297905115b2318216bd3f10446173c01d868305ba0b5c80b422380764fc41119123212e173a42fc48721f1088e8a5822325aa4fdc4794223839e173c1ed914b11de1a3c3f987f90f5a1b841118abe854b2a848574227844e0a923bfca9d0df24aba36fd12306f2173a2c1c7ad2205092665b85830b7a1204124441b8b9e0f6c334841b2785197665b93428cb3031c76e45fb97a22f0229ec229063514b616f852c87a34cb401686650802143a1e4c49515d9073e01d91230b9e073c1bcc3e52041087633493d6839f1a1c10e9271039d0d0e2978c00839f073c10e86870a5e173c8d88c00861b297430c41cf8b9e3b6410e85cb00761a1c2978a81039e0d4c3098683061a0de4406828d01220d0a1bcc24b0d060d4c2e78ed90b961ad42ae8ba51cd20de41cd83ab04ee1dfc32e83a9985e39d21bcc3530b9e0a34048819107910c3601d85cb0d0e073c309868306a6173c10e852f061a2034146804706870fbc80b806187a20182186c1cf0b9e087401d85cb0d0e184c3418ed9150214bc1ed914b0d6a15ac347830d07560b2c5fa834323120be4891850923f614f42c4885e86871fcc3d6856b095e15042638729125a11c4494430d86a619620e7c5cf1db200ec540927d27e21a0c18681cf06aa49fc35d83af033e442c02380b307de4bac1e88342839f173c1ed914b039d0c3601d93f10d06172c2e7821d07b6452c34386b50d720c342ae83a905ba0dc48ff866702fe12bc1dc82b71f52469430b86270d1e1fcc3fc87ad0dc2131c4eb8644861b1a0c2e7852f0ad60c3496484bb05f22ae49ec8508861b0b7496591fe843b173c01d8943122e144461286cd0b9e448c2e5803b2296238410e850706a624bc80c903705962e949f78e6911e60c3474e86691ee24aa43fa851d159d0c3634186cd076e1b7c1bc8d970bf60c3476848e180761a1c48b85110b9e448c2e5914b0c261a0c4b48353230e238480c83ab059639a436f86170bf64f641808f248dbf1b7c5758a5c92d34f8447949178b9e245c01d894387da448c1f282a6925f0d4c14694210779245e612821d06a6173c80c85070b9e4bbc1ed914b0d1e2e143f987ad083523861a98c250d9a19661469421008e0f261dc82f5202d087661286cd0b9e172c343821d0d720d341d485cf1db24bdca17942c843b406410e86870b96173c1d4c61324fa4f1c315862d234a238210ec6cd0d76406401d8c250d0e0b741b891ff203e173c2e586131db246249d793990bca031499e861683af2f5c4b1403b80760ea48a581d70b9e0f2432c821d27520f6c89186870cd21b3c4a189170fe625a4357879b0c4229dc53684990a3e3b6c2138a74922f295452789170a3e1a3a10ec21d0cd224bc3578f75128525a6542847114f1250e7b8868f150a147c538492f94aa296c8cc8a4e922f29442388a548cb3173c891835104964e8c4b443c980760ea40eb86870cb2253a1d4d14b03ae173c1ed83a9128600ec497824b25de0f247b8866f0fe61eb448b8a7314ea29dc28a872692870ea401d86870aba250c49786cf1d1124be0eb83a90b9e0f6c8a5892e928700ec0eb83a90b9e0f6c891914b084e24be10e8bd70793444c5428a7908e21a3a1d4c1d700761a1c1d483c9129d0ea68a5803b03ae1a1c1d4821d17ae25ca48bc62119dd075e01d8943229619cc34585cf07b6092c48b81d7125d250e8a58673122e1a2c2e783db03ae4acc5eb894292d3159c1f683e515f600b426c815124fd24be3f9875d125e21b44a1c99d08e22642497c97908e225da48bc91700760d5c2b181d70ce6452c343824b230e1a2c4978942928b348487149438fe239c41c085cf06422a944ba90f50c4e185c8d280b500d22fda497d14b122e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec40f281e122ce0c14552805b25a52636125898c95774aac813489f9576227a5d1c565246502561a9904d04aa41543c3933b0692121c750809495c70d4c12a90550f0e121c9b48ea1204d29560ea8e3693af42e4991471f8aca34ac15346bd8d56487a32fcf371ee21ff43bb9201071d0c168918a5c84fb1b2488c827d0d9216f4182932a84fb09f42de932b0d2e150213ec6c90b76158c2de8f0d0cfe32dc800827d0d4516ce17e850c8a83150428244178cbe105a2a0c50d097e065a182c57b223219f401484bd0a1206dc182812c897315249b143f98d7a33e21b8c015201109ae8f48bd4801716cc00540759b0201d400540ff83ca0322044c34d218a097416e80891bea491407f86bb075e47fc1b88685063634b480f93d50cce208c85a817f0c3e03f42e7417f808e173a044cd2d0d0603fc862825d05ba4f548ff834d0cce022463180fd02fe06041358acd0b9d09ae08b84b882ff462c08e4089a3fe0b74341817f0c2e34b49dc83710112407c18d85e51c5902268ff82dd02fe185c07f90c504ba4f541a6814d14ba07940cf8089104505fe07f834d0d761084696868323fe04f416e93b917461b3433384af02fe09ac92e83f90fe61edc29d8a4117ae188c4d643f99ee21a3c7758ae284d73bac3628a45147e14ec3df871f245e241a0bfd1ff05ba1a0c3338107218a4f5412d93b902fe0b4430a80ff069a2e8c0a68a551d6e462c366861504d63e4c56683af24e214bc796426b8d9a00ec2e78ad324e214bc4eb83af1c9105fe8628d2d0d0603fc12e82dd27aa47fc1b8834d016202d4333919f238239bc1fc899b03ca061c02590b50b9d03fe07f91ff0a82057e16e918881ff0d341b891ff27721ad4862825b04ba2e8c07f91a1184a3b940bf83b9056e0b447d490fd01c6057c01d925d1e46086421c804d1c5a185c31393691cd249c42978a670d1e1fe4370826b0c89057e35a91a115a649c42978c3081ff0d341b891ff27721ad475a82dd27aa057c7378013005229a434280fe9d6b3e8475a4fa59f3e00ea012c02525c24cb26cbc1c71b2d3e1633d92489a87188c950498d9ac20d3c4c8825520aa1e1c99d8e591b824efc83d898d1a860e1c7378a6891971a9c92490628a0f19ec7c244d5849609542e784d50f06141a3ecc67705de232c3ec4e378a2e38da7cac4b30a5219f492092c307ca4c7c89f4bc38d063edc16e90169783182c8724661978a2f0c2068bc08a7b1994330853c8317062c1ac459d8b3a4bea766d30b140d39fe10b821500592fa618f867f06512f366098be904762f3273ec0db23e917b615883030bda179417b83f29b5b0a4c11b8f949b571a149994da98bfa4caa397c1f70e5e08dc9db4d4fa3623d7c2e74ac5a7ce019248ec50b0a1a12ec76648f3923a23cc0ea8ac49a9b019c03280b1002604b25d5c6b7059e3cd46cf828a97232ff4551cc030a662e4210ec6ab0439179e27c85e69057105c80a882a94a32eac2058bac82b3056452843c58ab623ac1e248a39a36017473e415986a2157421888a302b216745514d4b8c3a1d648774b898c1a4e7a4ccc7f30fe21edc738899895e32bc43be435fa10200ea027c44f0d7500665c4835f0032013a1afc35f16a931a66d48d4d1a9e31a40608d4a9b5304cc6d68c851b5203046d5496592ca40325dec0c71f492dfe6078b5f02622dfa5c6c067124e03849bb4b7b833e39fc0ce41f183e2030c7c14b77977a2e34815813116f608ec5bb502b97aa408611d8bf0971b30ec0988b8ca033467c21c444b9e66112c033500780ce03949a65003a3563fa2270c4b909c13fde2068bee9ef719fc9ad4f7780aa2fea1e5cf3326ea3d541e54f758d6e1ad430f819d036a4dca7a1c4810c5d3cde92e83829e4b0a04314900e9e3319549a94efd897a02bc2878efb890a162a0fdc1fb05323502646c35727f531d663a8729081232326fad10d237a0d12117c3e307d63cda094d301005a085c2e54059825237d402c822e9dc30fb42e74207842a081a76ec22902193b2610a85ce9d6731448d74ead8ae23bf443c4ea58ab6470a71bce37213939fe0da81f09cdb15b476f4e379df621e26fac6851fed36962188e2c82130b840844d6b8a4e13725dac6231769359631189b295df12ec5774c9589621ab490b8f43192a0f6ca0d4b31966244a2696c2dd2591344631186030c52344268dc6231a23445c9504d0f8ae2477a662c66b1431328685d8fc698f34a3c2e44c478402311a630c5c90b9601344114c4d8c464faa622c8c126a930761f183eb1b8514de2588536982315b4286497b8d5625ea5e8d1cf09452ebe33f900306211af600386bd04d2343a5d4c143147d2e9609581bb2626423a5d1c2dd06e231125a9cc511c6d2c762b38117163a4e4a1ecc401085e0f841ec4b2d885e1d0257ed14918292be616e904c95e32d3453f8c1d1dc12bbe2188ab895db41dc21888e88a47148c93242d385a63a949d84aeb84a6238256fcf331e822b660728464840f14b416f820702192b46248802c959f159499d83e1085e09ec23144298ac24c6c21480c8957f19944114abd8ad2024c6fa4aad84a62ca2552ca5d07ed2a8e75986170c3a023437348e991d2185a542c42f00592a0e04b83570ad247645948b872186066c1278253202203e416a9147233a1192528c35114a123862ae8b7911c1) (ReplayFast.packedGroup 6 0x171c5648e7e87bf003c35d430986ea473215dc68525c5095e12b9222857319ac4f4429d822227a2148c787042a085c0ad843700590a3e1ed907c83bf15b447041a3896226620b7c8ef17ad05b610f800082d741e478041698c620a3a090c4b11515035692e80d482371b2473c40f3a236301a077cf5f089503960a187ee81ab3cdc7b887fd0eee4e2a066c1b92741032e1b1924281930b0415f8952815700840138874810f003c4748485234a162472880c9049e409a042cebd0b9501565ea9021187500be8d084a28017367c30c400381ee2dca000cbcb00ce03340058def1d6a36740728deb0b1e11b43bc80cb00da015424e87a30f421e9c375872300063ba40418001006214fc6e58bcb00c6377c15c8086800700bc6818eb51b3a000c058816702d603ca02ac0e51bd6110c02a8de4805f03946f5800b1bde3ad46ce858f08da1de4065802f02de02ac6f280551f02020a02ac00301ca37ac05a843b087e46946f440038016000c33280e51bd614c402a80851ada153c35c855b01aa326c0b5816d1b3a340c07080e71bbe03bc024804b199a372c1468de504d2110c4a040ef800614c402a80851ada035464d816d1a0603ec00585af1fad035600580030a6202142d78d6d00aa059c06d8d9d02d2340c07d8120810b0214066ccb519350216001805502ce0414058815d179603846ce816f1a0600f467d40559d6e000c05880551bc602146a2812f1a0646145e540ab88863e045a54055801637bc0728deb196a326c02a8ee9071a108a02ac00b1bde06a40728deb0b1e01b4236877901961c8439287c10f5215e424e86bf087e37cc6f48615053a02ac37980551bcd021608083090259002e5e580e11b3a002c6f384ed0a0237b40998d4480172cb46f280d90016326a001cbcb0006379c0668ded01c2367404281330a023512001c0d9193601b40708d9d01c6377c0668ded010a03946f580cb01de3794001843b087e37a41e78545270e12e42988d6d02d6068c06a814701ea199c2818d4481ab11ac02a85911e721c347dc87210576077a001c0e51bd611ac0708d9d019a37b4042877901aa1e943d187810f221bac00180d9193603846ce85a71a06032c05880830e8e059c0b5853101e7368c6b640ef81c2367406c8c9b01ca37ac22183fb01a9033604282911bce32d464d8bcb165a3794005c0e51bd6038c6ef8e3700aa03946f5846b088603346f187790196002c39a858d117e1272066c0e11b3a038c6ef806d219e1ba4696400b81ca37ac22183c108d601543bc8531001635b42a485731bd1002e01980e51bd6110c0708d9d01c6377c3bc80cb02d6485406683df052a03bc07984c51bc6340c005803d02352cb68d88bca917f1e943c08e908e8f032c05885a7010647dc3a3429189da021614880848deb13cc2748d3a852337bc0728deb0b1e3ada042cdef010a379c65a8c9b1d6e3a74036805501ca37ac2368779019606a4148853f0dea1e847a7849d179610fc22180e31bd237946ef86411bea37c2148ce9d01ca37ac23687791796038c6ef82911bba22fc3d28781170d22fe3bc80e51bd6032c24e843f167110f629891a4810b37bc45f80851bd22f2c0718ddf052e0a4467c8df2810b03946f5846d087a1e8c3c886eb010a108e6ef80e3179502160728deb052a0a446f18ddd196a326c21f80851b96080c2118de5009a2f2c0708eff165a3672211c423169614c42998167192235b277fc0b5015a0f340168ec3114932d606c8bca887b1de40728deb0196127421f843d1936379406e8ddf052e32d245fc0ab193603746ef80e51bd618e43208df31be2178c9b440ab81ca37ac6f7846d0ef2032c03688bf1a8a01440d980aa917f22fc75bcd9d1d6b03845e54cb58c8237cca018df0917f37bc0d4806d01ca37ac2368779019622fc055c6f301561e84298849d087610fc65a48bf83961de407288bf09ea16f271bc6391be51d1e68187471bd11de60728deb0ef237c45e580e30c82377a65ace9f1bd11de671b80e51bd63a74a0185e31bca2f2c85580e301b237a465a8ddf193634b4374877908493a766f980e51bd62f2c07186391bbd38de0728deb1796379c20391b11bc937d630a8ddd0b8e432c6e54d2d810a3d7c6e5474782ce05ac6b680f90e8d33e630a8ddc970f4d2459cc6151bd103960728bca965b169c6814a65802e00a401584910c32185c53282a91d3e43e215ec76f05792ca633c83630c52490a1d7c3af03312bd62188d4a913f055412a889e95d749f47644aad86ae0a34142809115d5118e04983eb08c51df63be878304a6421c1f58810954b19fc7e98c1d25090c168b98a1883c70d5c0f190c31dfe03e455241e3860a2a94452805b03c615a41ab86bb0cfa1b3a552caa51ac2448c73f8aad00592a961f18b2c860b078c55283570ad2078c35d805b060a1b3a0f1d1230ad20d5c35d805b012e3a7400d916f049e078a182c3570ad2025c0ce9123060a041c0828fea954b025c2b4802b0052005c1f18af524d62f42182c05b1cfe476202dc569012e0d5c35d9123060a2aac2e5805b159a0ec40f281e122ce093c064842b22de3d0c30b43059ac2448c1ab830521863bfc07c8aa51652173c12993b2954b448c2e38b2d1cfd0c162b483b103ca07845c391670b8e093c3a08eb71671016e89180970ad20d5c55585cb159a)) (q (ReplayFast.packedGroup 6 0x25633787a8810712cc7b58527037a07a4769850880b704e4523809513da19dc02b80310106290c0a091c300b620643dd835320aa09543c3862708421b0c360835b0ada41341a4813d0a8628ec7b48a3315fe14a49b04139948e02544f6867700b620643b089ff06d61f6c361409580ae020c52192b70281020e2e9805b10321c1c018805706a6020c52286cb012a0c747868511148e24ac31490f706b60edc18881cb024a04e204ac083148a015c01885d3123625744f6821f0002016c3d88353143a1fbc35080951d4a354c9d68a3b120628cc25684c8812b00c451484a3152237ec5e984ad1a420192041c05b0ff219c4423405b92ba02544ff8083148a0504521805b13da1b945234095810629140a08a430bfe015c02d89ed0ce61f1c01890550496189c4ae821f03fe17743f8865b0eaa0bbc1ad809515c50506522805b13da00c4442895d0c16321c3f9875d028213543c38743131a0a4425e84388283291c4ff886d13d9016e522805700624ee402d87a11485016e92e80570062174c338805a810700c402b835301063a946a993ad1476240c519814113da4ee418e89ff028604745ca8c4f02c6336a0a0ca4700ae00c41a993ad1466354c4818ea514761b2c4428141148619ec4c6861113fe1a8c1b585111a7d05065238903006222144c689ff02863bdc91c40839452257450e860d143a1884370879d0efe0f6c7e98a43048e291a02bca47010627b433b81db13fe2abc83c8a0f028e00c4130887f05e2399c12286190c4e015c34887f70fb1020e52380831452188416b81db20f20bc452389ff0d5e020c5078a290c4205ac57b865105b2195c0b081411e3905ae0ed9079148e27fc0418a0f14521884122895d0c320b0c29f86270c9a490a0b0c421028e290c34181db20f2291c4ff86af010605ac4818a290c42283c33384af02c2189c30c824503f628ec25a8a330cd64ca44ae41fb8286439c84a416183b641e44ff816b1206051c52181fb018e031421a862b070a058451d81431b0507ee04191dc83b7020c0a38a4314521884018834f20aa1e1c12a8743148e189c0ed821d148a19ec0fd82dd243a152c8e041fb828e290c01890550c4e283c0418a290c4205ac52381db043a29143558787069e22144f68387035e0b9440a8c8b1466010c30890611cfd076e5238a0f06c60d920b5c031010628a43108a0f049628744ae82c317121fa43bb816a8107020c4ae41af908a4402090c7ad0f6e0482041c0830c1a2872041ca0f00622214523808313da19dc4ae82c31566032c3b786270eba263430c91fd13fd020e52381471486221404181af148a076c5528a3a83b7291c0418031110a076c4c689fe83b707ec31382f1141e00c44ae82c32486195c0ed92e485e30bc450741fb941e00c482a8619240627fc1228a3b03f60bc63ae876f1e0225720fdc0310666076e0a181e3120506be32f8a0e828f076c301895c80af440440a875d1afa06bc73388170eae0d8c0659335258a0bc4069805701ea07ec3a285751e72074c0a341db948e283c0ed8827186e0d9604189ec83b7076c5238a0f01061e520edc8190dc2205c3ab8a47141e00c444289ed06c628741238a29131a27fc8e9895c810700c41ad8af920f100c650e88bf141e1de45218601139626bc31187a3148a21fc4418a470d5619d43148afd16523054674835b20f20d9c1b289ed0fbe1f747f981db03a60b7490e87491ce20d4444684af1f8e0d1451d8575048a1bcc8c58e6120b21ba451984ad00624a3404148bf92ba28744d782bf0ef2290c3d18a45117e172c2e785a112820c7435089ed170246c410f8bc917aa4cdc8f44941917e172c3bc894112562e024a0c8bf0ef2173c2d08a43236233340798fa91d4122fe3bc8a430f46291479191ad188e22fc99b80631282000410f89ed25b6236a4a0c8bf00c64cdc3bc8f23235a290c3d18a45063a27b410f87ef0b8e4ad245fc9af057e1de452187a3148a22fc18e89ed1ebe087c5e448bf935e0afc43acf5f17cd1de650e8779135e21d450782c10f4629143088a470d5619ec442895d0b961724167904324e62c9c19f92d30c4e346a43ac7a3148a19ec3658875063a18442e586a3231e49cc4dc48758f46457c52247ef8c0e17445ec47c18d5a4e123d4c68b0fe61fe43a486e10f4f398402e8c148f4b3bc490447a3935e291c291925b176912f6523866f143a2574307868b0ff21b8425e8a29153a189c53244bd8d0e00a40f18681080212f45a9904a8f431e844428621145235843d183e314e91e8e6e18b95267239fc76e47a1a4ba291c7b887a30fe5016e4ff868b0fe61d743d089ff110a188451493f100b635841e28215120628ec8a2814305b2370c19a824526751e8e4ff87a18cd2337216bc2d714891e5649a895c8ef318344ae4747818e10e20fec6ad0d661d9462592e5212a15d40fe8d4085a71adc35a82d28e6b0a4426a47258f0636942e38f9316991c8e15f82c1130d1c8671882fd182516d62da90028a5b09742964129a1a204a2386cf3300ce46c456c46eb8c063882318c6211711169e68e86a11a5d16465f386a117e515e61618b888ae71b2c1ae45459376335229fc2c32755140e26981e9091e39b225cc56120b9127628693610bc61e52236c2f90649112e024900a88873c8421fd2970b95108e11c8b3c87f7) (ReplayFast.packedGroup 6 0x640438e5f01320e6c1d2867d1e1a2bfc0608349068e199408092d1013e43ca060c0991e1a021c33e80d10cfa3c347d087ff0259021e72f809907360e94441867d1e1a3eac04380c101a206c42e781130cce004c1f584bb151a04b20d8c8830219044e33e8f0d2246173c2d0893103da00b2060caff04a20d1c332810125a2173c0db8ebe810f316c7d582cb2246021c060820b0219030633e85cf1e1a448c2d089310f41021e2e78f0d002a004c1f582e70d22021c28640999132026444189930216196a04cc8830d9619f472f8f0d018202640cb8f2f23990266786867d110602640608079004e004c0148e828183042c06887ff02250266441810b0cfa397c786809915fe030406881130cfa1ffa089c197025a02c403386f70ddd03463328101279206c496840c1869a0d2c69c83488133042c33e809927d6325c0988c64817b12ec73740998966422c28581130a1100ce0f48e5f1e1a00cc1188233002a009c01583710166030c0638065025a10142868279003100ce33e81e91e1a02f4019888501a203041128099052b12a49684099808a3d447868e5f0cfa221425f82eb074e0d4c04c80b105290bae7868e5f0d960bac0cb8f2f07710bae7868e5f0cfa2214286801901b609e2112c0c11e1a19f444280d10f8e397c1d281c58d96037435d874f0b9d03067868e5f0cfa221406880c107560bac16581ed25a20a5425d84b3018a08940e28b8f203e30ba0e2c019038a2dac2de8923121a197c5c542eb9e1a397c33e888501a203041d58fa103da0a56096801883db12fc25440c19e1a19f444280d10d961a8c3e380c1052a0bac28685050cca07b2175c67d1e1a22141759043200a0062175c6cb0cfa1a8c2e38f0d225e003c89e8ec9042e0a241dc8e830556071c1c442958cfa397c786854104f30e9c2cf41ed8cfa1b2c7868e5f0cce12fc09681971e5e030c18483b904f2427a060c88501620304081812c81831f1c00385c70fde2d845b18b6901822d9a068c00d23623ccc03380651ebe249c05880e1002604b43ca8237019f339467f813319ad00ce33e81e91e1a014c3f0803280a7314408e8405232612cc98c403383d2122433e8f0d211600cc27e8501019e003c0298f0d019e027c57f90ab0aaa48a43658f0d025a065c06282250d76117c2de856a819f1b2c067812d032e031420282f32281033e0149043080a3ea43e3409f816202d43e1812c80a73c3472f81b709fa122485586cb0cfa014c0688099013e1da406e9041019d06de00980170363389409640d19e1a397c02984fd0d9619f400780cf059209dc84f40cf877248a47974053875606dc0cb80db0f8e07b400990431f0e026a019c1e90912422c05e80530d96397c7868019073a0eac5bf87c710420a545b48b5105d606c40198045242639f47f28561095900ce8558b6516c2001c067803308820344791901508be2d9c2098a6c81a3098440780d108ce2d9c074822489131b2c33e86a31cbe3c3474b83cd01760314244862b0fb204b42e387c7075600623ecc4bf24521422315c3710096243a05ec67d03d202f431591b116b102f633e81e91e1a1f6405e8b59110b1e8c08e40bd801a3ccc8c28f5f124e340400380bd04d233da3ecc7d90fc3019c03280b527cd1f663ec8405232603145ac811d1e62475a3eccc5116b11f4e6848d0b08263412272d1b1230a139237bd1e7026a1f1a33cc4bb12222a6a32dc7d923cd0bce7d0830883d30bcc36583551e1a177c33e86a30bfa287c7ca8a350a363a14515849507ba107c3c4878f0f5a07a43938421147a157481991c9094630c22efc6cb27e9140ea0e86f6862f1aac68840bd9a12001c68380bd1a090bce2e988830d963c346a982f3184a016c2519267039e37ec10f89f31a1e27aa179c2f30c52309402d852114450bce6a985030d9619f43518c250bfa016c2908a17043e19e424b831724c6196c3f087e70eae1f4c3e882f30bbe049409983f11822165a281c6cb0cfa1a8c2fe8f0d13e6279c33a86210a06016c29089e491071b2c33e86a31e1a4304732861890ff395472e85db1bf5211e3558f3d0f364582422cbcf17a920868f28bf08fdf249c07480188fb31f1c8f2813116e91f1e5ab8b5a8f77255415f89c68f63087c53b423b8476272a3d1c4b3227d1e869ac802c8f2b31a46d78d51025e345a11ed287128d08ee28b897d0de108e611d82391b3608f46d04239847208dc6d8423b9b2a364c11d8d988eff46c48c2908a8efb186484f936915751de699d8e5913821862030c5c9172a1a14630806100591d8694e802c8e8b078c3be4735a4ba1a2a383c2c308891b0e1b592768d232e848d6465f8a42146c519465192b20444472462b80964e02302d2b90d6a3c6a2eed24106f23e522c1ca51176d15d69d490db1502173a191c557064515ce89187348a971b242b940ab802602aa231c56908c5150e8608820899b044452a43d989660f6225ec1b9174910e61a88a4e87ef06ac9c743d1a63a2e8a1dbc62b07ed0e1e34083d086cf19ac2c1436580562b1a191d11d26f90c5e30188c285e3148494842ef8a36133216bc0b71ad10a963028322848f088c15241e98c424aba0edc2f7251505ae3119058804b4c0421f893f265a0b7401241638c460c5a0b0c351114d051e006924700cd050695c86b527b904e616e82911d89))) (q (q (ReplayFast.packedGroup 6 0xa7613f82c883d309fc03a832503d201e42b3800f04d6067404b84b3163a4e4c14281991ed609fc03a84a30c264c041d8823127c625544c78bfe83d307a4135c2cb00ea0bac177807904fe003c2b384b3163a0a748d9811505e6448c340826b12622a5c21342cb85d609fc25991b322460b2a135c075001e12cc3408eeb04d60b9a179c32705e60c24087852518010c261c0832717ed0bce193838115122fda177c4b305d646cc08a800f00f22c742b3807505de2cac19c82f31b7e04947e5837522624c448ac42f389660f948d942ef801e004409283cd25a2198c99f81c321610bae175852704fe003c03c85670d761e1c12a87430d9e01ec9e692d906e50bae89184d9022a09fc259800f00f22c7403a8ec90b9200b417392bd0c250a767aa8ea701b2066a13fd2410ace4ae403a84b30cfa14a489f83cd022a00cc1ef86c91c0a3bc47b685dc80f301d4259807715fe09fc08b811503020a74294867d2482142c1e6802d1de201e2165d21112890b2603a8324853b01d4164832505390b2613f811500ee045c0bc807515fe149c7888ed10592095412982e7005a0bac19192bd26490b2603a8aff0a4e09fc0bc8ed1185601dc08b800f030212cc144861d0c324aac6d98d73138200742c28308853b09fc08a8077022e003c2b386bb030201d457f84b30d9e0a74144861d1f561864164849b035a1a0475e8386853b003c2b386bb0d9e09fc08a8077022e05e403a878504aa094c1d982e7005a09d495e812284ff12cc9c983e504fd0a167e18ea701b2067a13fc1e909664e4c961856725723dac03a8aff00ee003c0f1827f09460a1410a8e7f0b8e04148e483251dd626e41188e8127c62552142c00f11320a140bd878525bd09fe25993930ace4ae403a82cb00d20c941d892f283d3159c95c81e884d73af494e42518cc209ac11b91e71fee17ea112cba9140507167cb828c8043008c01081c4836300ac1298294824b00b46e093a480f344247d540758d0a12cc8c582df05c20944085829d05d601e403d8aa1005a3c4421b83d3086604648da92410a2201d40e58f551e0a049428781bb1df9049609282f910b604dc38587fd0362288203ac6df053a462c16f82e100f22a84128807b005a0f4c08c92412752159c259843704f23c44007819b04f609fc045861900ea08942b682ef161101d6342830f00ea143a112d18b0dbe12cc03c829d05be0b8403d802d07a610dc13c82510232003c2b3819b04fe2a8492093a91e220894177c2f907661b3a112d18b0dbe12cc03c829d05be0b8403d802d07a610dc13c82510232003c2b3819b04f6186431382eb15423c44219808b094a3ccc8da851124821a142878f630186089417b885b05e62882112c27b0c32189c799827f06220ca483e909f071608945698a450b261f3c3708a2d153a2882112c5d30b5a089440292b526122dbc94a80d3000a0dbc5ef846b17c101e630e807906f20bba184c57d16e10bce92e822485df0a748c582df05c2187403c802d015e0ffc200918c85d70a9430e8079005a31441f08740854b01ec542429da32e09466908250852b1864234861c84a3094436f427985c20b7462488dd1ce90946891918b05be0b8412882951ed60b74342800f005a2b3c13c856d125e0de4270852909da13c405784850b923d7c77e859d03764bcc17b85fd0c2643e431391f1044a288214ac00f0966159c9c98295033909e6128918b05c20b7c16e800f096616bc13c85672726329c14acaa104f6187213cd18b05be0b8401684b304f2144475983cd22e109e61bc918b04f20be430282df05c200b45678f6b04a216bc16e84e109ea4bbc2e48f5f0bfa128c42d8a21170a188450b4279a3160b7c170802d0d0a12cc287838707a64e22128d18b05c20b7c16e8685096601dc0168251038204ac46e8387079a2f1c9c982a484a3462c16f82e100ee00b416e815d0ace4bb2112cadb144507a67b5800f0d9e1aea0e2c02d202604620dbc05b1fe6075447c41b1a4ba1a3a0c7c4f7211905163409124822705640aa934482070dcc1a340d1969e108c59d40cf8552201c14240c18796047204fc11d21b63a2c821409b81663e62043c52109324542029c053110900ce019809b1e1a1b2c33e86a3010e255c04f805b129e17f4310849727ea257c4b186770c524d1c76f836b0ada15c44a88b0112b5027e6128086813700cc6a980878d9619f43518f0d010e22143088052810f255404d8087013e25549078f6b12ae016c24985211861021e06092fd12aa2394365867d0d463c34067808701a2256428d87291d561502068c4b30529033e3088e988183255404d908b013f2564328851b16d1026e365867d0d463c3449391b11e6623942fe8955001a019c8c280651ebe1dfc26780b30162005400989590ca208b4096851b05de001c06787d31a2e07dc0c740338bbe00ca04cc7b91401021e57f85c30a1900ce0f486cb1e1a19f435180330216220c0438f5f0b8e422c80783050132087c85f8845215640548a087871e45026614e88f4810f021c04c800f038a027c04380990d9619f472f800f1e1a026c1dc81031e5d026e00780db032e3abc009811b0135027e08580871e66220c32d4099810e3ccc441810b1e1a02648f3865b013e04d4377409fa426004c0cb409981ba05142e740878216397c04c83ab001a) (ReplayFast.packedGroup 6 0x12c8ca401b812e0b7433f80a1000a0d440368071069647bc1a2801b05f60bf401e873318c621846338c83026632ac34f86a12342406474f91a9059500f604b835105ba0d1400280a100d601b4038803d1e46186430e8295090e3ed47af808d167d00f604b835105ba0d1400280a100360bec1a581510cfe01ac4bb803d233e00b201ec09706a20b7405091ef0cfe01b4038817f007a4dcc59f403d90c24aec83a901880370b741a8834b00e601b40388e07194a374c0bd8e0d007a05fc03880731c0e01b400d8ca4807b01c40398e0700da3294022801b803600f402d40a1812e05540028351014a19fc16e888d01460d2c1be82fb04ba497c3f280a7109201b4050869d239502865dc80a101a1029e2ae835126e6044a052c097000a0564435806b014e029451988df10c6228433589d905821af2052c0a510b9029e0aa937906a212d421c8b1d1ff21a62052c07300da01c40b5874d0f3e112443940a385ba0d44035806f00e601b42ae934102aa0df41bd8d7918e20d2c21a8d8904ba3e2440940a185463e3a04bc00510d6217444b806f00e2025c4ff90950eba0af442a4097812e1dbc1609280812f01b4045c0710e9205aa01eca571c11006e22890a4800b029400d80a3112a01b403980711952092c0028cbf1e8e0caa002c073014601b400d8005199e078c01e824b012e332c5858b0d0d7e237c4668309044100160f180a5007a092c00d80a3112a059404b807300da332c8168cbf0cfa09fc002850f097e39d497f92a3191e33242c7808b11bd0016039806d112a0594635807119523d8405080a900e601b42e985ef000a327a052c03d0496006c0518895018a39d408390d31fd5028e051801b012e2a3c125803d03c606c2051c67d049600f430a80a320d6029486984d10ccd029604b801b00de01b405340a3812e092c30a801b06ae01bc03680a30ad24c0c05280a798fe320463986bf112d02961ab84910e32006c03581b50296061c01680491505028e04b824b007a3a7c0d8801b18d9025e00d806f00da025c05881c1037606547a28b36812f00f4125801b1df619f444a90d30a8e199a01ec89f03c609fc2ae801b06ae01bc036807110d6029c01e819b18de4c0c6398181112a01bc0368497086a3c1463d403d80e6029400d806d029e01c4654906b197e028c6479031012e00f2053c06f00e2232446f89ff1466188435590950cd63f82051c86b071a072c00d80a3014b126c01e40a38aba0d5c0cf807300da32c479f8b48812f1524035806d00e601c400d8ca9049e02fc2ae814f150e02469b98b48807b054c13f855d003601ac01e8eef049e024201ece230aba40ec25d835700363a240a9827f00da0244129861523ba00f45438b7b1eea4a9417380a305f232bc65c8639197900f62ae903b1c46477421b806b02a600b425d8e89029e01b401e82e7012e028e9f6869f1685025e03683f5168502461ab828b0512436c5bd408b80de01cc03888bb11aa27fc51990dd2129006e04b82610142028c05280a700de01cc038801b0116092c04888bb119223544ff8621212a07f43b1864f20a50246037807300da01c4184879908920c3c45a408b80de01cc46f88d9119a412413f8799209e234a00dc01b0aba022c048809700de01c444f886b024a062c6b78d7f04f609dc15593071559062e24c84971179049604b8125092e06064668361115504961ab806f00e601c46c38d6f04ee18548e58d751b1e18dc6bd869d1b19024685487308117006c04880971192188444f855d11be022c35588bb00d601bc03889ff212a1d9440e899f111210dc0928969102215b4534939111410496037807104a62c54359408b917601ac0378073162e154c2a884c3098215b40928c4b13fd006e00d8181029e022c04886170c3a094c37388e08303006c0bd8181012e0984037807300da01c40c5816505e60c243cc8449116a2334187c8ab118e16fc84a430980de01c47ac8309116e236484a88ae86133d643da806f00e601c4839853b20de22c2179c0a101460294053806f00e622ec46488df11aa27fc31081fd163e2c4c0978b1083171e1c00dc01b0936024404b818b11c210d410291dc8317126c04b818b093606c60b28e9f0cfa2c242879019018a13420c5c09703620244035814d02a23d6c016401b831601ac04880970036173c2e58253079e1a6c57d83ee83170624744417d924a0bac295886b10ba229c1a8886905e621dc0be83510ac61b2495c8f110316064c0c185c51d1e2252179c6af0cd601b4038816b0c4639ea175c2eb111e0bbe295803285d70bbc447887b05d600cc2889071022220c41798d5310e50bce019851100e601bc3d583dd10dd0bbe44786cb00de01b417581cf00b620c44378111010e42cc0ba42eb806614a443b42cb911201b403882cb05d6326464e86150baa328a165c889059601b40388cad0c2a1512175c06d0bae176466386150be10b2e039806d1986327a164c9910ae50a762f28e0a850b399c99a92310fed09ae2b493e908ca024c152424986ee3cea0f4c1731061056e00780790a4e3c447b581bd09ba0f940f4815b01f64b9c9ca8249264907a68918e7f123200b203cc1e900f2159c007826b033a025c25992c3163a4e4c1428f6b04fe01d414e92ed09463bac1648ad317fd0b2601d827b0b8e0fcc276905f0529)) (q (ReplayFast.packedGroup 6 0xd4401d85cf0ef20f8c12e83411c3d09c63108a2484df4bbc3cd406b931a01aa133c20f0f4d099651887c11355093e53d87c1137908ee4c78954846b188477c40ab9b9a02ac4738cae8447184c09442219e523f7c2e442099f220a520fec19b2322067a0fdc35503ca3b9c0469191030d07a62ae8acc812f2f6c04b41db844636ea0c7c18f12a5072633486fb0d1e1fcc52587f11ce2222c3a28a2b0c4215cc66e8a00838326c431181c10d56292a0e0c6690db61fd40bd41b186a2266a0d7c6110cf6468a0d2d3ff0be9063e8e289e2831710fc7c8418999be00ea020c6870082053a0c0c85b0ed622020bfc17b0fe64974334879b17ae1ab4520417d82f61ff43bb895b05863e2c57c89fc82f749747b88a2324ba14943474175842e358401d417394460dac4fb4005800a06920b5c0050da5059600286f2829f1a0c04482dd06260d6c9059189029e173c8d884fd059e39dc0a58be6829f1a0c04482cf05ba0c4c1ad920b231213f473b887502971c8c4e882c3129901060448041059e052c0b2814f10e9059689180410076173c1f58fa5045224fa0a9c7ad0f36131c31188f0829f17942f4868305ba17f4821912d1ebe0cfc4408c070a222c1c3198b848083288404487ed059e053c044821b0bfa01041ad815314260e3c3b8873b0481054e1ad808916422c8c6ae898480830b742f28683062a17a411491230c2e21d4964932d09ee173c74780411705053e16787ed05ba17f40a789cf12960b742fe86830fda0c4c1ad838f0ee21cec0a9820f0485054e167894b132633320a7c86516422c8c11488750b9e25c451683eb2659052e510925d1a26288c4d3866f24a9033e3cb80ce824b08d473282090b49044e1a69273068904263018d42820f25fc94989c881f342ac9c491ac81a316445f840bf801e0242055cdcd04ca099c6e840a787a601ec0538a970b9502a619d83370391029e2269326814b0be4080819681473ccc1a9800d1ebe0a3204bcbd91852176c620408b83ba28ca03fc105267101ce24b86210b9e172c1ed85fd1d821be48944071857e228a025ca2d120e01fc4d9403d873a07ba00dc0f916e50016002801b0fe6025a00dc01b012e001200dc04b007a1c5c00d838b00e2015c03c81e880e3006c1c5815a80df15940228abd14de03a43b58bd080db18741f48f9080d715cc762403d8fe239c401e804b000a01ac43980730e8a225a025c85d00da022c00d403d800a10ec01e803b0e92083c051885c807b10ec025843b00de1edc3ae801b00d601c4433803d1cce0a44434406f88761d7400d806b00de01c409c8869212a225a051c06d00e209c2050c16501560ea200dc0050036025e39a80050cde225a039c7b7007b01bc039803c812309544c6877c809700ec00240478cd21e6c9fc8366807b21dc7b4887a803721ac3f9874900da01c4424803d0036217201ec8970fe61fc473887b70f1e0014035806f00e601b401e805b089241cc439874510f500f61a9800524ba1b3473c8c5910e5006e31182bf04dd0016175886b00362174002806d00e20b040b5874b0ee635da002c0051061006e44b801b00b60bac435888f007a011c429806f00e601b403880910096025c1b0909503f61d8c3ae84af0e3a1dbc0ba810b09be3c044284097911e1b24002806b001e1aec73c855f115a095426a905526561df409c85e3231d012e048806f00e619ac7b487b5001e08840254091808e21ea025c88f023621ca01ec0050036210404887bd009600f2048c88f0d92011c002883d00de01cc7b4883b0abe0f7a01ec005106a0bac41c8763103606bc01e404b808e001441e80910f7a012a048c06f00e63da403a883a8097223c0238763007a0d3c16e811b1d89006e023800505d601bc039804b1072210c41e907300361efc41a87770eca00f416e904d06b63c0a025c897008e01bc039804b02e61c543da907310f5011e44b804700970bac435404780de01c4023804b02e61c547ac90951ce21c6c3ce888f000a01ac039806d089202444c8899d11362a9447540918ae622aa025c2c9000a011c41b803d0eba1dbc68f404785d621ac164888f000a0bac023876d13fd011e0378071212a1d743b78361111e0014175876d1e02215201ec00505d601bc0388837212a20e2002c88f05d605f402d886b0142001443d8867112e006e1b1806f00e641cc7b79322800b025c16e867f0036011c1a08005103e063c4654005814a025c16e867f0096467c00d825d00d600b400284e71a4d001604b8351000a028c00d80470682012c05282dd0cfe467c050803d04ba01ac01680912576406405482cd10d601b4053800681530b7433f84f70d420c6c71e81da814f029c6498cc1071a32ca053c23b026a3212048c0470096006c04b80a104ba01ac05282dd0cfe467c016825b2356389c5f290188097006c04b804706820534435800500e601b40538cbf00960244647404b80e601b402540a78036025c0238341007a096c435800506a201cc0c4817b0d760b4c0538e351b6a0e3470c40a78d3a38b2023c06f00e6011c44a8f33172d011e01e809705ba19fc0508351008e06740ca856923564062023c0a5012e0b7433f919f00360974035802d008e349a052c03d012e054408440a38ace00f495c404b871a0b3c658403d812e006c12e806b05ba19fc8cf88a5005a) (q (ReplayFast.packedGroup 6 0x4ec10e85cf0b92083c2fe895b0586090c39c873f0e921fa43d389ad03c618c4513421d820e19fc33380fd043a17f48d8918b0716015c4ad82c310fa041c09d8a310a3603441678f35255615dc7c181e300d6065476c8e74843b0f6c083867f0cce462c10e86ab148108762578057027628c4842851b03c626b43119114834b180402b417d8a42015a083c95b04f2290408389eb05864e9c51f4107820e09e44ad82c3147e05ec3fe8777071e0d6c0be8a40820f26b451f817b0ff21b843f9874924ba09e408382670075041e51f817b0ffa1ddc0d2810704f20e3c1ad821d027509e60d28a0c843b448c0bd87f90dc21fcc3a4925d0f4e305410786270b9e06240918fa50c32307434181b111824b8a0d2c13b184a069451f80570a4600c44ad91f9135906ae14a90ef0e8e352a0d2ca3f0276290461281a51ee204ec0f1805b144e11c402b83dd00f228c20d2d283147d05c67b887f30eba21b20b4c49500ad052635586690fe61fc43fe879b1ce21ddc9c591108277015c0a4813b02163dac0b4413b843a28fc62a8525034a283477987fb0e1224040e9813a8293240410e81a50daa283451f81d318aa14947798a410fe61fec8bd91830e2e1c240b88137035603d418c814884db2da4799806500ce133c8038729002602c49cc421d82d206944c4831f02d2256c0d28a0d1202074c8f687710e0a20b451886d50a3604ea0b4c1a5141a2904480816913fa016c67587750fa208744804169948209e40b4826d0cee0694506895b06c60b0c1099243147a189c33e816c84f309b44f5416984da27ac0b48901147e016c64387fd0eee06940e88a0c82d3240413681a5141a29044b68997283e26541b186ab03b205a48f9426d9202069416e827b04da22e403589c884db09ec13c89df11ae09b213cc2dd04f23384035427983b20a0c13c839685070694083427b834a016c50681d91bfe09e63ba87d1043909b616e806a834b09b40d28a3f02f6290435587f5283e4e144d6426d84da069451f8a410d5605ec3fa941f1f0e424c513426d84da016a13ad12309661c7a136c1a5147e240402b817b0ff61f4404342478e320a9210ec08700ad0696019852b00b600cc294805712020bc45184173804e005438c8a5b06b1043e2ff94088213104c02b40cba4ba05ec90c841c80c318dc31e821c80af09b40848a1f0506032c02b8109143e09b425983bb10e2018435a8fb72459018602b8109143e09b429493f480af042450f80cb04da3db40308057208609b47b692b70cfe18447e989551a9e0b3c8969273067e4f8a02bc26d1eda032c95b8061172a436c28386b70d6a3f4c026861100ae08548938d4f18c242446e186651fbe08842f98fad04f20c2c8db81990e6d0186136810f27ea1adc35a80cb1eda3d7c7e9804d0c224adc33f8b9521b601848e8901722420cfc0948f9d0f760b3c410406185be40748938060821f09b47b680cb1fa6013430892b70cfe043c80e82f7001e08848938c1c821f013499882292671015e0b98057021e09b4065855d255a3f4c7b68611154a110a02bc10f019609b402b817306ae472c34e826d1fa6078c21f8fdf210a3f8c2f6930482e7043c13680cb00ae0c746628d1300b621c447d8a07095a35c45528a1680af032c084826d00ae4adc50f405784da032c6628d13021e3f4c7b686110a0e3e1402686b50a224ab455284a324fa3b6484290a104322f0c1238d470c3a3d7c2b6827504f632340e5805717fe2f9c31f914e819709b406580330a22043c365867b13ca3f4c7b68611087e463c1ed93dd080213a47ef8a2300b621c450c8a9902e6275c50d8ea52475032e5038a2313ca043c4aa867704da19ec16180cb0c4e05b630881a4821f287c084ca2302122554087816c8123448c1a7824b0121043e13681092386043c31086290cea0a4450b82cb1f0e016a148c26d021e18846a98a16821f18a433a810904da043c14880330d96470c28882cb039e354c50d92671a1d0b2e13680330a22344c47d852903aa33147f68c5f142e156c50d429192aa04240b6c5d305223efa087c16d0212174c136895500b6249405f829112aa043c10989e4817f448c05f416d80b609b408489550c060d4c36580330c5219d42e98f87185624945758cc5060a0474833816d108e0c744f241098ba609b44d38a230cea18a44aa8317021203e43ee8e710d8215b486f8cc4857b18a4944416d843e05b43508d0c8523281c49a835b15f23b32146d26700b509b6510828d02f60a443f9405d9a86017413642918cd2344c8a1428d94420a340bd87f11ce21fd48918669134e0a440ba8a23057a281c1a982cb172a0b342e7803b1f4a1d143b042cd972a05d40bd87f5224619a410a8e7f1046100416685c707f60d942178a1b1ece285a166c40124ba1bf49a5862715e63eb2165c28d144205ec0ba87f11ce2448c68993f1143e184c10a8fc70b9215b42d080752122421450b91710a222ad215ec38b144205ec3fe87771d9a3c044aa428d92aa28844f28c87051a1fc473887f30eba1fd45108669134e288c14889f70fb61b0a148d1231a2626348498a16851b188c689913885170f2457041c18df607020c7c6870642063c00041c1a4d207040c787a91342087c49b418b8d0e4fc4309818a851315b4257853484ff0b8c5924277a6f23704409407780ee) (ReplayFast.packedGroup 6 0x4434386130246011c1a882dd18c2080c12b909e80c325ec334817b0fea1b6c311893d129a24ec06a4047808e253c4b1895124ba05c2023c061008e016c7c3810e80c3011c13c805b069a19a4126803b2566083c4ab8963126e23943558b3304e62f5c12280610bfa0d6c0894279808e309402d410f92ae253c339806d12b24154313925100ad011e4a980470d0e0c844b1894f04c2448c1b1810f12be09e400087f7050644041c182850bfa00944a842838c4e0b9c0ac404792a60c244b9866f00ae011c304820f05050c2649b80c90c4619a435e896284a705ec3fe877700b627e467588fc82af094c3c1408f802610c4408815719da023c21441cf839e01c2182c54d00e10bee2d7807085e7005400b825f05290bc64d48a0913f2459451742ed8cd21e6c5eb92f085d70ba452f8a9e85cf19cc7338f070ebe18dc41f42858ce6205440b881d0eba1d5c3bb924d05090a7e1ee8056847f0a5c14f823e85c31db403842d39c5e376c1348cd285972e4c2998c188523299c02b42779fce1712127c47911ed07f662e859683033ed477141638d0a3ae433341498ed606042e38e8080ef0a4402381491ebe1a1c19280570c1e01dc036820f0d1e1fe4600873d0a5e090c0828c25057e04749f58b5c8293015c29280570c12015c0a489630d56058c49b41498d1e1fc473887f90dc2212c4a7896302922a743618957131a25420a4c963129e189c82a817112a101de02b807704c21824148868f02921fcc3f887fd0eba39c43aa8777129e258c4a986732202209c142862702b341544a8414980ae011c03b86090d0e01b4193868f0ff21cf4082cf5f041e015c6008c05048614bc2e38613001e06043b585e317fe039631c8c0680ef015c304829100ee26945da8a1480ef0a4434787f90dc21fcc3a48047041e1e9c4da82910d1e1fcc3a487f90dc2011c10787a70ffa1ddc4d083631e0224da036c0471ebe01b4023807701ca30ac2258f6b00ed039603b8f6b00da011c225815b00ef01dc343832509460a345ff407780da011c34383e70b92184c03b8d2113160f4203bc3b707ce2d4c82180e51ad60b2a037c2190c2608148e8406d80da011c343805700f201bc61284a3020a171c03b8203040a3d7c1928e2d0c323a0485589110bd50416036806f184a128c8918567008e1a1c02b82ed0a4a0c9408b8115230a216c60084f509d213b44dc84f3040a0b9c13b8ef1070e3a7c9c4406f80f201b42b380470d0e015c193806f094604141768525022a461442d8c011372081417386cf0ea50416251832700ae0f942e38077040608147af8e2d0c320a547fa8e81090e3b0a03bc3ed043101be03c806d008e3c441f283ed0432011c2e38687064e448c10182011ebe0b3c92e8619052a4f8c71086270fae25941c1814a80db0f9c2b380470d0e00dc56f8325008e35ac1f3931d14fe078c2b3805720861c940368f2300e2039442d88810dae3fa4854807700de3c540fe407786aa01da072d31d1d8612cc3d24077859e015c42d888117ce123c288814b1db600c2023c0e500e200ec2e783db06be011c0f1914b0cd2015c08281490fea056403b89bd0c4625aa03bc15922960d7c02b85cf07b60394038810502921fc473887f30eba011c03b85250f1628ca03bc66f007606241af85cf0ad2452c6128a0b22020d8c59a862720b615b430c86170396091422684550b820cbc35b819b00ee27ea0acd14b06be015c2e783db01ca01c40828a3882933dc420d868a820b146437193ce81cb00ec2e587830862011c0f1815915d2082c25d9203152a2bb2023c03b2296448c2e785cb06be06241ed83e301ca1aac35686b10ca601c43459203020a1fcc3fc8627008e1b84937864481cb015c07285250076448c2e5818906be173c1f18dc1029201c44c6914b07b61a3c3f987ad02c61c9c4d54149878a1e0c901825d10222a52072d14b06be173c1ed866902920a4434787f30fea1d743d682d300e21c9c127867324f203944ee42d38b9600ec1e292030bc22bba072c8f101ca270a0a4c0570a4a015c1af914b0076448c2e581890b9e0f8c082868f0fe61eb41ed80710e4e1a1c0a482d3048a28cc4858f8706420e045308bf68293452c34787f30f5a01c4393875d00760b4c5198f87141629840a488e285a71a3c3f987ad00e21c9c3c58a38820b0f143c1920304a617840168811102604149b642cd8ab601c2165c057064a22042258b448523149402b428392ce1ea449c427b878a184c63c807083b719fc35241578b02055c0ed42798a864ffa09dc96517ed041e02b84a31fbe4d9a038c07112b604ec02b810707ba09e2083c107006614a4518427980ae04ec13c8493020e00cc28886210c1a107c3c4878d0f1e1f9c597844684f3016c17781068277041c09d8d53144d099e42d805680e301c4506421d86ae03ba038ca4100e20e2c08390e100ae016c290849900e227ac1b1893280e3041c09d887d00ae087433282dd05be0b8497782670b9e172410785fd12b60b0c13c8a310cd625c451381e3135a188c03842798ace4884739882f04321a6c2ba4267843a0b744fe805710fa041c60e8a270c42099c308895b147a0b0c5c487dd1ce2267c520426780ae21f460e8a27092a188416e92ef05c20b7c083813b0b963a6c30b861d215a189c45384a312b61834598421d80ae))))) (q (q (q (ReplayFast.packedGroup 6 0x27e457b8a088153016401480bf0d0e01740bd87f324ba2e541768621013228bc1298a088133448c111405d813200a402e9269008e02a450286af0b6e28ba054c059005202fa04cc02900ba00ec3cb8059008e1a1c05480bf01320c9400040a980ba1aac0149269008e02a42db8a2a81531aac37285b713cd017602e8059005223aa02ec0590052011c3439123123601747c3898d064205ec00087fd031e02643bb8f0106c22a4a02ec07100da00a4023805b00ba241448488ff034607fa02ec05b005201b4023868700ba292c51c81ff0a2a1fcc3d6827a80bb01c402c80d7029e00a402389e913f61b9451a405980ee016433780470c1600a40bd87f90dc21fcc3a487f50d0e19a49f883c5006e083c038826500ba12c434488ec80ef011c02c860b02dd0166023860b005205ec3fc86e10fe61d249f8820f00ba26d2022c2bf05862732020d1230166030c12d830c80531a1c89180770d062e54022803b00523bac97c8667259239fc84282951cd23e440a982f303f60102014c045007601dc01491230d060b7c02c8dc30432100400780a90076015c3438d4f065214940a48c00815301dc16f804500761a0c891802900b2086403a8dc30802199402b817b0ff21cf45ca925d008e1a1c8c38525020a058c17c859b070d016616e86650076083c02b817b0ffa1ddc3fc86e10fe61d245ca925d0cd2005c0ba88ef157201640548c250d9a245c13740a98076083c477804700ba0bc42bc89a480b30b7402b817b0ff21cf492e8047091e3f349bf92f702ba14e42928c2523c22692022c0770052448c0bd87f90e7a1fcc3d6925d0d0e05fc02c801507d605d40c48045041e07cc24780a90cca02bc1e1849f02a60fc402b851d019502be83f8071008e144429c91e1135626942648c2511d902a605783b70ac21a0c89186670226035437a815301520a743bd8129275d02a63b591230c3202a499041538c5a08ac87c411389421a0c09584fd093e0c3452e825b2641035625083b722461a0c06a93af045617a4629849e81ab448c0c086191b02127202cc68700ee00a405783b70ac2448c5ca804700b2035408985cf1f4a3074534802d276a09640a981f5237613f42f386170ef614f42268829110e16f20fad1230b9e307408682590ac2015c8dc861503ea04ac27d8d4f093e33b48448d2304a107d63bd853d0a1a071c1cc838481ab02bc5ca91230b8e035416f8dc3054a45aa06ad1230ac202bc2e38adf172a01643418667265a080c9c686190bc603540a9c4f70ef614f4094c39906510356148849f0256070c29e40af8ac22e5434191230b9210fc8688129212230745348e2d04523d949988f9d089a13e43bd9089065100a6891807700ae05ec3f987b7172a1a0c92e82e90ba600a42e585c9087e0de429280a121a204a48488c1d14d2380c7168f9103ea08a499884af1f3a01c42108d5b1c2237f429d82990e0502863418107202e0bdc110402980ee00a401d80a1042e02bc96482dd02f61fcc477925d05d902be014803b014200fc10b8017002a171c03b86831cd20a540579227055a4c82057c4a305221a1c29740a1805200ec03b80a103ae035410440a18076448c02b817b0ff61f445ca868700ea085473f805b0a4a2afc2008f0f20a100a603b8b95005205d405085e3040e2e54891802d045e0a9405740a1848e185a02cc5e504522b42014c07702fe00a402b85250d0e353c1a14029805201dc02b817f0a4a2e540bd87f30d06011c34386690652353c297808915de311497780590cce12bc05085cf23ce0f6c54090d525560eb47d082d101ba3a1c73a8b8f02a502863418667188a171c14885e309fa18644ea93ae80b31a0c577817f224614bc3328c1d08da31dc95885cf0bc6186406190ee805301dc02b817f0a4a0edc5ca80470d0e186c49384ab01be00a402c8113188a14bc8f3405980ee05fc02c8b95076e186c25580df005202cc34380a10bc6186487781fb81120ca2050c07702fe2e541db861b0956037c01487250b8e01647f486d7091e01c402b8525172a1a1c19490db0a5e02240fd80a100b631d476d890883af3c8c7d2417f87b209d202cc687124e015c29283428053448c44c8e7f0b8e29d2009c027002600a402c41719056015a06ad12d1e46380a030cf23054d011e4b1806101aa0b24023410f80ea01b206bc0710ae24154313810f01ad053e28a906d0ff61f443f987b70f5a25e2023c07100ae3df402340d5829e4acc02b80470a3e497406a8f70829f011c33786ab22b6015a087c51f00ad03563f8878b1ce24264038406192c6018406a804707ce015c28f858d0f162bc403840d592a21abc4ab89630cde188492e8cee80c325ec4ac80470a2a0184310895700ae497424c896324363b6c2b68095918a01c2030cb85051e358a023c05b00c2011c04a80751ad60b1c959817e812b02540bd87f30fea19a44bd805b12a225644b18c8b21264e144ab89371f0e254c1b080d4812b011c92e80950076448c09c92b303ad0256087804724ba448c4c68113041e0252089d12327e23e940c4852d127d043e044804680c3016c612806103c605ec3fa8669021e01c47b38956821f018402d81e30076085c10a9157064502564a98963012a24da030c04700c21a1c087811306520102089c2dd00221a1c2e58c6104020ca40a7410f80c2) (ReplayFast.packedGroup 6 0x11f41e68e971d863dac0de84b3048e2d04280890f014e0eec1828bfd15fe2a8a123c4b3037a3dac2d485b91e160eec4874245848a3c7c6024245980a393403480e10a4e393c2de8d5704161404722423f83460b3457481a9060a009c9bd4235853e0252117c0d50c8e192c31385fd1f9d0896035807700b2035404986ab0d661ddc0e98dfe8447049418242218d56024a02bc40700ad085620780568417103402b42098832015a103c41100ad0806303805683ff105402b41fd8816015a0fdc51b00ad07d624c805683d3102402b41df8a26015a0ebc60d00ad0726298858a838314c473a40718a9e01c20d5c55100e106a62a98070834710c403841a1886a01c20c4c43700e106062bf807082ff161c03841758b1201c20aac15500e10576260807082b7130c03841578aba01c20a4c55900e104e62ab8070824b12ec0384103855e0492065c3d70cf1023e1a68102810f1a0462b4083896e3bd203fd12314b501f6891898c80d7024c03f807d017e1aac06a80cb04aa1354164806b0f0e213c14a813900e2198c830809902ea17f402b867700b612543218edf22520d8c2b68c7d010602ba03ec08f0152024c06a808718fa01f42ab9187029101f603f80bf010e025404986ab01aa016c03e80591b72015a03ec087011e01fc05f809318fa1aac06a805b10ae1e7424b8357012a31f406a85171252233c2b681cb1c461084760844907b601f40f485ce810f01e40ab805b011e02a4049805900ea026402b8d5f0f92021a0abcc2b02b5023e0498071011e05d402d8c2b012605d40c4408f80fe02fc0498c7d01aa1aac03888090f7a1ecc38e817500b602a40478149815e14fc023408f80e2025425892dd00b204140ae830680ff35840f1809301962634047805b02ea01c42ad843102ae0f149a8807f0e61023e0f180cb131a02a46b0805901261aac06a8f87011e02bc038815d06c206040ad8c7d012a200c7b48f5908420a6c19940d58196063c0b381490c4202fc4c68d61012605fc06a808f00b5063e02c818b829218840f180be81ab0354038418982b6016a06ac0a90a6218840a480bf02fe078c02d80591f0e0574057836102b602540c08f690842187412283330eba1dbc06a8f8a83030d843df87bd0eca206c84a92e5048a195c1d0408f8ac210c41e2842d0342023a0bfc149019626340f18d6102ea01c42ad843102ae0f14408943d0e6101762b6805c82f702a435788030f6a39c40bd80710ae2271402c8517192905ee130817b029e4ef47e3417b88621e0c574820b21d905d60ba809900ea05ec04a41758cee05d40f180bf092e092c054836b2826163403c927082eb01640ba8f13015105ee0bd81e3017e22cc02b417b899a01620bac175015e15c406582550112213c04c86770d822064370898d012200941b480be82eb15c42c686ab00b20d3c1c581d90d9e05d47fe80bf092e08d432782550c6a07f20bac5710d56032c63e8235131a02fa0b7c029161d023e0ab808f005905962c180568097105c02b40298052012a0aec0290449054e014891e829f00a45244149805235920a1c02915a504a601489da822700a4395410f80521fb2082c0290d89035e0148a8881ab00a456040cb8052224205fc029145902be0148a12815300a45014099805227c204ac029146d024e0148a4c80ef00a44d940598052241a023c02912c100ee1a0917880632de40384029806200ec0238a39012a05ec3f88e710ff21b840148a3524ba27ec02c81e3144a09c43149035133e48fc931856d1416123c412805a808f043c018403b806205ec3f9809500b2078c01d820f0126016c28a87fb0fa21fc473887f90dc21cf43d6878f24ba08540ba82610052011c04c80770152224c5179263088a2164735862708de08fc162856d0352185c4708165084201c43748449168e0f1a054c03102f601640f1803b0126016c10a8175034640d40ef8070813302bc3839263142218a450a409382f61fc473887f324ba00c402c81e3012a00a461280af0c420bb203bc03100b23094262802914962adc02d81a3039201c2036c2c314d500c602c8099184a00a403b817b0fe61edc9f8809515ea01c42b48d4b08420d540499269008e01b47b4813d1efe3e4430c8627178200c47a689b480db016404c8c25005201dc0bd87f11ce24fc404a8af500e2024c0368a33147228d43149204813300a404993f1041e1a1c48d832103820002049c099012a0164014912327e224ac6a580770ad22a9c57a842b208602a41aa8e8721b6329c049808d1f26370c124909f018639d41d78e62815300a434380a90c2610fa054c09500524fc403b8aa71256448c3438dc31f22186484f82b30575026604a805900521a1c04c801706be2b5c01b81aa8133448c030835e803b0aa4118941d0039025602c835100521a1c12581d70316184c84f8619087e0acc72c405d8ae2025202cc05d02f61fc473887f30eba01640148687224605d4054808906a64fc410a8b95157e451473f82d901321df412280bf019628ac47e89f91f8e0cd42b6813d028642f403840cba4ba316205fc68700520164054805d172a02640448047149628145178671158502be5158a2f13f2267c50440a98152016401480bf27e20854343817500ba05ec3f9875d0fea19a45ca800f228a0c8c16c809900e21df47b38245145e)) (q (ReplayFast.packedGroup 6 0x1b341328e790051010e0108c7d00b2035404986ab10121f4438e805b00860494024856d020a49c49179151027a050c16680708093024c3558021012a035463e8517229d010e02d80d5004231f435588090fa2025428b909c806f008463e8225015d00c60fa805a804300840188325004200dc02184b309c60fb47b592090286128c0328bfe8087008401b8f6b2412050c251803100863d7c05640438086008401b9209017d010e0248043006e3dac02d8021006e05242b38f6b2412050c251806b0d5a05bc03940438b9e00dc35c85670d6a482401883ed22c650845fa93c50772010c7954049804200dc2b38f6b2412050c2518031011d00de0308aab011200dc76a80210966498201bc0610042022402484b300f200da030c08320fa00840418f110286128c259806101120124043806f1c99020e0418021011200c42e384d90022026405c92a7014e43a412440b9a30a02b204cc0210062123c0a184d3064e0e0406b8245041238e2041c0890896018601080890092018401884b300f2003c76a8083064a47440a78613034a172426c8245017502268408088811f0c9c0f781531b6d022604c8021006212cc0448f11037a046419280fb23a2053c309808e811300840448087017613642e7409980c2008401890810b9e004426c8099184a128c0a180b88133008404c40bb8946050c6aa8e4902662ffc7aa8db681731394056c32517fd02660188381064e035c8c28bf6811f06941224089a10200840478eeb08da022401880f70b9e136404786810d6e008404c81831e6240143d182d705f625d411040999dc2262c047c0210245022603085cf07ce0fb4041c0311f7603dc57f8f31023202c4041408780620084192408380f245f2030c4db0b9e018402480f709ae136c25991b480c3008426b84db0b92173c2b281490abe12cc309868123f6021c28488a51de225d42018185016e018203dc02705c63b5c10181bf270501d60dd81c880c307240a4876680a730b42998c328043008433e8529006212cc03080530f4646cc74b83e5018a3cc498b40618a5200cc018831f0c09008633e8529006600c49fa8611028a1adc3648141232e17242e58021152d00c6018852900c2184449689432482422c8cb811880c300c429480330d0a12cc99586a302821ad435b930d245a3fec0108378806300c41f680170d0a01d4259806104ea1b7c2e48ab92442184c0a48c45173625d442f4061811200c41f6919500620fb40de84b324124e4c0f7815300c2050c19489271b6d018601883ed096606f49c9815303de48242518143176100de0378aaa806301d489180610dbd004601b8c25006200440418167031e011c938809300b6075c15f857103ea3c9a020c1d702d2192a01bc0af0106188c01b80990496043c01880950cd61af404940378106188c01880950cd6004435682dd06a200dc1a3835b049647fc057810f1d1900de16e92f9011202bc1259123006e0224087813d002200c404a818b0cd61ab486c8e8d08420d6c23181b0806f054409e80110062025433586ad2246020c047807b087e17f43f590d90dc2108430b8627182a022405740318496448c1a880ad00620f9c01b908114fe3c8c02080ff14de3c52018c24b015a30942b38031002205448918567096634ac531808e815b02b43a98d6b0d9d02b63a986cf1ed61d4c3679123022a045c008808f07ca3c4204ec0270056023e016825d0c3218742438b9a8107092c03b407b849604a2008c155002100c68ff824b06a21aec01880b500f6020c0cc8f8922fa023c1a383b71f964ff453f88e91f461432047d1231b820f8c53f408386a21aec03d80c523fe0e8c1a389d30cca198c9fe8faf0c2d01ee06280b523fe092c1a8842b090612148be83a3068e274c5844031a3fe092c0c4835104fe004489180ff03363e2401890a900f602c404680d917360f4c041834706960e6430a9339029e040c079408386a2092c891818901fe066c7c48031215201ec008808d17360f4c05881c9033247fc7988b0880f70d4413f836d013a023c172826a80630d441259123031203fc7c481990336004403d81c901620dd46e7809d03620b94018407b83120d4489180ff03323e2413f807b1d9e187419e86670d02469a03dc3512246062407f819b03323e2403d80dd016209fc1a383b305ca0fd41c391a680f7092c891809d011e0b946e08031a34e020c08f401182ae00c403d80ad016e02e405d801103563094749403186a2055c35d8031184a05fc13f815d030219940ad8347069600b415586dc83030d440ab815d04fe092c03881a90b4616ac0d1819b03323e24987809d1c3e00b496780f70d1a2d020bfc157030205fa018c35102ae1aec0c48031034206ac246861683130d4412d93c1069100c60ab815d06a209fc0c4819b03323e2470f8dc1005a0d2c01880f71b2e071c06c88a509de0bfc5a041898d9e03fe0f080fe82bb05740c481a882ff04940384175824a01c40ba817f1d2508862518143049a391a0d5c15502ae06aa0bbc1391fb500a6094822100b200a40bb426591a23094132426f87720d4c9f582bf17e50996177810484af30fc56e8b9e84a732e470d82691ba909466aa812f1b6d093672585331af509267728326848f4b3c8e384aa840f06940eb896e814f3c7c6008f1f048a448c2af820717f6) (ReplayFast.packedGroup 6 0xa6008802f265628cc01481ef03ea36c43e28dc8815b00bc0568a0b1e021dcc370876f0f6e075c161811d017619243138f250c2e1864855803b019600a40f78cf10f8a42a467340cb805e0044155852b1312058c0e182fd01960e1419b811a817700bc008867d091e07d4519852b1312025432e82fd05ea469c348866708420a2428640ad805e00445058f010ee61b84161811d015a1b2429593f5125a02ec26789271e662eec64440bb802200bc50582c3015a1b2429593f51312075c49580bb091e19748d390ab1b56058c148812b09f64cf42298a58817704743248f2516bd02b60178a33005207bc0fa8dbd0f8a369a051c02f0022256433e8a0b058628e4051923d1652189c0b68a348147004401786ab03ae282c15c80a314661b240d78a7d062e24d431489bd14a61f8c25c862114e5028e01786ab03ae282c16181d903a207d4581877514e61f4402e8596812f07d44994095802200bc1704087843a02e2027c9890021010e0ab80428067070425f8eec805f0044019852b00b607d4008804f006600bc275852b0cfa021c46d8d4d186a1b5c04b4087802200cc295805b005e13c4275867d0d42021c5ff86d7012a025e914812c812b0044019802f0d4214ac02d84f1010e2ffc008803309e214ac25186a1180613d402d92b7012a448c7cd936926ca3f041d9409580ba292c7f880f2810f00847999185001a3d7c267892701462e74129809527d5013e00885fd11b600cc01784f509d602a41f991d0805f00bc027808703ae02ea043c011006614ac02d808703961444017804f0b321f2c3d681d7002200cc01085110d96256439381ce810f004433e802f0bfa013c0108095010e3804049c8a51fb9021e00885fd11b60d54019852b0d96021c07583b9094646847954087802217f446d80330a561b2c04380930a0649d47d84093802217f404380330a5602a497484aa810f0044019852b1d2900be008804f0cfa021c0f284cf005e236c8ae8c3501261d44063847d0902022c2fb8097262a27ba017c01103c200cc295867d0d961a845ff809308fa11fc23d850f17fa049425f8aa3005e0702043c011009e0d54019852b0d96025405680d7002200cc0278095015a0d54043852b0cfa1b2c46d915d1c6203347bc80d917720e6c9b28c13262a31044f986bf188630fa06cc011006614ac01086cb013e128a066c0212531025600883550d963ccc8c28147001a3d7c8e491b1124e01940338921032a055c3128015002e02d45cd90c90c39021e008804f06aa00cc36580871e6600347af84cf2392249c1de86250d420b4c49b40878022013c1aa80330a561b2c0438095015a033406bc6a1077a4cdc74584a2819b0044010914d06aa1b2c05d8c211d0a4c9a05dc011004225641aa86cb053e3a144ab40ad80222ffc3508c34812b0044043804f06aa063485b4087802200cc295805b0cfa021c9798bff012611f423f89630a1e300c2b88124810f004401986a11c62021c0638c3501270044019852b1fd1021e00880330d4238c402781e103ca0c74425852b00b619f407f8963186a361471d847d0a1e022c09280870ae237e44af404f802200cc29580ad01264b1c76384cf224602ec00883a700661a843658c3501d23c146c280951226013c12b82cc8177075c00880330a56024c2678021023a194494f8b6681270044019852b00b6024c05686a10042047405d8e31019a07545aa80d583ae1942066c1d711c902ee008831d00661a84295805b1e6600347af892700ca019c00a80b3045a02ec0ea88ed11ca02fe0eb82d28177008408e82390ca233c2056c01100420474019867d0a221b2c35280ad25e6249c00882510b4d02b600880330a56133c94f8bfe81270044010811d006614ac3658353015a02ec94f8bff001a024a05dc0110d964bcc0068d36815b0044019852b015a133c94f801100661a84010811d017219445b340b983ae30d2056c021023a02b47008f33001a02be7af8898815b004401986a10a56128c49391c31c62115c7e980a9834a075c4af40a783ea477a04ac01100421b2c1cc880d216e0e9c04a80a703ae09ba053c021023a025404cc1d716d902560088021216e0e9c08e865111ca016c0ea8b54812703341da408fa49e128a045c0111f6208ca044c1fd1845015e02b81ff042a305a02bcc2100ae30a2043c01114ba3ec2029c257010e02240298b98811307fc1654087986607fc60f405980b22fea03bc155267d01ce3e586550e5901ae6048c0b03d2303a023c0591c8901065fd93e30f8a0162014c08b14150046010806b005201dc049809518fa0354008805b02f601ac04986ab18fa03543cd87df00ee011c15f8041017d00460088c25002209940358077005231f40498047062e053c34086ab01aa1e6c3ef896b0f5e0afc04a8087017e08bc03984cb021221e2043c2bf008100a603580288107164c78c91da80230254057866b044a0044089808318fa01ac057809300ee0d846ae4083802202a203cc1c7039101ce092823e80df49645d8820b175901862ea85d9180e00041588f4280b3301410a8bfe809304948e84025869e4f4c0124029802200a2021c15500e100de8918c60805300a402c803703aa016a01bc021006e05dc13286cd01aa31f4049896b0f5e0d3404a84cb1cf208d405f4029806e0d340108c7d0086))) (q (q (ReplayFast.packedGroup 6 0xbc0204247805e272a037c02f048d00460378010808b00bc022424b805e0baa0b9c02f02e504ee017813a83b7076c0084249805e19720b0c1610021091601788f2835f004401781ae81a303440084243805e1962120c02f1bed08fe9fa8010847b00bc11e41b7805e06da11cc02f0b69052e017814a846f1a4400842358a960042117c02f175508b60178be8844f00bc9294225805e400a0f8c02f03e108860178bbc843b3b2c008421b805e3e0a10ac02f12c9083e0178f3483ff3e1400841f3805e3dd20f7cb8d002107ae01791e283cb00bc3e241e19ef600420ecc507002107565d78010803f00bc00f41d3805e471a0e8c02f06b9073e0178a5e839b00bc65b41c7805e26fa0e1c02f136d06f601786d0837700bc53041b1805e38120d5c02f26e106a67b68010834300bc9b9418fa6ee00420c6c02f2021062e0178f46831300bc8a94185805e46aa0c1c02f20d506067e9801082ff00bc7ab417da23200420bdc02f1f9105de0178f4a82df3ac4008416d8d4600420b3c69d00210596364801082c71a5c008415d8d2600420adc67f0021054e33e801082a319ec008414f805e282a0a6c02f1411052601788f8828f00bc1c24145805e0e020a1c02f05a90506017837e826f00bc0f54135805e07ba099c02f142104c60178952825f00bc50a4129805e278a091c02f059d045e0178980822700bc4c140f58d42004206ac6a9002103263538010817f00bc4d240b9805e2b2a043c69b002101a675d8010800f2d9c8d8800680bf004403480b50c223a5a003cb6700ca004405c8d15010e34cc2d38d2516ce3ccc00381e91a52017c6848017007e15ec67e8d35046e1cbc3148962817300345b340879ee633f47af8b6680e72494008403d805e0c7a01dc0c902fa00bc064803b021e00f40338a0b03ba00a42c68e531b8a0d848d589fb05ba0d441a3814d02aa15c40e48e5a80cf00bc50581dd12b2144483287d50eee45fc7c689fb15f226aa01ec03b0246032428b8073007a34bc088851700ce07746e284cf1861019e01788f918623ccc7af800d043a33446ec8e2b04d2269201ec011005e032400480730d4200f44a980b91e66133c7af800d025223e410e80bf134900f600880090d4203240878517007601cc2c6836103ba41943e587d50f6e1ddc01e806712a23e3404389a280cf0b7499f813d223e055201ec011005e002435081ef19e203546e4403b807600bc7d38008807700bc1ad80730192163407a803d0076282c0ee806702aa494c49985110225019e01780c90b1a01cc03c80b52356019c700403b805e163401d91ab24a601e40aa403b805e00ec700811703ba3ccc7af800d050e26941fc812f18c9045e0178e010a2e04f42cc87cb0f6e447c0aa8f4700cd00f6017801100e603242c68009005200f409488f91fe633c4089865103ae503207ac0f506b601cc064858d001200f408b412983aa04446784117805e380401485170b1a06dc7998d67122a336447c40f5805e01cc064858d025201e40ab812500e2202c1a89253022d01e62c6857100f203d2094c02f2356045e80d8e0081eb00bc6988d59025e371c9b78c3280e700bc064817d021604a406480f506b605f408e810b1d5a055c08b812500e215b42c9807323b503d6064817d005e042c06480f51d5a04a650581dd24d903d6008802f0012042c06480f50d4249b40ee8953230a02e2091cd4f181903d60878117023a055c1748167021603247298d8b0246072c2cc87cd0e0a04dc07a83f70e221c048cd4123805e362c94c811d1b8a0774091835706a2064c4d287e513ea33446ec832d04d2383c878825e824703046184117823a055c0c180c1186200448148008822734f40898dc4822b00bc8124113826204cc67840c980b6004408980c91b5200bc008895903f6002408a88e5124a0b3c49b82c10245044e00880c900120b0c0eb8117005207ec089800d024738ac3508e2e822f0044017811717de2494167411b99161f7a08cd32b0021045e00885630d9214ac80341138022044c00441158022059c088811d022903260178a0b0192047447c8111005e00444a981fb03ae04562d38d32819300bc008895303ae282c0fd8925134a0b3c6a780c901a1044e61a86a11861043e017831f00110416017866d113900a601488fe819f003c0178227019d040e245862e81ff184400840f7880a00848a6408196e6004434a88a480132ffc0088f331972133c6db918523623d7c033800d1a3a38fc6ea80b31c3604d412880811c92353427a84f10dda0ba433f8e411c9613ac3c08f5d078211d41fe8dad0ba6002400040d983ae301206bc0110a223f440b240cd80221b249fa86170eb223a47a1827c817714ac00840ad8ac207cc22e8f3321560a42051c01109460a3492b409982d228aa04ac01101322d743508b68805300bc00889590146282c16181d7005202ec2958989012a05a405691ed0ee21cec6a782410486086c1078a25005e004424786c90c223c242b08f9f20023a8c13b93cb01a2032e10585fa815b00bc0e98a0a812b00bc0088a0b0586075c0148611017602b40e98011005e02544c4852b0d920d6c50582c303ae00a430891ed1f661dbc3b986210f6e1b8432486270c2e24ac21090ab1b56058c27d84af039a14d42b086bf15c902ee0178a0b058628cc0fa817d2831) (ReplayFast.packedGroup 6 0x12c70e8dd7197608f4397805d014d012e010804f095900be10e8075005e024c5f3940301c900be72194031001009e02781e5001205f4013822103fe0152013c22100c50066013804f00b6079400c402783fe258c01380b9043a0b0c70e802f1c2e42ac5f38f331562017c22f828b001100be10581e90012385478f8be6804f0874052802f018e02cc4b1809f010a012c00480270955029601782b11fe100be9ed89630002087c05280d502b600bc37540a5814a027e4b18f33016204fc2fe8021009e226402d809f029607d437886231642429a058cfc50012013c01840a5980202947a1810301260022052c9630002087c60380f317ce258c017815b03c2032435a8639001201ee74c807a813f048c355814b1645023e11d84a30011018e07180631e6608ba042cc011e8204fa03fd10d056206b203dc47d2156023a03ccc0102122fe203ac20b180101ae0a9850b0a1a01d4092406997f607a45fc40559802012e084820b17f23a5c5fd40238b7a133c0b2802302f9009e0b2817c804705942dd81390ac2008c1488055087a0332011c11902c6008c0b285bb0ac616f411f83d5039a1012011c1650b7a199433180c9014a142200cc1f500110056025802b235a006400880151d4e054407f823f035e4c0435b812313c2172c81f85f5040a008c1a2815c80471adc0a281bf02ed006600880151d4e00ac013802302b6370c035816d1fba05944f0866700d23e7418d8115003101ae00a802b0046370c02580ff046d01a602580150056008c6e1823680ab05942dd85630491012e00880151d4e00ac011829124fa01a403d805502b6370c02581651e1215843ad85bb02da04dc2e38161041a060c93d831a80970054015802300d201ec02a8dc300223a9c148806b024601e402585c704b20832025c0c70186005401580231b86056c03d903f01aa012c3338125056a07242d9407b82a203fc2fc407980d201e481f9305213d01e6034806b024600540088ea70522171c065896300b607d401d406b80d20054015802700464c0473f80ff00aa370c086406993c203fc4958055802a0154008806b1d4e009c93e8069010a074c7ea807e80d301541ad8069002a00ac35b81651cb240fc0b3809c80ab004400a8ea7028a02140dd81fb002200547538145010a085403c930113c2048c02a4079802200540358ea7028a02142e3807b00f102166068c0f0416302a03dc1bb03f6201c1548bc517c62fc413180cf038501e62e3814500220054753927d00f2059c042807b181902160a28011002a3a9c93e8085181e02360828a93025d02160a2820b181601ee10a80cb02860a8c0918fff1f5501e60048093180101ae00880151d4e0a42008c011002a0192008c0210021014e5f5807b01a1004600880850b9d012633580288023014c05a927d002211348d34011811a49f403580b50056014c202804901da01e422d818f036e004204ec031001101ae046806b016a00ac029840501d6037414885c702460d3c912409384162fea046c053005605c4046802124f90236013801500d6014c05a80b30c5e01fa035c085002a00ac011806b1b86056c02980b50cce02cc3178049024a023438c8122811b00ac05a86170b9e2e6c22a844d01d9021602980b5016618bc049407983c6023409180ec80d701ac02980b5004e00ac058840502a601e2035c02102ca02d40158053080a012404280b10166050405a802b00a6101407584a115d649f403582150376070c04e829f057e2faa04ec24b039e29e2042cf0924fa0a42029c0ff00a501ee0f48bec802317f40084069807a05f2029c151010a05440b686b702de014c034807b1eca13f429e827f073d01ee01e816e80f304b448e4069816202f2029c04902a2009c00a805302da059435b8021024a01a425180df023e061a034c0b1004e07040a8816d0d6e008c00a809d011a3c5c07e818680a719940b686b70d6a06640cd80df011a3d4c14884f91222014c092404981b6039c05a809f005603ec2bd80690d6e071408c84050bde005476180e901c2072c2e5903f203a187475e8049084212bc27e81731fb201ec72c813d02f20d6c29d87bf0eee045c5bb896300f2016a08bcb7703ea0e4408b4173813e00ac05a80db01d23b0c07d857b080a01a407380e1004217bc08c85cb1d7a13f435b81c5203a062c9d7815d806230c40b98bcd02b905ce11a81df0375057610a8c0c81f700ac05a809f080a03fc01580b5013e3b0c20289e10be9027e07080e901b603ec0ae804b02a6027c0b6415d81f605bc7b2803c813f008435a82910b9649f404f846081f7057407f80e901c20a4401085c7002a008c93e80e70056054c48e81731b86199c27d80fb1256032c4b1805d00b505ce013819682bb03fc05a80b301d2038414880210c5e008c93e81651cf2079c0b940fb9866309c1058c3881970b6c06591e6813f0a44026815303da2a84049c2030c31001e0ae8009000e024c07a809f0126002407a8007230a03ec044c089183503ee004803d012603d400384e90b9a436c07d91888127024c0ae823e8127001c049824d230a0a44010914d23590936004822d000e00849ef40938012001c07a8009004208b40494089811230d204fd057013e172a0aec007004200240ae81670125030635a86b7018101b60ee8517029d00be017806c8083)) (q (ReplayFast.packedGroup 6 0x401d86410c76007200dc021000e046402d810b008e072c0ee90c3029e006c0a6829f0105011e02d85950f921f5473887770d8e189c02381310266004486181d70145011e1ca917f05860562004c02100124faa012c15b00a2048c0eb85d10092004c5f94007800e0094048804a804b012c0038025002d0036010815302da00ac61d40078042054c0258051001a053c09781190042016c0fa800724da3ab425181e5044a06dc0ab9400801b054c028804d009e075c0068047023246140f88bb6809f054c0288963009e2542028c0210a2212b40b2816c809f0d8408c809700b501360ee811900b5012e08c80210246016c25681f5000e0894493804903ba004c6d88b1916361c3c91a4049817e04c415f8044808f0b0c00691850089003616181d7012a003468c404583ae0342020c021023212b201fc1a31c5900f60ee85b120c90006390800080730c0c000403785f2000201ac167000100ce0b18000805f03d4000401181fe004200ccf331eaa06840da819c80230084000803d006a00cc0178001002200f40a891230b9617245ca901d067e006201ac0bb002100ce00880bb02690046000803d004205440b68165026a0044017c1e30352060410b80a0804f04f429b8154802300440a8816d02ca009c7f4809b090211f404585f6804f00440a8816d02ca048c2678027021e07d4123402797e22fbc1048bf2802300040a8816d02ca04d40d8801105ee08a46304011a03a05440b6816504820614013802f259a1adc18d81b902f636440088036805f000417c84fd23a1009e000815102da05940c2806b060217e200fc281049e04441b08148803b3a3400dc4970299006600080f52661005e01e800080270b0416189368013047413080090026048c1608d4f16b5004e0a78009023a0524009816503f602ec1364013800204c409a805b036e145c67980f503ae33d2004c03f001219448078049062e0a02004c261189a06a4000865110660984024822d007a410c07f8181203a0a043c986ab1eca26e40b68165000b481c02d400380020a4407a8057011100060278003000200740ad801901fe002427a85f88007000400e800500120c4490680ff00050026000801d045203fc000801d224606a40c0843f21220102002c6d70139000e00e814702f608ac27f920a8003005c7af802100262d74017801d00262d7400c82e9000213d427690ab16fa300c5fe805101e206cc09384730e02000c95f823901363d0c5f38ba7000a301a001c01d0032005c009801f0002056c2748ebd00062fe41748b5d09ea2df407884ed180606cc09386ff0f2242ac5fe84250011000e01083cd009a42447f74001802e006c0098b5d0096128c5d3856900022fe422684590006395a000c04b174e006404d80130946430c8118be701a63d0c603829717f611dc013801703fa30140439105234200040798189155201145fb81a70db1009e00980170036012c25181950ad2037c8548ea91722026c0ba401b84ce171c02c4013803a005c010801321b5005e00c801d002e353c5fd802703b6301402c86b50d6e07f402584a300c22fe45d3824508b2187c00d819a804f353c5df801717f63ddc00c8021010e009c08e92990102099c02384a301361b5c8d08e8b04be408c7a1814717ba2f9c6038bf7054207e413180d308ee069c6a040279a9e00845ae8027005f016c79281f5180e29c400440279a9e2d745df8033005e07ac091802717cd00be017805a8067443403f8618804f048c01a801d05d2000466682930421005e00c84ed09d213d400e815f0066009c74b801d05d203dc2028017077e01945fc8b7d18062d7401c8051036603c409386ff02d607dc0fc8001221a2f72019cbbf004e2b12001c01d02b60064278812b0006088c30f8195234200ca025c019003a12f40bf4027803a031c12181d4803b007400c80bb004e1b5c7de812c804f007400c84f50176054c025800900b2099c07f934f09ee00040808055025a0fac1f180b7018603146e0862f004d012e6a6801c808f0064133822501ad01060c08021020d00be251926700110076027805b009e07d4004801d124e08940ee8ba680573ccc06081f2803b0074010814e803b131400e804b009e00640fa8009124e0894979914d2532076404381b100de036409d843f1c3d0076025804f0056128c004805500025074403936b003a017a015c04f00b6013c0258019005607d400481e500de010404d82331e860004023808723423a2c10a8e33005e384a023c04f03ca353c602804b034a081c0f1802f1a9101062b4807a8057353c025804f003200ac8d0801d010e01049f190d104421012015c04b0ad2013c6a78019028a018c732880704661e5c11891670166031c5fb802b095610140e381c3040202ac023808703221aec0c992f280c7078c0a280190a22048c5fb884d03860afc068405f801207d40e888a880ab05a404781f50f622b9a025c0210095009e0a280268097013c09a805b03ea00244938736807f0524088814e805f01144a482c10225009e5fb80f3038d006610e8019170207fc01393db0031009e00c822b125500660be86b5009e00640138079001207fc03d80691801009e0138f33003202bc0be86b5009e0cc401085cf007e005410c4019a362087402780270b8e33340178019011e002422c88990002) (q (ReplayFast.packedGroup 5 0x884000802f1b3e038c61e4003800200bc00282c3001a016c0b285d30012189c06686192156443400792ab037a050c0c6821b00061c4c9ec85c4801f37842ed8e28801b174c00480050b1a0804000802f001a189c16181f50c32185c88690ab10fe128c0f2844f089a0cc4029400d8402002400282c303ea431c8324009804200340108009024600140098511000203fc25681fb135600a451a8563062e07bc582400d83f628e2004c021095a07ec0398028800b00840028123029e07ec6a78048800b00840978131000203fc0998629005e00140a78d4f03f601140d58c3c800b04c400080ff0266003c01085d3001a00140048629057e0b0c05f814f056e000401a802f0d7607ec077892b23ce30f42e3936901f2000c24084a6801b0b0c15f8091017d00160038009011a0b0c0024009858604ba003c9630d5600240038936801300044b1802101fe257c311813112b217f4355811b0579001e01089630726000407f895f0cea18a4003802f0bfa3d24894856d091e07d4011805a800f000407f895f12c604c4310895703c601f447280250add00160988133126a084c0944001802e008408c805b000e042c004800103960774036812f03ea00ec251892721860062000c021000a28e4004811900b6054c000835b03ea12b4033800c800b000400280250036046402d8517000e042c00e8037004e004409986030c52007c671805d02990046010801103ea075c01d89271c61009e0008005004a007401b801b0232016c28b8009000e042c1b08027140200440eb80a31c6215a438640278c0618a400f8ce300ba27e2012c96315aa04c200ec11900b6145c0a9801b003a0494333401f9942165200ec11900b642743e587ad18f1006e002811900b6145c3358009025e281400d82c325021abc3b78fed246a28bc31181211369001608c805b0a2e19ac004800106b60b741a88345267e01dc01386ad12c604bc12a89b50c460012004c02100020d6c003802900122be400f401b940a1abc7f68a2f03c600fa00cc12300910036010816d001a00ac05480111765000601080070232016c00080290ca2044428b8149058607d401e40018232005c00080190d560094010839321ae04c200cc02100b628e40978517012d0006010811900b6000451c812f12c6145c161803d092e078c517400180420d5c003811900b6042c02080010032504c8ed803b02ae04942b68071060a42a40cf82411c4d006608c8030800319d4020801b0cea19341ab811900b615b42b88157024a088c0218001002207c41208227003200e45e6895e800300843558357000e046400b805b0216430c0cf8f332152) (ReplayFast.packedGroup 2 0xe00840018001005e00cc07f888b000a00540048023149600ec04c80ad07d60f8c016919303d9002601080050006000407f80310076292a002c005000203fc1618009124e0114110820f035603ac0054003800a0b0c00480031a9e0112001c0030ba600240d58619041e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32530 : (runProg 6 (evenMask 217) (s32530,get4 s32530 0) p32530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h26 h28 h30 h46 h56 h64 h76 h84 h90 h100 h107 h114 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32530 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z840 65),(R (R Z5335 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1805 107),(R (R Z6844 u4 4) u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2672 56),Z7631,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z268,(R (R Z4286 u26 26) u90 90),Z268,Z268⟩,⟨Z1116,Z5486,Z1116,Z1116⟩,⟨(R u71 Z2013 71),Z6931,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4944 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,(R Z5961 u4 4),Z1375,Z1375⟩,⟨(R u107 Z2233 107),Z7096,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3425⟩,⟨⟨Z683,(R Z5120 u84 84),Z683,Z683⟩,⟨(R Z1601 u127 127),(R Z6756 u4 4),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2431,Z7366,Z2431,Z2431⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3915,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z938,(R (R (R Z5361 u26 26) u90 90) u100 100),Z938,Z938⟩,⟨Z1871,(R Z6861 u4 4),Z1871,Z1871⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7695 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4343,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),Z5544,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,Z6969,Z2071,Z2071⟩,Z3117⟩,⟨⟨(R Z491 u90 90),(R Z4990 u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6493 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u12 Z2260 12),(R Z7134 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3469⟩,⟨⟨Z705,(R (R Z5193 u26 26) u90 90),Z705,Z705⟩,⟨Z1641,(R Z6779 u4 4),Z1641,Z1641⟩,⟨Z2485,Z7421,Z2485,Z2485⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4095,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z995 u4 4) u28 28),(R (R (R Z5396 u26 26) u90 90) u127 127),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z1931,(R Z6883 u4 4),Z1931,Z1931⟩,⟨(R u56 Z2897 56),(R Z7749 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4494 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1197 56),Z5630,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2126 121),Z7005,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3232 u64 64)⟩,⟨⟨Z605,(R Z5062 u84 84),Z605,Z605⟩,⟨Z1487,(R Z6720 u4 4),Z1487,Z1487⟩,⟨Z2328,Z7203,Z2328,Z2328⟩,Z3517⟩,⟨⟨(R u71 Z746 71),Z5222,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),(R Z6799 u4 4),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2504,Z7464,Z2504,Z2504⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4226,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1076,Z5433,Z1076,Z1076⟩,⟨(R Z1974 u118 118),Z6899,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z365 71),Z4702,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),(R (R Z5701 u100 100) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2186 u122 122),Z7061,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3335⟩,⟨⟨Z649,(R (R (R Z5086 u26 26) u84 84) u90 90),Z649,Z649⟩,⟨Z1557,(R Z6740 u4 4),Z1557,Z1557⟩,⟨(R u126 Z2388 126),Z7298,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3594⟩,⟨⟨Z787,(R (R Z5313 u26 26) u90 90),Z787,Z787⟩,⟨Z1743,(R Z6824 u4 4),Z1743,Z1743⟩,⟨Z2644,Z7584,Z2644,Z2644⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R Z5341 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1820,(R Z6848 u4 4),Z1820,Z1820⟩,⟨(R u56 Z2683 56),(R Z7647 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z284,(R (R Z4295 u26 26) u90 90),Z284,Z284⟩,⟨(R Z1126 u118 118),(R Z5508 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2021 71),Z6937,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3092 u64 64)⟩,⟨⟨Z436,(R (R (R Z4951 u26 26) u90 90) u127 127),Z436,Z436⟩,⟨Z1379,(R Z6001 u4 4),Z1379,Z1379⟩,⟨(R u107 Z2238 107),Z7102,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3437⟩,⟨⟨Z687,(R (R Z5133 u84 84) u100 100),Z687,Z687⟩,⟨(R Z1605 u127 127),(R Z6760 u4 4),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u107 Z2440 107),Z7384,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3967,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,(R (R Z5366 u26 26) u90 90),Z958,Z958⟩,⟨Z1899,(R Z6867 u4 4),Z1899,Z1899⟩,⟨(R u56 Z2830 56),Z7714,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z310 7),Z4378,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1167 71),(R Z5580 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2080 u120 120),Z6976,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u107 Z535 107),Z5002,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6533 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2271 107),Z7153,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3489⟩,⟨⟨(R u7 Z714 7),(R (R Z5197 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1646,(R Z6784 u4 4),Z1646,Z1646⟩,⟨Z2489,Z7436,Z2489,Z2489⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1046 u53 53),(R (R Z5410 u26 26) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1948 u46 46),Z6887,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7759 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4527,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,(R Z5637 u127 127),Z1210,Z1210⟩,⟨(R Z2159 u46 46),Z7022,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u126 Z3302 126)⟩,⟨⟨Z625,(R Z5068 u84 84),Z625,Z625⟩,⟨(R Z1497 u125 125),(R Z6725 u4 4),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2336,(R Z7238 u28 28),Z2336,Z2336⟩,Z3528⟩,⟨⟨Z754,Z5239,Z754,Z754⟩,⟨(R u1 Z1674 1),(R Z6807 u4 4),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7481,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3758⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4259 u26 26) u90 90),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1088,Z5441,Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z6906,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z369 71),(R Z4914 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1341,Z5736,Z1341,Z1341⟩,⟨(R u107 Z2217 107),(R Z7072 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3372⟩,⟨⟨Z653,(R (R Z5090 u84 84) u100 100),Z653,Z653⟩,⟨Z1564,(R Z6744 u4 4),Z1564,Z1564⟩,⟨(R u126 Z2394 126),Z7303,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3610⟩,⟨⟨Z800,(R (R Z5317 u26 26) u90 90),Z800,Z800⟩,⟨Z1756,(R Z6830 u4 4),Z1756,Z1756⟩,⟨Z2649,(R Z7591 u28 28),Z2649,Z2649⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z887 u50 50),(R (R Z5347 u26 26) u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1826,(R Z6853 u4 4),Z1826,Z1826⟩,⟨(R u114 Z2694 114),Z7683,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z290,(R (R Z4308 u26 26) u90 90),Z290,Z290⟩,⟨(R u7 Z1132 7),Z5513,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2036 56),Z6941,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3102⟩,⟨⟨(R u12 Z453 12),Z4972,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1388,Z6145,Z1388,Z1388⟩,⟨Z2242,Z7114,Z2242,Z2242⟩,Z3445⟩,⟨⟨Z693,(R (R Z5147 u84 84) u127 127),Z693,Z693⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6769 u4 4) u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2472,Z7392,Z2472,Z2472⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4059 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R (R Z5374 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1905 117),(R Z6874 u4 4),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u56 Z2879 56),Z7729,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4419 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R Z5596 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z6986,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u12 Z550 12),Z5037,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1470 u30 30),Z6681,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2295,Z7164,Z2295,Z2295⟩,Z3501⟩,⟨⟨(R u7 Z722 7),(R (R Z5203 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1652,(R Z6788 u4 4),Z1652,Z1652⟩,⟨Z2495,Z7442,Z2495,Z2495⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4151 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,Z5420,Z1054,Z1054⟩,⟨Z1954,(R Z6891 u28 28),Z1954,Z1954⟩,⟨(R u57 Z2937 57),(R Z7765 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4582,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5655 u100 100),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2166,Z7027,Z2166,Z2166⟩,Z3317⟩,⟨⟨Z631,(R (R (R Z5074 u26 26) u84 84) u90 90),Z631,Z631⟩,⟨(R u126 Z1536 126),(R Z6731 u4 4),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2345 u125 125),Z7244,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3546⟩,⟨⟨(R u12 Z764 12),(R Z5246 u127 127),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u65 Z1694 65),(R Z6811 u4 4),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z7512 u28 28),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4268 u26 26) u90 90) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5453 u100 100) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1990 7),(R Z6922 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u1 Z389 1),Z4927,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R Z5767 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2222 107),Z7077,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3380⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5100 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1580,(R Z6748 u4 4),Z1580,Z1580⟩,⟨Z2404,Z7339,Z2404,Z2404⟩,Z3616⟩,⟨⟨(R Z809 u76 76),(R (R Z5325 u26 26) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1765,(R Z6835 u4 4),Z1765,Z1765⟩,⟨Z2659,(R Z7595 u28 28),Z2659,Z2659⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5353 u26 26) u90 90) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1835,(R Z6857 u4 4),Z1835,Z1835⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z7691 u28 28),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z294,(R (R (R Z4312 u26 26) u90 90) u127 127),Z294,Z294⟩,⟨(R u7 Z1141 7),(R Z5522 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2047 56),Z6959,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3107⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4981,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1392,Z6305,Z1392,Z1392⟩,⟨Z2256,Z7126,Z2256,Z2256⟩,Z3454⟩,⟨⟨Z701,(R (R Z5171 u84 84) u127 127),Z701,Z701⟩,⟨Z1633,(R Z6774 u4 4),Z1633,Z1633⟩,⟨(R (R Z2480 u46 46) u64 64),Z7409,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4071,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z974,(R (R (R Z5381 u26 26) u90 90) u127 127),Z974,Z974⟩,⟨Z1919,(R Z6878 u4 4),Z1919,Z1919⟩,⟨(R u56 Z2888 56),(R Z7737 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4440,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1184,Z5609,Z1184,Z1184⟩,⟨(R u121 Z2119 121),(R Z6996 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R u12 (R Z571 u4 4) 12) u28 28),(R Z5058 u84 84),(R (R u12 (R Z571 u4 4) 12) u28 28),(R (R u12 (R Z571 u4 4) 12) u28 28)⟩,⟨Z1479,(R Z6716 u4 4),Z1479,Z1479⟩,⟨(R Z2319 u46 46),Z7169,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3509⟩,⟨⟨(R u71 Z739 71),Z5209,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1656,(R Z6793 u4 4),Z1656,Z1656⟩,⟨Z2500,(R Z7449 u28 28),Z2500,Z2500⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1062 117),Z5429,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,Z6895,Z1963,Z1963⟩,⟨(R u57 Z2943 57),Z7831,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4647 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R (R Z5671 u100 100) u127 127),Z1235,Z1235⟩,⟨Z2177,Z7049,Z2177,Z2177⟩,Z3326⟩,⟨⟨Z641,(R (R (R Z5078 u26 26) u84 84) u90 90),Z641,Z641⟩,⟨(R Z1547 u90 90),(R Z6735 u4 4),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 Z2380 126),Z7284,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3579⟩,⟨⟨Z774,Z5261,Z774,Z774⟩,⟨(R Z1706 u113 113),(R Z6816 u4 4),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2623,Z7557,Z2623,Z2623⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4276 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1107,(R Z5463 u127 127),Z1107,Z1107⟩,⟨(R u7 Z1997 7),Z6926,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z4939 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1370,(R Z5837 u127 127),Z1370,Z1370⟩,⟨(R u107 Z2226 107),Z7083,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3386⟩,⟨⟨Z679,(R Z5108 u84 84),Z679,Z679⟩,⟨Z1585,(R Z6752 u4 4),Z1585,Z1585⟩,⟨Z2425,(R Z7356 u28 28),Z2425,Z2425⟩,Z3620⟩,⟨⟨(R u1 Z817 1),(R (R Z5329 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R (R Z6840 u4 4) u28 28),Z1788,Z1788⟩,⟨(R Z2663 u113 113),Z7615,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R (R Z5338 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1808 107),(R (R Z6845 u4 4) u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 Z2673 56),(R Z7633 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z269,(R (R Z4287 u26 26) u90 90),Z269,Z269⟩,⟨Z1119,(R Z5487 u127 127),Z1119,Z1119⟩,⟨(R u71 Z2016 71),Z6934,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z4945 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,(R Z5963 u4 4),Z1376,Z1376⟩,⟨(R u107 Z2234 107),(R Z7097 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3427⟩,⟨⟨Z684,(R Z5122 u84 84),Z684,Z684⟩,⟨(R Z1602 u127 127),(R Z6757 u4 4),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u107 Z2432 107),Z7369,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3923,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,(R (R (R (R Z5362 u26 26) u90 90) u100 100) u127 127),Z940,Z940⟩,⟨Z1893,(R Z6864 u4 4),Z1893,Z1893⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7697,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z307 7),Z4350,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u71 Z1158 71),(R Z5550 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6970,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,(R Z3118 u122 122)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4994 u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6495 u28 28),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u12 Z2261 12),Z7141,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3472⟩,⟨⟨(R u7 Z707 7),(R (R Z5194 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1642,(R Z6780 u4 4),Z1642,Z1642⟩,⟨Z2486,(R Z7424 u28 28),Z2486,Z2486⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4119 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R Z5398 u26 26) u90 90),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1937,Z6884,Z1937,Z1937⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7750 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4506 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 Z1200 56),(R Z5631 u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2128 121),Z7016,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3233 u64 64)⟩,⟨⟨Z609,(R Z5063 u84 84),Z609,Z609⟩,⟨Z1490,(R (R Z6721 u4 4) u28 28),Z1490,Z1490⟩,⟨Z2330,Z7204,Z2330,Z2330⟩,Z3519⟩,⟨⟨(R u71 Z748 71),Z5225,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R Z6801 u4 4),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2505,Z7475,Z2505,Z2505⟩,Z3754⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4227,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1077,Z5435,Z1077,Z1077⟩,⟨(R Z1975 u118 118),Z6900,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z366 71),(R Z4730 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R (R Z5707 u100 100) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2187 u122 122),Z7064,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3337⟩,⟨⟨Z650,(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),Z650,Z650⟩,⟨Z1560,(R Z6741 u4 4),Z1560,Z1560⟩,⟨(R u126 Z2390 126),Z7299,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3595⟩,⟨⟨Z788,(R (R Z5314 u26 26) u90 90),Z788,Z788⟩,⟨(R u114 Z1744 114),(R Z6825 u4 4),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2645,(R Z7588 u28 28),Z2645,Z2645⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3877,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R (R Z5342 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1821,(R Z6849 u4 4),Z1821,Z1821⟩,⟨(R u56 Z2684 56),(R Z7648 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨Z287,(R (R Z4296 u26 26) u90 90),Z287,Z287⟩,⟨(R Z1127 u118 118),(R Z5509 u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2022 71),Z6938,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z440,Z4956,Z440,Z440⟩,⟨Z1381,Z6077,Z1381,Z1381⟩,⟨(R u107 Z2239 107),Z7103,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3439⟩,⟨⟨Z690,(R (R Z5136 u84 84) u100 100),Z690,Z690⟩,⟨Z1606,(R Z6761 u4 4),Z1606,Z1606⟩,⟨(R Z2451 u127 127),Z7388,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3971 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z961,(R (R Z5368 u26 26) u90 90),Z961,Z961⟩,⟨(R u117 Z1900 117),(R Z6868 u4 4),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2863 117),Z7723,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4379,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R Z5586 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6978,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u107 Z538 107),(R Z5011 u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1447,(R Z6535 u28 28),Z1447,Z1447⟩,⟨(R u107 Z2274 107),Z7154,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3491⟩,⟨⟨(R u7 Z716 7),(R (R Z5198 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,(R Z6785 u4 4),Z1649,Z1649⟩,⟨Z2490,Z7437,Z2490,Z2490⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1047 u53 53),(R (R (R Z5411 u26 26) u90 90) u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1950 u46 46),Z6888,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7760 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z334,Z4546,Z334,Z334⟩,⟨Z1222,(R Z5646 u127 127),Z1222,Z1222⟩,⟨(R Z2161 u46 46),Z7024,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u126 Z3303 126)⟩,⟨⟨Z626,(R Z5071 u84 84),Z626,Z626⟩,⟨(R Z1498 u125 125),(R Z6726 u4 4),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2339,Z7240,Z2339,Z2339⟩,Z3531⟩,⟨⟨Z758,Z5240,Z758,Z758⟩,⟨(R u1 Z1675 1),(R (R Z6808 u4 4) u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z7491 u28 28),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3759⟩⟩,⟨⟨⟨Z194,(R (R Z4263 u26 26) u90 90),Z194,Z194⟩,⟨Z1095,(R Z5442 u127 127),Z1095,Z1095⟩,⟨(R u7 Z1984 7),Z6911,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z370 71),(R (R Z4920 u84 84) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1358,(R Z5737 u127 127),Z1358,Z1358⟩,⟨(R u107 Z2219 107),Z7073,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3373⟩,⟨⟨Z654,(R Z5092 u84 84),Z654,Z654⟩,⟨Z1566,(R Z6745 u4 4),Z1566,Z1566⟩,⟨Z2396,Z7316,Z2396,Z2396⟩,Z3613⟩,⟨⟨(R Z805 u76 76),(R (R Z5319 u26 26) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u114 Z1757 114),(R Z6831 u4 4),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2656,(R Z7592 u28 28),Z2656,Z2656⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z888 u26 26) u50 50),(R (R Z5350 u26 26) u90 90),(R (R Z888 u26 26) u50 50),(R (R Z888 u26 26) u50 50)⟩,⟨Z1829,(R Z6854 u4 4),Z1829,Z1829⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z7688 u28 28),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z291,(R (R (R Z4309 u26 26) u90 90) u127 127),Z291,Z291⟩,⟨(R u7 Z1135 7),Z5514,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,Z6942,Z2041,Z2041⟩,Z3104⟩,⟨⟨Z458,Z4977,Z458,Z458⟩,⟨Z1389,Z6209,Z1389,Z1389⟩,⟨Z2253,(R Z7118 u28 28),Z2253,Z2253⟩,Z3446⟩,⟨⟨Z695,(R (R Z5156 u84 84) u127 127),Z695,Z695⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6771 u4 4),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7398,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4060 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z968 u84 84),(R (R Z5375 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1909 117),(R Z6875 u4 4),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u56 Z2882 56),(R Z7734 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4422 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R (R Z5597 u100 100) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6988,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R u12 Z553 12),Z5040,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1471 u30 30),(R Z6713 u4 4),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2310,Z7165,Z2310,Z2310⟩,Z3503⟩,⟨⟨(R u7 Z723 7),(R (R Z5206 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1653,(R Z6789 u4 4),Z1653,Z1653⟩,⟨Z2497,(R Z7444 u28 28),Z2497,Z2497⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1056 117),Z5421,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1955,Z6892,Z1955,Z1955⟩,⟨(R u57 Z2938 57),Z7787,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4587 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1232 u120 120),(R Z5661 u100 100),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2171,Z7029,Z2171,Z2171⟩,Z3319⟩,⟨⟨Z632,(R (R (R Z5075 u26 26) u84 84) u90 90),Z632,Z632⟩,⟨(R u126 Z1541 126),(R Z6732 u4 4),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2346 u125 125),(R Z7248 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3547⟩,⟨⟨(R u12 Z770 12),(R Z5247 u100 100),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1698 65),(R Z6813 u4 4),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z7518,Z2613,Z2613⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4271 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1102 u30 30),Z5454,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1992 7),Z6923,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u1 Z392 1),(R Z4936 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),(R Z5773 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2223 107),Z7078,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3382⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5101 u84 84) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1581,(R Z6749 u4 4),Z1581,Z1581⟩,⟨Z2405,(R Z7343 u28 28),Z2405,Z2405⟩,Z3617⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5326 u26 26) u90 90) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1768,(R Z6837 u4 4),Z1768,Z1768⟩,⟨(R Z2660 u113 113),(R Z7596 u28 28),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R (R (R Z5355 u26 26) u90 90) u100 100),Z917,Z917⟩,⟨Z1839,(R Z6858 u4 4),Z1839,Z1839⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7692 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z295,Z4315,Z295,Z295⟩,⟨(R u7 Z1143 7),(R Z5525 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2049 56),(R Z6961 u28 28),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3114⟩,⟨⟨(R Z488 u76 76),Z4984,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1393,Z6307,Z1393,Z1393⟩,⟨(R u12 Z2257 12),(R Z7128 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3455⟩,⟨⟨Z702,(R Z5176 u84 84),Z702,Z702⟩,⟨Z1637,(R Z6775 u4 4),Z1637,Z1637⟩,⟨Z2481,Z7412,Z2481,Z2481⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4083,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z977,(R (R Z5390 u26 26) u90 90),Z977,Z977⟩,⟨Z1924,(R Z6879 u4 4),Z1924,Z1924⟩,⟨(R u56 Z2890 56),(R Z7740 u28 28),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u71 Z326 71),Z4443,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 Z1191 56),Z5610,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6997 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),(R Z5059 u84 84),(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,⟨Z1481,(R Z6717 u4 4),Z1481,Z1481⟩,⟨(R Z2320 u46 46),Z7184,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3510⟩,⟨⟨(R u71 Z740 71),Z5211,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1657,(R Z6794 u4 4),Z1657,Z1657⟩,⟨Z2501,(R Z7451 u28 28),Z2501,Z2501⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4186 u84 84) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1064 117),(R Z5430 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1968,Z6896,Z1968,Z1968⟩,⟨(R u57 Z2946 57),Z7843,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4654,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),(R (R Z5686 u100 100) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,(R Z7058 u28 28),Z2180,Z2180⟩,Z3327⟩,⟨⟨Z644,(R (R (R Z5080 u26 26) u84 84) u90 90),Z644,Z644⟩,⟨Z1553,(R Z6737 u4 4),Z1553,Z1553⟩,⟨(R u126 Z2382 126),Z7288,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3589⟩,⟨⟨(R u12 Z775 12),Z5266,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1712,(R Z6817 u4 4),Z1712,Z1712⟩,⟨Z2632,Z7559,Z2632,Z2632⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4283 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5465,Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z6927,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4940 u26 26) u90 90) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,(R Z5852 u127 127),Z1372,Z1372⟩,⟨(R u107 Z2228 107),Z7084,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3388⟩,⟨⟨Z680,(R (R Z5114 u84 84) u127 127),Z680,Z680⟩,⟨Z1590,(R Z6753 u4 4),Z1590,Z1590⟩,⟨(R Z2426 u43 43),(R Z7357 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3633⟩,⟨⟨(R u1 Z823 1),(R (R Z5330 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1789 u43 43),(R (R Z6841 u4 4) u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2665 u113 113),Z7623,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5339 u26 26) u90 90) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1814 u100 100),(R (R Z6846 u4 4) u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2675,Z7639,Z2675,Z2675⟩⟩,⟨⟨Z270,(R (R Z4288 u26 26) u90 90),Z270,Z270⟩,⟨(R Z1124 u118 118),(R Z5493 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2018 71),Z6935,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4947 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1377,(R Z5985 u4 4),Z1377,Z1377⟩,⟨(R u107 Z2236 107),Z7099,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3434⟩,⟨⟨Z685,(R Z5125 u84 84),Z685,Z685⟩,⟨(R Z1603 u127 127),(R Z6758 u4 4),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u107 Z2434 107),Z7379,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3931,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R (R Z5363 u26 26) u90 90),Z943,Z943⟩,⟨(R Z1894 u53 53),(R Z6865 u4 4),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u62 Z2792 62),Z7700,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4362,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),(R Z5565 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u100 100),(R Z6972 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R Z3119 u122 122)⟩,⟨⟨Z493,(R Z4995 u100 100),Z493,Z493⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6515,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2262 12),Z7147,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3475⟩,⟨⟨(R u7 Z710 7),(R (R Z5195 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1643,(R Z6782 u4 4),Z1643,Z1643⟩,⟨Z2487,(R Z7434 u28 28),Z2487,Z2487⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4125 u26 26) u84 84) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z5401 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1940,Z6885,Z1940,Z1940⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7752 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4510 u100 100) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1201 56),Z5633,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2136,Z7020,Z2136,Z2136⟩,(R Z3234 u64 64)⟩,⟨⟨Z620,(R Z5065 u84 84),Z620,Z620⟩,⟨(R Z1495 u125 125),(R Z6723 u4 4),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2332,(R Z7217 u28 28),Z2332,Z2332⟩,Z3522⟩,⟨⟨(R u71 Z749 71),(R Z5234 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1669 1),(R Z6802 u4 4),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2506,Z7479,Z2506,Z2506⟩,Z3756⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4248,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1079,Z5436,Z1079,Z1079⟩,⟨(R Z1976 u118 118),Z6903,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),(R Z5716 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2188 u122 122),Z7068,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3339⟩,⟨⟨Z651,(R Z5088 u84 84),Z651,Z651⟩,⟨Z1562,(R Z6742 u4 4),Z1562,Z1562⟩,⟨(R u126 Z2391 126),Z7300,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3596⟩,⟨⟨Z798,(R (R (R Z5315 u26 26) u90 90) u100 100),Z798,Z798⟩,⟨(R u114 Z1746 114),(R Z6827 u4 4),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2646,(R Z7589 u28 28),Z2646,Z2646⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z859 u113 113),(R (R Z5344 u26 26) u90 90),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1823,(R Z6851 u4 4),Z1823,Z1823⟩,⟨(R u56 Z2685 56),(R Z7649 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨Z288,(R (R Z4306 u26 26) u90 90),Z288,Z288⟩,⟨(R Z1128 u118 118),Z5510,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2023 71),Z6939,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u12 Z441 12),Z4959,(R u12 Z441 12),(R u12 Z441 12)⟩,⟨Z1384,Z6079,Z1384,Z1384⟩,⟨(R u107 Z2240 107),Z7105,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3441⟩,⟨⟨Z691,(R (R (R Z5137 u84 84) u100 100) u127 127),Z691,Z691⟩,⟨Z1614,(R Z6762 u4 4),Z1614,Z1614⟩,⟨Z2454,Z7390,Z2454,Z2454⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4057 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R (R Z5371 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1902,(R Z6869 u4 4),Z1902,Z1902⟩,⟨(R u117 Z2864 117),Z7724,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4383,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5588 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6980,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z540 u76 76),Z5014,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1461,(R Z6551 u28 28),Z1461,Z1461⟩,⟨Z2280,Z7159,Z2280,Z2280⟩,Z3498⟩,⟨⟨(R u7 Z719 7),(R (R Z5200 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1650,(R Z6786 u4 4),Z1650,Z1650⟩,⟨Z2491,Z7439,Z2491,Z2491⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4142 u84 84) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1049 u53 53),(R (R (R Z5417 u26 26) u90 90) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1951,Z6889,Z1951,Z1951⟩,⟨(R u57 Z2933 57),(R Z7761 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4551 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),(R Z5652 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2162 u46 46),Z7025,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u126 Z3306 126)⟩,⟨⟨Z628,(R (R Z5072 u84 84) u127 127),Z628,Z628⟩,⟨(R u126 Z1530 126),(R Z6727 u4 4),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2342 u125 125),Z7241,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3533⟩,⟨⟨(R u12 Z759 12),Z5242,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u65 Z1689 65),(R Z6809 u4 4),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z7502 u28 28),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4266 u26 26) u90 90) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5443 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1986 7),Z6919,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3018⟩,⟨⟨Z386,(R (R Z4921 u26 26) u90 90),Z386,Z386⟩,⟨Z1361,(R Z5746 u127 127),Z1361,Z1361⟩,⟨(R u107 Z2220 107),Z7074,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3375⟩,⟨⟨Z657,(R Z5094 u84 84),Z657,Z657⟩,⟨Z1574,(R Z6746 u4 4),Z1574,Z1574⟩,⟨Z2401,(R Z7322 u28 28),Z2401,Z2401⟩,Z3614⟩,⟨⟨(R Z806 u76 76),(R (R Z5320 u26 26) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u114 Z1758 114),(R Z6832 u4 4),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2657,(R Z7593 u28 28),Z2657,Z2657⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z897 114),(R (R (R Z5351 u26 26) u90 90) u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1830,(R Z6855 u4 4),Z1830,Z1830⟩,⟨(R u117 Z2761 117),(R Z7689 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z292,(R (R (R Z4310 u26 26) u90 90) u127 127),Z292,Z292⟩,⟨(R u7 Z1137 7),Z5516,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2042 56),(R Z6949 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3105⟩,⟨⟨Z473,(R Z4978 u127 127),Z473,Z473⟩,⟨Z1390,Z6245,Z1390,Z1390⟩,⟨Z2254,Z7123,Z2254,Z2254⟩,Z3451⟩,⟨⟨Z699,(R Z5165 u84 84),Z699,Z699⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6772 u4 4),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7400,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4063,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R (R Z5377 u26 26) u90 90),Z969,Z969⟩,⟨(R u117 Z1911 117),(R Z6876 u4 4),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 Z2884 56),(R Z7735 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4427,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1177,Z5601,Z1177,Z1177⟩,⟨(R u121 Z2115 121),(R Z6993 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u12 Z559 12),(R Z5041 u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1472 u30 30),(R Z6714 u4 4),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2316 u46 46),Z7166,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3505⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5207 u26 26) u90 90) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1654,(R Z6790 u4 4),Z1654,Z1654⟩,⟨Z2498,(R Z7447 u28 28),Z2498,Z2498⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4163 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1058 117),Z5424,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,Z6893,Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z7823,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4623,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5662 u100 100) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2173,Z7036,Z2173,Z2173⟩,Z3322⟩,⟨⟨Z635,(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),Z635,Z635⟩,⟨(R u126 Z1542 126),(R Z6733 u4 4),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2347 u125 125),(R Z7252 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3572⟩,⟨⟨(R u12 Z771 12),(R Z5248 u100 100),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1700 65),(R Z6814 u4 4),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2619,(R Z7526 u28 28),Z2619,Z2619⟩,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4274 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,Z5456,Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z6924,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z4937 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1368,(R Z5788 u127 127),Z1368,Z1368⟩,⟨(R u107 Z2224 107),Z7080,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3384⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5102 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1582,(R Z6750 u4 4),Z1582,Z1582⟩,⟨Z2415,Z7348,Z2415,Z2415⟩,Z3618⟩,⟨⟨Z811,(R (R Z5327 u26 26) u90 90),Z811,Z811⟩,⟨Z1771,(R Z6838 u4 4),Z1771,Z1771⟩,⟨(R Z2661 u113 113),Z7613,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,(R (R (R Z5356 u26 26) u90 90) u100 100),Z922,Z922⟩,⟨(R Z1843 u4 4),(R Z6859 u4 4),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7693 u28 28),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z296,(R Z4322 u100 100),Z296,Z296⟩,⟨(R u7 Z1146 7),(R (R Z5531 u100 100) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,Z6964,Z2052,Z2052⟩,Z3115⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4986,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1427,Z6313,Z1427,Z1427⟩,⟨(R u12 Z2258 12),(R Z7132 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3456⟩,⟨⟨Z703,(R (R Z5177 u84 84) u127 127),Z703,Z703⟩,⟨Z1638,(R Z6776 u4 4),Z1638,Z1638⟩,⟨Z2482,(R Z7413 u28 28),Z2482,Z2482⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4091,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z983,(R (R Z5392 u26 26) u90 90),Z983,Z983⟩,⟨Z1925,(R Z6880 u4 4),Z1925,Z1925⟩,⟨(R u56 Z2891 56),(R Z7742 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4471 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1193,Z5615,Z1193,Z1193⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7000 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3230⟩,⟨⟨Z599,(R Z5060 u84 84),Z599,Z599⟩,⟨Z1484,(R Z6718 u4 4),Z1484,Z1484⟩,⟨Z2323,Z7197,Z2323,Z2323⟩,Z3512⟩,⟨⟨(R u71 Z742 71),Z5212,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1658,(R Z6795 u4 4),Z1658,Z1658⟩,⟨Z2502,Z7456,Z2502,Z2502⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4191 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1067 117),(R Z5431 u100 100),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1971 u118 118),Z6897,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2947 57),Z7845,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4666,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),(R Z5691 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2183 u122 122),Z7059,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3328⟩,⟨⟨Z646,(R (R (R Z5081 u26 26) u84 84) u90 90),Z646,Z646⟩,⟨Z1554,(R (R Z6738 u4 4) u28 28),Z1554,Z1554⟩,⟨(R u126 Z2384 126),Z7296,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3591⟩,⟨⟨(R u12 Z777 12),(R Z5276 u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1723,(R (R Z6819 u4 4) u28 28),Z1723,Z1723⟩,⟨Z2635,(R Z7568 u28 28),Z2635,Z2635⟩,Z3826⟩⟩,⟨⟨⟨Z247,(R (R Z4284 u26 26) u90 90),Z247,Z247⟩,⟨Z1110,Z5468,Z1110,Z1110⟩,⟨(R u71 Z2010 71),Z6928,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4941 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,(R Z5957 u4 4),Z1373,Z1373⟩,⟨(R u107 Z2230 107),Z7090,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3390⟩,⟨⟨Z681,(R Z5117 u84 84),Z681,Z681⟩,⟨Z1591,(R (R Z6754 u4 4) u28 28),Z1591,Z1591⟩,⟨(R u107 Z2428 107),(R Z7358 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3641⟩,⟨⟨(R u1 Z828 1),(R (R Z5332 u26 26) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1791 u43 43),(R (R Z6842 u4 4) u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2666,Z7628,Z2666,Z2666⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5340 u26 26) u90 90) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,(R (R Z6847 u4 4) u28 28),Z1819,Z1819⟩,⟨Z2676,(R Z7646 u28 28),Z2676,Z2676⟩⟩,⟨⟨Z271,(R (R Z4294 u26 26) u90 90),Z271,Z271⟩,⟨(R Z1125 u118 118),(R Z5502 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2019 71),(R Z6936 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3071⟩,⟨⟨(R u65 Z431 65),(R (R Z4950 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R (R Z5991 u4 4) u28 28),Z1378,Z1378⟩,⟨(R u107 Z2237 107),Z7100,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3436⟩,⟨⟨Z686,(R (R Z5126 u84 84) u127 127),Z686,Z686⟩,⟨(R Z1604 u127 127),(R Z6759 u4 4),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u107 Z2438 107),Z7383,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3947,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z954,(R (R Z5365 u26 26) u90 90),Z954,Z954⟩,⟨(R Z1897 u53 53),(R Z6866 u4 4),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2825,Z7707,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z309 7),(R Z4374 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),(R Z5571 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6975,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R Z3120 u122 122)⟩,⟨⟨(R Z519 u43 43),(R (R Z5001 u100 100) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6525,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2269 107),Z7148,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3488⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5196 u26 26) u90 90) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1644,(R (R Z6783 u4 4) u28 28),Z1644,Z1644⟩,⟨Z2488,Z7435,Z2488,Z2488⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,(R (R (R Z5402 u26 26) u90 90) u127 127),Z1044,Z1044⟩,⟨(R Z1945 u46 46),Z6886,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7754 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4523,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1203,Z5636,Z1203,Z1203⟩,⟨(R Z2157 u46 46),Z7021,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R Z3235 u64 64)⟩,⟨⟨Z621,(R Z5066 u84 84),Z621,Z621⟩,⟨(R Z1496 u125 125),(R Z6724 u4 4),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2334,Z7227,Z2334,Z2334⟩,Z3524⟩,⟨⟨(R u71 Z751 71),(R Z5235 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),(R Z6804 u4 4),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2602 114),Z7480,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3757⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4255 u26 26) u90 90),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1082,Z5438,Z1082,Z1082⟩,⟨Z1977,Z6905,Z1977,Z1977⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z368 71),(R Z4908 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1282 u90 90),Z5733,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2216 107),Z7071,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3341⟩,⟨⟨Z652,(R Z5089 u84 84),Z652,Z652⟩,⟨Z1563,(R Z6743 u4 4),Z1563,Z1563⟩,⟨(R u126 Z2393 126),Z7302,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3609⟩,⟨⟨Z799,(R (R Z5316 u26 26) u90 90),Z799,Z799⟩,⟨(R u114 Z1755 114),(R (R Z6829 u4 4) u28 28),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2647,(R Z7590 u28 28),Z2647,Z2647⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R (R Z5345 u26 26) u90 90),Z864,Z864⟩,⟨Z1824,(R Z6852 u4 4),Z1824,Z1824⟩,⟨Z2686,Z7678,Z2686,Z2686⟩⟩,⟨⟨Z289,(R (R Z4307 u26 26) u90 90),Z289,Z289⟩,⟨Z1129,Z5511,Z1129,Z1129⟩,⟨Z2030,Z6940,Z2030,Z2030⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z447,Z4969,Z447,Z447⟩,⟨Z1386,Z6081,Z1386,Z1386⟩,⟨(R u107 Z2241 107),Z7107,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3443⟩,⟨⟨Z692,(R Z5141 u84 84),Z692,Z692⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6764 u4 4),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2463,Z7391,Z2463,Z2463⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4058 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5372 u26 26) u90 90) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1903 117),(R Z6872 u4 4),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7725,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4391,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R Z5591 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R Z6982 u28 28),Z2083,Z2083⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u12 Z547 12),(R Z5020 u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1469 u30 30),(R Z6555 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7163,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3500⟩,⟨⟨(R u7 Z720 7),(R (R Z5201 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1651,(R Z6787 u4 4),Z1651,Z1651⟩,⟨Z2493,Z7440,Z2493,Z2493⟩,Z3710⟩⟩,⟨⟨⟨Z88,(R (R Z4143 u84 84) u100 100),Z88,Z88⟩,⟨(R u117 Z1053 117),(R Z5419 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1952,Z6890,Z1952,Z1952⟩,⟨(R u57 Z2936 57),(R Z7764 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4562,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5653 u100 100),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2164,Z7026,Z2164,Z2164⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z629,(R (R (R Z5073 u26 26) u84 84) u90 90),Z629,Z629⟩,⟨(R u126 Z1535 126),(R Z6729 u4 4),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2344 u125 125),Z7243,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3545⟩,⟨⟨Z762,Z5245,Z762,Z762⟩,⟨(R u65 Z1692 65),(R Z6810 u4 4),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z7508,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3761⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4267 u26 26) u90 90) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5447 u100 100),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1987 7),Z6920,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3019 57)⟩,⟨⟨Z387,Z4924,Z387,Z387⟩,⟨(R Z1363 u28 28),(R Z5752 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2221 107),Z7075,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3376⟩,⟨⟨Z663,(R Z5097 u84 84),Z663,Z663⟩,⟨Z1578,(R Z6747 u4 4),Z1578,Z1578⟩,⟨Z2403,Z7338,Z2403,Z2403⟩,Z3615⟩,⟨⟨(R Z807 u76 76),(R (R Z5322 u26 26) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1760 u100 100),(R Z6834 u4 4),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2658,(R Z7594 u28 28),Z2658,Z2658⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z909 114),(R (R (R Z5352 u26 26) u90 90) u100 100),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1832,(R Z6856 u4 4),Z1832,Z1832⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z7690 u28 28),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z293,(R (R (R Z4311 u26 26) u90 90) u127 127),Z293,Z293⟩,⟨(R u7 Z1139 7),Z5519,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2044 56),Z6955,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3106⟩,⟨⟨Z484,Z4980,Z484,Z484⟩,⟨Z1391,Z6269,Z1391,Z1391⟩,⟨(R u12 Z2255 12),Z7124,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3452⟩,⟨⟨Z700,(R Z5170 u84 84),Z700,Z700⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6773 u4 4),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7407,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4067,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z971,(R (R Z5380 u26 26) u90 90),Z971,Z971⟩,⟨(R u117 Z1914 117),(R Z6877 u4 4),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 Z2885 56),(R Z7736 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4439,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R Z5607 u127 127),Z1182,Z1182⟩,⟨(R u121 Z2117 121),(R Z6995 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3203 126)⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R (R Z5057 u26 26) u84 84) u90 90),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1475,(R Z6715 u4 4),Z1475,Z1475⟩,⟨(R Z2318 u46 46),Z7167,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3506⟩,⟨⟨(R u71 Z736 71),Z5208,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1655,(R Z6791 u4 4),Z1655,Z1655⟩,⟨Z2499,(R Z7448 u28 28),Z2499,Z2499⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1060,Z5426,Z1060,Z1060⟩,⟨Z1961,Z6894,Z1961,Z1961⟩,⟨(R u57 Z2941 57),Z7830,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4624,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5664 u100 100),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2175,Z7039,Z2175,Z2175⟩,Z3325⟩,⟨⟨Z638,(R (R (R Z5077 u26 26) u84 84) u90 90),Z638,Z638⟩,⟨(R u126 Z1546 126),(R Z6734 u4 4),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2377 126),(R Z7255 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3575⟩,⟨⟨Z773,Z5258,Z773,Z773⟩,⟨(R u65 Z1703 65),(R Z6815 u4 4),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,(R Z7527 u28 28),Z2620,Z2620⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4275 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,Z5457,Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6925,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z4938 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1369,Z5830,Z1369,Z1369⟩,⟨(R u107 Z2225 107),Z7082,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3385⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5104 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1584,(R Z6751 u4 4),Z1584,Z1584⟩,⟨(R Z2423 u43 43),Z7349,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3619⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5328 u26 26) u90 90) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u43 43),(R (R Z6839 u4 4) u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2662 u113 113),Z7614,(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3907,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R (R (R Z5358 u26 26) u90 90) u100 100),Z926,Z926⟩,⟨(R Z1844 u4 4),(R Z6860 u4 4),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z7694 u28 28),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨Z298,Z4342,Z298,Z298⟩,⟨(R u7 Z1148 7),(R Z5541 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,Z6965,Z2058,Z2058⟩,Z3116⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4989,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6325,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2259,(R Z7133 u28 28),Z2259,Z2259⟩,Z3458⟩,⟨⟨Z704,(R (R Z5192 u84 84) u127 127),Z704,Z704⟩,⟨Z1639,(R Z6777 u4 4),Z1639,Z1639⟩,⟨Z2484,Z7419,Z2484,Z2484⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4094,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z992 u28 28),(R (R Z5395 u26 26) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1928,(R Z6881 u4 4),Z1928,Z1928⟩,⟨(R u56 Z2894 56),(R Z7743 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4485 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1195 56),(R Z5616 u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7003,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3231⟩,⟨⟨Z602,(R (R Z5061 u84 84) u100 100),Z602,Z602⟩,⟨Z1485,(R Z6719 u4 4),Z1485,Z1485⟩,⟨Z2325,Z7198,Z2325,Z2325⟩,Z3515⟩,⟨⟨(R u71 Z745 71),(R Z5221 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,(R (R Z6796 u4 4) u28 28),Z1659,Z1659⟩,⟨Z2503,Z7457,Z2503,Z2503⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4210,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1070,Z5432,Z1070,Z1070⟩,⟨(R Z1973 u118 118),Z6898,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2948 57),Z7852,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4671 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),(R (R Z5692 u100 100) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2185 u122 122),Z7060,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3333⟩,⟨⟨Z647,(R (R (R Z5083 u26 26) u84 84) u90 90),Z647,Z647⟩,⟨Z1556,(R Z6739 u4 4),Z1556,Z1556⟩,⟨(R u126 Z2386 126),(R Z7297 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3593⟩,⟨⟨Z782,Z5285,Z782,Z782⟩,⟨Z1734,(R Z6822 u4 4),Z1734,Z1734⟩,⟨Z2638,(R Z7578 u28 28),Z2638,Z2638⟩,Z3827⟩⟩,⟨⟨⟨Z267,(R (R Z4285 u26 26) u90 90),Z267,Z267⟩,⟨Z1114,(R Z5472 u127 127),Z1114,Z1114⟩,⟨(R u71 Z2012 71),Z6929,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z4942 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1374,(R Z5959 u4 4),Z1374,Z1374⟩,⟨(R u107 Z2232 107),Z7091,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3424⟩,⟨⟨Z682,(R Z5119 u84 84),Z682,Z682⟩,⟨Z1600,(R Z6755 u4 4),Z1600,Z1600⟩,⟨Z2429,Z7365,Z2429,Z2429⟩,Z3644⟩,⟨⟨(R u1 Z830 1),(R (R Z5333 u26 26) u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u107 Z1802 107),(R (R Z6843 u4 4) u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u56 Z2671 56),Z7630,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32530 ok32530)
