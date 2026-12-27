import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s14597 : Store4 := (node (node (node (node (node (lf 155653) (lf 1646665) (lf 2105595) (lf 868416)) (node (lf 5704458261) (lf 1630359) (lf 3342673) (lf 8412670162993851039802)) (node (lf 15503646887) (lf 7181475939) (lf 10201071640) (lf 1008926170412744794)) (node (lf 32439015923739) (lf 1958119) (lf 1035951066443415592) (lf 32439015923739))) (node (node (lf 9463472261) (lf 119860459299010) (lf 9445881521099734106302) (lf 126457528238156)) (node (lf 1677893641) (lf 15101239449) (lf 3539301) (lf 1026943867054456896)) (node (lf 11068532859376786292772) (lf 9003074083391570215076) (lf 8265042148516679974936) (lf 134703329247300)) (node (lf 69823216705591) (lf 2007219) (lf 123156845821996) (lf 69823216705591))) (node (node (lf 79791760605864921497911300) (lf 6376005711) (lf 3326217) (lf 139652607492186)) (node (lf 172045) (lf 1810525) (lf 3473785) (lf 8265096218100487585864)) (node (lf 1958079) (lf 66527500755045) (lf 524328) (lf 828753600967917590)) (node (lf 15235375299) (lf 8121147495) (lf 8486421102795223040044) (lf 15235375299))) (node (node (lf 1140957193) (lf 1728659) (lf 3424567) (lf 9150422830154240180278)) (node (lf 15235113123) (lf 14832804045) (lf 14227767307) (lf 8043735291414593568844)) (node (lf 101717107957927) (lf 1941613) (lf 125351036977192) (lf 855785096081817648)) (node (lf 112713432342661) (lf 1693419988264583272) (lf 126456051843126) (lf 112713432342661)))) (node (node (node (lf 548883) (lf 57729259986953) (lf 2105565) (lf 116561655005256)) (node (lf 116558434312338) (lf 1108007568218308758) (lf 3490133) (lf 918844280247222336)) (node (lf 26940786663433) (lf 15369789603) (lf 123155503644696) (lf 9372063005305799114848)) (node (lf 105015911276699) (lf 15973843120) (lf 1117018059967332392) (lf 105015911276699))) (node (node (lf 10000375941) (lf 42336231399437) (lf 2105599) (lf 119860995244116)) (node (lf 12416393365) (lf 104576584825608357357961290) (lf 3441003) (lf 1035953265466703936)) (node (lf 8707709976289488486540) (lf 57731273252903) (lf 8412724187497681911832) (lf 828759097586614280)) (node (lf 17114325175) (lf 2056371) (lf 136350985551916) (lf 17114325175))) (node (node (lf 13422895236) (lf 53331750395977) (lf 3227927) (lf 136354475212896)) (node (lf 532505) (lf 761947) (lf 3375485) (lf 9150539933640156676168)) (node (lf 3959873587) (lf 66527500754985) (lf 14630469672) (lf 828753601907441700)) (node (lf 55530505183301) (lf 7986798647) (lf 1008900881645305900) (lf 55530505183301))) (node (node (lf 663569) (lf 12544308438262509879364) (lf 3408193) (lf 8412670160794827784246)) (node (lf 10773096719422698307588) (lf 69825498701855) (lf 10200875032) (lf 9150539935839179931724)) (node (lf 9076653869361651925158) (lf 7315693645) (lf 954873077803057192) (lf 107764488405060)) (node (lf 117111747289221) (lf 17249018041) (lf 109963645616186) (lf 117111747289221)))) (node (node (node (lf 1335429) (lf 13490512009) (lf 1941693) (lf 126457259802696)) (node (lf 10256524826167014998022) (lf 1745049) (lf 3490139) (lf 1026930672914726976)) (node (lf 57727649128457) (lf 1876069) (lf 136349643374616) (lf 1144039658134257764)) (node (lf 9224218816401005428890) (lf 1007735) (lf 1144040757645852712) (lf 9224218816401005428890))) (node (node (lf 13221666949) (lf 112713566560397) (lf 3252619) (lf 14227947604)) (node (lf 6107389979) (lf 121510733373595) (lf 3482023) (lf 1144050653250650176)) (node (lf 1450151) (lf 127008828350631) (lf 9371954879332323426328) (lf 828743704692031500)) (node (lf 5033730115) (lf 9224480056518695862450) (lf 918828887084367916) (lf 5033730115))) (node (node (lf 614411) (lf 1728595) (lf 3227941) (lf 136354743648356)) (node (lf 2885984291) (lf 6241820749) (lf 3473789) (lf 8412724213885960978504)) (node (lf 12282388627) (lf 57731139051561) (lf 868392) (lf 882806693175001126)) (node (lf 97926681079912863791333380) (lf 16712130743) (lf 1035922479409578028) (lf 97926681079912863791333380))) (node (node (lf 12013707411) (lf 14832803989) (lf 3195205) (lf 9372062982216054931510)) (node (lf 125355869642914) (lf 17114587355) (lf 1026904284635398168) (lf 8486511192379956658252)) (node (lf 9076653868811560468630) (lf 1941709) (lf 1144024264971190312) (lf 122058139566174)) (node (lf 7822338331541218279556) (lf 1007707) (lf 12483117114) (lf 7822338331541218279556)))) (node (node (node (lf 1597603) (lf 58829979623499) (lf 14093884496544902529118) (lf 116561923440716)) (node (lf 1253401) (lf 2040009) (lf 3391845) (lf 1008918473160097856)) (node (lf 10994520700901422022666) (lf 107598678076773038304034852) (lf 83569997774872) (lf 134702523777060)) (node (lf 1564735) (lf 1007715) (lf 109962706092076) (lf 1564735))) (node (node (lf 319495) (lf 1062970472097464460) (lf 3178761) (lf 125358956118106)) (node (lf 14631256219) (lf 9224371956933029675162) (lf 3375481) (lf 8486421118188385828936)) (node (lf 1564843) (lf 1108016365720846502) (lf 918828887084204072) (lf 828747003763834900)) (node (lf 14161584323) (lf 2040053) (lf 7527172396562072010796) (lf 14161584323))) (node (node (lf 112711552835717) (lf 14295916739) (lf 3522861) (lf 139653412798566)) (node (lf 12013838499) (lf 14832853205) (lf 3408255) (lf 9150611991234194735176)) (node (lf 1499191) (lf 109412288176133265261609034) (lf 1026920777309929512) (lf 999900283486847014)) (node (lf 125907840311491) (lf 2023655) (lf 112162400469046) (lf 125907840311491))) (node (node (lf 12013756563) (lf 1728663) (lf 3440973) (lf 8043681238323460374586)) (node (lf 1368103) (lf 1585320401457348688) (lf 7822194189957278826520) (lf 1035940071595622476)) (node (lf 136351858475160) (lf 15906480301) (lf 112157300195368) (lf 136351858475160)) (node (lf 12027628456416746422278) (lf 2056379) (lf 14630469696) (lf 12027628456416746422278))))) (node (node (node (node (lf 548869) (lf 44535120453701) (lf 2056429) (lf 16643981376)) (node (lf 117108257235091) (lf 2023575) (lf 3391829) (lf 981886980462428218)) (node (lf 126456052375714) (lf 7181492323) (lf 109961363914776) (lf 8486529217773582450784)) (node (lf 11585104751532957909034) (lf 2089199) (lf 1117015860944044072) (lf 11585104751532957909034))) (node (node (lf 10000343173) (lf 14631395522) (lf 9445881521099733975230) (lf 13691076684)) (node (lf 10268893321) (lf 14295834777) (lf 3457383) (lf 123152416636992)) (node (lf 95119232770189) (lf 1099008066820014244) (lf 8412616101106624823320) (lf 138001864130628)) (node (lf 12819325111) (lf 2023651) (lf 125355869110316) (lf 12819325111))) (node (node (lf 79791760605869320014209030) (lf 5302214727) (lf 3244303) (lf 125359358771296)) (node (lf 1279072873453092876) (lf 6510321755) (lf 3539321) (lf 8412670170690432434248)) (node (lf 1450033) (lf 57731273498697) (lf 13422362664) (lf 855785094336987158)) (node (lf 1613893) (lf 8121147447) (lf 918828889097732140) (lf 1613893))) (node (node (lf 5435957261) (lf 14698569923) (lf 3391803) (lf 1116992771199598646)) (node (lf 1351717) (lf 1008927827197329612) (lf 15301640203) (lf 8265096220299510841420)) (node (lf 105015642841239) (lf 7315742821) (lf 126450682822696) (lf 101166881767472)) (node (lf 125908377215173) (lf 1693419988264583272) (lf 12214681654) (lf 125908377215173)))) (node (node (node (lf 548899) (lf 44535120437257) (lf 2105533) (lf 119860189937736)) (node (lf 954846693886673028) (lf 1843413) (lf 3359067) (lf 954873077803057216)) (node (lf 57727649128487) (lf 15504007363) (lf 125354526933016) (lf 9150621013826612281444)) (node (lf 9224227824150620029098) (lf 140753462198448) (lf 1144039658134208552) (lf 9224227824150620029098))) (node (node (lf 11074117765) (lf 44535388872717) (lf 17249067233) (lf 123159530176596)) (node (lf 828746454143238280) (lf 104576584825608357357961242) (lf 3457387) (lf 1117018059967332416)) (node (lf 8707709974640019669132) (lf 61029808136231) (lf 8486511163792654336024) (lf 855785093397463048)) (node (lf 139650796044470) (lf 1859795) (lf 139649520484396) (lf 139650796044470))) (node (node (lf 109961364447364) (lf 101553310987325458780586000) (lf 3277079) (lf 139653010145376)) (node (lf 794649) (lf 6510321749) (lf 3391869) (lf 8265123239698251857992)) (node (lf 11289668611578869858322) (lf 57731273269289) (lf 15033172008) (lf 101166076461092)) (node (lf 55531042054213) (lf 17114800375) (lf 1026915280154820652) (lf 55531042054213))) (node (node (lf 1543675923) (lf 12544308438262509879316) (lf 3440961) (lf 9150593966940080570422)) (node (lf 125905692565667) (lf 15101321435) (lf 83567179005976) (lf 9371900864724097204300)) (node (lf 9076653869361651925142) (lf 7315693613) (lf 1026930672914726952) (lf 108864000032838)) (node (lf 125907840311429) (lf 1153058410315284664) (lf 119859250413626) (lf 125907840311429)))) (node (node (node (lf 1597573) (lf 13490495625) (lf 1810621) (lf 13422641224)) (node (lf 12282175639) (lf 1843401) (lf 3318163) (lf 1035937872303685696)) (node (lf 1400875) (lf 107598678076773038304280644) (lf 139648178307096) (lf 1144040757645885542)) (node (lf 9224227823600260169882) (lf 974947) (lf 139646433312808) (lf 9224227823600260169882))) (node (node (lf 13221798021) (lf 1062970472097464516) (lf 3260675) (lf 136353669906516)) (node (lf 120409073868947) (lf 122610245066907) (lf 3359091) (lf 7822338331533634011208)) (node (lf 1564849) (lf 135805726941351) (lf 8486529178191163850776) (lf 828747003226963980)) (node (lf 5033746499) (lf 991349) (lf 954857684640202796) (lf 5033746499))) (node (node (lf 1155085) (lf 6107603027) (lf 3162407) (lf 139653278580836)) (node (lf 2886000675) (lf 761941) (lf 3506557) (lf 8486511190180933402696)) (node (lf 12550824099) (lf 66527500509225) (lf 16643981352) (lf 891813892429758502)) (node (lf 97926681115943860034904068) (lf 17114783975) (lf 1116987273641803820) (lf 97926681115943860034904068))) (node (node (lf 14161191059) (lf 14295802005) (lf 3162439) (lf 1116994970222854202)) (node (lf 125355399856260) (lf 139653010940122) (lf 1035911484024356888) (lf 1008918473831350348)) (node (lf 136901614297241) (lf 1941677) (lf 954875276826345512) (lf 130854232637544)) (node (lf 8412670170696942895236) (lf 1007675) (lf 13422362688) (lf 8412670170696942895236)))) (node (node (node (lf 106663500726404) (lf 120410282221763) (lf 14093884496544902529086) (lf 119860458373196)) (node (lf 1677910037) (lf 1646745) (lf 3424613) (lf 112157300195392)) (node (lf 12550774955) (lf 125909316706469) (lf 1116976278525181976) (lf 134702523793446)) (node (lf 35738356244535) (lf 811091) (lf 112161729380396) (lf 35738356244535))) (node (node (lf 581639) (lf 1062970472097415308) (lf 3211529) (lf 126458467762266)) (node (lf 119859250946194) (lf 9224371956933029609626) (lf 3408249) (lf 918844282260521032)) (node (lf 1958059) (lf 1071983720075411622) (lf 94565113888808) (lf 828753600833699860)) (node (lf 15235326147) (lf 2007269) (lf 7822320301741961707564) (lf 15235326147))) (node (node (lf 11543879812) (lf 14295916691) (lf 3277107) (lf 16643981418)) (node (lf 15235063971) (lf 14832853197) (lf 3441023) (lf 9150620998433449492552)) (node (lf 11437260579116744491030) (lf 109412288176133265261609002) (lf 1144014369366392872) (lf 101166210678822)) (node (lf 125908377182403) (lf 16577781943) (lf 116560447045686) (lf 125908377182403))) (node (node (lf 14161240211) (lf 1827015) (lf 3490125) (lf 8265042167208377647162)) (node (lf 56628540153895) (lf 140752589668572) (lf 8264916047727113371672) (lf 1144026463994724428)) (node (lf 136351858475160) (lf 1957999) (lf 1026937269984591912) (lf 136351858475160)) (node (lf 15503794375) (lf 1007725) (lf 15033172032) (lf 15503794375))))) (node (node (node (node (lf 155659) (lf 57729259987013) (lf 2105589) (lf 17046683712)) (node (lf 117108257235077) (lf 14967005383) (lf 3424597) (lf 1144016568390074426)) (node (lf 22542605918217) (lf 15504023779) (lf 112160387203096) (lf 9150621011627589025888)) (node (lf 11585104751532957909018) (lf 17181819116) (lf 1144037459110920232) (lf 11585104751532957909018))) (node (node (lf 11074084997) (lf 1679437) (lf 9408965512754617893054) (lf 136353133035596)) (node (lf 12416393367) (lf 16711950489) (lf 3359083) (lf 1117015860944044096)) (node (lf 97318390243469) (lf 1892455) (lf 8486403077401597247512) (lf 828752500516749320)) (node (lf 140200551866551) (lf 2023635) (lf 126455380754476) (lf 140200551866551))) (node (node (lf 10201669764) (lf 6375989323) (lf 3293455) (lf 126458870415456)) (node (lf 253975) (lf 6241869909) (lf 3187075) (lf 8486457146985404858440)) (node (lf 35737416605737) (lf 57731273498665) (lf 13690830888) (lf 828753601236353050)) (node (lf 55531042021443) (lf 8523800679) (lf 9150503889449974857772) (lf 55531042021443))) (node (node (lf 139273) (lf 14698569875) (lf 3522875) (lf 7822320307239519846454)) (node (lf 55528357437477) (lf 1826911) (lf 868363) (lf 8412670172889455689804)) (node (lf 100617327796375) (lf 7315742797) (lf 136347495432232) (lf 891817192172601406)) (node (lf 125907571875973) (lf 206716307161204) (lf 139650191573046) (lf 125907571875973)))) (node (node (node (lf 77978150488493595035746308) (lf 57729259970569) (lf 2007277) (lf 123158724870216)) (node (lf 116558232961156) (lf 1745097) (lf 3391835) (lf 981894675969933376)) (node (lf 57727112241161) (lf 15504007331) (lf 126454038577176) (lf 9371981942711529554020)) (node (lf 9224227824150620029082) (lf 17181819056) (lf 126450951569448) (lf 9224227824150620029082))) (node (node (lf 13221601413) (lf 100344827939109294114947140) (lf 2105593) (lf 125358553464916)) (node (lf 1269787) (lf 104576584825608357357895706) (lf 3506539) (lf 1117019159478976576)) (node (lf 8707709976289488437388) (lf 108203214782563847118798886) (lf 1008889886529028120) (lf 891813890416492552)) (node (lf 175926223028272) (lf 1859763) (lf 8412535047308448284716) (lf 175926223028272))) (node (node (lf 106507) (lf 12396644407632502292496) (lf 3391773) (lf 126459138850916)) (node (lf 794689) (lf 6510321741) (lf 3416479) (lf 8412697192288196706376)) (node (lf 12550856883) (lf 66527500738633) (lf 15301640232) (lf 828759099599880230)) (node (lf 55531042086981) (lf 16712130791) (lf 9150611975841031946284) (lf 55531042086981))) (node (node (lf 10134659219) (lf 12544308438262509764628) (lf 3522881) (lf 1026920777712959542)) (node (lf 125905692565637) (lf 140202833862875) (lf 900803493189976088) (lf 8265123241897275113548)) (node (lf 9076626847213796245654) (lf 7315497005) (lf 1035937872303685672) (lf 1071965575314260038)) (node (lf 125908377182341) (lf 1040507) (lf 123157785346106) (lf 125908377182341)))) (node (node (node (lf 1335443) (lf 110514207752328) (lf 9445858999802391134396) (lf 136352864600136)) (node (lf 12282159251) (lf 2040033) (lf 3440993) (lf 109958276907072)) (node (lf 58826892337187) (lf 107598678076773038304280612) (lf 900803493190172696) (lf 1144050653250650218)) (node (lf 12685107373) (lf 974931) (lf 100067101294636) (lf 12685107373))) (node (node (lf 73735) (lf 990904631520952460) (lf 3449251) (lf 139652204838996)) (node (lf 12483518610) (lf 122610245001371) (lf 3539315) (lf 8043699260418551283784)) (node (lf 1958065) (lf 131407143297191) (lf 9150620972045170425880) (lf 828753600296828940)) (node (lf 13356277955) (lf 958565) (lf 1008900880973955116) (lf 13356277955))) (node (node (lf 5167489029) (lf 1745107) (lf 3244331) (lf 15435907174)) (node (lf 11208532131) (lf 761933) (lf 3359103) (lf 8486529204579442917448)) (node (lf 12550824083) (lf 61030211084363) (lf 17046683688) (lf 909828290939273254)) (node (lf 125907571876035) (lf 2089207) (lf 1144008871808679980) (lf 125907571876035))) (node (node (lf 10403111059) (lf 9003002017000365523092) (lf 3227975) (lf 7527172404258653405242)) (node (lf 1026915284114751620) (lf 1843297) (lf 94568200896536) (lf 9371954907919625748556)) (node (lf 12416630936) (lf 15906676941) (lf 1026932871938015272) (lf 12416630936)) (node (lf 8412670172896167501956) (lf 2089211) (lf 13690830912) (lf 8412670172896167501956)))) (node (node (node (lf 872488965) (lf 13691871426) (lf 14093884496544902398014) (lf 123158993305676)) (node (lf 13745439023113) (lf 2039961) (lf 3457381) (lf 1008922871206674496)) (node (lf 102815948431523) (lf 1099008066820260036) (lf 1143997876692058136) (lf 138001058676774)) (node (lf 69823350956091) (lf 111830139851395718072385586) (lf 116559775957036) (lf 69823350956091))) (node (node (lf 1122313) (lf 5436465227) (lf 3227913) (lf 14630600794)) (node (lf 221205) (lf 9224362949183415074970) (lf 3424633) (lf 9150503904843137646664)) (node (lf 1564839) (lf 1108012517094375590) (lf 12214255656) (lf 855785094202769428)) (node (lf 13624729795) (lf 2007253) (lf 8265060173910305767468) (lf 13624729795))) (node (node (lf 13691363460) (lf 1794259) (lf 3359031) (lf 17046683754)) (node (lf 12013854883) (lf 15101305045) (lf 13422362635) (lf 9371981927318366765128)) (node (lf 11437512784544503578662) (lf 109412288176133265261412394) (lf 109955995140136) (lf 1071957877524906022)) (node (lf 117111747322053) (lf 2023607) (lf 123157516910646) (lf 117111747322053))) (node (node (lf 7748434236364146507923) (lf 1826967) (lf 3178833) (lf 8412616119798322495546)) (node (lf 10846928731713944436742) (lf 1859683) (lf 100065759117336) (lf 9150611997831264501844)) (node (lf 16644513944) (lf 69826438324327) (lf 1035947767908483112) (lf 16644513944)) (node (lf 15503777987) (lf 893021) (lf 15301640256) (lf 15503777987))))) (node (node (node (node (lf 548875) (lf 44535120453641) (lf 2105581) (lf 112163608428616)) (node (lf 83572884127876) (lf 16577716423) (lf 3473749) (lf 9372062984415078187066)) (node (lf 57727112241189) (lf 15369789635) (lf 116558433779736) (lf 9371981940512506298464)) (node (lf 105016045559963) (lf 140753462198448) (lf 1035953265466703912) (lf 105016045559963))) (node (node (lf 13221568645) (lf 44535388921925) (lf 17249067257) (lf 139651667968076)) (node (lf 10268876937) (lf 1117015867118911640) (lf 3391851) (lf 1144037459110920256)) (node (lf 8707709976289488486564) (lf 61029942616103) (lf 9371846792941266337816) (lf 828753600028393480)) (node (lf 17114325179) (lf 2023603) (lf 11543593004) (lf 17114325179))) (node (node (lf 109961364447364) (lf 7449862223) (lf 3162391) (lf 15033253984)) (node (lf 6375596055) (lf 6241869901) (lf 3219847) (lf 954873079279550536)) (node (lf 1450157) (lf 66527500755017) (lf 14227767336) (lf 855785094605422618)) (node (lf 46734412161093) (lf 8523800631) (lf 9371864818334892130348) (lf 46734412161093))) (node (node (lf 5435957257) (lf 1744981) (lf 3350935) (lf 8265042165009354391606)) (node (lf 55528357404677) (lf 69825498701915) (lf 17046683655) (lf 954875278302806092)) (node (lf 7010591510958326464662) (lf 7315742765) (lf 918844280247222312) (lf 104465953521726)) (node (lf 125908377247941) (lf 206716307144808) (lf 12482773050) (lf 125908377247941)))) (node (node (node (lf 1204357) (lf 110514274869385) (lf 1941725) (lf 125357748158536)) (node (lf 116558434312324) (lf 2040021) (lf 3440987) (lf 1008916274136809536)) (node (lf 57727112224777) (lf 1035953273856082082) (lf 10201415704) (lf 1117018059967381604)) (node (lf 9224227824150619963546) (lf 17181802672) (lf 1117019159478976552) (lf 9224227824150619963546))) (node (node (lf 11074183301) (lf 100344827939107644646129676) (lf 2105569) (lf 126458065109076)) (node (lf 6107127827) (lf 104576584816600607743361050) (lf 3285391) (lf 136347495776320)) (node (lf 1450155) (lf 131407143526567) (lf 9150593950447406153752) (lf 101164197412872)) (node (lf 4765294659) (lf 1728691) (lf 819749697295401004) (lf 4765294659))) (node (node (lf 352267) (lf 12396644407632502259728) (lf 3490077) (lf 15301689444)) (node (lf 6510092313) (lf 794717) (lf 3441021) (lf 9150566955237920948296)) (node (lf 12282388643) (lf 66527500738601) (lf 15435874344) (lf 855785095410728998)) (node (lf 97926090784102505085681668) (lf 2040055) (lf 9371972904725949218860) (lf 97926090784102505085681668))) (node (node (lf 10403094675) (lf 14832804037) (lf 3547567) (lf 9371981917422762115126)) (node (lf 94569074278532) (lf 17114603743) (lf 1008889885857480728) (lf 981896876067078220)) (node (lf 9076653869361651826838) (lf 1941733) (lf 1117002666804314152) (lf 111063023288394)) (node (lf 8412670172896167502018) (lf 1007723) (lf 125356808634426) (lf 8412670172896167502018)))) (node (node (node (lf 1597587) (lf 1663051) (lf 69826438225983) (lf 139651399532616)) (node (lf 100065759912082) (lf 1843353) (lf 3514795) (lf 1117002666804314176)) (node (lf 58827831877675) (lf 107598678076771388835266596) (lf 1026904284635594776) (lf 138001058529300)) (node (lf 12685099180) (lf 974899) (lf 11543248940) (lf 12685099180))) (node (node (lf 188423) (lf 1062962225558880396) (lf 3383707) (lf 123159932829786)) (node (lf 14631002258) (lf 9224371956933029675210) (lf 3252619) (lf 8412634141893413404744)) (node (lf 1400999) (lf 1108016365720846534) (lf 11543085096) (lf 101164465848332)) (node (lf 13624713411) (lf 958549) (lf 94565114052652) (lf 13624713411))) (node (node (lf 5167751181) (lf 14698586323) (lf 3309867) (lf 136354877866086)) (node (lf 11476967587) (lf 15101305051) (lf 3383707) (lf 1026930673317609544)) (node (lf 837769598262853778) (lf 61030211084331) (lf 954863182198259752) (lf 101166210482214)) (node (lf 117111747289283) (lf 17114783927) (lf 12214337590) (lf 117111747289283))) (node (node (lf 12013723795) (lf 1728711) (lf 3260743) (lf 7822320309438543102010)) (node (lf 125355869642884) (lf 6510338129) (lf 774702703086764056) (lf 1026932872340865100)) (node (lf 16644513974) (lf 15906676909) (lf 1035940071326973992) (lf 16644513974)) (node (lf 1630279) (lf 2056411) (lf 14227767360) (lf 1630279)))) (node (node (node (lf 4630585349) (lf 14631403723) (lf 9445881521099734106334) (lf 125358016593996)) (node (lf 1677910025) (lf 15101239497) (lf 3506533) (lf 1026937269984591936)) (node (lf 24741897609229) (lf 1099008066820260004) (lf 7822320290746845429784) (lf 134702926594110)) (node (lf 69823350956087) (lf 2023669) (lf 119858310889516) (lf 69823350956087))) (node (node (lf 79791760533807327459983364) (lf 5436465223) (lf 3260681) (lf 136354072559706)) (node (lf 221197) (lf 9224371956382669815962) (lf 3449251) (lf 8043735289215570313288)) (node (lf 1958055) (lf 1108016365720617126) (lf 12482723880) (lf 101165002719252)) (node (lf 14161633475) (lf 8523817079) (lf 8412634126500250615852) (lf 14161633475))) (node (node (lf 9961593097067841011718) (lf 1728707) (lf 3408183) (lf 139654620758136)) (node (lf 15235080355) (lf 15101305037) (lf 13690830859) (lf 1117002666804592712)) (node (lf 11437512784544503480342) (lf 109412288167125515646877738) (lf 123151745286184) (lf 101166479114282)) (node (lf 125907840344261) (lf 2039929) (lf 125356540198966) (lf 125907840344261))) (node (node (lf 1220629) (lf 2023623) (lf 3244369) (lf 8265060181606887161914)) (node (lf 127005875298467) (lf 6913040483) (lf 102264782405656) (lf 9371972926716181774420)) (node (lf 1531963) (lf 17114718439) (lf 1026943867054456872) (lf 1531963)) (node (lf 126457260597442) (lf 1711434936395595868) (lf 15435874368) (lf 126457260597442))))))
set_option maxRecDepth 524288 in
private def p14597 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf5c210405f806e031c02f438d84be07041d843898712101c1c6483183820872417c45b094a0ab2416c50b010218b2415c4bb09320c4a1e9c37f07a6107a414c3c107c1209e12a83dd0761012e011804a904b0c04189482381260f7414d882184ba0adc4018288903f0c1418e47fd863e0c7401987fc83f30b0c17381f8903b07540f2801a90370c140fd833c90330dfc1c247b187a61ec240bc48904d11ce61bd841a8e631ce405f873089570ecc0d084aa902b094c135481388b612741894811860a0ec2407c3f308dd203617382aa8ff7097415e457b8ff609a22b9c57b0ae607242b447b387da0d9c1be87b28f0b087411182db0fb9135626a84b889af1e141f040fd860203f21cbc7c70eed057e26b803a82b7056c1cb815e811700bc0454431806e10c2405c03300350466068811f0231202602e8128900f0bfc18a480585ba1052047c06f01690226047800f0111200e0de81fe90030dbc1c741f586de10520f7c1ef002607d23ffc42d08291ff60db81f08ff712241ff439b89061264189839b04d11fe612b82748fef079c13a435b899212041ad47f581261fce1ee82888fe30f740b5435988b612941ac41b987560c7c18e8033037207c23f7c1e706411fb61ee809302d51fae0cc818c8fd30c2400d47e78822102c1c247e585ce0aa23f1c3bf07c91f86184830700351f7e12b82b68fbb097415c47db832a1052157c2c5055d1f460c384148f770f5421147b980a2013c3cc47ab888a12a23cfc7c707c91e661808358855f094c157442587aa10923bfc2db05791de6016805c89af1ee401f44d380420172268c07501690ace159877881eb0ec43c9801b060e03d205cc25d05ae0bac15b407b816a02e403d82b6899f0c3c1d844cd84a607e2265c211008d131e1708414898b06bc01d44658426012a1cec465073906060c0843681ef1e4c07a40d381ee034a25fc141083d11561ea841e88a306d40f941bb837606e41d840e981d2114422a44b78046011225ac3dd02e105be1ee816882cf059c1d3816e883b0fb420e44b180ce1f42127c241049d12be1f684c489570fb43bf449b805e1e621afc3f90f3d0246062809086bb0fb43dd404187da1eaa01ac035008100fe01a803e808700d4021435b87de0d721acc3ef06bd0c5e1f7835a855b0fbc1ac42a987e20ab20fcc3f1055103f61da8316807300e407e403b807607e2136c3b704d909ae1db826a88330fb420c418387e6060a157c3f1055d0aae1f882aa830b0fcc0c243e787660f9a134c3b704d1106e1f6841a86330ed418c4313876a0c4a18ac3b50629118625f8460892f12fc24d446f899a12d2226c4cd0899114625b845088db11bc236446588de119222cc46f08b1124624b84908913125c244447b892e11ea227c497089d129625884aa894712c4251449d89621272240c4d70949119e2338480829712bc0a54471898e11c21ffc4d307fd12d626583fe88b713441ff4433899e0ffa1cec4b50739052e22d814a801b10cc00640d38072034a3d8c3f50f611e961dc87a48f3700bc3cd431f87760c7a212c3f5084910861fa8420831b0fe40c6441f87ea107a211c3f508450ae61fb82b885770fdc15d42bd87ee0af215bc3f7056d0c761dd831c86470eec191432187760c8213ac3bd04e90fae1dc83ea83270fe40c9418f87f2063a0c5c3f903150afe1fb82be8fb310ac20a47d786f2049a23ec47d04991f5601280488f7311cc21c440382660e2a09ac403026a1ee23e9c131071d1f46105824a812300d404f8090892710f423f424f85ee093a22bc49308ad1f3e015812301ae03ba08cc04f02311f161d987c48f9b06740d64463899a118a3e5c125094d1f26012804487c70f8c3e3c3ff0976133426547c5877e0f8a246c4cd09191f0e0a184bd86f60e1a222c4bf0979017e222805e8907133424144d589ae1354235478981aa03ba201c40108060e3a21ec4b7087912ce01b8090886f0e741ff87890965107621b841c898b0ecc21b846a8887110c02f4475896e11d2224c4b70891114e1be85a4888f131422340f781ee114a3e0c13d02d91efe262845288e71314239443180be110c21884490121129e015805a81ef131421c40f1899a129a008c0f1002203da3dec3f907ee02e2069c0d301f91eee1df841b0efa0f823dcc40308020e123dbc0130f6b006407747b3878a106c21bc4d5086e132626483fe8eff0efc3bf47b188520dfc21040dd81ba037c1d847af812605b23d4c3c1068e0f82235c3bf0f5110d625e843508d606b23d6c79300351eae1e3841c88bb135c22e47a987da10721f2c3b307c9121625f84848917135c24547a78762005400b830e892b0b841ba81e704650be617c84bd097e12523d2c42707d51e8e007801703e11e8606c80d703211e7e0c6879d827206423cdc071010d1ba60de82228dcb15cc374834f0dc91e66043801501e506461fc81908f2f11dc225c4af08951e561ff849b097e133a3c9c0d901b60ec23c8c385026a0e3a3c7c23d04991e3616f823a88d30ffc0d684cb099a11a23c5c2c707e208641b282a907fe122c3c4c4d709911e1e1d983e3062a1e1625d8499899a12623c1c2df08291e061f882c704320aba3bfc3e308361df625c877b89ae13523bcc07b016d1dde1d983c307c9096e12c825b00351dd61f981490336060a1f0c3b307c1) (q (ReplayFast.packedGroup 6 0xa6430948eb885222f4024817f042e01543d982d3076e0124214884911d30fbc32686510606116c1e584a5083e0dec15648e78c4a187c472c3cb116e107a02ac7b307de0b4c1db846f0976237c02a87770bbd237e31088290c3d138e2d1859b09c61692068c0d110eb0b4c43a40d181a218c446b84ad01a2085c0de88df0c5a18cc1da8867085a225a471c3b30f3d23861bd81430711237e1d986350c5a2346433837b06fa18bc1c488cb82620cea08fc1cd06ca0edc1ff843310da11ec24b822f023e03f2068c8d701a2085c27284ad11b521261db87e68f670d8c46f40d191ae12b4068473991a6180a2e5c01900262122209c30306fa0ab2158c0cd0b4103a61b383650b3503462e581bd11ae085c06880e90812104c158818f032206641d6814d11a20edc3f383ef0ca619442d185df0f660f1c237864d09b21ce445047e7912e219a074c0d111ae0fe410b86f711a20fbc1db83ff10ce11ec1bd80e9039a08bc02b85a9085a0e12074c6250fce1ffa068c5cb037a235c0bf821701a2104c158818f032206641d383ad11a203a41ad8055876e015443640e987de0edc32985a3077e11bc3d984d90c9a03a420d40d191ae03421adc3b70c4e232c43380e986f60cda068c217037a0d6c468817f0dee238402ac1cd06020fbc1db83ff086611ec24b822f01fa214402b805501a204641a780e891c31bdc10b83b70bea219c1bd8385085e2376066861c8def17f406688910c85172e2e586f710eb0b5430c46f785a6172e10b88d7022612b446e88748b87172c1b583690b85172e2e5836d0ded237e1b383650b7d237646b84ad042e06f4089835a91b70edc46d435b89ca0edc1ad88db8b4e193c311836d039a015c1ff847b045d12b6256821d003221260e081b710910d6e1db835a8dc70b4c16782d50dc52366015805c8dcf0b5437348d7832a014408d88ce91ab17dc066862a88ab12ec07882ad06f61152469c0cd0c9117862ef85e110530d0441448d186ca0d8c30f48cf828e0874094801300b923361be85fe91030e6c44048cb8c3e1884464c37d10cd231e182831d036e0872462c61d118703342fa48c1885e0b5c3ed48bf84ca02cc15c44e3839a138a45ec1a507ae108a45cc69b019a1bca44fc365113d0d6e1ad88bb10da0dec17e830310aa19321adc8b906b506f60de821c91770d6445cc36510e6187a05bc141070901460288141028e0e22028c87d032a01440c5818f02aa02da154c0ad055112be314862d0bee176c31586330c6218d41738363033e12ba45bc37b10cd21ae0a3886b01d6049a028c87d05b6065402880b3043622d60a3886b024e03640c588b382820e22458c3ef06020d8c457c795062921de0a0838a90e318143f288830c0521ae0a3801b00b204a2433c3ef06020d8c41747ef860a0f641d847db87f21f6a2c3c353068e161a151c0cd0545137600d808709b914a617081e900b208ea151c0c90a5101be17081dd054601bc13a40e184ae0b8415c80e100de04bc13a813b03ce08c41c5840b10cd038617082570572046c438821b0226006c07080d70fde21dc217821710d521de12b82e10572046c438821b0036035c07087ef0226085c17d886b90d6222c43988768f7710a43dd48ad884e21ba151c2e103ba09d415180868f330d8c3cc48ab878e067c20d48a985be2242453c1df103d229603a80b691470a7404448a1879a0cda1c6c29d037e005c1dc83f9079e0a241c6814d012d227e181835883f3094c0fc489d8036055444dc261076122661d5809500f911de1738476912f0dec1c2489586c61a823ffc3b90ffd224e00980f2912310bc17d488f8bfa2236066864291171804444c0cd0c8d135626a83e4910f07ac0768320910b0ecc1db863286b30fbc1ac488387da11bc440c4bb0f8921fe1df878690fb04ec43dc12f071121e625d83e08a2f032c28b4877819a17f2433c867025921d6316863110e70ed44364871801e02d2437c3cb084521ae32185f10c8e0ed4435486d87de21ae1b1830106b120ae1f68827877e1e7a3e3c7c707cd1f9630087b986c617f22f8c3f307de17c21adc3ef06b513961f683ef0cb9138e1a0882a8007019c00140fd86c603f2270c3bd104d137e16187e487a710bc1c7424f80d2093a020c19f0081012621483d28043008402444dd836e09d2256c0130439014615c83af032101361b084e506de138c3dc84ad08f60144026837109be21ac11781c909ba073414684e090d70dc416a84de90d30d14072836b100d219e00a800f01e5219606a81028f571eac1f24863875a0cf2430c2f10fb910ae215842290bf00bc04640fd839a03f22b3c1cd0396159a42ec3b10376216e186801a90b30ad417948578026021a42ac3d9066d214e016805a90a30da4189482b87820bfc41583e0909f0b8413a484d84a209a2425c2c504a609a220cc4190efa0f9221ac43507cd21260778320908f10a420a4845818a01ae03584b290870b6c11c481585c2095413a447789aa1f12221c2c51029001623b84750896110c00284b290830c041b18314907f0c1418f433f85fe0c4a19dc33f07460cea0fac3bb03e91fde12a82e10fed20f61df841890770674235483986de0c7241bc1d108e210ea3d2c3cb0f4910fe182833c800710fc23b82070076000c01f4835832a0632232c021008d009e01384649067) (ReplayFast.packedGroup 6 0x3f408fc38d044504660d3842480a30dc402840fd801a039c1b884290092085c34e40e7809a087a068c79510490036026800d06e2087a031c2c505961c0202fc2530af5013e0728786801b01340278055001a013402782d3076e085c31e84e50cba193c2d3805f06d6132424581f91152191a027c04d00a2087a006c04d001a087c02883ef05a60edc10b806308661324242848b00aa0344433837b070a10bc21686490cbe07e431f400d87de0b4c1db804d0dd205fc10b80fd06c6087c028886d10ce1324089837b09160034027811501ce17e40fc8385085e17ea073c2d3076e13242458385081610bc0734115874e0eb419b40e78226064405682af015f033431b404f8c820abc1c280ad081610bc0c8814d072d0036169836307de0edc26484810916219c229800d082618ec0fc8645085e225a006c2d3076e21b408a836307de13242458433092e013c180864109ce196412982af07820d044768437015e22c4412814b01ce071400640fd87de0b4c1db804d042e087c028806308661324242848b00aa034616986390ca6094c0fc8643052e20b413540638cae01562e58222809b03441b08407081a103c1b78371009a015445e80630c6201241f786190c5a18bc2ed863305aa23b202ac0d106e2013430c863505aa0dbc31683b50c620dc40de821711a10136068837106de0dcc10b804d0092015423c406387f20f2c437821d106206fc15c818907610156068804d042e0b4c1f7840700920edc1b8836f06e60d84031846f0976015408f88df11cd015616988bd076e05fc02a88e880c70b4c02483b706de0dcc203836100c616a41e5841f01eb0dec3f2406386e60dbc1b8804906c2138a026c0d1042e01341b8836f06e6017e16984e511b501361f780d106de103c10b804d00be1bdc2a882d306e20fbc1db83610bea10cc22280cd0c3a1ddc14a862480bf01341f780d106e20dbc10b805f00c617642a885de80c701341f780d1042e018c2a883db06e206f41b7821705a620c41ad406386de103c37b405f88b60136068837306e206f41b7804d06c205fc10b85a30b3616ac29b81cd01ea165c1e385a30b360734168830107de0edc0cf846f117610cc1ff841d10ce117c24b847b048e0dec07e822f045a0cec08c806301f2115c02f815a88b70fbc068837106de085c408821701a21f441f7837106de0d8418182ad0952129424b845b10d215442a2445b876e187c168845a8fa30dc41b783ef0fa20df4408c6210aa219323e8c3ef0c4e194c2a8c2d1023d14de1b8836f06e610341fc82170b46166c2ca81cd029a03d41ed88310a5b08740df83b081eb0dcc1b785a306020dc42cd836108a6169415684a9092e21441a2853681a314b407a80d105b60e941bd84290092235c1fc82170b3a18c4317836706060ab425484970fa2154431647d1809218bc43485468a5b03d406882db08520fe429685518776061e20a83d510c2061c211452d81ea034446b852c874b10a41fc8425083e0e941cf87d1057114b616d8429117a01241fc852d0c9e178c32a855110de1ffc0c388608aa30bfc1e485a706d6196c1a0878701ca1542296c2d3076e10a402482170a5a0f7c1e5841f06f6195c3f2c86711d1195e1b183670b4514b61698429117a0124296836707de0edc23784330976125c2f086510cae21a42a945e18eee178234ec3ef05a60edc34e86030bfa1f942ff87e988de12ec414469d876e0b4c1c2837b10ce2232296c3ef0b52168c2d2859506c623b21e6c323063e07ac3f440f581a20b6c44880f485f70b3c34e40f591aa034416d889101e90946064852c81eb03d412885fb0c06032c14e850084a313941fc88d701a20b6c07a88bf05f60b4c1dd83b70436085c3f382b1019a1924323836707fe116c24484a50826191441f83cd103e070c0f58269003609443c947e7819a192a07ac3f911ae034416d88bf05f603d416983b70fce204415880cd0c8e18341b3888306a6152a408c4e507760edc1fc85ab0cba185c1b383ff08660e5c2448445029a1ea432c830507b60c741d881c3109903d60ef831d075a03d23f3c2d3076e085c27286050b2e18041b3845b1106129420985ff114e17cc1a985408bcb0f7440840f58776077c11d831d06460eac1d1802b01e915ee1db857a872f0edc2f2864b07860b2c3cf42fb81a2235c27283970b4e1974327836b0fce0b6c30080cd05f6191a3f3c3b705a610b4413865a872f1394424839711d60b4c1db82170fcd23ae10b85fd11ee0b4c1db86530b46177c1b3846f09b2225c455439789ca0b4c1db842f085a23ac2eb87e5072e180a475c2d3076e23ac1b18433088a234c06687770bb9212627282d3042e23cc47788490bf92336466860491df085c47b88ee91f7033447cc0c90a11114e22985aa91ef0b4c42448ef85a60edc10b86530b460d9c22d84a5082619341ed88ef0ca20fac0b988f58192142a477c3df11dd23ce272842d05a60edc10b88ef10da102c0a6811311e3068c0c548ef85a623ae1db86530ca2168c1df83670f3d23961e5841e905f0dec41740d191ae034421484ad11d622f402482170b3a1864318862d0c5e176c1b382d507de0ed447688e50c6523b61e483b506820f8a475c0d111ae012410b88eb08f30b4c31185a70b86193c32a81cd00ae0bfc1178479092e21441a083430cb6))) (q (ReplayFast.packedGroup 6 0xdbc0ee83e3107d170e019831c80eb01d404b41b7836e006a2dec3b3110502960b480a502e1153e049854f027a1fc22d3c687033619c22bdc3db0b320ec229bc5370af515c636e83490ae116961ee889a8b470ecc157879e8b33053c2cc4283850609e41d8459982a2006a21bc3bf086d10661df841884d30e5413445938692164a2bdc6730342198a2abc8cd0c010426397876302121d6a2a8c3dd04c205441d8454f87ba1eba2a2c7f5054d150e0ab81ba8a6f067c0ce866080e701c403983b0822304443a6810d0e5114a62c180fb0e090b2e1f087c50595044608581110e4d139e131821c89c7072c06844df87b20ce226ec34d069e150a26dc1a50f61135e1ed8338835b067c0d644b5839a12d2264c2ef00910aae15584c889ab0b9444844b583961af2257c1cd03961ad212dc3ef058e096a256c3d907620c2c42d44a983ae09d2027c30106c6013a252c3bf09a9013e1a7804e892f0dc411d449186d60d8c2e9448f88522062245c42908411206214883288f70d3c2ab447986820d3c2c0446981e2085c3cc445f82ea1e920b9c17307d5116e1b887fe81a30fbc068445781ca13a222ac1cb1095114e07d832c889f1ecc2e1444d876a22c221bc3e50efa106a213c3b31055109612f83b08557122c155441d87e20fbc37743ff903a0c721f1c0330f6a07c21e3c3ed07de1c521d2c30503f621521cbc36f107d0be61b7831e85430be41f240e981d20a842d3438d812612d21b0c3bb0bc90d6e129880c862b0c541b283670b790c56379836d0b910b2e1e08658855f0efc1e183c10cdd0ab61f883ef0c790aa61d987c685430db4311418d831a054e0a981550035096e264848b0f0108be1dd836f108d08861dd83f902a60c241d8421f843e0d941b385c6843f17541b686fa837f0dd4453405f87e2017a037c42711c90036006821f00de06fa10fc00d05b222440dfc0531115069e1b987da80ff0dbc1914053801a0a3c006805300fe01be16e82a100de088400c8017002606fc26e407f80fe1ce20c3c3db061a0ec20bfc709019a1ac203fc05300fe087a08fc34f0a9d01fe1d9805307de00341de837105c201bc03f8429009222f43ed814b01c2195c23784bb0bc101fe029807f0032088a08cc137031501fe006805306e20464294825b05c2088c00b807e82330034029806f07de052c32b888f01c20ecc21984450f3e0f9c1df834d051a185a070c2cf059218da061c34d0ab902b61d983e280ff0a4426e406f85c22242029c053030e003202bc2cf0d49014e08c800d00a6015c12b82d903ce077415c806f07fa0dbc10b8891059e19140d38303097603c420982ad0c960dec1d24057801a0b64448836f095a0dbc16c83bd042e1f6c117842902fe0efc1fe82d5059e047c37840538232003402b80e107de0ecc1ff844f03ce095c16c827500fe0ae41b780ad0186014c11d42478766209a0d3c6450f521832070c11900ae0d9c070821b06de003416c88bf0b2e21f40ca886a81c3015c08c8367001a079c0ee825705b209d403f82b900de0dbc05680e1034e16620eec36f103d069e1b385a50f5212ec066844d0b42030c029878c81c3003416c821b06de22fc0ca80e110d5015e006825705b20ae444883b3023202b40ee81a700ad08be1b788c680af0dbc1f783bd042e0ffc264844f08f6120402b87db0852181420988c70bfd069e1f7821707fe1324227847b090208bc06681a6845f0dbc1de82170fb610a4066864b0826231c322422d861203ac18f41dd86ca231208cc00d0232061e16c86031122234a08cc11903ba003416c822d07fa0b3c117825705b20ae4037837111220b641de83f90b4218341a68247030e192a123c3010f8a12ec24c831501ca152a116c89101cd061e214818683bb046432b800d04ae0b6415c8217045a0dc4123806f0be617f41a683b310ce0dec1d2887080df0dc40ee806f04ea00a411d424786e20ecc16c83ef042e10cc22280cd045e219c1bd83a511221f8c325422f8516190a116c657076602b41f7821711220ffc227847b034e033402bc5f500ae165a0d3c5a10c3a015e02b822f0186070c03f82748233046400682d9117e086c1b98195023622d20c9c14d11e1062616782d50d3105fe16782d50de9046600683bd06e62304073817f0bfa06541b98217023105fe1de83731182039c0ca8217019a190c08cc8730226233a073c2cf05aa1872031c2d904ae00cc017827480ab1f9c302405185ce123c26d84df08d602b43f5404d86de172a006c00d0c620134073837100a2015403140f5828a11a2028c05101cd018e0068063009a18a4164862d076a1ba410b8223038203d445b88a081eb0034031842d009a18a4164862d06c60ed41ef82170c5e05fc07a811882ff0ed410b88c90c69047e3d5841281fb0d8c26b882480c705fc0068633009a085c0318429009218bc07e81890c5903f6181836308aa20a2031c04d03120034315804d0c5218d41738633077e0b0c44283ef042e18b41b1841d10da12bc1ff81990226053424882a9032500360268189009a1ba408f80e7115201340068049085222f407e80e700a2018c0d341c586d611ba0d3c63d0c9e169c32d86550bc60fc41b588ec8313052c028821e81fb03f40bfc8a901cd056e40b849e82970dbc02a40fd81fa0dbc02680e700a2015207ec04d0dd2) (q (ReplayFast.packedGroup 6 0xcf61f88660859b0da4166422184420cf438583510db50cf61a583450db108862b785890686163a08ac3ad074e0cf409f811482430eec1fc82211139041e18480d5063d001e22c8120800b041c00380048b8b06540c543b7876a0edc37e4425884a17121d8c3f70762098e132826300351e56098813f07111e3639b80c10e7d1df642f808d06411cae01580f2813b027439544c7877a131a398c7770efa22aa2e0c00d0b8115562aa80e50b551c3e1bb873102be207219cc3a7075a0ce2248c23910a608ca215c4910b9a0d9c38743d787ae0bb4215478985ca1e2a3c2c3b501a11e0e30680cd0be51e06066854a8d3b06d40ff464d819a179a284c69d0a1102be05785f8823f047c3264765819a18323b1c0cd0bad1d3e1e0834907c11d3624786c48e930c0c22944df82020e0426f47318e620c72399c3ad1131030e061834f06a61a42061c0c30ac11cc63f080ed06450ffe0af83fe8abf16641ee87c10abd1ca624184428e4b0324283467f8b7e18aa0cdc2cf0cfd06160cd81848e431a8c37fc8f90bf51a8e065869d819a1402337c3ad0df50f461e887a701690bee16982fa8cbb0d8c363427f84fe1bfa32dc501019617ea32ac8950d45193e1b180f687330bc41ea83988c4705f437d439b821213aa128c39b04a21a8a309c19d09490af615e8820878b0d9407b42bd84fa13443ee4085816a0af2041c083010a006a135c2c504d50cb61e2832c838307043c2460184361a72090c3670241131611f84c483770f640dd4023814e008a254c2e1095100d600e80348bc30f642f045c185b21f7a2c3c3730bc90d6e162835a830f053c0c34519869a161a287c2b504450e6e06580cd0a310b3616681cd073503de30080f71111064608e819087a70b7c34d42ab859202c415541c786f21f6a07bc0f70c9e196c31182d10526184c0e382970a1e17041e980490caa0f041f284bb090619ba32dc5c111510f4e1e9864f852a196a1e9c5c10e4219741df84e5044a0b541e9864e8b4b0ef42d243d3828e0dcc1e947219152188a2e0c5c1085e0e1414a865b05ca0dec17784190cb9193e07488e28c63079c0ee45c185de19741b7864f06e2188c1498613052a196c14585c10c6103de145863080c7018c07b4715881610443c8416f82de025a196c30306fa0cb2384c3b5076e1b0a296c3b9079e14b2380c1df10711bee3e0816a813f1d0404f87268aeb0b6c411417582ea05da000c23f000115ce1d68151029e207441c44e386c6138a2b3c1df0b7112fe25f85750ae612fc0e3856a897f159c2b9426984d20f92211c23b05b6088c0484399897e108a189c43307320c4a0a0c13b0282062a047c08f0ff5122e1ea848a8def0dc421787828b4b10bc402433783d2213a185c3990f0d07f6204823a83770c2c0fe833682c3058407f81350b4a06ea37ac28102d91bce1c882a88de3005c42b40fd84ae0efc13a81c301f91bbe1bb83208d3f066421b44cb875a0e8c0b440238046132a340c0d503750cce19783328b4f11d423f824e800b001401d44c5840613120ddc1bb101511261f78448845308a4398427f8d3e0674340427784fe09da29bc5370b4d09de13b83b08d070a6414d817c8abf16643f844ef89ea02042ce444987e20fcc3414431889208da087c3b902fa1c82046c0310119041e2188005001200ea082c1070e961d6c082872e820f043c08681070e49043e3a4810f0e4d0426088810889d713ac06580c90abd13ae27780cd09d505d614e817487a301e405a417387a205ca12dc36504b509ae129808104d51ba61da8866813b027439e445f853a117a36ec3a710c50f361ba83cc8d630fbc1b286a785aa11ba34ec01704c602d43bf469b87ea1f620c6c01b0166063234cc2310ef11a562a5864301ca1682001c06700051a1e00682b681a30d8c06844538792114a1cdc39b10f11a1609e827b067519461b9848e8c8f0ddc18f45c58c8e006a2e0c1c705a20da41a6888087d30fa40be41a185ce20f20c1c1a10292060a2dcc375064508a606085b883631d94194874e80c3007c0d88229106e00d6030803482bb0f2407d815c8b7f0edc169846e8b7302f4399459581ca19422a1c5df01ca16520c2c149030914e600c80170a8514c61bb831c8a3b14c435380cb0a3914c606680c90a610ae616b82ed05710f8e29c83e30b8a0d241a783530b8216fc2dc867383f60f6418281dd0ce60e5a1f1c539051e0a641f1467383ca1e2419e43e38b720d2c1a885c107c616fa338c2d30cdf020413645e1861607f419e432b859211ba193c3b305aa1f1a0dbc033036d031e19583270ed501ae063806a8487090c0d9803a88970eb41d1816c82bb05240cd815c846f026c422422f87ea08ba11ac379110d08b61b1882482bf0ddc116403787da1782002c0370009024611b840f0469000e105801f007d000604f8003040e112c04880090002057a012c0250f5907161da81c48cc30b1c219465f86de123a32cc09502d9191e2cc85a48c7b0ebc3f8463b860e076c18e405f858a017a31bc69306fa1a52319c3ad074605aa199c3330761169e2d386b08c4b0c2417c442587ba109230cc62b109618da2f2c1470259048608b81208bc70d2434945e187e60fbc34245db86da0d9c34d45d987b2226a2eac40b070d172e42585f88b9305a41c6817c8b8f0d4c1a3859087c7) (ReplayFast.packedGroup 6 0x130c2368143070a102404280db04921f3412940db820e036a130c3df01860dbc0dc831f01df0eb418381ff0a8a0b94252841903320dec077838c81570f7c05582a68493178c2ae40ab81860dbc049854f014a054418f877d0faa02aa092c59909c1041e1a9834705de09242bb40db86a60d1c15082ee814b0eb405240a981520d241a98524815313b41a384f2814b0e8c37d409183b220e203ec07d07be030c1b782a703ce1fdc1ee85b9063a00bc3cd87e1012a188a03ec291018602440ec81eb0b32058404983dd06de0eec13b81250636153c054807d020e02940cc843701b61d9431b407d8b32006c21282610f7a01f2092c16104ee030c04881d903d616641ef809307ba0dbc18f83ab03fe151417284a5083206641bd817101df04c41c440db86a60d1c16382ee8123030c1b7831d05e21f8418383ad075616e406d816101260f7c2a7827701de02a403e81ff0a8a0b9442c8419012208cc1bd8125057d0bc6061836f063a0eb41d585b902c2024c1ee802b04ee1e540528199094a0b943f9880301210bbe1a983470b0109de2e3857082c30f7c06181dd072e00cc182836f07760584153863b04aa04d42bd416185220f7c061816103ba0e5c01981f10f2a17820b0c1dd03ce0a9c0ee8397006607642cc83bb060a058413b836f080202da13bc30507b60eec2a882770d0210fa0b0c09307b61fb40b0817085cf10bc15ec3710f2104660a6811885770b5c20a411982320e32067c34f06820b3c21383630b19030e06180cf05260602067c0c305760b9c15e825b019e0b32173c341069e11e427980cf0ac50b3635483490ac10b1e06685628577030c14d818085130a2415d425b84b615fa15ec4f1069214ca150c2a10af90aee2c583490e190a261a0834f0b21096e1a487028303146412d8519030215aa047c2d9011d07be16982d50dc905a62ea810e829310442ea412b8e2a04aa080c40d080a0e3a061c101018607ec1c0833a821f049c39581288187030c14880c305160522061c0c3021e05a20a4c0c309d60d3c1a981490da105a606682bc82cb195c07b410f859a0dec264810f05ca106415d410f852e0f7c0be82cd06f60f6c0b48335021e0a2431e869f05cd043e166829707be05f40b4827902ca22a41ef817d03de0b1c25f810f0e460cca0b4c37b07b60b9c21b819902ce05a414086dc85cf132415d42cd852e0f7c0be810105990b461d5833105110b361ed833b06721bd2163c34f058b0d4c30742c3812a021a150c3bf05860b9c15042bf881e10241c342bd8c1a0d3432142bb8c2e0d34329406384ae0ef41fb806285730fb41f78710855722ac3e181ac84bf097c256426d86b602f42214253819a19ea0e0c1290f261caa0c2c8a502e101be16780ac80bf01bc148805e80df01bc281418186921b52037c06f0192032c347416385da1702037c28b00bf01bc3458181052a01bc345818100be01bc36186c902c612ec3848459030a070435f82c90cba11ba0e0c2ed1151061622c86b3030a1a9a0b1c7771052199426d86c480df17cc0378764812f0b6c12e868680df0a5403786910d2e025c068c2ef1151025e04b82970a29025e34481cd030a0b4c040826d090e1274264869306820cfa037c2970192140a02fc05f00de0f2c1dc83f501a20b6c12e82f1115a012412982bf038206f410e852d0512005c14e8163012d0346068805e84cb038c2264253816a09941e8415b85da0ae427382ba80df017c03782db01a30bc40ad406f8bd2017c384806f0d861acc1b486c90d160b5440784bb01a2060606686c081a30bb40c0406f80be0b4c129860f05e2012422c8709030a10cc222806f0e120e9c36f822101a101be41486b90da615b41a7806e84a7017c17682d702b701240ad418586d20d8c35d415b87aa0af203dc07b05750526067852280df0b440e682cd07260e540ad885080bf182403782ab00be10a40a4868f019605cc28a41498852033406481730a41017e02f8371055617a424781490d1a033436541498be6094c38484590c1e02c40c2861105fe05220c2c0cd0ccd05260a483c9073a0612155c06f0772017c1b882df0d36065c134c371085208660a38383071501be0378608830320a402486c480df17a4307860b0e12193c12984590c2a16fc15584bb05ca20a40248610800f001c420405f80be181a003c0070941017e0c0870900be1afc36186c700de1b141bf80490d0a1ec2037c68b04320da4163842904d205cc28f806f05de033c36042698cee1a2c22c8665086611840ae856880df15bc037405f83021c24134805f0c1509a6366825304d20124172878b0dad09a6366825305a21b5436b830304d21e24037426984320d9422c882e83031c240c086b30d6a094c35b867508b209a402482e50d760d8c15542698d7a0b1435b86b906820f0435d83630969096e1a783410ad90606384845903021b3435f86cf095e0da41688433088a1214134418189ae1c24163818106d2017c36386c904320c041ac81170b76096c1b9874c8adf0dec374425b88b21fa20c0c2c709ae1c2422c86c30db2094c36b83650432096c3c582e500921b541e083030302227a26bc67d0cf219dc02fc1cd06d2017a25ac0ad08b30fbc07b43a78d9212d436c40ff81fe135a0d7c1af039d07d616b81f4868b0b643fc4343851e05f201dc23f0075)))) (q (q (ReplayFast.packedGroup 6 0x10740f8846e830b061441a41f3885e07ca0cdc2d5033507ee15480cd062907e63c984ce819f174c3c285cc815702ac16980cf097507be1c981ee8197032c06486a483eb14bc066851a83e70fdc15d41f185920b3c37641ef876a22ba04ec09d0e8506fe2ec825f0035005e00b81f283771c9c3a982070ead060e1da84e282c71db43ae83290ee504963f08124819f1ac4067415b85aa06fa03dc2d702c60bb403d821d02b6005c05a417b85a60b243144163834a0f5a0aec14d0c021662090c05f0c2d014e0fa80530bba014c3b1408187c212ec222849903f5014e07b808102f6014c1e1804507c212ec0c181630376057425c877b08c60fbc06685bf015217b4090864a82bb1c540f8865f07860f8425c845d019a17b4322815d0a9506ee14880cd052e18aa0b1c053010206ec14b804502c60d9c15841bb82f6060c1fc83bb0786014c02283e109721dec38a86f7037607e432588ab06fa19141ec81dd072e0c140ec81eb01d607ba0fcc3bb07f21c5437b837107860f8426084a30cbe10a42a586450606051c25e84528377033402941ad80421c9a090c1210ee9060e0408297008a02040b18363111d058e14881b902c504861ab88aa80a7020414b81ad01020a441f783c3008a0bec02981210c0a0f8405684bb090612342fb81bb030607740e185ca83770d542fd81f90bf1048614883c3008a197c09083e10307130425185ff0e921502090c42907aa0bec1bd841f05ca17dc1f783c307c202b425d8355091a13342fc4053835a1c540bd82db045e011404083c305220bec1f783e1015a12ec25c84630ef6181402981210956179a090c3570306179a029c2db04ba0484029883c82430dec1be85ff07b2077418281bb03d60482029c2e500a60ada0d6c081052e06b402282fb07de0f0c3dc80ac82f7020414b817a83eb0a5c040417b878605ec1f78045035a1b8c056836511b906b6148808082f706241f783c3008a02b41b285f482c70f0c1f780ac810303dc04084fd019202042eb414b819616d2040c279008a0f0c1f084c308da12ec1f783b30e4202040bd81f5019213d41b381450d6216fc0d685050a0e144c1b78261032e058c0a5849482f7020439083c307c212ec1f7859706ce0a2c2df85f681031c84217836f07760f0c1f084c308da12e422e877b09760f7c0bd83b3010207d406486b10a0a0b7c15587db0a2613fc32f815d04b507d606484e8810310bc1e183e10976120c28082a1011217dc040826b0e2a1c5c0fa85f885430dbc38a826084f309e447a8279008a0f0c1f084bb07de0d8c15085bf0e490a8614588fa85130b3c1544279808a0f7c0bd8279011214042fb80810e7d09e6145865a84ef1504072859684c304d42d2425b8bfe032428642598546145c350422187460b420c0c1810441078e1c881e280030194000423b81220f3207fc30d01fd02461838090843f0ecc1db421984b212a20fdc3b5062507be1fc889c83c70fec18541df84a20d8c15185170ca9069e21781a6837f0b2430d41b580b200c411d4179843a023a08fc2c5027e0e92083c4070816049a067c2c90dc102ae16986e680fb078c03f404580fa011421483730431011603e871506e6077c01283df01561c3c0af800f020e040c06781b502f201140a3839a820f0b140df813702622022055c07d03be0094055871503f6041a055c2af01560a22067c42f0f2102ae067802507ca12e43bd811f06920d040558558820f0dcc0a3838110aa0cec1868137021d01f6150807d0852041c0998800836b0a6c0ef41078706122a03ec07d01520b1c144807d03be0a7c03e82e707be07bc1f6827880fb077c146807c819f0b341a0834f0ac502ae455837d01ed01f616381df019e0a2403e82cf036a02aa067c025058e0abc13082c703be00940da827704b6033c17882cc8157087c01282af0b4602ac2c9810684c31b8c2138261069202ac2bc836d0a7506d60da84a70acd098613080ab0df1096e23c825a84f3113c13c42ff85a60b54375427785f60bfc169827685e30bfc178842685ff1ddc261846d0e6223840d642f185e216b41b185ae85e30d9c1b5866c85df0d9c38842c783be19cc15042c587b2206a150c2a103be0b141a782d3059e18b414f8642858b077c16982cf0a8e0a7c2a542a182ca0a841e1845911c509e6012842711c60f0c2ad802504f10a86012853d04f30d3c2ef4277804a11ec334426186da0d942e840ab87660f9405584ba84a70de42634249877e106a0f8c3bb06ea0f4a0efc1df015207c41a9878283e31e042a040db81b6049a0efc4dd058a1532061c137018506e616982cf0c5500960b08024836b0dbc38081df060e108a0d4c17d045105860d483830901041e1f683ef0e2503be1bb83fe818704c409340ab87de11bc358836707c502a621780a8804b009421780c301530dbc3c8407d8e0e0d242c2402581520f7c061807d0ae60f740be86fb012a0a0413c870f01561edc1b7802508021e42012c3bb0f26009440e821481570dbc1918625103902a614d807c810b0324066852a80fb058403e80a9010a0324124408586a613aa03ec29107be02ac0be816100fa09dc061836f03720f7c13080ef0109036e46c8128810b0f7c061836f037220e43fe87a3006607c40da87150a8a0b94252841903320dec08c838905ca10641bd83bf07ca) (q (ReplayFast.packedGroup 6 0x7c43280d503aa20e400f886501aa04f409883ad0c6602e404a802b005e04fc0a4818b016a08a200fc07f05f20dbc0f2801f0d06029404a87e0803f001400f82f906120e5c0818105053205da00fc2990ace01f42a94005800a084c03f4009854214dc0044017818e058a004c1b10ecd001614d87c8800300f439a80170ea200041128778800300043a080050502002401e87350ea6007c0dd80a308c9007e0018755036611d401d8756800b00143ab82f700d2000c3aa847f0f1d0006000873b000a1d5c17b806900061d54122824d086211fa00bc009007a1cd4002875705ee000c3aa8027003e06b2004c0050eae0bdc0018755004e00243a980170ea2007c1088726802f00243a9803d0e6a00143ab82f7002e1de2004c201007a1cd4002875705ee01a40018755036600843a8803b08ea0022010c0030eaa06cc002875705ee01a41228227049611fc23a803a801311fc0048778800b1d6413d8023000a00f40dd80210e6900163ac827b0ea6000c3aa8001000a1cea011c27b0ea6000c3aa80010e760804002c27d0486012c3a04003807e000c3ab80050eb20bdc1208069044a008c23e4005855e017c3ab80430ea2080c11f8069004e09f43a080c50009017e001875700861d44101823f00d208943ac82f70559012e3cb823680071d5c0218751004e134c39380030872008e021875108e6111c26280230ea5010e34c803e804709ec3ac80010e76009c1408022807f1cd401ec0010181008e0358740803f000c2498252802f009c100820f0e4e1d6c033800908fe10f40218017022100060008297007900261128231047a092a000c0010536002200bc7cb0209002600480888003000400488a2800300043a88009054e029c393801700120a9c05387270002083200bc01f00ca009c01f844108ce1d5c155824f0eb1000600080090119000603687410012005c011875300960a9c053872700021d5a025c0270e361c7414e83cf009601cc393831b0eb6041410484ec804700c4004871b0e3a114404680710d3a0c142ec4009851a1d5c004829100e90026148875704e61d440118267004e14840258727003e000c21c843b088e11c40d781cf03a61d4c004831100be09ec29382810eb20ba425987408047080c105875300461c9a03ac2730ea2009c115873508ca1c9c1058502807b0a2c0444027813200f439380270e82026c25b873a804f1d6c04c803d0e4e1d5c140802704fa1d4c3a88759040a169c262403d807a028439d809f00da026403a8745010e00a41584075807a02fc050873b013e01b404c807502de068c05a40bf807a027c15d87350546053405f84d10e890a8e15d8735007a027c04c807505450aee01e80a10e7600a404f806d0132021a158c0bf0e690abe13d8752855709ec1558752847b08f43aa42ad849611fc23a84c4855709f40008740841b1d44106875a854702fc3a240c181821cea150c6ad019214d406682970e0904a608d8128850f154c2ca85a8850b0bbc2e74279829a171213bc04510fd085607680eb003506f60de821484d70dbc216879083fb101c0fe426184ee17f212fc033005a179212dc287050a1e4a129c23d044e12c200bc00f002d08ce012835c83ab07940ea82331039094602c8496831704dc09e818a81730c1c05c423b82be006c076823a81730f742cc80b9003508ce04a855e83f70f740fd41d983b207ac2cc420788ae13d20fdc1510cb107c617082328033006444940b181620d6a0edc71504a5062607380ac80f701f403d861f010301ec03e81ef01ee0fbc022832680f7020403d805301570094073825a810301ec0408363117101ee145808100a6009403d80f70c3a0fbc1b1828880f7014c012818903b60ff417f807b0155076e02980810312009431380f700f60d8c103418980a6009443a864f0b79020616a81db00fa0da402980250102072402f828d10ea07c402981db034a0da4012808101ee0fbc05683c10f6206220edc2d500a6009403e81db06d216f430280810392048414f87e683b7014c01281da83e317c40f8805283b70da443a85bd03b602020f8c02505aa0da41544081876602041c98391102507be1e2861e83db0dac1b4859a81fb0b6407e41db839a18d20cdc1e303de02b20c4c621039a18ba03ec39700f902e604a86fa80fb01f4042c16100a501f605c828b0522147402980b905220be41b7804500fa1c54061828b07be05f4265819906ba155c128837d010901f602980450f8a12ec17c80b900fa0a2c1ee83df076606240cd829103b607c40bc827d0b81066e0f687c509760f741d987e1012a09bc1398733033607c612f81fb07fa07c20fdc3ed03f5066e1f680b310420b940fd86130335097e1f682d503f506263e284bb076606242de85db0b6e1ac42d841db82fa19ba05cc0b903b60f7c0be80530e2a0ddc2c3826b0e2a030c26581390266049a0edc715052e076c214822f07320b8a0edc2970dc601140ed80b904be1c541bb80c300a6024c1ee80450b0e09ac1d6826102e109ae3bc86ee84c3066421a81430272049a12fc3c50be902e605c804504bd02e61b783bb0172011407480ab87660f9c0558206817307cc17580b9001a065a12fc0e90dc6096e22c82a8840f0ab415441db8de61394056412583da076c092417982f20d12052c0a5063d05e6378817883e3) (ReplayFast.packedGroup 6 0x19e1c184030841019603284f7019a13ea032c0c90295017e02f862a80b703dc0228840809f024400c4043804a0f9a01cc363048d008e01c821c803b02a430740158a5219aa003c0f7000e18741b2804f0c920fbc00a8645003a190c32f805b0c950076003804f0c92011402180f6800f013c3248053008a007407b83ef000e0dcc00a86450bf6008c1de86310c860d8c15480e1091e0fdc001860104ae192c0c380fd010623ea011c3db0c92183400381b90c56060c1f3864309760eec18281dd072e120c11a81c303b203ac1d88618803b03dc00e864306c6001c00a86450ca2192c1f782990c9201143e284bb051a19fa00ec015023e191200ac01d004619242a5834b0029008e1a4854a803b008c3248053064a008c032864905961304251864b0bf6001c03380f706fa0cb41b2802106ba03e430e85ed0332000c1ee801c80cf001c192802300ca192416584bb01e2192c2fd80f706060df418b802106ba044c2f6819904f1008e011842d00cd008e216800706e617742a587d301f6008a032c06b08be0192035c0650852019e2fd817311f5019632483b3078201940dc83e10976019c30e80f707de0d94237406784d2001a032c6490766152c3a784bb00ca187435880f680cb001c21483f503b5001e0038649009f0a7437f401585321832003c5a1000e191402780150c860dac07b83ef08520d041e080ad057a039a00ac04f000e19141e085a101ee01141f7836700ca02b416080e1002a08ba032c5a101ee0d9c1f78045000e19141e08188809f192c1f685a101ee019c1b3806b048d001e029802500ca190c2d0854b0d2a013c3d885fb034a05142f6800701ed013e032854b0b42190c32583bf009e03da032c65f00ca0772033c0450b4203dc2f681170c96019c1df81b901c201b432180fd07c2023c23484ba80db168403381b901c2039c325804501ee0d9c03287f7011e085c3e284bb01e2104c0ee864480d7039c00180e080cb168432580f7008a0d9c03281e7037216f2033c0f706ce109c32540658b4203dc1b3864b07da016e0738246808718740738265010101060ca8147025100c6018807e807f024411d403b805a161a01cc0030445009e01c8509004e0a5428840398a1602a4284402787be009a01ac2df038d009e2888035004e143201ac0f706020d8c28880530a0220a425d84b901e21dec01d851300720df401a403b81ee0c041b1804507821e1c071803b00f500e627a8511077e00e201ec13901b500a62e1831e803b05340c24017826a105200ac19700070af42058003029a0d7c01f801680270f742e44003802a0b6c1b88491057a10bc214801d00b6004c2168053078e00542058029110a06e400682e50a1e0d7c1d68003085611bc26c806702fe0104301400386e20774001832080530b6c00e8345007a00a424b403d803a0dc402181f0803b00740f4805a803b0af421781b903860054214842d081601940fb806b043e016c00981e1005a00f4006887d0a1e0d7c0c7814d022a06640298181003901ae0f5805a80870af420580430019019615e842d012e016c00981eb03c200b403282bd08160dc41af82b5108501960a6817700ca09ec08a406583fe06043b5405b85b60af41b880150816025c021805b0471010e10d850f02a60d7a00ec42b019e0f1c02180f50039000e029886500ca05dc150806701f6000a034c3bb0fdd019e0298663019a19aa032c05300c300742b2405f819a16ca02bc5430a79012e2aa865280871abc35580570f0900fe15a800c802f005416d8371092100561b88195002e051c00a812702760e2a00ac01506e20b6c0ca83f7002e105401f8123108500fe0a383a106e221dc2e24017832a005401e8059007e02cc08d81470fae005c0488214802f065408d8405002a00f404b81470fae016401f82b306e20fdc00b83d90381005e1fb82db032a116c08d8405002a00f404b819300a60a840a387d700b205dc07988650002036412d8141002d00fe0ca877f075e06441314015812e06541b882db07ee0ad401f8015082900fe0ca83a10f3a20d200ac147002a086c04b82b505b606541b8803f0f42006c0db8250807f0654096810700b2047400d4015812e086c15a8195002a003c0aa879d031900f61b8884280770344284403981ee013c274402780a6011407b83df0a0205f401383970e96142c103836306020dcc24785130f8a12ec25c84c301e21dec236803506f603fc01c84ff033a1f343b38143027205a201cc0530a0203dc01383970a1601141ef817d0e96081c1b1830106e6123c28987c5097603c425c877b006a068c0a68373091e144c1ed876702d6105c13e8770806b09240108317033213fc0898278804f03dc07180270a1600441b1830106e609dc2478512804f014c18284de804705d40004021833a08ca00ec0cd0b05002e14c800b004a154c005802100020a64162802505420ca400283dd021a1cb42b986f480170074010800102b20014100872f004e002c39b80230ebd007609a8021003e07ec1ee83bb00561f8407787b70b320a0c0b6400b804e00143978021003e00040ac83110402035c3e781d50e6e1da400e803500c210e421d876f0f7e11c401c800b03a208940de4027804e024c01080050212007c0fd828d01161f2c3c6402780420f742b9816c8047034c01a4021823e))) (q (ReplayFast.packedGroup 6 0x1a004c043088a002415c83b3050a10ca006c045010a004400982d30b7a0032009c0090c5900460b2800b810a002c006c0090ca5002e07b805306e6002c0068011001217ba008c42f0012004c2fe400d801610bc1b980450f8a11140048195003a012c01480228017001c029800b010a003400b802307ee0dcc38a83dd04ba04cc09c801080170214006801700460b3c004800b04b21c5412e83dd07ee0dcc1c681370076051c087400b86e601142de871507ee002c16d815d0072097c02c81fc802f011423b80210012005c13f400d808a1f1425c877b088a0efc042800905720654029814d001a008c0d0805106aa01ba006c02500a60534006819910f61712006c025008a1f1425c877b08d60b9412e800d056e051c15f402580a60654022837b06ba066408c86a280431f8c25d848d090609b2004c053008612ec00480e3004a126442080f68013002403d40138086130c23687cd0f860082004c009000e014c07b8363004a0fbc14440098e2a014c07b836300120de416f804b0092010c25d83b3002e004a004c00905ea00b400d40098622001c0b28033005e065c0298043097600f41d98008807b0fdc01e40098012008a019c053008612ec24c802500f6038c0f1803306d20c640e6804f10ea07142ce403380a6009403d80e303c6010c25d8499062207b4403859b0c4207141ed815b00c621d2017c02f06220134019402f851600bc01182c907e2014c02184bb009a07140298043097613bc39485f7019213e2027c1c9053e0062026c297009a0a44016805e805f0c44017404d84ce0ecc0298025008612ec026807b01c6078c0f6887508dd01360268053008612ec2418003004611541498018809b00b4003801b819a165a008c0110035012e00881f2809300440d3403d80221bda01dc01101b900e60088414806b0d9c2d540298766187c0f7833c804702bc0118029054a18fa018c1cb003100a60578031005205ec2fc80850c8202bc0298043008e12e41b583690ef6167c30d842f05be00742f584d51075008e0118026806302a431c4029851602ba011c0c90bf1007e02080230929007601a8011820200740a383b902ee0eec0088719050e098402b80850266012c0cf871e803b0e7c1d083b9026604c42e4401980320a543c140198c2a1e0c00c845901ee007418880390241006630a878308b20ff4029804309760a2c2df8608802b0a4401d401382f61124237400b80f6038c02184bb0932016c0f7400987e20caa000c05307be058400580a9008200041d980170011002e0548738801306e401b8043097611bc00380f706ca230a000c0050082057c1bb8009000206ac1ea804c800305dc081800100a61eec29b8767028e1d840858552801305dc02980050082057c1bb83bb060a07741cb804907b200a40d58537026a14e410a81bf00f201c43a380bd0e79001602e80050152002417983f7006100260028377002a002c323830700ba1c5402083770026014c0d5801f018605dc0ff800880270ddc38a800b000a030c009400b800a0ddc0058015885a0f3c1f587d304fa05d405b817080171e5400580050027004c09988b2801702a400540058e2a0012005c0530029001602e8377075a14c4002829d001605dc0ec887d028e036a005c005053a0ddc020815f0016055c01f80930f2a059c099803c8017054402981ab04f604540818008800b0104135817d00321c3c005800500e201dc02981ab0a6e02740134019815200ec00c404186ee01040a381950236049a020c377028e01040308307009e1de4298406181da06540a98141071101760a3806a802b21940bb800100c20a8400a80fb019a198a026c42900cd00be001802e808f010c25d8025076611bc2de83f10c8100ee00b82a680670194016825880630974034402f802201ea011c04d004500b6029836b005a039401280e3005601ec15483f107e61524001853e805b014c012836b033600ae167800680370704093401980a601ca00bc3bd04aa0f7400d802b002e00b409a801903f100b6148801701c600ac147801b026a13843ca828b05fa05f4225827d009201cc12c81df04ee147200bc291051a0dcc147802f0516005c40a807c802f09bc38a803100360f7412a83bd006604b40168017080201fc42e40338e2a0ef40238017006200b4232801b05160a3c1ee8255077a1004270885d012a00ec019827b119500ce00d840109c20884019403b865e00ea023c12f025500ce19d8281006500c6017828b00560a3c00d825500620cdc10c8047026a138418780df007705f408284ea80630a2c147807c805f0dcc00d813509c200bc38a83bd04e21054018803387d2112a018c715018500be145828f058601f417081b480570a441a1801b026a1384183828f07ba1bec2a7809500560b74170821500f900ae1ee801b04aa04d437d80950056049413a402b87ba006c37d80950a9e021c017803080370eb400d8531051e00ac00d8151006500ae148801b02a205340bc80bb0076053c079802b093606a201dc291051601f2019c0810522021c40a401b8066053c0a8803b0036075c02e403b8e2a00cc0a7858701e605441d4812480671c54019803a81031c5412a837900b20cdc01785e480ff0a3c148807480fb01ec0394075812a05441ee862280e7032c0fa406d819a001a035c4291001) (q (ReplayFast.packedGroup 3 0x1e14c8003800600240668297000d0026064802680030a3c1458000800b0d4400c40018522000403940038c06000600580850006001c02a864d07be002400580530022000402180070026003409a815f000a12ec24680cd0bee02c401f8023001e054413183610aea01d2009c0f706ce006a000c00101d1000e008800b00120214020801301d201040018023000e03dc0108034802700240058013003e2352009c009008203a4008c053001602ac0428053008612ec1d98011008e11bc00180368023002c015400d851a0052005c0a900130044006800b010a00240294011801a002c02281650b790036167800d0516) (ReplayFast.packedGroup 1 0x900da002c00085fd01ee150400380050bee00c4116849f091200042fb8671004e0a74001400b84d6000a004c2950005)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14597 : (runProg 6 (evenMask 217) (s14597,get4 s14597 0) p14597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h87 h90 h96 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u80 := (R u16 Z758 16)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s14597 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1818,(R u126 Z3195 126),(R (R (R (R Z5348 u26 26) u90 90) u96 96) u117 117)⟩,⟨(R u14 Z453 14),(R u108 (R u107 Z2224 107) 108),Z3696,Z5545⟩,⟨(R u87 Z961 87),(R u57 Z2512 57),(R (R (R Z4786 u26 26) u90 90) u96 96),(R Z5819 u117 117)⟩,⟨Z1464,(R u120 (R u87 Z2858 87) 120),(R Z5173 u84 84),Z1464⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1922 u69 69) u117 117),Z3259,(R (R Z5368 u26 26) u90 90)⟩,⟨(R u16 Z557 16),(R u108 Z2281 108),Z3783,(R Z5632 u96 96)⟩,⟨(R Z1098 u30 30),Z2611,Z4842,(R Z6538 u28 28)⟩,⟨Z1566,(R u121 Z2953 121),(R (R Z5201 u26 26) u90 90),Z1566⟩⟩,⟨⟨Z164,(R u7 Z1986 7),Z3359,(R (R Z5396 u26 26) u90 90)⟩,⟨(R u16 (R u14 Z663 14) 16),Z2348,Z3862,Z5665⟩,⟨(R u87 (R u71 Z1175 71) 87),Z2668,(R (R (R (R Z5075 u26 26) u84 84) u90 90) u96 96),(R Z7217 u28 28)⟩,⟨(R u65 Z1704 65),(R u57 Z3020 57),Z5263,(R u65 Z1704 65)⟩⟩,⟨⟨(R u7 Z335 7),(R u121 (R u107 Z2125 107) 121),Z3575,Z5429⟩,⟨(R u65 Z856 65),(R u126 Z2391 126),(R (R Z4275 u26 26) u90 90),Z5709⟩,⟨Z1369,Z2772,(R (R Z5121 u84 84) u96 96),(R Z7688 u28 28)⟩,⟨Z1751,(R (R Z3092 u44 44) u64 64),(R (R Z5322 u26 26) u90 90),Z1751⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1828,(R u126 Z3202 126),(R (R Z5353 u26 26) u90 90)⟩,⟨(R (R Z489 u78 78) u90 90),(R u107 Z2241 107),Z3713,(R Z5587 u96 96)⟩,⟨Z976,(R u121 Z2542 121),(R (R Z4792 u26 26) u90 90),Z5852⟩,⟨Z1485,(R u120 (R (R Z2927 u104 104) u116 116) 120),(R Z5181 u84 84),Z1485⟩⟩,⟨⟨(R u65 Z66 65),Z1931,(R u126 (R u120 Z3292 120) 126),(R (R Z5374 u26 26) u90 90)⟩,⟨(R u108 Z588 108),Z2316,Z3805,(R Z5638 u96 96)⟩,⟨Z1126,Z2623,Z4883,(R Z6829 u28 28)⟩,⟨(R u87 Z1597 87),(R u121 Z2960 121),(R (R Z5206 u26 26) u90 90),(R u87 Z1597 87)⟩⟩,⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z2041,Z3425,(R (R Z5401 u26 26) u90 90)⟩,⟨(R u16 (R u14 Z770 14) 16),(R u62 (R u14 Z2358 14) 62),Z3873,Z5670⟩,⟨(R u57 Z1248 57),Z2675,(R (R (R Z5080 u26 26) u84 84) u90 90),(R Z7491 u28 28)⟩,⟨Z1724,(R u57 Z3033 57),(R Z5294 u117 117),Z1724⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z2157 u44 44),Z3615,Z5467⟩,⟨(R Z885 u26 26),Z2411,(R (R (R Z4752 u26 26) u84 84) u90 90),Z5715⟩,⟨Z1389,(R u62 Z2789 62),(R Z5128 u84 84),(R (R Z7746 u28 28) u116 116)⟩,⟨Z1756,(R u108 Z3116 108),(R (R Z5328 u26 26) u90 90),Z1756⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u108 Z1853 108),(R u126 Z3208 126),(R (R Z5358 u26 26) u90 90)⟩,⟨(R Z515 u43 43),(R u108 (R u107 Z2272 107) 108),Z3739,(R Z5592 u96 96)⟩,⟨Z989,Z2560,(R (R Z4797 u26 26) u90 90),(R Z5859 u117 117)⟩,⟨Z1498,(R u57 Z2938 57),(R Z5186 u84 84),Z1498⟩⟩,⟨⟨(R u65 Z70 65),Z1957,Z3322,(R (R (R Z5378 u26 26) u90 90) u117 117)⟩,⟨(R u14 Z609 14),Z2330,Z3830,(R Z5652 u96 96)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z2655,Z4888,(R Z6891 u28 28)⟩,⟨(R u1 Z1666 1),(R u121 Z2964 121),(R Z5236 u96 96),(R u1 Z1666 1)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z2083,Z3491,(R (R Z5406 u26 26) u90 90)⟩,⟨(R u1 Z817 1),(R u62 Z2365 62),Z3877,Z5687⟩,⟨(R u121 Z1277 121),Z2682,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R Z7589 u28 28)⟩,⟨Z1735,(R u121 Z3048 121),(R Z5303 u117 117),Z1735⟩⟩,⟨⟨(R u65 Z421 65),(R u108 Z2175 108),Z3633,Z5508⟩,⟨(R (R Z912 u84 84) u90 90),(R u107 Z2439 107),(R Z4762 u84 84),Z5733⟩,⟨Z1393,(R u126 (R u120 Z2812 120) 126),(R Z5137 u84 84),(R (R Z7766 u28 28) u116 116)⟩,⟨Z1760,(R u62 (R u57 Z3130 57) 62),(R (R (R Z5336 u26 26) u90 90) u117 117),Z1760⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1879,(R Z3232 u64 64),(R (R Z5363 u26 26) u90 90)⟩,⟨Z546,(R u108 (R u107 Z2276 107) 108),Z3776,(R Z5601 u96 96)⟩,⟨(R Z1044 u23 23),Z2586,(R (R Z4834 u96 96) u117 117),(R Z6362 u28 28)⟩,⟨Z1553,(R u57 Z2942 57),(R (R Z5196 u26 26) u90 90),Z1553⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1974 u104 104),Z3351,(R (R Z5391 u26 26) u90 90)⟩,⟨(R (R (R Z649 u69 69) u78 78) u79 79),Z2344,Z3858,Z5658⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z2661 u116 116),(R Z5062 u84 84),(R Z7058 u28 28)⟩,⟨(R u65 Z1694 65),(R u126 (R u121 Z2992 121) 126),Z5247,(R u65 Z1694 65)⟩⟩,⟨⟨Z292,(R u121 Z2117 121),Z3534,(R (R Z5411 u26 26) u90 90)⟩,⟨(R u65 Z845 65),(R u126 Z2380 126),Z3882,Z5696⟩,⟨Z1341,Z2740,(R Z5096 u84 84),(R Z7594 u28 28)⟩,⟨Z1744,(R u121 (R u107 Z3058 107) 121),(R (R Z5316 u26 26) u90 90),Z1744⟩⟩,⟨⟨(R u65 Z430 65),(R u108 (R u107 Z2219 107) 108),Z3674,Z5524⟩,⟨Z917,(R (R Z2475 u44 44) u64 64),Z4774,(R Z5743 u117 117)⟩,⟨(R (R Z1444 u84 84) u90 90),(R u126 Z2818 126),(R (R Z5144 u84 84) u117 117),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z1787 u43 43),(R u126 (R u121 Z3157 121) 126),(R (R (R Z5344 u26 26) u90 90) u96 96),(R Z1787 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1819,(R u126 Z3197 126),(R (R (R Z5350 u26 26) u90 90) u96 96)⟩,⟨Z470,(R u108 (R u107 Z2225 107) 108),Z3708,(R Z5562 u117 117)⟩,⟨(R (R Z967 u67 67) u84 84),(R u57 Z2518 57),(R (R Z4787 u26 26) u90 90),Z5838⟩,⟨(R Z1469 u30 30),(R u120 (R u87 Z2860 87) 120),(R Z5176 u84 84),(R Z1469 u30 30)⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1923 u69 69) u103 103) u117 117),Z3260,(R (R (R Z5369 u26 26) u90 90) u117 117)⟩,⟨(R u108 Z581 108),(R u108 Z2283 108),Z3789,(R (R Z5634 u96 96) u117 117)⟩,⟨Z1108,(R Z2612 u116 116),Z4843,(R Z6540 u28 28)⟩,⟨(R u87 Z1590 87),(R u121 Z2955 121),(R (R Z5202 u26 26) u90 90),(R u87 Z1590 87)⟩⟩,⟨⟨Z166,(R u7 Z1990 7),Z3385,(R (R Z5397 u26 26) u90 90)⟩,⟨(R (R u14 Z677 14) u30 30),(R u62 Z2351 62),Z3864,Z5666⟩,⟨Z1182,Z2669,(R (R (R Z5076 u26 26) u84 84) u90 90),(R Z7248 u28 28)⟩,⟨Z1712,(R u57 Z3022 57),(R Z5264 u117 117),Z1712⟩⟩,⟨⟨(R u7 Z338 7),(R u121 Z2126 121),Z3591,(R Z5441 u96 96)⟩,⟨Z864,(R Z2396 u78 78),(R (R Z4291 u26 26) u90 90),Z5710⟩,⟨Z1379,(R u62 Z2777 62),(R (R Z5122 u84 84) u96 96),(R (R Z7695 u28 28) u116 116)⟩,⟨Z1752,(R (R Z3093 u28 28) u64 64),(R (R (R Z5323 u26 26) u90 90) u117 117),Z1752⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1831,(R u126 Z3203 126),(R (R Z5355 u26 26) u90 90)⟩,⟨(R Z490 u90 90),(R u108 (R u107 Z2269 107) 108),Z3733,(R Z5588 u96 96)⟩,⟨Z977,(R u121 Z2547 121),(R (R Z4793 u26 26) u90 90),Z5855⟩,⟨Z1495,(R u120 (R Z2928 u104 104) 120),(R Z5182 u84 84),Z1495⟩⟩,⟨⟨(R u65 Z67 65),Z1937,(R u126 Z3293 126),(R (R Z5375 u26 26) u90 90)⟩,⟨(R Z593 u80 80),Z2318,Z3806,(R Z5641 u96 96)⟩,⟨Z1127,Z2632,Z4884,(R Z6839 u28 28)⟩,⟨(R (R Z1602 u79 79) u96 96),(R u121 Z2961 121),(R (R Z5207 u26 26) u90 90),(R (R Z1602 u79 79) u96 96)⟩⟩,⟨⟨(R (R Z191 u67 67) u84 84),Z2052,Z3427,(R (R Z5402 u26 26) u90 90)⟩,⟨(R u16 (R u14 Z771 14) 16),(R u62 Z2360 62),Z3874,Z5680⟩,⟨(R Z1256 u26 26),Z2676,(R (R (R Z5081 u26 26) u84 84) u90 90),(R (R Z7529 u28 28) u116 116)⟩,⟨Z1726,(R u121 Z3045 121),(R Z5299 u117 117),Z1726⟩⟩,⟨⟨(R u1 Z389 1),(R Z2159 u44 44),Z3616,Z5492⟩,⟨Z897,(R u107 Z2428 107),(R (R Z4755 u84 84) u96 96),Z5716⟩,⟨Z1390,(R u62 Z2790 62),(R Z5132 u84 84),(R (R Z7752 u28 28) u116 116)⟩,⟨Z1757,(R Z3119 u116 116),(R (R Z5332 u26 26) u90 90),Z1757⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u108 Z1859 108),(R u126 Z3209 126),(R (R (R Z5359 u26 26) u90 90) u117 117)⟩,⟨(R u107 Z529 107),(R u108 (R u107 Z2273 107) 108),Z3756,(R Z5593 u96 96)⟩,⟨Z1023,Z2581,(R (R Z4798 u26 26) u90 90),(R Z5865 u117 117)⟩,⟨Z1499,(R u57 Z2939 57),(R (R Z5189 u84 84) u117 117),Z1499⟩⟩,⟨⟨(R u65 Z71 65),(R Z1971 u104 104),Z3323,(R (R Z5380 u26 26) u90 90)⟩,⟨Z644,Z2334,Z3833,Z5653⟩,⟨(R u87 (R u71 Z1163 71) 87),Z2657,Z4889,(R Z6922 u28 28)⟩,⟨(R u1 Z1672 1),(R u62 (R u57 Z2966 57) 62),(R Z5237 u96 96),(R u1 Z1672 1)⟩⟩,⟨⟨Z247,(R u57 Z2089 57),Z3498,(R (R Z5407 u26 26) u90 90)⟩,⟨(R u1 Z823 1),(R u62 (R u14 Z2367 14) 62),Z3878,Z5688⟩,⟨(R u121 Z1279 121),Z2686,(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z7590 u28 28)⟩,⟨Z1738,(R u121 Z3055 121),(R Z5308 u117 117),Z1738⟩⟩,⟨⟨(R u65 Z422 65),(R u108 Z2177 108),Z3642,(R Z5519 u96 96)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z2451 u79 79) u103 103),(R Z4763 u84 84),(R Z5734 u117 117)⟩,⟨Z1430,(R u126 (R u120 Z2813 120) 126),(R Z5138 u84 84),(R (R Z7768 u28 28) u116 116)⟩,⟨Z1762,(R u62 (R u57 Z3131 57) 62),(R (R (R Z5340 u26 26) u90 90) u96 96),Z1762⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1902,(R Z3233 u64 64),(R (R Z5365 u26 26) u90 90)⟩,⟨(R u16 Z547 16),(R u108 (R u107 Z2277 107) 108),Z3778,(R (R Z5604 u96 96) u117 117)⟩,⟨(R u87 Z1051 87),Z2596,(R Z4836 u96 96),(R Z6410 u28 28)⟩,⟨Z1554,(R u57 Z2945 57),(R (R Z5197 u26 26) u90 90),Z1554⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1976 u104 104),Z3352,(R (R Z5392 u26 26) u90 90)⟩,⟨(R (R Z650 u69 69) u78 78),Z2345,Z3859,(R Z5659 u117 117)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z2662 u116 116),(R (R Z5069 u84 84) u117 117),(R Z7097 u28 28)⟩,⟨(R u65 Z1695 65),(R u126 (R u121 Z2996 121) 126),Z5248,(R u65 Z1695 65)⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R u121 Z2119 121),Z3559,(R (R (R Z5413 u26 26) u90 90) u117 117)⟩,⟨(R u65 Z847 65),(R u126 Z2382 126),Z3883,Z5700⟩,⟨(R Z1362 u28 28),Z2741,(R Z5101 u84 84),(R (R Z7595 u28 28) u116 116)⟩,⟨Z1746,(R u121 Z3059 121),(R (R Z5317 u26 26) u90 90),Z1746⟩⟩,⟨⟨(R u65 Z431 65),(R u108 (R u107 Z2220 107) 108),Z3677,Z5525⟩,⟨Z926,(R (R Z2504 u80 80) u104 104),Z4777,(R Z5749 u117 117)⟩,⟨(R (R Z1445 u84 84) u96 96),Z2825,(R Z5151 u84 84),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u107 Z1799 107),(R u62 Z3181 62),(R (R (R Z5345 u26 26) u90 90) u96 96),(R u107 Z1799 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1821,(R u126 Z3200 126),(R (R (R Z5351 u26 26) u90 90) u96 96)⟩,⟨Z481,(R u107 Z2226 107),Z3710,(R Z5583 u117 117)⟩,⟨Z973,(R u121 Z2535 121),(R (R Z4788 u26 26) u90 90),Z5845⟩,⟨(R Z1470 u30 30),(R u120 (R (R Z2925 u104 104) u116 116) 120),(R Z5177 u84 84),(R Z1470 u30 30)⟩⟩,⟨⟨(R u65 Z64 65),Z1924,Z3263,(R (R Z5371 u26 26) u90 90)⟩,⟨(R u108 Z582 108),(R u108 Z2287 108),Z3801,(R Z5636 u96 96)⟩,⟨Z1114,Z2613,Z4844,(R Z6796 u28 28)⟩,⟨Z1592,(R u121 Z2956 121),(R (R Z5203 u26 26) u90 90),Z1592⟩⟩,⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R u7 Z1992 7),Z3388,(R (R Z5398 u26 26) u90 90)⟩,⟨(R u16 (R u7 Z710 7) 16),(R u62 Z2354 62),Z3866,Z5667⟩,⟨Z1193,Z2670,(R (R (R Z5077 u26 26) u84 84) u90 90),(R Z7322 u28 28)⟩,⟨Z1720,(R u57 Z3029 57),Z5266,Z1720⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R u121 Z2128 121),Z3596,Z5444⟩,⟨Z877,Z2401,(R (R (R Z4299 u26 26) u90 90) u117 117),Z5711⟩,⟨Z1381,(R u62 Z2780 62),(R (R Z5125 u84 84) u96 96),(R Z7734 u28 28)⟩,⟨Z1754,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z5326 u26 26) u90 90),Z1754⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z1834,(R u126 Z3204 126),(R (R Z5356 u26 26) u90 90)⟩,⟨(R (R Z491 u78 78) u90 90),(R u108 (R u107 Z2270 107) 108),Z3735,(R Z5590 u96 96)⟩,⟨Z980,(R u121 Z2548 121),(R (R Z4794 u26 26) u90 90),Z5856⟩,⟨Z1496,(R u120 (R (R Z2929 u104 104) u116 116) 120),(R (R Z5183 u84 84) u117 117),Z1496⟩⟩,⟨⟨(R u65 Z68 65),Z1945,(R u126 (R u120 Z3301 120) 126),(R (R Z5376 u26 26) u90 90)⟩,⟨Z599,Z2319,Z3808,(R Z5645 u96 96)⟩,⟨Z1128,Z2635,(R Z4885 u117 117),(R Z6841 u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2962 121),Z5216,(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z2054 u56 56),Z3452,(R (R Z5403 u26 26) u90 90)⟩,⟨(R u16 (R u14 Z774 14) 16),(R u62 Z2362 62),Z3875,Z5681⟩,⟨(R u121 Z1274 121),Z2680,(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z7578 u28 28)⟩,⟨Z1729,(R u121 Z3046 121),Z5301,Z1729⟩⟩,⟨⟨(R u65 Z415 65),(R Z2162 u44 44),Z3619,(R Z5495 u117 117)⟩,⟨Z909,Z2430,(R Z4756 u84 84),Z5725⟩,⟨Z1391,(R u62 Z2792 62),(R Z5133 u84 84),(R Z7753 u28 28)⟩,⟨Z1758,(R u62 (R u57 Z3125 57) 62),(R (R Z5333 u26 26) u90 90),Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1867 u104 104) u116 116),(R u126 Z3210 126),(R (R Z5361 u26 26) u90 90)⟩,⟨(R u107 Z535 107),(R u108 (R u107 Z2274 107) 108),Z3760,(R (R Z5594 u96 96) u117 117)⟩,⟨Z1030,Z2582,(R Z4826 u96 96),(R Z5871 u117 117)⟩,⟨(R u126 Z1535 126),(R u57 Z2940 57),(R (R Z5193 u26 26) u90 90),(R u126 Z1535 126)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1972 u104 104),Z3333,(R (R Z5381 u26 26) u90 90)⟩,⟨(R (R (R Z646 u69 69) u78 78) u79 79),Z2336,Z3841,Z5655⟩,⟨(R u87 (R u71 Z1165 71) 87),Z2658,Z4896,(R Z6961 u28 28)⟩,⟨(R u65 Z1689 65),(R u62 (R u57 Z2970 57) 62),(R Z5240 u96 96),(R u65 Z1689 65)⟩⟩,⟨⟨(R u14 Z265 14),(R u121 (R u107 Z2112 107) 121),Z3521,(R (R (R Z5408 u26 26) u90 90) u117 117)⟩,⟨(R u65 Z840 65),(R u62 (R u14 Z2368 14) 62),Z3880,Z5693⟩,⟨(R u121 Z1280 121),Z2722,(R (R (R Z5087 u26 26) u84 84) u90 90),(R Z7591 u28 28)⟩,⟨Z1741,(R u121 (R u107 Z3056 107) 121),(R Z5309 u117 117),Z1741⟩⟩,⟨⟨(R u65 Z424 65),Z2187,Z3645,Z5521⟩,⟨(R Z915 u90 90),Z2454,(R (R Z4768 u26 26) u90 90),Z5737⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R u126 Z2815 126),(R Z5142 u84 84),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z1764,(R u126 (R u121 Z3151 121) 126),(R (R (R Z5341 u26 26) u90 90) u96 96),Z1764⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z3234 u64 64),(R (R Z5366 u26 26) u90 90)⟩,⟨Z548,(R u108 (R u107 Z2278 107) 108),Z3780,(R Z5610 u96 96)⟩,⟨Z1054,(R Z2607 u116 116),(R Z4837 u96 96),(R Z6412 u28 28)⟩,⟨Z1557,(R u57 Z2948 57),(R (R Z5198 u26 26) u90 90),Z1557⟩⟩,⟨⟨Z141,(R u7 Z1981 7),Z3353,(R (R (R Z5393 u26 26) u90 90) u117 117)⟩,⟨(R u16 (R u14 Z653 14) 16),Z2346,Z3860,Z5661⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z2663 u116 116),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z7128 u28 28)⟩,⟨(R u65 Z1698 65),(R u126 (R u121 Z2997 121) 126),Z5261,(R u65 Z1698 65)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R u121 (R u107 Z2121 107) 121),Z3572,(R (R (R Z5414 u26 26) u90 90) u117 117)⟩,⟨(R u65 Z851 65),(R u126 Z2386 126),(R (R Z4267 u26 26) u90 90),Z5701⟩,⟨(R Z1363 u28 28),Z2743,(R (R Z5115 u84 84) u96 96),(R Z7596 u28 28)⟩,⟨Z1749,(R u121 (R u107 Z3060 107) 121),(R (R Z5320 u26 26) u90 90),Z1749⟩⟩,⟨⟨Z436,(R u108 (R u107 Z2222 107) 108),Z3689,Z5526⟩,⟨(R Z938 u23 23),Z2507,(R (R Z4784 u26 26) u90 90),Z5777⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z2836,(R Z5167 u84 84),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z1805 107),(R u62 Z3191 62),(R (R (R Z5346 u26 26) u90 90) u96 96),(R u107 Z1805 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1825,(R u126 Z3201 126),(R (R Z5352 u26 26) u90 90)⟩,⟨(R (R Z487 u78 78) u90 90),(R u107 Z2232 107),Z3712,Z5586⟩,⟨Z974,(R u121 Z2541 121),(R (R Z4789 u26 26) u90 90),Z5846⟩,⟨Z1476,(R u120 (R Z2926 u116 116) 120),(R Z5178 u84 84),Z1476⟩⟩,⟨⟨(R u65 Z65 65),Z1925,(R u126 Z3291 126),(R (R Z5372 u26 26) u90 90)⟩,⟨(R u108 Z587 108),(R u108 Z2294 108),Z3803,(R Z5637 u96 96)⟩,⟨Z1124,Z2620,Z4848,(R Z6808 u28 28)⟩,⟨(R u87 Z1594 87),(R u121 Z2957 121),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u87 Z1594 87)⟩⟩,⟨⟨(R (R Z189 u67 67) u72 72),(R u7 Z1997 7),Z3422,(R (R (R Z5399 u26 26) u90 90) u117 117)⟩,⟨(R u7 Z723 7),(R u62 Z2356 62),Z3868,(R Z5668 u117 117)⟩,⟨(R u120 (R u87 Z1212 87) 120),Z2674,(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z7353 u28 28)⟩,⟨Z1723,(R u57 Z3031 57),Z5267,Z1723⟩⟩,⟨⟨(R u7 Z341 7),Z2136,Z3613,Z5447⟩,⟨Z883,Z2404,(R (R Z4309 u26 26) u90 90),(R Z5713 u117 117)⟩,⟨Z1388,(R u62 Z2781 62),(R Z5127 u84 84),(R (R Z7739 u28 28) u116 116)⟩,⟨Z1755,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z5327 u26 26) u90 90) u96 96),Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1848,(R u126 Z3207 126),(R (R Z5357 u26 26) u90 90)⟩,⟨(R (R Z492 u78 78) u90 90),(R u108 (R u107 Z2271 107) 108),Z3737,(R Z5591 u96 96)⟩,⟨Z986,(R Z2556 u117 117),(R (R (R Z4795 u26 26) u90 90) u117 117),(R Z5858 u117 117)⟩,⟨Z1497,(R u120 (R (R Z2930 u104 104) u116 116) 120),(R Z5185 u84 84),Z1497⟩⟩,⟨⟨(R u65 Z69 65),Z1949,(R u126 (R u120 Z3304 120) 126),(R (R Z5377 u26 26) u90 90)⟩,⟨(R u14 Z606 14),Z2320,Z3823,(R (R Z5648 u96 96) u117 117)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z2652,Z4887,(R (R Z6846 u28 28) u116 116)⟩,⟨(R u1 Z1663 1),(R u121 Z2963 121),(R Z5218 u117 117),(R u1 Z1663 1)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z2055 u56 56),Z3456,(R (R (R Z5404 u26 26) u90 90) u117 117)⟩,⟨(R u16 Z777 16),(R u62 (R u14 Z2364 14) 62),Z3876,Z5685⟩,⟨(R u121 Z1276 121),Z2681,(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z7588 u28 28)⟩,⟨Z1734,(R u121 (R u107 Z3047 107) 121),Z5302,Z1734⟩⟩,⟨⟨(R u65 Z418 65),(R u108 Z2173 108),Z3620,Z5502⟩,⟨(R (R Z911 u84 84) u90 90),(R u107 Z2433 107),(R Z4761 u84 84),(R Z5728 u117 117)⟩,⟨Z1392,(R u126 (R u120 Z2809 120) 126),(R Z5136 u84 84),(R (R Z7757 u28 28) u116 116)⟩,⟨Z1759,(R u62 (R u57 Z3129 57) 62),(R (R Z5334 u26 26) u90 90),Z1759⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1871,Z3231,(R (R Z5362 u26 26) u90 90)⟩,⟨(R (R Z540 u67 67) u79 79),(R u108 (R u107 Z2275 107) 108),Z3763,(R Z5596 u96 96)⟩,⟨Z1032,Z2585,(R Z4832 u96 96),(R Z6132 u28 28)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R u57 Z2941 57),(R (R (R Z5195 u26 26) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1973 u104 104),Z3341,(R (R Z5390 u26 26) u90 90)⟩,⟨(R (R (R Z647 u69 69) u78 78) u79 79),Z2342,Z3854,Z5657⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z2660 u116 116),(R (R (R Z5057 u26 26) u84 84) u90 90),(R (R Z6999 u28 28) u116 116)⟩,⟨(R u65 Z1692 65),(R u62 (R u57 Z2971 57) 62),(R (R Z5243 u96 96) u117 117),(R u65 Z1692 65)⟩⟩,⟨⟨(R u14 Z267 14),(R u121 Z2115 121),Z3524,(R (R Z5410 u26 26) u90 90)⟩,⟨(R u65 Z843 65),(R u126 Z2377 126),Z3881,(R Z5694 u117 117)⟩,⟨(R Z1282 u90 90),Z2723,(R Z5092 u84 84),(R (R Z7592 u28 28) u104 104)⟩,⟨Z1743,(R u121 Z3057 121),(R (R (R Z5314 u26 26) u90 90) u96 96),Z1743⟩⟩,⟨⟨(R u65 Z427 65),(R u108 (R u107 Z2217 107) 108),Z3647,Z5522⟩,⟨(R (R Z916 u84 84) u90 90),(R u16 Z2463 16),(R Z4771 u96 96),(R Z5739 u117 117)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R u126 Z2816 126),(R Z5143 u84 84),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z1765,(R u126 (R u121 Z3156 121) 126),(R (R (R Z5342 u26 26) u90 90) u96 96),Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1921 u69 69) u103 103) u117 117),Z3258,(R (R Z5367 u26 26) u90 90)⟩,⟨(R u16 Z551 16),(R u108 Z2279 108),Z3782,(R Z5611 u96 96)⟩,⟨Z1082,(R Z2608 u116 116),Z4839,(R Z6534 u28 28)⟩,⟨Z1560,(R u121 Z2949 121),(R (R Z5200 u26 26) u90 90),Z1560⟩⟩,⟨⟨Z163,(R u7 Z1984 7),Z3355,(R (R Z5395 u26 26) u90 90)⟩,⟨(R u16 (R u14 Z654 14) 16),Z2347,Z3861,Z5664⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z2664 u116 116),(R (R (R Z5074 u26 26) u84 84) u90 90),(R (R Z7135 u28 28) u116 116)⟩,⟨(R u65 Z1703 65),(R u57 Z3019 57),Z5262,(R u65 Z1703 65)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R u121 (R u107 Z2123 107) 121),Z3574,(R (R Z5417 u26 26) u90 90)⟩,⟨(R u65 Z853 65),(R u126 Z2388 126),(R (R Z4271 u26 26) u90 90),(R Z5703 u117 117)⟩,⟨(R Z1366 u28 28),Z2744,(R (R Z5120 u84 84) u96 96),(R (R Z7650 u28 28) u116 116)⟩,⟨Z1750,Z3071,(R (R Z5321 u26 26) u90 90),Z1750⟩⟩,⟨⟨Z440,(R u108 (R u107 Z2223 107) 108),Z3691,Z5535⟩,⟨Z958,(R u57 Z2509 57),(R (R Z4785 u26 26) u90 90),Z5778⟩,⟨Z1447,(R u120 Z2856 120),(R Z5172 u84 84),Z1447⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z5347 u26 26) u90 90) u96 96),(R (R Z1814 u67 67) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14597 ok14597)
