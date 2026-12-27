import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s40558 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 57349) (lf 57349)) (node (lf 53328528777241) (lf 954865381221548056) (lf 53328528777241) (lf 53328528777241)) (node (lf 1044953874766004360) (lf 792721503199559712) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 108203214782563847118798886) (lf 7305703369191469744150) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1269899) (lf 3449251) (lf 1269899) (lf 1269899)) (node (lf 12550791339) (lf 8043735265026314502172) (lf 12550791339) (lf 12550791339)) (node (lf 16040845519) (lf 7969741112153366380552) (lf 16040845519) (lf 16040845519)) (node (lf 7584211047) (lf 7305703374689027883040) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456905) (lf 918828887084204043) (lf 11879456905) (lf 11879456905)) (node (lf 1466531) (lf 1116987273641852972) (lf 1466531) (lf 1466531)) (node (lf 1549304248486494232) (lf 828747003226963980) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 1153058410315186392) (lf 7969849220534656024624) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 120407194820755) (lf 1008922874092453972) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624729795) (lf 1116994970223247418) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926708908190) (lf 828744804740546580) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391773))) (node (node (node (lf 1597573) (lf 3342681) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 1008926169741606936) (lf 1368227) (lf 1368227)) (node (lf 44535388921869) (lf 7231754255613330292744) (lf 44535388921869) (lf 44535388921869)) (node (lf 8781695141208057757862) (lf 6272613645666841002010) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 6346382602072256233604) (lf 3441023) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686285) (lf 1026906484464451612) (lf 11879686285) (lf 11879686285)) (node (lf 1728595) (lf 8560081958509419560968) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 7305793446681575456800) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10403111059) (lf 102263641554998) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 981901273039798326) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765570287955625000986) (lf 8781370831999322030092) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 210014640521278) (lf 891817192172601406) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 33537050976269) (lf 1035951068658057312) (lf 33537050976269) (lf 33537050976269)) (node (lf 125907840311491) (lf 8486529206778466173004) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212121) (lf 7453205263087864905748) (lf 123710025212121) (lf 123710025212121)) (lf 3522857))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 125355869618308) (lf 7527046286976412385308) (lf 125355869618308) (lf 125355869618308)) (node (lf 121509793849485) (lf 8559955857719852957704) (lf 121509793849485) (lf 121509793849485)) (node (lf 15638257893) (lf 7453250302382673575962) (lf 15638257893) (lf 15638257893))) (node (node (lf 81605370723245044590002182) (lf 112159246352408) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 8264979109117012951084) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400518164) (lf 7453367386077380771848) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13651122103079349665842) (lf 8191147093527231856678) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 117108525670533) (lf 9060614198) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094124061) (lf 125351842578486) (lf 4094124061) (lf 4094124061)) (node (lf 6241869909) (lf 7010555458514021908492) (lf 6241869909) (lf 6241869909)) (node (lf 3260681) (lf 1071971072872398928) (lf 3260681) (lf 3260681))) (node (node (lf 121506840682637) (lf 126453166243942) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736546106338197510) (lf 1026937270790029396) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9445746397716005191888) (lf 7969786154746709934100) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3473719))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 162734700625958) (lf 1116978477548355612) (lf 162734700625958) (lf 162734700625958)) (node (lf 7449747535) (lf 7305604282303086018568) (lf 7449747535) (lf 7449747535)) (node (lf 129757540335786) (lf 7969903251635556663322) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1187857) (lf 136348770959384) (lf 1187857) (lf 1187857)) (node (lf 7583703087) (lf 954857686519414828) (lf 7583703087) (lf 7583703087)) (node (lf 14161600663) (lf 6493920523659648335884) (lf 14161600663) (lf 14161600663)) (node (lf 7986798647) (lf 7969876236634862157862) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945346057) (lf 1116994970222805003) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015844126878) (lf 954865383100809274) (lf 105015844126878) (lf 105015844126878)) (node (lf 14832804045) (lf 7969876222341210996748) (lf 14832804045) (lf 14832804045)) (node (lf 3227925) (lf 7969930297422576746566) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 954857684640038936) (lf 6375596055) (lf 6375596055)) (node (lf 15637995657) (lf 1026943867859796064) (lf 15637995657) (lf 15637995657)) (node (lf 1876069) (lf 6493974572352735019030) (lf 1876069) (lf 1876069)) (lf 3178821)))) (node (node (node (node (lf 155655) (lf 3211601) (lf 155655) (lf 155655)) (node (lf 87046200935750735069642768) (lf 102262098051096) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12175256455500754599946) (lf 101166881873968) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 128108608643239) (lf 8781442895090918227990) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 954848890426392604) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502292496) (lf 7231889363602151653384) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7449927759) (lf 8781442900588476366880) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 981879282806915083) (lf 14027202705) (lf 14027202705)) (node (lf 1515699) (lf 1008908577555300406) (lf 1515699) (lf 1515699)) (node (lf 1777877) (lf 7674539165976971395084) (lf 1777877) (lf 1777877)) (node (lf 1153058409375531192) (lf 7674737344151785357360) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 8043492070650799079562) (lf 116555749425163) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 8486457149184428113996) (lf 15235375299) (lf 15235375299)) (node (lf 53332690051105) (lf 7969669061156398088212) (lf 53332690051105) (lf 53332690051105)) (lf 3522845))) (node (node (node (lf 1597575) (lf 3473755) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 1026943867054456856) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 8559919828922833928200) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 8191075029336124031002) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980775231620) (lf 85771235328007) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693907596) (lf 1116978477548830748) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916739) (lf 972878683709308936) (lf 14295916739) (lf 14295916739)) (node (lf 13577312605488510795824) (lf 8781587015776552484896) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161240211) (lf 112155286749195) (lf 14161240211) (lf 14161240211)) (node (lf 11584825526706189451290) (lf 116555749425206) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122610379350171) (lf 7453232280287582666764) (lf 122610379350171) (lf 122610379350171)) (node (lf 3252619) (lf 999903583229689918) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280084) (lf 1117015861950873696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13758931077) (lf 9150621000632472748108) (lf 13758931077) (lf 13758931077)) (node (lf 141302345490649) (lf 6494001592850987663380) (lf 141302345490649) (lf 141302345490649)) (lf 3260715))) (node (node (node (lf 10000343173) (lf 3375461) (lf 10000343173) (lf 10000343173)) (node (lf 6912598055) (lf 8412490002516081475612) (lf 6912598055) (lf 6912598055)) (node (lf 130306155323533) (lf 6272568599774962565128) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960227) (lf 8560054946807259938842) (lf 16040960227) (lf 16040960227))) (node (node (lf 1433745) (lf 123151744958471) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 9150422824656682041388) (lf 11745452199) (lf 11745452199)) (node (lf 990910679573217428) (lf 7969930263337716285448) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1859795) (lf 882806693175001126) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 136347495350283) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 136347495825462) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 8191147079233580695564) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 7969876249829001691198) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084556) (lf 136348770959472) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1695943) (lf 1117009263874408532) (lf 1695943) (lf 1695943)) (node (lf 9445746396616225063072) (lf 7231979442191768993812) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3440955))) (node (node (node (lf 1368199) (lf 3408241) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 8264979100320919928860) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 6493974564656153624584) (lf 6375989319) (lf 6375989319)) (node (lf 7584194637) (lf 8781587012478017601562) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957261) (lf 918820090991050763) (lf 5435957261) (lf 5435957261)) (node (lf 401425) (lf 8486484153190006341676) (lf 401425) (lf 401425)) (node (lf 1108007568621060294) (lf 7305577262904345001996) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2039929) (lf 8781695105466144456742) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233353) (lf 981896878281670732) (lf 48930482233353) (lf 48930482233353)) (node (lf 1441185969645944864) (lf 8486484160886587736122) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 53332690034767) (lf 8191264172823892541452) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211543) (lf 8781650092559614853200) (lf 3211543) (lf 3211543))) (node (node (lf 12819112095) (lf 1035922479140667416) (lf 12819112095) (lf 12819112095)) (node (lf 15638143173) (lf 1117015860944175200) (lf 15638143173) (lf 15638143173)) (node (lf 13134604257418382426180) (lf 7674566193072293806102) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3342661)))) (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 1008894837821505680) (lf 1026932871938015256) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13758980291) (lf 909831586185822270) (lf 13758980291) (lf 13758980291)) (node (lf 135805324288199) (lf 7674701301061115166742) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81000834017453136398098442) (lf 3416479) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90673421238059478307651596) (lf 8486484144393913319452) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027448525) (lf 828759097586614280) (lf 14027448525) (lf 14027448525)) (node (lf 16040911023) (lf 999900283084193824) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 1008900883859898412) (lf 1812111379) (lf 1812111379)) (node (lf 12349489300) (lf 1116994970222805046) (lf 12349489300) (lf 12349489300)) (node (lf 2040025) (lf 8781343810401557757964) (lf 2040025) (lf 2040025)) (node (lf 1711431637323710524) (lf 7969930285327948841008) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1286173) (lf 1008926172627337306) (lf 1286173) (lf 1286173)) (node (lf 11953868503918561476612) (lf 8412697194487219961932) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332555800657) (lf 828747003763834900) (lf 53332555800657) (lf 53332555800657)) (lf 3277089))) (node (node (node (lf 1335443) (lf 3211615) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 1035953265466703896) (lf 15235113123) (lf 15235113123)) (node (lf 59928551661581) (lf 6272559592575707807752) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642343) (lf 7010510430214329516058) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 647185) (lf 85770966892568) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 981879282806997036) (lf 4228259887) (lf 4228259887)) (node (lf 1728659) (lf 7305766411889671651336) (lf 1728659) (lf 1728659)) (node (lf 958547) (lf 828755801064947750) (lf 958547) (lf 958547))) (node (node (lf 10182728842672787832836) (lf 119852807667723) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 102816351084699) (lf 1035947767908483126) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410684874907) (lf 8560036924712169029644) (lf 120410684874907) (lf 120410684874907)) (node (lf 3449251) (lf 936856486981271620) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397525) (lf 1035953267949748324) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377247941) (lf 8486484175180238897236) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345490593) (lf 7969741118750436147220) (lf 141302345490593) (lf 141302345490593)) (lf 3391789))) (node (node (node (lf 1155205) (lf 3506533) (lf 1155205) (lf 1155205)) (node (lf 95668720124038) (lf 837755296490635292) (lf 95668720124038) (lf 95668720124038)) (node (lf 8707800064226900869260) (lf 7231799291609604079624) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906463915) (lf 855785094605422618) (lf 15906463915) (lf 15906463915))) (node (node (lf 1695883) (lf 125351036649483) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 8412634126500250615852) (lf 16040452263) (lf 16040452263)) (node (lf 14564352199) (lf 8191327221019652587528) (lf 14564352199) (lf 14564352199)) (node (lf 991349) (lf 972878685722574886) (lf 991349) (lf 991349))) (node (node (lf 10256632915856606773254) (lf 954865381221548043) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 516151) (lf 8412634134196832010298) (lf 516151) (lf 516151)) (node (lf 6241755165) (lf 909828289194442764) (lf 6241755165) (lf 6241755165)) (node (lf 3162383) (lf 7969930293024530235454) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 1008892084880637976) (lf 2214846491) (lf 2214846491)) (node (lf 14564253893) (lf 9150593986731289870426) (lf 14564253893) (lf 14564253893)) (node (lf 1876195) (lf 7969849205141493235732) (lf 1876195) (lf 1876195)) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 3506545) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994520702001000833034) (lf 9150422815860589019164) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14027448519) (lf 7674566185375712411656) (lf 14027448519) (lf 14027448519)) (node (lf 7315497005) (lf 828753601639006240) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288604689) (lf 1035913683047514123) (lf 3288604689) (lf 3288604689)) (node (lf 97318457409680) (lf 8486511174787770613804) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568620961942) (lf 8191020978444014092300) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1693419988130267224) (lf 7969876238833885413418) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 85232590831888008332066826) (lf 1026932871938015243) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 8486511182484352008250) (lf 4765294659) (lf 4765294659)) (node (lf 6376087631) (lf 8191291194421656813580) (lf 6376087631) (lf 6376087631)) (lf 3326231)) (node (node (lf 14966579355) (lf 112155286749208) (lf 14966579355) (lf 14966579355)) (node (lf 14564335753) (lf 1117019159479058534) (lf 14564335753) (lf 14564335753)) (node (lf 15638241477) (lf 828753600967917590) (lf 15638241477) (lf 15638241477)) (lf 3260743)))) (node (node (node (node (lf 1106053) (lf 3178841) (lf 1106053) (lf 1106053)) (node (lf 123156108116112) (lf 1026937269984591896) (lf 123156108116112) (lf 123156108116112)) (node (lf 14698504387) (lf 6124949611188743929864) (lf 14698504387) (lf 14698504387)) (node (lf 131407143297191) (lf 7674728322658879438870) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 95118293049477) (lf 3539325) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 8486511165991677591580) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432081) (lf 7453277314084833198088) (lf 14027432081) (lf 14027432081)) (node (lf 62129856913489) (lf 7969849211738563002400) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 94565516541963) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 1026932871938015286) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950553) (lf 7010483400919983849484) (lf 16711950553) (lf 16711950553)) (node (lf 17181802716) (lf 8781623053369664536624) (lf 17181802716) (lf 17181802716))) (node (node (lf 15944730714125) (lf 1117012562409111563) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931139) (lf 8412724216084984234060) (lf 13758931139) (lf 13758931139)) (node (lf 12986944728738600517712) (lf 6125039689778361270292) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309863))) (node (node (node (lf 1089541) (lf 3342687) (lf 1089541) (lf 1089541)) (node (lf 1417349) (lf 1117019159478976536) (lf 1417349) (lf 1417349)) (node (lf 114912724082885) (lf 7231790284410349322248) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584161893) (lf 8191102050933888303130) (lf 7584161893) (lf 7584161893))) (node (node (lf 647179) (lf 3624075275) (lf 647179) (lf 647179)) (node (lf 7449468971) (lf 94565516623916) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 8191210127429340741640) (lf 48933972254741) (lf 48933972254741)) (node (lf 974899) (lf 8560054953404329705510) (lf 974899) (lf 974899))) (node (node (lf 10537312403) (lf 126450682740743) (lf 10537312403) (lf 10537312403)) (node (lf 102816283967642) (lf 1035951066443415606) (lf 102816283967642) (lf 102816283967642)) (node (lf 990912328639266970) (lf 7453250294686092181516) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3383707) (lf 1071965575314260038) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230805) (lf 1117018059967332363) (lf 121506572230805) (lf 121506572230805)) (node (lf 1468216364241534982) (lf 8486511196778003169364) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 141302345441489) (lf 7010555462912068419604) (lf 141302345441489) (lf 141302345441489)) (lf 3522861))) (node (node (node (lf 1613957) (lf 3424615) (lf 1613957) (lf 1613957)) (node (lf 3288653833) (lf 1008892084880850972) (lf 3288653833) (lf 3288653833)) (node (lf 1695823) (lf 8559964864919107715080) (lf 1695823) (lf 1695823)) (node (lf 15235375275) (lf 8191210137324945391642) (lf 15235375275) (lf 15235375275))) (node (node (lf 1433759) (lf 9060614168) (lf 1433759) (lf 1433759)) (node (lf 3288719405) (lf 8043735273822407524396) (lf 3288719405) (lf 3288719405)) (node (lf 14564253847) (lf 5682263784414951669772) (lf 14564253847) (lf 14564253847)) (node (lf 8121147495) (lf 7674701309857208188966) (lf 8121147495) (lf 8121147495))) (node (node (lf 13745439023113) (lf 1026922976333217803) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819316910) (lf 8043735281518988918842) (lf 12819316910) (lf 12819316910)) (node (lf 14832853149) (lf 7969849200743446724620) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 8560262132181328658494) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 1116978477548142616) (lf 2080595991) (lf 2080595991)) (node (lf 15638077639) (lf 1035947768579670106) (lf 15638077639) (lf 15638077639)) (node (lf 15504007363) (lf 8191327227616722354196) (lf 15504007363) (lf 15504007363)) (lf 3473729))) (node (node (node (lf 221195) (lf 3252619) (lf 221195) (lf 221195)) (node (lf 102815948431523) (lf 8412634117704157593628) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 7010510420318724866056) (lf 14966972619) (lf 14966972619)) (node (lf 15906676941) (lf 8560036935707285307424) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715085) (lf 94561624227851) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 1026915280557473836) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 7969669056758351577100) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303956185305) (lf 1044936280431722544) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 120407194837147) (lf 1117004865827602443) (lf 120407194837147) (lf 120407194837147)) (node (lf 13356277955) (lf 1026922977138868282) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195679) (lf 8781650055176219508748) (lf 123710025195679) (lf 123710025195679)) (lf 3277083)) (node (node (lf 1318945) (lf 125351036895256) (lf 1318945) (lf 1318945)) (node (lf 972891882010476680) (lf 909809595953266710) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 61029942616103) (lf 7969741119849947774998) (lf 61029942616103) (lf 61029942616103)) (lf 3195211))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 90117) (lf 90117)) (node (lf 6509830173) (lf 1008908577555300376) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 909815093511405600) (lf 1663051) (lf 1663051)) (node (lf 108203214755541699262988326) (lf 7674638250666331865110) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1400971) (lf 3473785) (lf 1400971) (lf 1400971)) (node (lf 12550758563) (lf 8265096193911231774748) (lf 12550758563) (lf 12550758563)) (node (lf 1712209) (lf 8191102041038283653128) (lf 1712209) (lf 1712209)) (node (lf 62129856897103) (lf 7674638256163890004000) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14026940553) (lf 918828891312324652) (lf 14026940553) (lf 14026940553)) (node (lf 1466515) (lf 918836583665713206) (lf 1466515) (lf 1466515)) (node (lf 1549304248956297240) (lf 7010456379322219577356) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 1153058410315186360) (lf 8560145030894435418160) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120409073901723) (lf 1026937269984591883) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161600707) (lf 8043735291414593568844) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 7010438369321756573716) (lf 1843297) (lf 1843297)) (lf 3440925))) (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 1026940568519524376) (lf 1400995) (lf 1400995)) (node (lf 59928551710789) (lf 7453115184498247565320) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076843046387410583718) (lf 828750302701420570) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7526974222789667537028) (lf 3473791) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15906250925) (lf 9150611967044938924060) (lf 15906250925) (lf 15906250925)) (node (lf 6107603027) (lf 8781442887394336833544) (lf 6107603027) (lf 6107603027)) (node (lf 62129454063665) (lf 7969876233336327274528) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 102258474139659) (lf 12013723795) (lf 12013723795)) (node (lf 11584834534455804051498) (lf 1008922871206674486) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12765570287955624935450) (lf 6494001588452941152268) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 210014103650366) (lf 909831590682116158) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 51129237020685) (lf 1035951066443415563) (lf 51129237020685) (lf 51129237020685)) (node (lf 125908377182403) (lf 1026932872743518284) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025212113) (lf 7674566191972782178324) (lf 123710025212113) (lf 123710025212113)) (lf 3162411))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 7822194192156302082076) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 8781316786604770230280) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712016103) (lf 7674611231267590848538) (lf 16712016103) (lf 16712016103))) (node (node (lf 1187979) (lf 112155286503435) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 8412553061706957799468) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237781) (lf 7674728314962298044424) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023651) (lf 8560081975002093977638) (lf 2023651) (lf 2023651))) (node (node (lf 14295474325) (lf 7516635147) (lf 14295474325) (lf 14295474325)) (node (lf 499757) (lf 1117018059967332406) (lf 499757) (lf 499757)) (node (lf 6241869901) (lf 7453277316283856453644) (lf 6241869901) (lf 6241869901)) (node (lf 3326217) (lf 1044953873154637912) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 1117019159478976523) (lf 121506572181645) (lf 121506572181645)) (node (lf 13893165251) (lf 9150611997831264501844) (lf 13893165251) (lf 13893165251)) (node (lf 8302034753247350751392) (lf 8560081965106489327636) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522871))) (node (node (node (lf 581639) (lf 3309935) (lf 581639) (lf 581639)) (node (lf 162734700544008) (lf 7527109337371195686940) (lf 162734700544008) (lf 162734700544008)) (node (lf 5302214727) (lf 7453178234893030866952) (lf 5302214727) (lf 5302214727)) (node (lf 130857051963562) (lf 7969930273233320935450) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1140957193) (lf 774704900767711243) (lf 1140957193) (lf 1140957193)) (node (lf 401453) (lf 9150539918246993887276) (lf 401453) (lf 401453)) (node (lf 16577716423) (lf 828743704692031500) (lf 16577716423) (lf 16577716423)) (node (lf 16712130791) (lf 7969930279830390702118) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619751945) (lf 1116994971498381370) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228259873) (lf 9150539925943575281722) (lf 4228259873) (lf 4228259873)) (node (lf 14832803997) (lf 7453376395475658784780) (lf 14832803997) (lf 14832803997)) (node (lf 3277077) (lf 8560262142076933308496) (lf 3277077) (lf 3277077))) (node (node (lf 6375858207) (lf 981879282806915096) (lf 6375858207) (lf 6375858207)) (node (lf 14564335813) (lf 9150612004428334268512) (lf 14564335813) (lf 14564335813)) (node (lf 107598678076773038304280644) (lf 828750302432985110) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195205)))) (node (node (node (node (lf 155659) (lf 3244369) (lf 155659) (lf 155659)) (node (lf 123705863954589) (lf 1116994970222805016) (lf 123705863954589) (lf 123705863954589)) (node (lf 120410416455883) (lf 855780694075883568) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805726957799) (lf 855785094336987158) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538393350157) (lf 9150539909450900865052) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396716465226540220432) (lf 7305676339897124077576) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7449927727) (lf 855785095008075808) (lf 7449927727) (lf 7449927727))) (node (node (lf 7674638256168252833928) (lf 981879286095626284) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416606357) (lf 1026922976333217846) (lf 12416606357) (lf 12416606357)) (node (lf 16711885013) (lf 7969687071156861091852) (lf 16711885013) (lf 16711885013)) (node (lf 893021) (lf 7969885249331675054128) (lf 893021) (lf 893021))) (node (node (lf 8043618172539944263818) (lf 1117009263874179083) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8338874188302428700867) (lf 954875278705459276) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018385) (lf 8559964871516177481748) (lf 53332690018385) (lf 53332690018385)) (lf 3178785))) (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 1035951066443415576) (lf 12013854883) (lf 12013854883)) (node (lf 51132727140365) (lf 5534689829625983565832) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454243941) (lf 8560009910810986151962) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 139275) (lf 9060139019) (lf 139275) (lf 139275)) (node (lf 1433647) (lf 837764092583657516) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 999900281473581064) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488242360368) (lf 8191327234213792120864) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7748434236364146507923) (lf 116557292929078) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834533905444192282) (lf 1117009263874179126) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610245066955) (lf 7674593209172499939340) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 1044939579503476798) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280076) (lf 1117015860944044043) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15369674949) (lf 1117004865827897420) (lf 15369674949) (lf 15369674949)) (node (lf 123710025179297) (lf 828753600833699860) (lf 123710025179297) (lf 123710025179297)) (lf 3309867))) (node (node (node (lf 1122437) (lf 3391845) (lf 1122437) (lf 1122437)) (node (lf 6912663591) (lf 8486276978811053899804) (lf 6912663591) (lf 6912663591)) (node (lf 130305886822541) (lf 6493929528659879837704) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960203) (lf 8781415875692177211418) (lf 16040960203) (lf 16040960203))) (node (node (lf 1695889) (lf 123154362794008) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 7822338316140471222316) (lf 12819226795) (lf 12819226795)) (node (lf 972894631594852500) (lf 8191291192222633558024) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1859763) (lf 891813892429758502) (lf 1859763) (lf 1859763))) (node (node (lf 84022336846697872777953286) (lf 136348770959414) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228341815) (lf 7822338323837052616762) (lf 4228341815) (lf 4228341815)) (node (lf 6510321693) (lf 8560081960708442816524) (lf 6510321693) (lf 6510321693)) (node (lf 3260685) (lf 8560172060188781084734) (lf 3260685) (lf 3260685))) (node (node (lf 990878240020267148) (lf 774704900767711256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1892551) (lf 8412724223781565628506) (lf 1892551) (lf 1892551)) (node (lf 1859683) (lf 7305766418486741418004) (lf 1859683) (lf 1859683)) (lf 3473723))) (node (node (node (lf 1630343) (lf 3441009) (lf 1630343) (lf 1630343)) (node (lf 32438747504683) (lf 8412553052910864777244) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731143) (lf 828750301493461000) (lf 7449731143) (lf 7449731143)) (node (lf 7584194605) (lf 8560289133987883630618) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731785) (lf 954848888546885643) (lf 2214731785) (lf 2214731785)) (node (lf 925745) (lf 981879284283686956) (lf 925745) (lf 925745)) (node (lf 999917878626533526) (lf 7453151215494289850380) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 13872496543863466164312) (lf 8560081977201117233194) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269787) (lf 1008918473160097799) (lf 1269787) (lf 1269787)) (node (lf 175926021586976) (lf 981886980865081402) (lf 175926021586976) (lf 175926021586976)) (node (lf 6510338139) (lf 8560199054298754662412) (lf 6510338139) (lf 6510338139)) (node (lf 3227927) (lf 8781695132953935151192) (lf 3227927) (lf 3227927))) (node (node (lf 14966595743) (lf 94565516541976) (lf 14966595743) (lf 14966595743)) (node (lf 14564237449) (lf 1035953266137808996) (lf 14564237449) (lf 14564237449)) (node (lf 13134604257418583777348) (lf 7969714098252183502870) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 123156108132508) (lf 1035940071326973976) (lf 123156108132508) (lf 123156108132508)) (node (lf 14698520779) (lf 936853183950094398) (lf 14698520779) (lf 14698520779)) (node (lf 135805324288167) (lf 7969849206241004863510) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 95118293082253) (lf 3441021) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532865973856059404) (lf 981870488190664732) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 123709085573325) (lf 7010555456314998652936) (lf 123709085573325) (lf 123709085573325)) (node (lf 131407076245678) (lf 1044936279357980704) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812127763) (lf 1026915279751708683) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 954875276826345526) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 6125039685380314759180) (lf 15101272277) (lf 15101272277)) (node (lf 2105581) (lf 8191291214212866113584) (lf 2105581) (lf 2105581))) (node (node (lf 18143888236565) (lf 1026940568519524363) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953940561512599404548) (lf 8486484170782192386124) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 53332555800609) (lf 7010456383720266088468) (lf 53332555800609) (lf 53332555800609)) (lf 3326241))) (node (node (node (lf 1597587) (lf 3244383) (lf 1597587) (lf 1597587)) (node (lf 1417379) (lf 125351842578456) (lf 1417379) (lf 1417379)) (node (lf 100344827939109294114947140) (lf 6493920521460625080328) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584161895) (lf 7305658335394219212826) (lf 7584161895) (lf 7584161895))) (node (node (lf 90119) (lf 85763786211339) (lf 90119) (lf 90119)) (node (lf 7449485359) (lf 1008900880973873196) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 7453340364479616499720) (lf 14698569923) (lf 14698569923)) (node (lf 958515) (lf 7010528451209908797478) (lf 958515) (lf 958515))) (node (node (lf 83418980732527781374738436) (lf 119856096297014) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 104466155454634) (lf 119854284357686) (lf 104466155454634) (lf 104466155454634)) (node (lf 999920078253867210) (lf 828755799320117260) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3482023) (lf 972885284000301124) (lf 3482023) (lf 3482023))) (node (node (lf 88521223397517) (lf 125351842578439) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111747289221) (lf 981901274516242516) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890961617) (lf 8560036929110215540756) (lf 123709890961617) (lf 123709890961617)) (lf 3440941))) (node (node (node (lf 13221601413) (lf 3539301) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583015338118) (lf 918820090991263772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132620) (lf 7305586267904576503816) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040878283) (lf 936849887898239002) (lf 16040878283) (lf 16040878283))) (node (node (lf 1302663) (lf 125353654517784) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 8486421102795223040044) (lf 16040583343) (lf 16040583343)) (node (lf 14564352151) (lf 8560262102494514708488) (lf 14564352151) (lf 14564352151)) (node (lf 958565) (lf 999900283486847014) (lf 958565) (lf 958565))) (node (node (lf 10671546515) (lf 981886979388424203) (lf 10671546515) (lf 10671546515)) (node (lf 4228341815) (lf 8486421110491804434490) (lf 4228341815) (lf 4228341815)) (node (lf 15101305051) (lf 936849886958714892) (lf 15101305051) (lf 15101305051)) (node (lf 3211535) (lf 8191291221909447508030) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 1026906483658555416) (lf 2214846487) (lf 2214846487)) (node (lf 15637995717) (lf 8486529214475047567450) (lf 15637995717) (lf 15637995717)) (node (lf 15369789635) (lf 8560145015501272629268) (lf 15369789635) (lf 15369789635)) (lf 3375425))) (node (node (node (lf 79174032212100) (lf 3539313) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994520702000933650442) (lf 7822338307344378200092) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966989007) (lf 7969714090555602108424) (lf 14966989007) (lf 14966989007)) (node (lf 1941733) (lf 7010510433512864399392) (lf 1941733) (lf 1941733))) (node (node (lf 5436088337) (lf 85769423388683) (lf 5436088337) (lf 5436088337)) (node (lf 97318457409680) (lf 1008900882047959084) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568218308758) (lf 8559955859918876213260) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 141303956300009) (lf 855785096081817648) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 85232590957989897410068490) (lf 1035940071326973963) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 1008908578629353530) (lf 5033730115) (lf 5033730115)) (node (lf 12913153249393756454942) (lf 8781587004781436207116) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162395)) (node (node (lf 12819095703) (lf 116553870131224) (lf 12819095703) (lf 12819095703)) (node (lf 15638077577) (lf 792708309060026376) (lf 15638077577) (lf 15638077577)) (node (lf 1062977070778040516) (lf 7010510428015306260502) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3293511)))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 1035944469373550616) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 6272523563778688778248) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805189808295) (lf 7969930271034297679894) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112710479093893) (lf 3359103) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611234445) (lf 1008892085954936860) (lf 11611234445) (lf 11611234445)) (node (lf 123709085556881) (lf 7674638242969750470664) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913457) (lf 8191210140623480274976) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094675) (lf 94567329038380) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503480342) (lf 1035940071326974006) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1794139) (lf 7453205258689818394636) (lf 1794139) (lf 1794139)) (node (lf 7449862207) (lf 8560289146082511536176) (lf 7449862207) (lf 7449862207))) (node (node (lf 33537051025421) (lf 1117012563684425818) (lf 33537051025421) (lf 33537051025421)) (node (lf 14295802051) (lf 8486511192379956658252) (lf 14295802051) (lf 14295802051)) (node (lf 12986944728738600517664) (lf 6493974571253223391252) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3408169))) (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 1876141) (lf 136347495825432) (lf 1876141) (lf 1876141)) (node (lf 114912724082829) (lf 7453151213295266594824) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121032805) (lf 6494019610548032061466) (lf 8121032805) (lf 8121032805))) (node (node (lf 385055) (lf 102263641554968) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 1116987273641377836) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400632900) (lf 8560145008904202862600) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811091) (lf 828759099599880230) (lf 811091) (lf 811091))) (node (node (lf 117108525670547) (lf 126452897726518) (lf 117108525670547) (lf 117108525670547)) (node (lf 855786745484361882) (lf 123152819290166) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999919527894007962) (lf 7969759128750899150860) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178761) (lf 936859785516154954) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230797) (lf 1117018061242564708) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736546106338197510) (lf 1008922872280514644) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123709622460577) (lf 7231916391796985692180) (lf 123709622460577) (lf 123709622460577)) (lf 3359031))) (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (node (lf 7046832167) (lf 1026906483658768412) (lf 7046832167) (lf 7046832167)) (node (lf 5436465227) (lf 8781325793804024987656) (lf 5436465227) (lf 5436465227)) (node (lf 130857723248842) (lf 7453367395972985421850) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1695903) (lf 7516389387) (lf 1695903) (lf 1695903)) (node (lf 3288719405) (lf 8265096202707324796972) (lf 3288719405) (lf 3288719405)) (node (lf 16577667223) (lf 5903624713299868942348) (lf 16577667223) (lf 16577667223)) (node (lf 8121147447) (lf 7969849215037097885734) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945346069) (lf 1026922978950807610) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819316894) (lf 8265096210403906191418) (lf 12819316894) (lf 12819316894)) (node (lf 15101305045) (lf 8191210129628363997196) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 7674737355146901635140) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 94561624227864) (lf 4228112411) (lf 4228112411)) (node (lf 14027382921) (lf 9150621008329054142554) (lf 14027382921) (lf 14027382921)) (node (lf 15504007331) (lf 8560262109091584475156) (lf 15504007331) (lf 15504007331)) (lf 3506497))) (node (node (node (lf 352267) (lf 3375481) (lf 352267) (lf 352267)) (node (lf 11611234467) (lf 8486421093999130017820) (lf 11611234467) (lf 11611234467)) (node (lf 16040714443) (lf 7231871349203642138632) (lf 16040714443) (lf 16040714443)) (node (lf 15906676909) (lf 7969759139746015428640) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456909) (lf 837764092583575559) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 9150611975841031946284) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865689) (lf 6125012663782550487052) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303956185273) (lf 1071957878195994672) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 102814874558611) (lf 1117004867103031372) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624713411) (lf 9150611983537613340730) (lf 13624713411) (lf 13624713411)) (node (lf 15101321375) (lf 5903633724897170210836) (lf 15101321375) (lf 15101321375)) (lf 3293467)) (node (node (lf 2214846493) (lf 126450682740760) (lf 2214846493) (lf 2214846493)) (node (lf 1044949476048404616) (lf 765696606900404250) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 57731273252903) (lf 8560036930209727168534) (lf 57731273252903) (lf 57731273252903)) (lf 3244363))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 155653) (lf 155653)) (node (lf 6509830169) (lf 1026922976333217816) (lf 6509830169) (lf 6509830169)) (node (lf 99739700883462732043010058) (lf 792724801734443046) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407277777123) (lf 7969786155846221561878) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1663115) (lf 3506553) (lf 1663115) (lf 1663115)) (node (lf 6862972516324592599178) (lf 8412670146501176623132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192781) (lf 8560036922513145774088) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211023) (lf 7969786161343779700768) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879587985) (lf 954857684640038923) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 954865381221548086) (lf 12550824099) (lf 12550824099)) (node (lf 12691900407449987481624) (lf 7305604284502109274124) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 1153058410315055288) (lf 7305793455477668479024) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 120409073868947) (lf 1026937272601968724) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235342531) (lf 8265096220299510841420) (lf 15235342531) (lf 15235342531)) (node (lf 53332690051161) (lf 7453160227091591118868) (lf 53332690051161) (lf 53332690051161)) (lf 3473693))) (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 119854284357656) (lf 1466531) (lf 1466531)) (node (lf 42336231399437) (lf 7674476113383164837896) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 7010483408616565243930) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046280383705464964) (lf 3506559) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 1035913683719208988) (lf 130304007577741) (lf 130304007577741)) (node (lf 1745107) (lf 855785093397463048) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992464) (lf 7969930276531855818784) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161207443) (lf 102263909990454) (lf 14161207443) (lf 14161207443)) (node (lf 11584834534455804051482) (lf 1026937269984591926) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12765561280206010400794) (lf 828753600296828940) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17249018081) (lf 936853188446388286) (lf 17249018081) (lf 17249018081))) (node (node (lf 85835946946058649289785356) (lf 123154362925152) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 14295867589) (lf 9150611993433217990732) (lf 14295867589) (lf 14295867589)) (node (lf 123710025212065) (lf 7969714097152671875092) (lf 123710025212065) (lf 123710025212065)) (lf 3195179))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 3691307043) (lf 8043555121041219354652) (lf 3691307043) (lf 3691307043)) (node (lf 114912724033677) (lf 5903633718300100444168) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712016101) (lf 7969759136447480545306) (lf 16712016101) (lf 16712016101))) (node (node (lf 1187975) (lf 116557292929048) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 8486340038001930223660) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 7969885227341442498568) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023635) (lf 8781442903887011250214) (lf 2023635) (lf 2023635))) (node (node (lf 14295408773) (lf 9329049654) (lf 14295408773) (lf 14295408773)) (node (lf 499741) (lf 126451354222646) (lf 499741) (lf 499741)) (node (lf 6241869853) (lf 7674638245168773726220) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 1071975470918910040) (lf 3178765) (lf 3178765))) (node (node (lf 720662262378037388) (lf 1117019160754192486) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630403) (lf 1035944470044786772) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005191840) (lf 855785094202769428) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3359035))) (node (node (node (lf 1122439) (lf 3342703) (lf 1122439) (lf 1122439)) (node (lf 1333122667527847944) (lf 7822257242551085383708) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 6375989323) (lf 7674539163777948139528) (lf 6375989323) (lf 6375989323)) (node (lf 1941613) (lf 8191291202118238208026) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 85765531074571) (lf 2214731789) (lf 2214731789)) (node (lf 7583703085) (lf 8265123224305089069100) (lf 7583703085) (lf 7583703085)) (node (lf 14966907031) (lf 7010429357724455305228) (lf 14966907031) (lf 14966907031)) (node (lf 2040055) (lf 8191291208715307974694) (lf 2040055) (lf 2040055))) (node (node (lf 48930482233365) (lf 954875276826345483) (lf 48930482233365) (lf 48930482233365)) (node (lf 175926021685296) (lf 8265123232001670463546) (lf 175926021685296) (lf 175926021685296)) (node (lf 14832738461) (lf 8191246158425383026700) (lf 14832738461) (lf 14832738461)) (node (lf 3326229) (lf 8781623070961850581072) (lf 3326229) (lf 3326229))) (node (node (lf 10805829787) (lf 1008900880973791256) (lf 10805829787) (lf 10805829787)) (node (lf 15638077637) (lf 1035951067114553440) (lf 15638077637) (lf 15638077637)) (node (lf 13134604257418583777378) (lf 7010483406417541988374) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3227973)))) (node (node (node (node (lf 286731) (lf 3260753) (lf 286731) (lf 286731)) (node (lf 123705863938193) (lf 954875276826345496) (lf 123705863938193) (lf 123705863938193)) (node (lf 13893214411) (lf 1044931878425788464) (lf 13893214411) (lf 13893214411)) (node (lf 131407277777095) (lf 891813891356016662) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068316686594672508940) (lf 8265123215508996046876) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12396716473473078771728) (lf 7674611221371986198536) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 13503521126143398363182) (lf 891813892027105312) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1204243) (lf 1008900883591462956) (lf 1204243) (lf 1204243)) (node (lf 1466517) (lf 1035930175722176566) (lf 1466517) (lf 1466517)) (node (lf 1843417) (lf 8191048000041778364428) (lf 1843417) (lf 1843417)) (node (lf 892989) (lf 8560181059691454447664) (lf 892989) (lf 892989))) (node (node (lf 8043618171440365453450) (lf 1117009265149542484) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 9150539935839179931724) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 6125012668180596998164) (lf 53332690018337) (lf 53332690018337)) (lf 3211553))) (node (node (node (lf 1335435) (lf 3539291) (lf 1335435) (lf 1335435)) (node (lf 15235080355) (lf 123152819290136) (lf 15235080355) (lf 15235080355)) (node (lf 59928820162573) (lf 5903624711100845686792) (lf 59928820162573) (lf 59928820162573)) (node (lf 66527500755045) (lf 6272640667264605274138) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253969) (lf 123154362793995) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 918828887084285996) (lf 3288719403) (lf 3288719403)) (node (lf 1794259) (lf 1044936277747367944) (lf 1794259) (lf 1794259)) (node (lf 13577312604388730732592) (lf 8781623044573571514400) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1220629) (lf 116553870131211) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 1008926169741606966) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 7969741114352389636108) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326211) (lf 1071961177267748926) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663780156267462668) (lf 1117015862219309152) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14295801989) (lf 8265123246295321624660) (lf 14295801989) (lf 14295801989)) (node (lf 141302345490641) (lf 7010510426915794632724) (lf 141302345490641) (lf 141302345490641)) (lf 3326251))) (node (node (node (lf 13221568645) (lf 3424613) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 774704905331245084) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132676) (lf 828744803935240200) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906660555) (lf 7674638252865355120666) (lf 15906660555) (lf 15906660555))) (node (node (lf 1302667) (lf 123151744958475) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 8043699245025388494892) (lf 16040452267) (lf 16040452267)) (node (lf 990909030104334484) (lf 8560226073697495678984) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1728691) (lf 909828290939273254) (lf 1728691) (lf 1728691))) (node (node (lf 10256524826167014998022) (lf 918836583665713163) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 516155) (lf 8043699252721969889338) (lf 516155) (lf 516155)) (node (lf 6241820749) (lf 855785093665898508) (lf 6241820749) (lf 6241820749)) (node (lf 3293453) (lf 7969885257028256448574) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489035404) (lf 85765531074584) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15503777987) (lf 8486511200076538052698) (lf 15503777987) (lf 15503777987)) (node (lf 6913040483) (lf 7453340371076686266388) (lf 6913040483) (lf 6913040483)) (lf 3506491))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 8486340029205837201436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 7010483398720960593928) (lf 7449862223) (lf 7449862223)) (node (lf 7315693645) (lf 8781650062872800903194) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473609) (lf 981870486713761803) (lf 3288473609) (lf 3288473609)) (node (lf 97318457409680) (lf 9150566939844758159404) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568621060246) (lf 7674512144379207122956) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1693419988264583272) (lf 7453340383171314171946) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 50031738724379) (lf 1008918473160097803) (lf 50031738724379) (lf 50031738724379)) (node (lf 175925887369248) (lf 9150566947541339553850) (lf 175925887369248) (lf 175925887369248)) (node (lf 6510338127) (lf 8781559983183671934988) (lf 6510338127) (lf 6510338127)) (node (lf 3277079) (lf 8781695136252470034526) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 1116987273641295896) (lf 10671579287) (lf 10671579287)) (node (lf 15637979273) (lf 9150621013826612281444) (lf 15637979273) (lf 15637979273)) (node (lf 15369789637) (lf 8191075027137100775446) (lf 15369789637) (lf 15369789637)) (lf 3211591)))) (node (node (node (node (lf 548899) (lf 3424597) (lf 548899) (lf 548899)) (node (lf 1008894837821505680) (lf 112157702848536) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13893198019) (lf 5460866824533992112136) (lf 13893198019) (lf 13893198019)) (node (lf 128108608413863) (lf 8191210135125922136086) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112710479126669) (lf 3473789) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068532865974057410572) (lf 9150566931048665137180) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 15101206735) (lf 7231916385199915925512) (lf 15101206735) (lf 15101206735)) (node (lf 62129856946281) (lf 7453340377673756033056) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422740499) (lf 1026915282369413164) (lf 3422740499) (lf 3422740499)) (node (lf 11437260579116744491030) (lf 981896874993221686) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136904298930389) (lf 6493974566855176880140) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105565) (lf 8191327243009885143088) (lf 2105565) (lf 2105565))) (node (node (lf 18143888236557) (lf 1035947767908483083) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953940565910645915652) (lf 981896876469731404) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 53332555735073) (lf 7453178241490100633620) (lf 53332555735073) (lf 53332555735073)) (lf 3227943))) (node (node (node (lf 1597603) (lf 3277151) (lf 1597603) (lf 1597603)) (node (lf 15369347235) (lf 1117018059967332376) (lf 15369347235) (lf 15369347235)) (node (lf 100344827939109294114947084) (lf 828743704423596040) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121032807) (lf 7453232287984164061210) (lf 8121032807) (lf 8121032807))) (node (node (lf 253963) (lf 94560952975371) (lf 253963) (lf 253963)) (node (lf 3154468903) (lf 1026915279751790636) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 7674701293364533772296) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 7453250308979743342630) (lf 974947) (lf 974947))) (node (node (lf 10182981044251920580612) (lf 123154362794038) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 104466155454618) (lf 1117012562409111606) (lf 104466155454618) (lf 104466155454618)) (node (lf 999920078253867162) (lf 7010528436916257636364) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3514795) (lf 1071964475802632260) (lf 3514795) (lf 3514795))) (node (node (lf 121506840682651) (lf 125351842578443) (lf 121506840682651) (lf 121506840682651)) (node (lf 8412670172895966150788) (lf 9150566961834990714964) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709890961569) (lf 7453250299084138692628) (lf 123709890961569) (lf 123709890961569)) (lf 3457325))) (node (node (node (lf 1220741) (lf 3359079) (lf 1220741) (lf 1220741)) (node (lf 126455045701766) (lf 954848888547098652) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707854107422429315212) (lf 7674521149379438624776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040878251) (lf 7453340374375221149722) (lf 16040878251) (lf 16040878251))) (node (node (lf 1433735) (lf 126452897726488) (lf 1433735) (lf 1433735)) (node (lf 8781505959783715651750) (lf 918828889500385324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14967054535) (lf 8781623031379431981064) (lf 14967054535) (lf 14967054535)) (node (lf 958549) (lf 1044936279760633894) (lf 958549) (lf 958549))) (node (node (lf 86871553228934) (lf 981886982677020730) (lf 86871553228934) (lf 86871553228934)) (node (lf 4228309039) (lf 918836586081779770) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 7453340366678639755276) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 8560226103384309628990) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 1035913683047514136) (lf 4228128799) (lf 4228128799)) (node (lf 13356277897) (lf 1026940569324912730) (lf 13356277897) (lf 13356277897)) (node (lf 15369789603) (lf 7674755343157132083220) (lf 15369789603) (lf 15369789603)) (lf 3408193))) (node (node (node (lf 1138699) (lf 3391859) (lf 1138699) (lf 1138699)) (node (lf 102816082665643) (lf 8043699236229295472668) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040730831) (lf 8560009900915381501960) (lf 16040730831) (lf 16040730831)) (node (lf 1941709) (lf 7674593220167616217120) (lf 1941709) (lf 1941709))) (node (node (lf 5436219409) (lf 1116978477548142603) (lf 5436219409) (lf 5436219409)) (node (lf 11879694480) (lf 9150593961442522431532) (lf 11879694480) (lf 11879694480)) (node (lf 1777753) (lf 8781316788803793485836) (lf 1777753) (lf 1777753)) (node (lf 136905775456441) (lf 972878686393663536) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 87421711769747) (lf 112157702848519) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033746499) (lf 9150593969139103825978) (lf 5033746499) (lf 5033746499)) (node (lf 15101321435) (lf 8781623033578455236620) (lf 15101321435) (lf 15101321435)) (lf 3195163)) (node (node (lf 14966579351) (lf 119852807667736) (lf 14966579351) (lf 14966579351)) (node (lf 15638143113) (lf 792710508083281932) (lf 15638143113) (lf 15638143113)) (node (lf 1892455) (lf 7231871356900223533078) (lf 1892455) (lf 1892455)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3227993) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 116555749425176) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 6493884492663606050824) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394310) (lf 8560262110191096102934) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 15906218155) (lf 9150593952646429409308) (lf 15906218155) (lf 15906218155)) (node (lf 15101206673) (lf 7969786148149640167432) (lf 15101206673) (lf 15101206673)) (node (lf 62129856716849) (lf 8560145022098342395936) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013707411) (lf 1116987273641295883) (lf 12013707411) (lf 12013707411)) (node (lf 2031801) (lf 112157702848566) (lf 2031801) (lf 2031801)) (node (lf 52232909840411) (lf 7674566187574735667212) (lf 52232909840411) (lf 52232909840411)) (node (lf 210014640652382) (lf 8781695110963702595632) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143888187405) (lf 1026943869403299936) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369543875) (lf 1008918474234003532) (lf 15369543875) (lf 15369543875)) (node (lf 12986944728738600452128) (lf 828750302298767380) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3424553))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 15369347205) (lf 774704901438930972) (lf 15369347205) (lf 15369347205)) (node (lf 121509793849541) (lf 7674512142180183867400) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121098345) (lf 7010528444612839030810) (lf 8121098345) (lf 8121098345))) (node (node (lf 647199) (lf 102258473893899) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 7527109346167288709164) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632852) (lf 8781505937789120135176) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811059) (lf 7010555472807673069606) (lf 811059) (lf 811059))) (node (node (lf 14295408787) (lf 126450682740747) (lf 14295408787) (lf 14295408787)) (node (lf 499771) (lf 1117015860944044086) (lf 499771) (lf 499771)) (node (lf 1810525) (lf 8191120057635816423436) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 972891881070067792) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 126452897808486) (lf 88521223348365) (lf 88521223348365)) (node (lf 1468229558381068294) (lf 9150593983432754987092) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 141302345441441) (lf 7453277320681902964756) (lf 141302345441441) (lf 141302345441441)) (lf 3408183))) (node (node (node (lf 73735) (lf 3539303) (lf 73735) (lf 73735)) (node (lf 7046750217) (lf 1035913683047727132) (lf 7046750217) (lf 7046750217)) (node (lf 5436465223) (lf 6272586614173472079880) (lf 5436465223) (lf 5436465223)) (node (lf 130857723248810) (lf 7969876230037792391194) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1695919) (lf 136348502523928) (lf 1695919) (lf 1695919)) (node (lf 401455) (lf 8412670155297269645356) (lf 401455) (lf 401455)) (node (lf 14967005383) (lf 6124985642184786214924) (lf 14967005383) (lf 14967005383)) (node (lf 974951) (lf 8191210143922015158310) (lf 974951) (lf 974951))) (node (node (lf 18143619768329) (lf 1035930175722176523) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015844126878) (lf 8412670162993851039802) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101305037) (lf 8560145011103226118156) (lf 15101305037) (lf 15101305037)) (node (lf 3178773) (lf 7969885260326791331908) (lf 3178773) (lf 3178773))) (node (node (lf 6375596059) (lf 837764092583575576) (lf 6375596059) (lf 6375596059)) (node (lf 15638143175) (lf 1117012562409291866) (lf 15638143175) (lf 15638143175)) (node (lf 1859779) (lf 7010456384819777716246) (lf 1859779) (lf 1859779)) (lf 3522881))) (node (node (node (lf 614411) (lf 3408249) (lf 614411) (lf 614411)) (node (lf 12550774955) (lf 918820093407363100) (lf 12550774955) (lf 12550774955)) (node (lf 14966972615) (lf 7305658325498614562824) (lf 14966972615) (lf 14966972615)) (node (lf 15906480301) (lf 8191120068630932701216) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940557) (lf 837764092583575563) (lf 14026940557) (lf 14026940557)) (node (lf 3691405331) (lf 1035922479812231212) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769369) (lf 6272586616372495335436) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303956054201) (lf 7453340386469849055280) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 120407060603027) (lf 981901273039798283) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 1035930176393625658) (lf 14161584323) (lf 14161584323)) (node (lf 14967070927) (lf 6272568606372032331796) (lf 14967070927) (lf 14967070927)) (lf 3326235)) (node (node (lf 6509830175) (lf 7516635160) (lf 6509830175) (lf 6509830175)) (node (lf 1044953874094915720) (lf 909811794976522266) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 61029808136231) (lf 7969759134248457289750) (lf 61029808136231) (lf 61029808136231)) (lf 3342667))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 548869) (lf 548869)) (node (lf 6509830161) (lf 1035930175722176536) (lf 6509830161) (lf 6509830161)) (node (lf 12175202411205714526218) (lf 101166210785318) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 128108608643271) (lf 8560081966206000955414) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 8486457122796149047324) (lf 1417261) (lf 1417261)) (node (lf 62127843418129) (lf 8781397851398063046664) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584210991) (lf 8560081971703559094304) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027071633) (lf 981879282806915079) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 981886979388424246) (lf 12550824083) (lf 12550824083)) (node (lf 15101272277) (lf 7453178237092054122508) (lf 15101272277) (lf 15101272277)) (node (lf 1121531562716496056) (lf 8781532981377116962864) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6862900449933387776138) (lf 1035944469373550603) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161633475) (lf 8412670172889455689804) (lf 14161633475) (lf 14161633475)) (node (lf 53332690051153) (lf 7674521155976508391444) (lf 53332690051153) (lf 53332690051153)) (lf 3490077))) (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 1859747) (lf 1117012562409111576) (lf 1859747) (lf 1859747)) (node (lf 51132727140421) (lf 7969624018563054534664) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870067985174806694) (lf 7674566195271317061658) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046286980976582794) (lf 3539327) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15906218125) (lf 9150620974244193681436) (lf 15906218125) (lf 15906218125)) (node (lf 14698586323) (lf 891813890416492552) (lf 14698586323) (lf 14698586323)) (node (lf 13577312605488510992432) (lf 8560226086891635212320) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013756563) (lf 112155286749191) (lf 12013756563) (lf 12013756563)) (node (lf 11584834534455803985946) (lf 1035944469373550646) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 122610379350219) (lf 7010510422517748121612) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249009888) (lf 972881985465417790) (lf 17249009888) (lf 17249009888))) (node (node (lf 85837127537679366701088780) (lf 123152819290123) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15369609413) (lf 1035940071998275660) (lf 15369609413) (lf 15369609413)) (node (lf 123710025179345) (lf 8560009907512451268628) (lf 123710025179345) (lf 123710025179345)) (lf 3244331))) (node (node (node (lf 9463472261) (lf 3539297) (lf 9463472261) (lf 9463472261)) (node (lf 3691372583) (lf 8264916049926136627228) (lf 3691372583) (lf 3691372583)) (node (lf 121510062301325) (lf 6124994647185017716744) (lf 121510062301325) (lf 121510062301325)) (node (lf 136355080093924) (lf 8191120065332397817882) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1302673) (lf 116553869885451) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 837764096207568940) (lf 16040468655) (lf 16040468655)) (node (lf 990910679573217476) (lf 7674755336560062316552) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023603) (lf 855785095410728998) (lf 2023603) (lf 2023603))) (node (node (lf 954848892909928580) (lf 136348502523958) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094009373) (lf 1117019159478976566) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 7969786150348663422988) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 7674728344649111994430) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489084564) (lf 136347495825419) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15503777987) (lf 9150621005030519259220) (lf 15503777987) (lf 15503777987)) (node (lf 9445746397715736690848) (lf 972878684514615316) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3391803))) (node (node (node (lf 1237127) (lf 3375473) (lf 1237127) (lf 1237127)) (node (lf 162734700625928) (lf 8043618171436002656284) (lf 162734700625928) (lf 162734700625928)) (node (lf 7449731147) (lf 6125039683181291503624) (lf 7449731147) (lf 7449731147)) (node (lf 7584194661) (lf 8560226083593100328986) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473613) (lf 837755296490422283) (lf 3288473613) (lf 3288473613)) (node (lf 7583703085) (lf 8412697176895033917484) (lf 7583703085) (lf 7583703085)) (node (lf 16577716375) (lf 7231790286609372577804) (lf 16577716375) (lf 16577716375)) (node (lf 2023655) (lf 8560262118987189125158) (lf 2023655) (lf 2023655))) (node (node (lf 48929945329673) (lf 981896874993221643) (lf 48929945329673) (lf 48929945329673)) (node (lf 175926021685280) (lf 8412697184591615311930) (lf 175926021685280) (lf 175926021685280)) (node (lf 1826911) (lf 7969903243938975268876) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 8560289163674697580624) (lf 3162391) (lf 3162391))) (node (node (lf 10805829783) (lf 1026915279751708696) (lf 10805829783) (lf 10805829783)) (node (lf 14027366537) (lf 9150621011627589025888) (lf 14027366537) (lf 14027366537)) (node (lf 13134604255219359170628) (lf 7231844335302459260950) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3260741)))) (node (node (node (node (lf 548875) (lf 3293521) (lf 548875) (lf 548875)) (node (lf 88521290514576) (lf 1008918473160097816) (lf 88521290514576) (lf 88521290514576)) (node (lf 120410282221763) (lf 104465953628222) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407277777063) (lf 972878684648833046) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532865974057410602) (lf 8412697168098940895260) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 12396716473473078755344) (lf 7969759126551875895304) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16040911055) (lf 972878685319921696) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 1008900880973791243) (lf 1543675923) (lf 1543675923)) (node (lf 1515669) (lf 102262098051126) (lf 1515669) (lf 1515669)) (node (lf 16711950553) (lf 8559982881516640485388) (lf 16711950553) (lf 16711950553)) (node (lf 761917) (lf 8781541988576371720240) (lf 761917) (lf 761917))) (node (node (lf 8043618172539877081226) (lf 1008926169741606923) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042086981) (lf 8265123241897275113548) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 6272586620770541846548) (lf 53332689952801) (lf 53332689952801)) (lf 3244321))) (node (node (node (lf 1597579) (lf 3162463) (lf 1597579) (lf 1597579)) (node (lf 12013887651) (lf 1117015860944044056) (lf 12013887651) (lf 12013887651)) (node (lf 51132458639373) (lf 6124985639985762959368) (lf 51132458639373) (lf 51132458639373)) (node (lf 7047274597) (lf 828753601236353050) (lf 7047274597) (lf 7047274597))) (node (node (lf 385041) (lf 126452897726475) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 954857684640120876) (lf 3288719399) (lf 3288719399)) (node (lf 1728707) (lf 7231979435594699227144) (lf 1728707) (lf 1728707)) (node (lf 974965) (lf 8781695102167609573408) (lf 974965) (lf 974965))) (node (node (lf 46731190542357) (lf 119855827861558) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911211163) (lf 1026940568519524406) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 8191102043237306908684) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 909834889216999492) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736230924) (lf 1035953265466703883) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15369543813) (lf 8412697198885266473044) (lf 15369543813) (lf 15369543813)) (node (lf 123710025113761) (lf 7674593213570546450452) (lf 123710025113761) (lf 123710025113761)) (lf 3375405))) (node (node (node (lf 10000375941) (lf 3457381) (lf 10000375941) (lf 10000375941)) (node (lf 127005338427555) (lf 9150359765465805717532) (lf 127005338427555) (lf 127005338427555)) (node (lf 8117504253868195217548) (lf 7010438362724686807048) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906660523) (lf 8191147086930162090010) (lf 15906660523) (lf 15906660523))) (node (node (lf 1433739) (lf 125353386082328) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 8265060173910305767468) (lf 12819226791) (lf 12819226791)) (node (lf 990910679573102740) (lf 8781587002582412951560) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 135255098540210) (lf 936849888703545382) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10256632915856673923078) (lf 918836587893719098) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4228309039) (lf 8265060181606887161914) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 882806691430170636) (lf 6241820701) (lf 6241820701)) (node (lf 3326221) (lf 8560181067388035842110) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 837755296490422296) (lf 1302559) (lf 1302559)) (node (lf 14027382981) (lf 1008926170815397978) (lf 14027382981) (lf 14027382981)) (node (lf 15504023779) (lf 7674701299961603538964) (lf 15504023779) (lf 15504023779)) (lf 3522875))) (node (node (node (lf 1677860873) (lf 3482023) (lf 1677860873) (lf 1677860873)) (node (lf 10994466657705893576714) (lf 837755300114546716) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448523) (lf 7231844327605877866504) (lf 14027448523) (lf 14027448523)) (node (lf 7315693613) (lf 6494001599448057430048) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957257) (lf 1008892084880637963) (lf 5435957257) (lf 5435957257)) (node (lf 11879694508) (lf 8412724198492798189612) (lf 11879694508) (lf 11879694508)) (node (lf 1108004269683425430) (lf 7969660049559096819724) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1693419988264583256) (lf 8560145027595900534826) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85231410240267290920763402) (lf 1008918476045942860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 8412724206189379584058) (lf 1597507) (lf 1597507)) (node (lf 6510338079) (lf 7969930265536739541004) (lf 6510338079) (lf 6510338079)) (lf 3293463)) (node (node (lf 12819095707) (lf 102258474139672) (lf 12819095707) (lf 12819095707)) (node (lf 15638143185) (lf 1117018059967430756) (lf 15638143185) (lf 15638143185)) (node (lf 130307766132933) (lf 8560009908611962896406) (lf 130307766132933) (lf 130307766132933)) (lf 3227975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123156108132496) (lf 1117004865827602456) (lf 123156108132496) (lf 123156108132496)) (node (lf 14698537163) (lf 5534653800828964536328) (lf 14698537163) (lf 14698537163)) (node (lf 127008828350631) (lf 8560145016600784257046) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112711552868493) (lf 3506557) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686315) (lf 8412724189696705167388) (lf 11879686315) (lf 11879686315)) (node (lf 15101206733) (lf 7305703361494888349704) (lf 15101206733) (lf 15101206733)) (node (lf 62129856946225) (lf 7674701306558673305632) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5570224147) (lf 1035922479140667403) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503578662) (lf 1008918473160097846) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885013) (lf 828750301761896460) (lf 16711885013) (lf 16711885013)) (node (lf 1941725) (lf 8560262124484747264048) (lf 1941725) (lf 1941725))) (node (node (lf 33537319477275) (lf 119854284357643) (lf 33537319477275) (lf 33537319477275)) (node (lf 11953940565911115702276) (lf 9150566957436944203852) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 53332287299617) (lf 7674539170375017906196) (lf 53332287299617) (lf 53332287299617)) (lf 3260711))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1876131) (lf 126451354222616) (lf 1876131) (lf 1876131)) (node (lf 100344827939107644646129676) (lf 7010429355525432049672) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66528037642341) (lf 7674593216869081333786) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 385035) (lf 9060139032) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 1035922479140749356) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 7969849198544423469064) (lf 1744981) (lf 1744981)) (node (lf 974931) (lf 8191120071929467584550) (lf 974931) (lf 974931))) (node (node (lf 10182981046451145187332) (lf 123151745204235) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 104466155389082) (lf 1026943867054456886) (lf 104466155389082) (lf 104466155389082)) (node (lf 999920078253801626) (lf 7231889365801174908940) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3547567) (lf 972886383511928902) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 125353654616164) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 8412724220483030745172) (lf 1630279) (lf 1630279)) (node (lf 123709890896033) (lf 7969759133148945661972) (lf 123709890896033) (lf 123709890896033)) (lf 3506477))) (node (node (node (lf 13221666949) (lf 3408231) (lf 13221666949) (lf 13221666949)) (node (lf 126455515504774) (lf 981870486713974812) (lf 126455515504774) (lf 126455515504774)) (node (lf 8707854109071898083468) (lf 7969669054559328321544) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040681643) (lf 7674701303260138422298) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695879) (lf 126450682494987) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 9150503889449974857772) (lf 1450033) (lf 1450033)) (node (lf 14967054487) (lf 5534689831825006821388) (lf 14967054487) (lf 14967054487)) (node (lf 991351) (lf 1071957877524906022) (lf 991351) (lf 991351))) (node (node (lf 18143619768341) (lf 1008908580441292858) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015844126878) (lf 9150503897146556252218) (lf 105015844126878) (lf 105015844126878)) (node (lf 14832853197) (lf 7674701295563557027852) (lf 14832853197) (lf 14832853197)) (node (lf 3260687) (lf 8191327250706466537534) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 85769423388696) (lf 6375612447) (lf 6375612447)) (node (lf 14564335815) (lf 9150612001129799385178) (lf 14564335815) (lf 14564335815)) (node (lf 1892579) (lf 7969930269934786052116) (lf 1892579) (lf 1892579)) (lf 3440961))) (node (node (node (lf 106507) (lf 3473779) (lf 106507) (lf 106507)) (node (lf 11745468587) (lf 8265060165114212745244) (lf 11745468587) (lf 11745468587)) (node (lf 13893198023) (lf 828753600028393480) (lf 13893198023) (lf 13893198023)) (node (lf 1941677) (lf 7969741125347505913888) (lf 1941677) (lf 1941677))) (node (node (lf 9731940489) (lf 1116978478823964700) (lf 9731940489) (lf 9731940489)) (node (lf 11879678096) (lf 8486529189186280128556) (lf 11879678096) (lf 11879678096)) (node (lf 66526963769429) (lf 7453160222693544607756) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775325369) (lf 999900284157935664) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 102815008792731) (lf 112157702848523) (lf 102815008792731) (lf 102815008792731)) (node (lf 6644359235) (lf 8486529196882861523002) (lf 6644359235) (lf 6644359235)) (node (lf 123710025195727) (lf 8560289126291302236172) (lf 123710025195727) (lf 123710025195727)) (lf 3244315)) (node (node (lf 14966841503) (lf 123151745204248) (lf 14966841503) (lf 14966841503)) (node (lf 1044953874766020804) (lf 909808496441638932) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 61029942616135) (lf 7674593214670058078230) (lf 61029942616135) (lf 61029942616135)) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 1335429) (lf 1335429)) (node (lf 3422904355) (lf 1117009263874179096) (lf 3422904355) (lf 3422904355)) (node (lf 44535388921925) (lf 7010393326728413020168) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266394278) (lf 6125039693076896153626) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552966797) (lf 3408255) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125901) (lf 8486529180390187106332) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008921229322190992) (lf 8191147077034557440008) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 62129722695761) (lf 8781505950983259668512) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161191059) (lf 1116987274916986924) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 1117004865827602486) (lf 1531963) (lf 1531963)) (node (lf 12765570287955625001034) (lf 7969714092754625363980) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 210014640652350) (lf 882809992917844030) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 33537319477269) (lf 1026943867054456843) (lf 33537319477269) (lf 33537319477269)) (node (lf 117111747289283) (lf 9150593979034708475980) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944727638820388896) (lf 7010483405318030360596) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3457321))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 1876101) (lf 6862963500321660567580) (lf 1876101) (lf 1876101)) (node (lf 112713566560397) (lf 7969660047360073564168) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835916005) (lf 7231889373497756303386) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647215) (lf 102263909990424) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 7822257251347178405932) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726246480931749908) (lf 7305793433487435923464) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 679987) (lf 7969786164642314584102) (lf 679987) (lf 679987))) (node (node (lf 10537312389) (lf 7516635143) (lf 10537312389) (lf 10537312389)) (node (lf 4094124077) (lf 1035953265466703926) (lf 4094124077) (lf 4094124077)) (node (lf 6510321755) (lf 8781415867995595816972) (lf 6510321755) (lf 6510321755)) (node (lf 3227913) (lf 999913478834339920) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682645) (lf 126451354222603) (lf 121506840682645) (lf 121506840682645)) (node (lf 1468229558850871302) (lf 8486529211176512684116) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 141302345375905) (lf 7674638249566820237332) (lf 141302345375905) (lf 141302345375905)) (lf 3424567))) (node (node (node (lf 188423) (lf 3162479) (lf 188423) (lf 188423)) (node (lf 7046832137) (lf 85769423601692) (lf 7046832137) (lf 7046832137)) (node (lf 6376005711) (lf 7010456377123196321800) (lf 6376005711) (lf 6376005711)) (node (lf 130857723052202) (lf 7674755346455666966554) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 7600842271574581133446) (lf 136347495104523) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7583703087) (lf 8486457131592242069548) (lf 7583703087) (lf 7583703087)) (node (lf 14967005335) (lf 6272559594774731063308) (lf 14967005335) (lf 14967005335)) (node (lf 974903) (lf 8560145025396877279270) (lf 974903) (lf 974903))) (node (node (lf 48930482233367) (lf 102262098051083) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819218590) (lf 8486457139288823463994) (lf 12819218590) (lf 12819218590)) (node (lf 15101304989) (lf 7453367388276404027404) (lf 15101304989) (lf 15101304989)) (node (lf 3195157) (lf 7969903274725300846660) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 918828887084204056) (lf 4228112407) (lf 4228112407)) (node (lf 14564253833) (lf 8486529217773582450784) (lf 14564253833) (lf 14564253833)) (node (lf 1859747) (lf 8191048005539336503318) (lf 1859747) (lf 1859747)) (lf 3547567))) (node (node (node (lf 1155211) (lf 3424633) (lf 1155211) (lf 1155211)) (node (lf 11745452195) (lf 9150503880653881835548) (lf 11745452195) (lf 11745452195)) (node (lf 16040714439) (lf 7674593206973476683784) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 7010555469509138186272) (lf 1957999) (lf 1957999))) (node (node (lf 10805715081) (lf 918828891043889196) (lf 10805715081) (lf 10805715081)) (node (lf 1532083) (lf 9150620983040286703660) (lf 1532083) (lf 1532083)) (node (lf 1549291054346960920) (lf 6493947545257412608012) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 136904835801273) (lf 7674701315354766327856) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120409073885339) (lf 1008922873824018516) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235326147) (lf 9150620990736868098106) (lf 15235326147) (lf 15235326147)) (node (lf 14967070879) (lf 6493929535256949604372) (lf 14967070879) (lf 14967070879)) (lf 3375389)) (node (node (lf 2214830105) (lf 918836583665713176) (lf 2214830105) (lf 2214830105)) (node (lf 1044953874766020744) (lf 936833392740794394) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 108203214782563847118798918) (lf 7010555464011580047382) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375437))))))
set_option maxRecDepth 524288 in
private def p40558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ee0aa801d206943e616382f4a1ef04c43b1c8610ec543d634e848aa1e701ec39450f18fd61cea86dc05d00fa1cbc86d50ef8eea1fb2876c375081143ae368835aa1d304243aa47f98fda1fbe44587f88eab020c16080de8ea303043a88755111221e439d87ef00e2001c1dc50e780d20b0c06f50e183b601e487050e586262492871c0cb01ba0bc2870c11306261ca286fc0cb05e9437601d808ea1b7116c02e9068877701741dd50d9900e122a86bd07101151d6e3ad80c0a1ab1074244414d80ba05740a650d3818e434606c82f09f57163c7d550cf8e7e202a866c72f077d432e3a880c0a193050c2664875912221d436050c780ba00fc038503b81b2034c81d50c58b1e1232861c0c701b20bd2860c76b0eed1eae41b87aa8fcb21e43f247f58fa21fd2838d07101811d4e3a980c0a0a30c84060905102dd3eae060848d1f561d4285fc75f026142f6850836ca1770174071808b00e242e639f874884db0c84136509b80d2426a85bc1ef216b0b141ae50b3a12e09843cf8882a14b041485250978da2425a858c34305c60db2857c33d069a0d92856c89f0f8f22443e350ab8ed61e3a3d4c8610f5142a603280492069424e0329092a14f20443e8874e8e9b1eac41b874ca14b0b0c17a50a381f60a84176507780fe03ec1509076a14321fc3eb42518586094284fc6ed0e2221f4448888e8f3f21bc3cf504181824104038509d818e034c83346ef8da2128c27d85410ddd426e161903aa1333f9c2cd50978dae1bb284ac89f104b2244412502d85d60d923e2d08b0f8a2274816487f910221fa3acc7590181204e4488812a127040483350918a0e1322810c36520421f12847c1ef06c142363168f96a1170bec1a98324a0bf03e482f508980620074120475f8ebe222c39e508788ea037a842c4810b0140fe06380cd207d420e03381f302a9413e13787a58182413c3d247a391121e8a840c5a709dd1e5643c8794a0ff1e3c39fc8790e7d41f602f814c80e703dc039472980be1ca283dc89d0f891d1e44587469137226c3904f9b8da2401c44dc7111f36226a83ccf85109141de02880a0a0eb222c3d2507383a20654060808d20e31d4444487448e5f1fd4060872f0eb541be3aa80c0a0db0dc406083bb0eaa41ae43c87eea0d30dd41e05067809201ca832c08520c711bc06f5061a0c203023b5c8790ed541863ab861102951ca606087550e521dac0a8505f80fe06f481f476791121d9a825c05f209541760609041a0821cea82dc2cf20b301a4128505790c21de282ac7eb0f151dd644587748fd722243f5505381821d5439487ef077141463ba904f91161d4a826c78b0411062e040818aa097044c824c0c10eaa1ca43b5814c8f2f04640aa476d8eda21843cb50478ece222439d50458f1a1e66445875e8e571cac3cc504381f60bc20c7c0810242063a820c8890ea140fe02780a0a07b01a4167903b8442094281cc8a310db1a9c399c73310d940de36b871f1f0e1baa81ac0ff00e540ce1d584c69f1702040c7435b8dae3e2a1acc35b01b20d623e1c3a50e6f1584263422d8e6e1f0a115c22b045a1b3a818c5170e6b190c38046ef897a205c3778735110940be2a582010b3540b63e98366a057025422b502982da06a239cc87b0e72226c803c6d70e413fe67fc87c48e6321fc39887d706c91676388859d200e223a813c7db06cd409610289e6a0473f1401b50218e721f4a80fc7d3203b1ce444d9014a0370bac57c5019844601441205017894a142c80850158dbe1c82809c4a50ac640460a184c8a01f1f4c3ddc89d0f7540360fb835ea0171664804c813200f224441e50058da21bba801c5570e31205644088149047208c44e877ea003049c3674fff80aa09027fec82b108a1f327fdc89d10453fe644e887a9fef1cc43df83189feb159404a820d03913fce16582849fe3145439287009fdf19d42ab841308993fb638e86a51fd7226c44e88669fd316647f3c87f110220fa7f2c5f30e2e131a7f1c6df06a20c5a7f0c22504460ce27efc4e509ba04aa7eec065020201ca7edc55d042513c61c084f09fb33f64315863717513f665d5862d174d3f5e39287089fab031c06585809fa7032c06d82109fa3001c002800108ba0ee40a68fcf8fe21846430876c8c0f181c30886ce9f9b07ac2c04fcb81a2035c01b4fc98da617ac7e3c711109a22044494fc5844a089c3674fc38dca1c027e0c0ff1f7f079c1074fbd8902037a7ddc55d08a53ee636186c909d93ede37187069f6b03fc7d9c06500e520be444882e9f6304640a342198aba115a109c219018e084a7d7c67d0e313eb608282f49f5722244034fa9858e1a4a278c08508ee106a275c4f10d8a13aa2d6c5bf0b6e1c622d1c5ad0b461c627d3c08506f610e4237841a9f4b1c441b2888f11221f527d1c23f046e00da7d0c5650e313e7e28f8f9d8e22208c7cdc89d11193e6611482849f2f1b4437685e51f2b21f4425c89110953e4e1478f918e221ed443788949f1f19f42ae8718892b125424e80de9f1b1b4436b86230c4e18a433f8f8b8dda3e2638f8f8790f63e1644e889a9f0704a40c44f818da21b6c3774f7f867a0d145374f7d86862b827bdc34314993de625484ab006d3dde33582e70d593dd617d834b1ee70cf419144338cd215242194f7185ce19ac1474f6f84960982375c6d10dd5) (q (ReplayFast.packedGroup 6 0x14928fcc2cb065e423a72cc07f01f2037a70ac5570a711b06300885b0d81377e02980a29bbb37740ec8e149bbb377c6ee81e11cb1377e0ef81db03c6377a70ac1dd03b638528fbc7470fd947d607780e301da35128f6d1ed19260afc65151f380be223c7e781509103010402f80e523e222043b38744a3e3067404551ef8bae196a8f6c2b3056232f28f5c55f039947a601f83c123cf43c403851e59ada17f46b151e3808e028a2bec57d095a14ca8f0c1ed0242061a8efc67d08a947762968f828b8f1a642fb868c8b87171c38a85c2a2f7022c8bd8208a3b7049c17f8186a3b307b40aa51d783be0c4c0a551d58be20ed41f485550991474e25685530aea14ca8e8c11b03ca06c40c351cf84820c0418850e1856a087487051cd81d2010c214808ea2eb19cc8ba51cb830e062c0948532a393079c10b51c783d2085a8e2c10905e1449e2ef9126a387158c38c51c1858a0bca8dfc38507061b3a3d2c07b056e1e943ad80150fea0ee2828c07b056e41423d2c07b056e0c843d251bd8542417a8ddc2c5235d45062d682f505ee037404f849e854b0a948a051b1842e46c42d651b9808e41dc1509134a36f0b14176c10505d946d60828fbea36712e450651b18cee0bda8d7c10905e946b62308d6ca357117c42251a98b5e085a8d3c03b0852469603891a3a17202328d0c1f502a9467e33a8660a33b403c1b2519b803a3eca826c7672099466600d8fb2a32f17442f95195858e0bc2886c0672219464e06c820ea3230b147d6518f857241ba8c6c5610e3105be19082b70ee61e8c0b7801104e505be19081db02dd462e16282f4a3130b140fb90fea30f07dc7de51858d26460e2eb8660a303142425287c2a2ff165c244517d86e20ee28bdc7470f1945e62a68710a2ef12048a74fbd85a63ef28bac5d10cc145ce3b08748a2e3175c311516fa19e12228b6c77302e145ae3b5907ca2d300ec07190e0a2cf04440985165885202328b1c1031f65458614490e0a2bf165c104515d8ece41f28adc3090d9d456606480c706b9111e1538718838703f40e184470145455e83d888ca2ab3f1412050ab8b1a0824855907ca2a7211482650d9908a43628a8c4b90265453e1698692a18341f48608170a29b0bfc19c514b863e0d5a8a4c31f02dd436e07690daa28f012c7d951458bf6450e1b883c0a2831124052513f83e61e5a89ec7dd0e2144ee23f80dea27307a410751378cce217a89ac0a50aca071a899c2d306b944c64038488a25f19d438c51218116444e3a48761026144063b3814ca1db03f422280a4a1c3022c3a6826e86ff1c443ee836686fb0dfc1be86ce88970144153844b014943760ee8844a1b71a74230848aa1970b4c1af50c5896614e285dc0491f6541ce44988430b3141a60898150a0cf06f48904fdb8ed605427bdc0e520e5227623190da84db01ec136489981de122244bc45f2189225603e90ec91230aec870488f88ca41a2445c077217522262b28fda9103074c889487980d644020a6c1d302990eee22e83ba90df01dc86e407180ba01c22f3c6d30bcd17a636985e882df01e40b7408f80ee023a137c07b04dd05c603c817082e701e40b943bd80c60ef2045c0770115101e03e84068773018c1dc43c180c60f021dfc063077d0936030824c82a3017c0a8414f80be053a0a5c05f0295101603e8404811b01dc046409180ee0242219c4850865130636a84c0897f1b5425f44bd8daa12f2139c07b04e5102603e84088ddb1b4437646f18da21bc225dc6d5097509c603d827090cb0d147bd486386863dc22f5c6d30bd5178e36985e28bcb1b4c2f2486180ce419a42cc88110b11efe44087be8f3b22043ce484d9102213242fc891111d200644888008f6322443d8478191221e0240ec87910391d8643c8760908b222486547f79112217a3efc8890fed1f763ef87dc8f9f1f7c3e747b98fbe1ee23d0c7df0f411e263ef878890872114421482b908a20aa40bc845102d201642288048f0f21143c3485b90de216a401c86f1005213e437884e90ab227442a47d18fa2219241cc7d1107120863e8882090231f4440847e98fa21fa241bc83710c520d64308834903f218440f479190c21e423f1c88b0fc51c4644c87109127225c388488f911e1c42446c88d0e2121de44a87108e5b224c38846c190ee1b0200bc72d002d44a60e8912884a301a412850318dc640c280bc563202d3fce0418ff28837021420d40a980fe02a2052c07f01490956034825484a701a4129425780d2095a142c08305093e660418f9882ab019c0aa40a380fe028a050c07f0141029e03f80a69f0702047c14189810206220c3c081030d0636040818ca06b019c81a512d82d20822895c1e70f2f019c3cb512980f204440c9816ea24f177401b51258e4e1c623dac86f0f69448e22485aca24303e4107511f80ce079c0aa4fc38a223f0a87dc06703ce43ea81ac0472069447633e844c8b6b16d42de8718a23707ac2d58210a233160488bc4ad0a711ea633b82a88ef31ea43bc5115869a2c1a3fec7d10ff91dce4448772a227043c0ab814aa22300cc1da510f810207c487f510d83ce037a885c221048144261e584ee8f4b1e941394757869a2c3a060c757018101ce023806500e5441e0258fb4a20b012c7ee5103808e3f72880c10908e2037a87fc10908e6037a87ec35114a1) (ReplayFast.packedGroup 6 0x3584299520d9026212c2f186bb097540ce19489af137e199c40081a700fa01dc8198973207e261c848c54d071e10da819c1a72066261c81fc4a5212140ce412807900fa47ec4ca841300fa209403c91fb23a62652194c1a7243e21f443d87b10f8e20947c283291346485c339903f12e648349148995095a40ca914c07900fa47ec2928987094248d2906c673242e483438c5213894e1332906c70f00f201ec4df920d122e484c7af895ca42722bc03a807900ee01ec914827d11e245d42a29212a41b1c2c387807700f6487281fd21f10fa19cc41283291346485c3e381a7241a1c3c2a185510a9a26544788987094e40fc264895d02fe1c642de81c6a41b487c43f86d1248e489c3964329a43e21f44128801034e48f44c3832912e6491c2a3920c86530ca4913c3430476245a912c09f24490ca690f887d104a069c91e89870a8e1b4442f8329122e19ac4df432980fa487c43e882500f2069c91e898723f626542ab85470ce6221442188130f8e1e0403d925311e2027c927922712ba1afc19452538a8e494603c80771a5a06aa927c557013e05fc0e550338aae1b5c2e884130a6640cc32d523d80f201f4927923d247e26542aa83ab0999493e29e853f0a9226544b984a7246b0ec4266521f8dae487c91a89a3034e1b5c80284f7130e492e1d59239894a132a91ac1a72472492c91a924d8756133a925c6d7243d491e33489bea47718f484b52398ab648d64c39247246140ce33f8f9b8ace1c7273dc351063124f625284c8834f069c3878e7b132a3e6c4c3854f11e240cc49e84b5096648d443e9230a46b22bc03a87c7207e25740bf80551fc200da49ec1a71f36261c2a788f11cf6265429e870f246a21f443d87c71f0a40fc4ae817f127a14d42b39006a46b48c4819cf9b248e261a7cdce7b132a129c0d386d7028623c42a889731f36401427a87c29f3723c443e81a70e1e01dc09680790f0206940ff88d69cf7069c2a285412475069e096807900ee3e6c38681a7035a48d20d3c77f00f239ec4ca807d1ff614948fd89870942069c4d192170f0621fc36b9033137d3e6e91c8f9b24930d14478524789f6235a91cce7b132a04b4368807900fa01dc44688931ff61e1c8fd81ad247548d64788f9b9cf626540968143130e235c27d92389cf712b473d81a71346154c09686d71f360cf44ae834511e205fc0a1813f0a6a261c46b856709f648d2922c2ff248709f419c4f9b8da2224c3c385530da201e403b888d035a41ec478903f12ba24f40bf8f9b0ace14d291dc8f123fb050c4c34e7b895a069c4d18553025a39ec29989bf0cd247f273dc6d70ace39ec44f872124760d344ae523b8ace1b5c73d889f0e420d2438e867f05fe0cd42978333247609f448b523b8cca19bc4d792338ba2196a8fec41312e524f61a8893c9cf715dc2bc870d0aa601e403b87810f8e06b4478903f12ba05fc73d503f80f201ec7afc34d064d39ee457807505fe0cd419c82cb01be48847fa81c912e6024c3388916907f0d2419a41a7907e261c27b812d107a04b40d3883f130e13dc6b09239132a01f403b85990ace39ec43e87810f8e200440984bd0d7e3d7c386843512e63f962ab84130a653d7e03c807700f606b419488f112ba3bc62ac8d1e9cf720fc91989869cbb1e1c4494d61a47212b44ca483f907e050c4788d2d8402235a68fc17f0a6920fe0d386d711ae13f42cf8fe72009069e0d384fd11ad130e1d58fe4834f20fc4c386d709861bac43e88851086069c91d8d1e834f20fc4c38781025a01e403b858f034e347e0a188f0898720fc4c388af00ea01dc03d92451cba265477885670b1e130c2aa84a70a6a14cc02b84c506f6046c01b8d611a76347c11491d11a5a0cbc6ac893d22560c4c67c4d618236015c0db843f0146031c07c8187050639ea261c8af00ea01e403e807700f6130c2848d609de31b5c92190049cbb1b5c03c807d0ad647f42914d619de23d7c6b08e5d098e013c08d81b70a623de47c1818d04f240fa261c07900ee130c2aa85610ac6358472e804f0146046c0638188a48b18a441f8987090601f403b838d248a10041fb8049094a131c3e185550ac613c46b380f70145491641f8509130d490e43d8f850e3a1a644df5241932a48fe2b58522a47b01e403e84a1094e14944ca483f825a13dc91c883f132948ee81788d6a47301e403e91fb0946209c91bc815097920fe09684f70dae20fc241881309820e3491b8fef12e548d691a9004a46f12144df5235825a1b5c457807510fa21ec4098f85097a1c8425083490a720cd408e8305083200da919c4f724631b5c802522f85960d7241fc87d200920f641e883f102621fc25e86b7200948b6102859ea45712143348434a453174404f871304fa198467e8411047a08d40bd80368bab17542e98036a3ff152c8ff522789ee12f425d812d071a48960e6845703f2120c2cf51fb8a8247ea911d0a106cd4886106820b01bd487e27a9004a06740cc376521d85ce0a4290dc543225e25ca90cc6650e3140ce31b89af0a2640ca90bc07900fa14f42a9855b132a47ec4c3521584fa1972909c413132948462ab920f92e6483690089bea41720ac292520984fa0cca903c27d240b0bfc199520180fa01dc90052038cea25ca900c485086947fe03c8077068a080c0d551fd904e21fc80251fb8946))) (q (ReplayFast.packedGroup 6 0x8748b04c8f842e1c94372850f07b21c02613cc271902323c073804105124382932c25919b9498e076816100e1497e01e80ed02ce01c2928c06b09d50c6e08380f919d90c5618a86b90635493e01d8421011946b622d91ac8f5b1f443d6524d8c32094a924c2c506bd491e4218892a2a301148a8522981060b2c06f52278cea1972912c4b909fd485e25c921700e1487e1968358a437043c0898cd8a42f1d7c09944498892127a907c1271f15412602f90489fe7016401b4d2d88d617dc1e04d0b865e3fca4e1c34904d20cca17bc0fb01490bbe17b80c905dd26fe2b2809f039926be34086330d4d268e7c2871c932b092c7634987868a29924b9c1f90b35245e2e685e491e3180442ac8551091235e2cd8843114922be0b18cb68f87156c26344358dae1bba1d2c4ad0a690da608d8186834f069c4e183a50f860da4392898713450da61d28369086a26fa1b4c9170f0e01dc1b488f100f206ac0fc882b115e261c4d192170b9226fc24b866912e522be48b878700ee0da44788079035606b44578d2d134510d61d2882b100a1e1c48b836911e201e403e8077035607e446b89871346485c2e48483092e10d44b949878f0e483a46bc917074a1e1c03b836911e201e40d6807d1056201445789a311ae48fc9008995200625ca457c36911e2069c4e18515243e261a1d2c917115e261c36a83a50f86224a1d2c3a51a1626fc3338669135e25cc2e883a70be5342e0d389c30c8a342a907c91706d2494447848af834e270c28588af241e15849238972a41f4894685cd0b135d22be48b87c311261edc457491786d223c40d389c30a9e15442a58545130e25cc4d189950a2a480a457c7c300ee01ec36989af04760a4c48b47c386d249221d2c36911e219943398675135e25cc3698551112619dc1a3891686d31f0c9138665241e26bc36983a51346157c0d389c30e4a0da44ca921b24511f0e9138665074a268c2af88af06d2265403c807d00ee201441591fb130e12943e184c712e60e342a18436a483157c91a5227874a268c2af9240a41f0e944d181a71386257639284338c8a3f0a1d2c369132a069c4e1807900fa14fc91f88291006235c1d289af0c8a26fc2e885f3071a0e9c219897291af199433a920e874b342c1d289870daa01f403c8369132a14fc91f882910063fec457807700f622344df833d068648044ae891712e609f404f88d709f234ea1d2c07d00f20da44ca853f247e20a440188af0ac6050c1d25225834e270c33983ab0c8a390626386c90be5342e33389be874b01f403b84cf249a0e341d289af12e619b421b48af834e14444e14369834e270c28889bf06d226bc33386d3034e270c2ac88af0e321c944d1807900f64894685895d067a0d3438887cf064d342e0bf8d0a86d3069c4e18559115e1c6439289a3137e0da403b807b244e390448b866b05ce0a443d987b7102a20142e8924f244a191490085f3074e25ca927c1a713861c944d1812d09ea1be42f9838d098a498c4c34e41a44e069c4e18559115e1c6439289a306d204b4927925f12ba39042a392250a2e261a92fc1a713861c944d1807900f60d3419387c9102a1744372925f09ea1be428585f3130e0e34931c5470981497e0d389c30c8a1c1a927c1a71386156445787190e4a268c03c807b0dfa4894720895d069a0c9c3e387d506ce081446b52258a92151c4b989872407129c3e14e4182fe069c4e18559115e1c6439289a306d201e403b807b1c8209f467e4d0b834e270c2ac88af0e321c944d1836900f201dc0a1898711ae151c27c8e411a1547f60f490c585960d7a457d25f0cee22ba5fec4a7098d22be1b48559115e01d448b8bfd067e257409c813f02fe0bfc19c82230ca2431401b4bfd8da619941b4867512e647f43dc8bfd0e2147f648b866500ee01ec1494bfd8a9a47f21b4c1a713860da45fe89a30a8e261c285903297fb0da42ac81a713861c9491e8719130e15349014369937e156403c807b244a1c645fe81cb039a05fc0fc895d067a0d3419387c70faa0bac1b452258cca489492789a32402480a927d2250cca069c4e1807d00ee19cc33a89af12e610dc1c78987247b146481952258cca200c33989af0cee1b4c927891697fb15640d389c300f201ec39289a3244a245c04f89730cd248043ff907b17fa05fc4ae8f5f867a3d7a912c1a713861c944d1807700f619ac1a182e705221ebc3dc8ffb0e221b4c36a89af247a261a720c559036e2ff603c807d00f62ff420986750a7214dc72086c90cb60b345ffc4810d252ff64df858300f201f403b89730cd2121421a8805244a224c5ff8bfd08de498607e849ea44b489419e924512b9497e33989ae8e0b1b94382525d8cee1c6292dc87724b31ccc356525781fa029292ac6fb0e31494e40b8892a49f0d0c43b5241834e270c91ac7250e3148a633b8893244b0d0c48b521f825e235a908c56b0a7e166a819c555094e1322194c41323a5069e0d3887d212e0ca431d89ae9ac305fc8a641a7904a200419489af00f201f44df8667034e14f490b89a3242249020d3c9bf1002069c03e9033134635844c384a5099a0e3421983a512e5358619489af0c6e199c4128801034e1b5c368807900fa151c27b91fb10be48043758995068625cc4428413122e19d4421920d071a3fbc912848311e216642cf8567033e) (q (ReplayFast.packedGroup 6 0xe4427c8488a6fb01e403181dd0e5e45f29bdc37108ba47343a49379a0d60ee29bbc66d0bc54b0636c85cd25821bb29bac66d1f2d4dce12c8e02a6e315940e6536f8ac213329b6c1b301454dae83e87690f3204d225dc541094612ea9b4c71d1f0e40129b3c12d207d491e923859ea6cb14bc0c4536183a64d829b1c06700d613ac06b80d3206616029b0c0f120914d7e1b6859f26bb210c3ed535b83c241f29acc2e706860db29abc55708a54d4e0ce9352a6ab0a6c050535381ca02329a8c041033204ca9a7c425011945ce02080e522e54d362b084a509994d2e06b80d50d2516e603580690dce188a2d9c5b90b661c629a4c6e709e54d1e2e785f2a68b1ccc3ee86a70e1a0d929a1c2591d054d063f6933f8fde101a99eccdd04b2338299dc6810bfd4ce634083511b754cde36686c709e54cd612c8ef4a667327412d8cd2a4ff1ce484b4cc7998e109461249a38a8249fa375c6eb134621ea998c7f120d61844837800b20f94c4e36486c309dd3dee03c8f7a8c4b1b9c98946218c4a1b0c310532f8ac224f28b9c19d22e5456e2f6915aa65b1b5c38e532b8826196a994c52f0b014c9e33e809f08ad4c961ba8404a09707648255173811a45cc099459b8a8e166a991c03f00e20e4c3f1873ca64319bc2f54d9d80ce01946ce531f8a7e226a98ed1f701194c6e175836ca3d30dc48f453198dca4c4a98bc2eb12814c56625815b18654c4e0358067094a13ba988c7e307214c3e2888c3101ae034c03580670b021b9425684eea61b32a40af8c4c9b3b36749868c3500ce01940ab8c4ca61b019c6ce806518d536766ce815d02c636026cecd9d02b2378a985c24d0eda0542984cc5502ae30f2983c557225d4c1606980c5042d4c0e3719170a6030d4480a92ff86ca4bf63ee88a6a5f715640bf81c6a5f305740b18d8698cf319c12d8c68a5ef035406282f4a5eb097412f8e6ea5e7156438c4e8d9b8630cc12e8da89c1b01ac03380651c1a329c0ae8e8ca5e308ec17852ef8b9e188a976c7410fe20ee40038070a5d715640e652e98fca1fea973c61504ad39e674382591cf14b9606d80cb042d4b8e21f92e186f6106a96fc2b301ce41ba296c52d1f154b761159058a5b702847d080a4a5b314740b9506983b241a296bc05f03c21d6296ac4af07121b3a969c52f09e14b4615a824ca59f015c1da84c507fd4b360ef8150a5970764089819302ae4302964c20524461bc2963c1c923d64b1608d8f8aa58701a4129802d01bd4b0643e884b0bc5208e41181aaa57f07a491452bd8392071c02780a4a577104c22a52ad8b9e4ab295cc53f0ad6147a95bc67d013e0aa295ac39d075e00da888c01d22214ace337834305c60a52624c3511891460e042808323054ac6426886aa55f08ec4dd52ad8c8217ca382c5110e094aae04280810ab214da954c0cf254f00b482c52a58d9a0c42951d2470b354a862878704a5231574948529f892e172294ecf850e3d4a46042807f0cea4a4294dc56508a54a663498662a52f19fc38f529590be4a4e43e86f09b2336746c8819519c54a4624b8452922b0214041866d22ea2452947c07f01061ea2946c513098d4a2e2ad925ca51301fc04085630286072a943c55924d944263739108a07f156c81f5285810a020c8ba5199818646621adc6d106a60d6a941c63d0dd94a0627c927f894612f293ec0850102155493dc4a70a713fde042801b010600b47fb527982920c62302c6050d9d21b64368876a4ef21dc42785e2a4eb0c6493886eca30b034406780850106461432f527390ee1ccc3544ff7a2ea09026c9cff71b25499e36d92729fef499c6cf81991a3138967fb88a09b27364c712527386324014938c22d110d49be2b58520a4db02140409116a17300ec03890b910dd49ae01580cd02a949a60ce81931a1148de91b872ca4a7494c25d4d939b2606746815267832606546725263859208a4129525f8586095a928c053014947f611782310d9d479e2fe83bea367155c1d251ad80fa1194422516184be3b52808c161029d3e5607d8299014937f60f7832f030d36ee36e871e9b6f04146bec1e901bd347e0828cf983d6037a64cc2c1052e323e1118284991b199c48b4c898c6e17ac7ca86ec98930d0c1b34c3180ce4942613c4ad1a3d306e2af8507094a404260bc421083e339a00bc017063928361a182e71f491d7e353874d8e66220a00bc35905fe47f4372835903d2085c392820f0abe1c6418f850f067202040d881b302fe05ec88f835f01aa037415582cf058a0b4c00b84ef0d9212bc01c464da3ce0ee21c2ccef02c2335a01cc6630cea106a00bc6e5042e143c392911f041e157c38c87010dd2160c0c88c8f0b82137436784c9070a0f841e98fc5006e00e43268675002e47d45068c1b0e9a043c0ac81310ebe01c23a6cc1719f21d346fe4c1782ce305c92f4c1b984e306c66b874d1af9309e677874d1b6d306e0b09263182f140c4108742941b47d45068d7f1b7e36ec6e08161234e3382506ca0d00e21cf43a08799103e04c4281810f1c0928360ac81671c09005e00b8c4b183a326c6198c9d193232540ad84212365005e6188c27141a309461191ad1836305c60c8c2100fa107c1b9840700be043c10e87fd002d28363a68c891892323421484b902b628323a6c0e70512022c3a68270986330546188c2f01ce) (ReplayFast.packedGroup 6 0xd0c10294410e2152f643f883ea9771e643f654b985ce21b2438c84310e152dea4d94b580a6072aa59d3cd1625431619c90c5066952c62a68b9ca95f0b8c35354ad90d21a0435354ab85c64c02a54c2c10665529e441885b0c0152962e794a0a93f1b9ca4f54a387960ffaa50c3cb270d527e1e58622a89708141b64bada8962eb2a4ec2e706d93fa67f49004a937071c0e580f901492eb65d685490a7e2e0a5d6cb850a862eb2937c4a324dd526636f871ea92f0b94a3b53838dbe4e0aa4ac2e306c9524e239840b08995246a418332a057041c81553359da24cd4654548f8e2617ca864c563094a4322a46c1e9038d522e1609042a9130cd419b808329053d4e0408083066d3a6ea448f530b2e3a6aa44c58d0b163a5aa43c58f1e21521674c8f510b1e3d5aa41c305060e00daa40c217039151fe0e381cb01f2085aa3ec2eb13f951ee19986550d9d51e6099904504114bfe97f871ea8ef1d7c84b5475894a142c26354098cf25022a39d41506a24bfaa38c85f28df1f541b652a384024a8aa08c4a5282151b602780a0a8d705542795469840206a2a08c50b2821519ea3385430a7e2e7aa33cbd10a922e5aa32d46517a2151454e54658a7e152c54a54438686510aa10c6cb0665426684c9004a04f1b9c367501d8f0e409a2c9c59314fe152454e45938aa2152c5cf458586a240742c98585203f407c1b3501d86a23e04a10887b0b124072a31d4630a92152c53c54639732154454b54618aaa129c02c8055099920fe2b58827114248fc803816b107d517e1a88fa4a8bb0b8c7d2545b964214fc591545995b214fc56d5457a8ae14fc2a28a82a8af2eb42a58a808e631cc4376541ba83613a2a2ac66f10bd51462a79450a05715948154b918a8215345c85453906e1fcaa28c5410a8e2a32a27d0590c45513642687d6a4a7128c929520d871e4832a25c5410a9a151c5c741af811206baa24c6e50d9d511e2a68876a88b151c52c508d8b9a1b648465443840a491aa20c7dd2161494e36a9252a87f05ac0d4543d8dce0f2c274542f8db250ba054c051015150ee33f9414a79315649e44a73a87650f45398549150550f62a58551170950ee2a685470a9e29daa1cc051014550de5458551171950d6101837ea8670d441b3543186920d92a17c62d0dd94b0633692c0a85b0ccc0f78188a8573f1c2f25429a25613aaa13c20303fe28a2a12c6e70c4d508e06d835ea8430d449f3541f8596423aa0ec16b0391126624c80dea8371b2430e5419895e00da85ed0bd2009505e0fc89bea82b1b7c1a8871ea82705dc0e454118dca13a2428c4bf102e21427cecf9d23f5503e1c4837b0be55036318940327cb4f94450540b8d921b0c2745409874e4ab281bc6810c6240daa03c1ed02420622a02c63f0b9e4ffa9a3c63f268d500e36e86810e395006372851109d14ffe371861ca7fb00dc18393fb89621b3a0cfc19f26014fe62b5927ea7ef03d486c53f5825e1bba9f9c0d9042d3f9e7f386f08e731ce480253f1869a2dea9f7c4970a3217029f6cf8527c54fae321861ea7d30ea422b53e7a4463e029f2c87f212d4f5636f835127a94f8e3408dbaa7c3079406f53df90be4f7643e9096a7b7199c38853d985820bd29ebc24b21654f561259382842b079410a537da15a1c7a6eccda51bae163c6ec52c78abe4b1a964c4fd2591475602c91d4a2f703948bd50ab83ae42aa828c1db20a146e607d91b8826b011409a48f18c5623c299dc46926f94b0631692c0a5eb1b7499d52ed81de4bb273cd2f51cf14b7e03b92dea25b03ac89651f383c247ca2e3c46b0b8d2276077889c9f7b01fc7de5029868240a29a8c11126a14a062a09280a5b3077496c52bb8aae4aea224c0fd0891479e23591e6a2cb03a48b24db7858a36da8f8c04123e148fe29f923ea40319a490051a781d2469a136c2b704d9225e0798896911f018c447488b8076222a946c55b25194f2e2ac93caa78715549e1539780b24e5a9c6c45b27194ca60f89328a7a707c49b25363a07e4d8a9a9c04126a54c9e2b29326a7a30b1c7d64c8d8c5632329e7c2d124994f361a89014984f156461351d982424762152c0fd054921be071886ea46719cc919452d83e214b298cc50b26314a8639292a0922b19c448a51dd83e247720e1c04f03853e661648f98a79705fc29b53c982fe14d43668338a78f120416680dea78b01e403e84a1094e14944c753c382fe4e4a9e0c22120b14efe7c88290a77b142426353bb8a26129c3e153b98f620a429dbc62f0cde245a9dac84b0f3504d625c81348ea31d44001800f0c994ece1108254a763003c1dc4039807219729d7c73b00e14eb68238070a7570bfc19a43bd86e20ef29d4c0fd014d4b4610e92d0930f0cf44c353a78a82153c2a68a74a74b156c26453a382020bd29d0cbc7071e2ea29cfc6670bd64e7695886a68a5b04a42964fbd80ca03dc7de539b8b2e12328f1c0f723c54e660248fb0a72f0a5c2f89395844609029c9c4a70a694e460f88368a0531514814538f8bb600da375c6d70dd54e361b9841f08094e2e09485311f15419e0f39066a65311e499450838242420a9c4c6750bba104432d53878dce18729c2c1f306bd4e0e340871f11421efc42c83170d7a1802478c5cd191a1a04478538180a602829bfc429008603a422e837122fa1fb483587e31016)))) (q (q (ReplayFast.packedGroup 6 0x38044d4805b0cfe2694355823b121938062e7806b00d25572651d34b00b5325e44f89a190963232456c68304fa5082355c63d05ca19aca3b46838cee485202dd5e9134a0bac06280d505ea22b44d086331e1a1a0c124930f1352191c36c85e12506220c43d88870e663e143ee805b00d6019c03294030d024f8c7878e0919461aac0ef846902c255a2341c9a1134a0bac06280d505ea01a43408ec480b70bac3198f0d00d6019c032805b04923c1c7858c971c023c3c1f7930507d21a0c7848e811e0a03bc0e9815d007e4102783cf0d00ce01942fe86a71e321aac7048ca30e1a19a41f480ef06da3c1c0ae837126453c3603580691e3a3c342fe8ec2abd301ac03485d72849578e333863d2bc60bac3af53ef8aba4fba478c6dd11e14bb622e92ecab2f055caf4554d8dca5772aa1c5592b2d477e04f91dea53f157494f54578ab2550aa28d45128ad3ef60fb8fbca57719d495d51f181ca47c2900c54924014cc62ac954c97fb15545fe516b82b645aa3d2c1db0f49418602f9060a28303f48a0445180be4cc2227c4510e2e113aaf4c1d32b1d19360ae92ed0c22053400980050c99579e03c904aabcb012c81154558da65152af1c63b0de15786369885eabbf150c39655dd8a1e1c02aedc2eb1f49488e91186ec9b8f0b1c68f4ca99b8e32a40ac8e0eabb315ac80a55d780a6015c0e255d58cba3e6431355d3ab2a0bc2a40c08100fe5202ae8c34d25fd573e03f808508a9573636286c70255572e07b80a48afb15642be52538a82494aae4c16302ae312aae3c7750e79571625184beab87159c2e255c1869a27baaacc1f706b915f6aac85390afa07c406f55bfa45e07a40f781c8ab7b03249f955bb83ca3e2aadcc1e9038956de01b817b291156d6257838aab0b08fcac255b3a75607a486255a9839a072409c95a8ab630e8c25484ccab5f3e143578720ab5b1ae439055ab8dce4feaad4c081006d56261349588ab4f02040418338ab4b56945de8549171956962a3854d173d520606180cd290136260428d88ab4707dc19a55a182f604e40e5559f86a20d34555559d869a0c92acdc5470b3d56660828216ab2f04e40be81caaa9b05f4aa6559585820b1c32e548780b217ca742d4871d09564e1718266a2cb010c8b24deb85fe0c426c4c37b006d30fe6f58da5187e05746c45591a0fa002c422558f821e41f26f5cc7318ae058c6f54c7382ae05646394387870e106aac6c343051952561a19494ab17123409887991011562633f865ca52b1b4494a4f57867a0d341b34f15867a422a755ceab1eae0d8c78a558782f214d2ab5d56b1ba156167d1957b02720c42ac1c03d00e156063388294851b0b8c146557f869a2d8aabec139006d55ee1808303006d43b602990ec9d8312b4aac4c9f9e0632ec12c8ede9907327c760825f1905327e12d825d193d55e616882529f131b5c7c453698dae4da2abbced31956096477b55759e4a165c7455573869a0cf439090ad064d32b66568ef904b23b52ab8c5631ef200dc09d84c8aadf159c9f2556d813e4a6a9bec34d067a4df41935563a82a558c38f556baad6384a7b9c34d1ee555ae0ac8cb6aad303bc3a8c0630ea1559e0e08718aacb0d44ab1c34d162155863df88a0aabf047408f86ceaabb18fc3718622aa9707a41ae4c91aa963aec12e8c90a3bf15948ef555b8e2a071aaacc5590a65555e17d955584963f8aaa9c2eb2601554609184eeaa9f0d349f152c7a442037c04992c6aa9b12d429a554b84b6097c63b53e5a7ca4cb2014c0190052019403583b507f155263ee94312409551e7c29414aa8b13bc8d084e8aa8705fc29c5541a1520fe2a9fca270a86285aa9ec0c9018e0d7aa9dc5410a9a2c52a9ccbb30a862e2aa9bc26910c554d62ba8c268a43128c2a0855f02d614848fd85670806170c0d9844eaa673c0465b82591db554c61068016aa5f539c14a552da5fa1c7aa95c7ef101154a637187250a321cd294fc7250a324a7aa93c89f0e3d126e24d85410a862e3224dcbb50a9a2e5a249c49b0926037aa92c5630991548e4e18364aa431504596551f8dce1b3c9c7c5d9271d54760bf8334aa370e7c26647398dae1ce2a8cc17f184e15fc86254ab868652aa49ec5091279545e31c8bdcaa2b01648aa551386862bb2a88c3cb07ed534ea698364aa1f1ec43ea550d895e1764813550b8a8e15ac93790952029542685384888e6318dc1738730aa0f0c74188550590a61e847b7529da53a219aa81c6d50a82517aa80c35106c953fe06088350ae553f63218fb6a8bb0d0ca2e54fb8a1624f2a7cc6431f85235e46b8720a9ef0b8c14754f5868644f46245247890a491aa79d009097553b617594eca9e3144438354ef85ca53b631c86a6a93b217c3ea949ca9d7056470254e98a8e5162a73c7b910a5539617393bea9c7151c29f8bb2a9c3151c29f8baea9bf533435653b5a76a099aa6ec2e71eee536ea668364a9b34ac435654d785d63a1aa6ac24b0c01534e3ea87b1051d53461a18ae68933124424c513b80d644ea93dc56302fe49eaa67c4ed09de11f42c052dd85a24b727c4cf892009533639987d8a9970b8ca61c7111f4a1ee41a494c3051d510e36a84f9288553260838217298f036c24f54c58692530e1349204a9831f5485854978cd618c43409496a97f12bc1e2838aa4e70b9c1a19272a883) (q (ReplayFast.packedGroup 6 0x33406880c3019e4a9c12e8e3906be021404180810e5e38b475a8eb30a3a25541a589328e5f008c06680d10186033c953825d1c7249ac040835f1bba0174042807f00ea249471a8e3319f638c423280e3056e1cbc9824925819e03341af825f04ba008c06880c3254e249417a8ebc9c73033c066835f0106020475b8edd124a38e24d8c0cf019a26c2954c54b0682080ca384c61a50a31828ccc7491a2741ac9824c8b8332344a4add28512b5314e63e896292b746644ad49b198fa0d724adcc8b136231f46458c530bf618bc06780cd005a256c1ae834d04a631e2492c32106a2249294cc0d1019e02140419298a29b06541044c8b99163182877d06b0781439606880cd12061602645c6290dc64aa48b84c6198c226ea63ec08301024532447c88f21de4b62630c6391391314e314969518a60204630808319161b9c872896318fa0c8465850e5819e00b4ad386cb289d31f606780cd06b9314e37180cf005a18a482c86230d96033c016905918fa0204630808319160334015833902aa0d5c6298cb106424392b4ac9b10c5e18cc4db5693895a14ea4d8c9b10c722702b48c6790be53c7601984b31c2a3c74299568f8dca1c9a532d68f0a8a1504532568f94ce153c5ac568dad1a2d942a58a66ad1b151429f8a68ad1700dc0c29488ad1315242a88a68ad0f1744019827d060e1a0c8ba833908f6061420d552d869a54b47ab486d8da218c443656859bd60154b30568385a61972b40c47b229d59feb0993faacfb180cb3e83149913199c644567d845a2172b3dc7eb103143c68789304acf30edc27456778fd61f82b3ac4451bbd4c76074930508424c72b39c1df2b1d49de2e69276ace303bc863566f8db6488ab36c631146559ae5dc84fd143559a627b84fb1455599e27b84fb145942660229098accb19dcb31c5d70cb9598613e82830481535637094d4acbf0cc48ee947aacbb046c9e9565b8696596619e8fa4acaf100c8f75655aaa25512b29d3910a6559461a18364a9b303fc1084dc78902371a9e5d4d90bd549c620993ca93530d4c36d8635135249c484b55a383e2568ab27c4ad070d26a612589a8ac9b03bc0758e82ac97017407682ad01814cb62b5932cac93067402080e5011619c49a95479821e074ca3c55fb8ac657ea974c373080e4ba41c955cb808e572ab23c05124ad591681f855b0a0e590e02b84c6ac7b0d4c17d83229c471b6c9414d01ac7a388c68056418236047c29a563f8ac613329dec4a527793fb631586810dba3fb2b1ec19d1a0158ee0ce819319f558e679085fb1d8d58de078933a9c9301ec03c8e48ac6b0754079875aa0433dd41a59020ac6715842674c49a82a4bf46244d998b82041c2e24d8d8daa153c42f4d1799ba36340ca8d989a03345c0c98d009c470664711530dac624c323a6c74d0d5958c631a863b0c7a2faa986d30d17de18cc5f6530d8c5e18e45f852a7a54e037a698c2591a61383e986816902ba383ab17d62f02d20574702562f9896057c64e562d8076022ab15c11320f958a6089817084ff1a4413f865ca3fb47f4142562788f214bc97051cb83de0cbc8e5562588f24b82114c2290c1e094ab11c51b0311588630486ceac3f00ec03855c9811227b2192c2fb06493c760f8818698673c74ae48c32ac3b01ec03c8cfcac371fa43a756198cee4902b0bca99040a2752b0ac7250b91457e079915ea90b3a6ca42561384520b2482c5611823242740aa560fa782012c0648fb2ac1b571c12b812501b20552a3fd47f03ce071ab05c0ff042d4d1634093e30c660bac4519345114d437e16390df1f51514ea29868cac1311b423085989e1f19cc787554d88263852a78c2d104ad4fee37393478796189a7dbc45b0915240e392954c91ff1b94a784703ac1223fcb058aad0c521b8c7db87030e260d4456a82ef0c720bac5688ef30b9e4d1c81e83d10c4523feb058ad50c7a18e456b8ad1046e0c242e786e311fe19cc9a348ff91fe240c9fd92b4ac172b4c3198ad4ac132b5c31e8ad4ac0f11e420d5605868a50cab00c14320652786b0089e509ee2782b01cae315ea13e44f6560189fa13ec56d55ff8ae605c43ba8830abfb2dbc1a98b36abf73de426355f990b6228aafbc4190a6557d625884eeabe7325c9f155f18682217aaf7c0591b11498621d9260abbb1c94aee4e258dbe389480a55ed8cea3e82831c1e50102041c83155eb83ca061aaf4c0f521e9578e0db8188ab8f08ac12a5569807a04440c980eb02e2571c038555d83c2563a9c9c46922f94d2e22e917ca60b118c981c3750771469621291a484630a14118865aa58316340eb912ca42f04849e95215807a485a86cc1e102a142661b8904189720e427e3c0fd08de10ec051802108353c760b1815d1afd3c3e2e8865c9e1b15549c94f0b85d6312a784c74100e13c1e2eb86829e0b1b3419a4ec588c2081c86c4e819e5a17f47904e098806196a651c117021e12f2467d2c1119d26a617d8316934b19fc9b4499d9f8e4dda4bfc54709ee42623a6c74d0dd924d60ac815718e924362888c3091970bec1a5831680b7232c651806b00d2016c98189a880b724d446589a5121a267431c866700b619fc03580650db64a0c44187330d4a120c1fd838d1911232e486899d1946016c33f89a50c8626a446595e309ea13ec312897e9c030d24903490d9946) (ReplayFast.packedGroup 6 0x5b1481d8cdd039e441c0f381e503d2305466b8cd92436339403c82bb0626418412c96b919c24f4467a56c581de03ccb62424990da33a4b618ced207633741248c15220e336c1f083d507be33cc6738cef0bf2165c67a90cd10da33a4b618ced2076337403081cf2d9e5b540608845106a201c244841d09e2146c2bf857319e15b5681d8cdd056a195c66f56cfad8633b46758dd506e65b26714848884935b2481d824919b95b264368ce920763374b6496cf2da3339c1e99144ad9f5aec81d8cdd00c2073c863873b04961d9c4228079001633640a581ed19ad5b264368ce920763374b4bc3dd228b097467950cd80f601f466f865719d521b6b618ced08ba21b466b81ed19b201e40e7903b19ba01840f38cdb01e607cc67282bb20de41ac06d80d9077e479c2fa96969d670fd41f58cf3228a339a436d6c319da3acc66d80f308ba40ec66e8061039e5b3c67281ef19b201e4b6490cd2d925b0c6768eb319b65b3c67281f719e2163c22e80f30c9a30544368cef2076337415e82b519ea337c1f583bf19ce41ac40584890cae3752b64d6c319da3acc66d845d01e6193460a886d19de40ecb648cdcad9f5b0c6768eb319b61174079864d182a21b4677903b19ba0aec12696c98bf60fd46794eb3ad8633b422e903b1d663372436d6c319da117481d8cdd10da336c759d10703ca07a460a8cd919ca03bc448486dad8633b422e903b19ba01840e780f30b2e057c75987710ed61fd440888210f1e0ee41df91e709123a3427f850322be003c334854d068a41bc157886cad875b3c60a96d12c053ace0af903b19ba3accb6196c8ada35b44679903b2da7096c66e56d1ad9e0fcc60a56cf81b25b3c8d78ce0ad9f40ec93256cd84ba3372b65c1e903e6336c0ae8cd6a0430cf481056c986263392b63c0f101da5b1666d910718295b0e0e781f303de335c90d907cad8311ac67a56bf8ee21fd41df56bd85ea3382b5dccef070a05a40f38cdaad735ae40ae8cd703e633940fa9286ad73336c0f48ce503d64a1ab5bc25f19c15ad67d98c14ad67041488656b188b65abe1b98406ad5b1174405906b22f94c2e12d8ce0849b077c02f8313001a41bc394879500220932006c00b001a4c2ab55c5f5079633a403190cca0d30aac16182c519ba339410e8313049a1db483453f78d3a4fdab54d17719e93eae22f8faaad4f0f64b52cc152d47097c679480f901e1a32ac8c80b100e1dacac856a1810a006c6758cf307e633b41f0969919d15a7e032810101bd5a760ea82b110895a6e03d82b720dd43a615782b519c243a466f4ff386fa3fcab4cc3ed182e03cc22d83f519de45fc689880aad2f1a4c67a56958192032c349422985560ab415782b319be33741148cf4ad27118467a5603a20a3382ad4c04d1f69569e07a86a30919561e23583be8f5b0ae413787ad0d19520666f91f919b1171e12d825919e630542e383f319d9171e2fe846b01ea1a742e38cf304b230541fa910719de336c746939b1015203e41b880e8fe7096c67945c7856603d422e806304be096c60a8cdd220e40f466d8ce503aa1fcc696800f0eb61f442e347f385661fcc41b85c6a89f0d8c672539ba0d60efa99fd33f19b6447c0908cd903b63394a9e8016a67f07448ec8cd8a55f043488f52a789ca4a1e38d8cf08c170a8487646058c161812940c0930399491e02a8146a1cb279c85cc6711421277e33689de9b2313ec27e8bb69a0334046c84ff986a20d345854ff786a20d345864fb789ba138c1154ded9bd2162c6f64e8f9d1e31ac0b08de29af705840b381691af527864f096029dbb1564ac34eb78aca11326eaceb71baa10946764eb78852107c6754eb586e234b2759c1d3029d3a3622e939a9cf311846984e3980b20ed271ac0e3217138c620f8da91c534cfc4044da9883e3eda698c0ef091a433c0384d23a14e122a656d04908a230a600983b8983b0ce40f78332983330a46568c1d04b63062656c25d04be348a614cd4b1a6230a263acc911959319e0f885290315318673c8c6718e9314e1a68351161126de2c0926d01bd26467468991188209646d949ad824e061a4c8cda904b630ba293c671052510f621e85272c4926361a6965892f71294813496f879e17ca4b4c7dd215d00be2a49246804712142cf401ba50a008c017801a922b3e047fc8f74902f0eac9de472f8e5e25bc29f89688e5f150c2a4899089a3144c9d240d18e221f747ab402f8c7a26da011c63b00370334061872f18c238c44d680d11336134400d92870421006e470927d131a13e403f80810036071448a820111ed006e93e802300fe00bc015801b005a205c0a3491580fe02040e28da5025e23da268c0850102134426a853a902f1564ad440d19c62034447b8c6118fa258c4d6853f11c20334061807f0102085ca40833d038a158c2b2812d131a25ec36a9281102e224c48a866d255d034628d8e3111c231844d680d1019a030c0408191040208442c0856b1c5205b46294e3181a2033c04280830c5238c47e187130d26197a719c715290138c66ee8ff69b53097412f8da898c318a44818c609c5b154c38c4ddd8cee460a506c67d1f41256e36386cb0c3925563339285137524ce3358a0c924b3a2c0ae8e0a8e5f256c6308c7d0e5e18a487280850102249429c87151f85249625690e48e5f021404096930046))) (q (ReplayFast.packedGroup 6 0x1eac10e82e304d901be204806f19ea0b4466e801d01920b1c0928ce08677085c66d412584b25ad2037c8950812048466c8079024a048c05f914519c20b0c66e919b00de441460a825d19e60cec3038ce886773374030846b0ea65b140758ced2a4e336a037d19b0812451467082c319ba01840908cd9058a33941608cdf0642048c19d889500f202fc9e787531fbe33a42fe9105182a01bc5034fdf881245146708121058a33940918fdf250d466e0908cd90812451467082c519ca0b0466f83210586337410e80bf20ea09ca8a2d14519ba466c60a80310246049412f8cf304aa184cb10519b881203248cd514584b2171c12d8c152db633a244ac40901ba048466c8025005607440ed8cdb19ca441c6db82cf267a3052204c02b004a065c20480df23ce54f467244098812479c67290e919ba5b149538ced19ea11c467485c723763382204c409267e338a204c459019643a466e80610242336403c80bf0eb61ff444a8cf5081211dc67485c72d7910260908cd900f202fc22c90e919ba01843ad87fd112a33ac67a845900f202fc030875b0ffa41bc83584090a3a33c423e8ce90bfa0dd41e0440988b210241ba837319d2339c1ea83d3228a305244ac45908fe120423d8ce919e2225467551e7a1d23374030812119b201e405f81db23ce4a9cb76845908fe120423d875b19d233c467587fd112b147444a56eda3ce43a466e8125024600acb76860519e65bbe0cb825b04ba3384b4f8c14addb1a4c8f356eb99c25ba612c8c14a54f0094015819701c25b1406f847519d9479e012802b032e33d48f380e12d8a037c6768473250d479e67a812119b2076c8748cdd00c201e405f93cf20de41ac95391e719d15b9e2eb86cea79f048c090846d08d633c47ef8ce88c37185c30d86cea5b300c49e740bf817e0aac874c03120b102fe66e82b519be0aec67296e9065e00cc0158025003a520c15e8cf50062195405f8cf109624ff4273812a817f337415a8cdf057a33d432b8ceb05763394b74832f19b20c7c1578ce100565b9c0128db719b643a467680bf017604342c7851d25b21df441c8572add333740cb82bb19ca0ad49178cdeadcf337415d8ce50556065c1ae82bd19ea11ec675847f19d20dd42408cf1056a337c15d8ce5017e043418f832f19b2147496c877d0ffa1022874c2bd19ea065c23a90e8adcb339c1e996a2a10707840ee81e319ae33648418ce4adc701742c5845f2d8a211440388992dbe1074278851b29fd38a6230848319d63754b6f83731c513eae0eb8faa90f31184235846719da33a4675808510f15b8623082bf20dd57960308cdf00f61cec4228ce3267733940ef933f19ad41b6674906d2d5a1a0444b506d8b1e075c2b38ce906e21174b62819707821fc483588351016225c34c8cf307ea15cc343871b0a3641b499d8ce500f6336466f84eb065e063a90dcce719d20dc422e8063010a5b140cb84792dc233d4b718cdb24360194080969f21ce1d541628cdd19be33942fe81d521de5a6a90dc0852dc233d4b718cdb19d2339c2418c1507f257942fa921aabcb1174b6295e4adc7120c0cb9107020a0fe42d58216adc311e46748ce70906065c163969f07f25b847d68cdaadc3065c23c82c72d3e305422e96c52dc217d4af2d5e523d15b8622e80632d8a195c8bb8cdf19ca01ec0ea82b720de1cfc86395e582ba135c66b544f90721fd467384e3269633a2271c5972d8a138c678845f03ae39e6244841d2db213c2271cce70b2e138c1f0944f182a33d401f81690d3a39e2271c3810b2e13d4b62848319e6100435195a7091e118420e8cf50ca613c4295806b09c6579418186cea89f165c0fc96c5090601ac16b83e107a630540858ce702d2431c3a188112dbe02148c3944eadbf5b142418ceb1baa116c24456dd88fe065c163969f00365b6e1f08cf2adb3146c2b956d785a65b560cb835ea10f0b1c84356cf84b60fcc67950a586e211ac2fa83c10fea1d0c01f96c319b6429466e95272d97171c67050a5807e0dc423585f507821fd43a1906b00c613d48528ce101da01c41c2903d19ca584c99f969b19bd429601f96c3214a336ab61c0eb02d201c2a93c1092363065c8d8521b8bfa486a9e8c5f5077d41b6b628063220e0fb466d8ce703ae41b29d6c2b904dd486e92f8cdc88a311441dc516f88c2074c02f96c50b2e1a64ac8848c90db1cac9684249a18e339a0cbd6c319da065c22f8cf103ee33940f596ca832f5b0c67696c5207633740e7824927a2336c8b78c15275a5b3c67281f303de07dc66b8cd9243633c42c796d510da33bc855904920fa065c15e87711022208444b84890a0613fc3348d8d0dae549a436d16f182a21b41ef8ce8adab21b4674815f07be33bab67d3d12d97336c06380d906c65af2b5dc2bb04995ae60af8ceea75b5b0c67696c52076337403c80b719b207b40f78cd7049a33928b7d3d119b65b0c67696c5207633748b780790006002c66c81ed03de335c672815d275a475a8b7d03b19ba45149e88cdb2d8633b4b62886d19d240ec66e96b919ea0f4c67396bb05760ad46728cdf03ee5b2c32b8cf1218e37542c7916ead7721b467483d319ce5b0c67696c52076337403081cf20de1cfc86383dd2d755ae6b618ced2d8a21b4674903b19ba01840e796b9057a41bc39f90c707a6339a9e8d6c319da) (q (ReplayFast.packedGroup 6 0x21400d8ceb19e6118c1ec8ce8824b01a4932406f982a338412c806f19b902fe3c7873f2d8501be60a93c105a24992006c033049233a40928cd9001a1164234846308ba33c46758ced0a5e106c24b9328801b049466c806f19ae02fc08680250056065c0068cf102a2102467a90cd0902037c0b98ced0636443c0818cdb19c230540ae936082e7102467a84e319ba00346788025005605cc66d91071b8e5baa0b9c151081233d4866800d19e205cc2718cdd049233a40378cd700be02fc08681d30c9a41248378c1502be41ac1364409801a33c40a88173024a33641248ce900de335c00e8025081233848878ced0c0e336c3268fdd1829181e0a884091f5a3382204c24919d2138c126c5c719b905462718cdd049233a40378cd7017e05443038cf50bfa093467282c52d95054606e84e319ba0034678824919d201bc66b810d015a5b14b638ced19c2102416382c102a233d466f876f0bfa21b2303c4e319ba01bc66b80bf021a0b4c1668ce519be077c18990f289c743a478482c919be01ec05f82c319c25b1c0378cd7059e33940ef96aa86c3160c2444173804a00ac0cb80e12d8a037c2398cec801b003466e806f0492159c0928cd9025200c49a48254801b01bc66b800d0626181c672400d82e633841248ce906c233d42fe84e300de335c0f080bf021a182400687288c0f05cc670824919d20d8467a85fd2daa138e0378cd7021a0b041628cdf19ca0c4c3b690d886c343340b98ce1058e4a9c0378cd703c202fc086872906265b5c672417380de335c0f0824919d2017c05f810d2d8e096460a910719b605cc67a90cd20921d6c0af87f504db3acc67741738492171c674412582e63394015826d19c20494012819700de05ac019801d06c2520c271417384da05cc670426d8c3a33d40378cd700f2092467480bf004a00ac0cb82c7254e09b406f969f020a042460a8cdb19da057422e904a84db187467a806f19ae076403c824919d2017c05f845908f61d6c67587f5260505ce09296c704da33740378cd71122092467480250056065c22c845d01be33b408196e8824b5b1c30e8cf504da3374037816b2b9a335c0ec824919d204340cb82d3059a339466f831306420494303817308d2117428d8cf119da421425890808c3b09b466e824919d25b2c30e824919d209b466e85fd00de335c160906919bd18761248ce904da33742fe806f19ae0434012802b032e187407096c50c12037c676831308e611bc6728cf119d6452c447461d80de335c1368cdd0c3a0c4cb6a8ce48c3b092430e8ce88c130924674806f19ae0434012802b032e0384b6280df19da11cc2378cf123e633aa136c26d1e11138e258812a84db00c482d8ce509c633cc304860f04d91876235860780de335c03c81d9021a02fc394426d849233a467a846b00de335c0ec807900be02fc0868033006209b467096c720b2584c3a980dd19be1dd419081730a3600e2271c06f049205ac31484e305a243a2271d5cd12b61874364812a84930f2c124440980de335c012802b032e2252124c06f19ae04342718ced07ae0f6c60a8385081202f4058907d208e0922204c60709c633b41ed8c1500de0f646798cd7004a00ac0cb840919e207843bd80e101da037c67082c32d9910262718ced0c0e10240378cd7004a00ac0cb872b19c222568c4810919ca439c1898cdc8e57138c67683db2d4d138e303806f19ae009401584832d8a3f6c67884d509c630541c2872b017a074c0ef81d919b6339466c8db719c25a941e98ce7218e1d0c4088895091610749698dd4912b1a74b54472b9fb633c426a806f09c630541c296c519ae043483e877b0c221d0439590c72da23372271cfdb19e21354677806f19ae02fc086802b220e0f841ea889519b633cc67381d30b2e45bc83e8cf50ee25b74408883919c2138cb6f4fdbad8a120c258806f19ae017c05f810d0ace078422f877b182a441c1f083df112a336c6798cef09da170c8249591112e163437281a70c6226aa3bdc06f19ae02fc0868fdb20fa1dec8244fdb80de0e141ee8cf32d9a3c2601882548c0f01bc66b80bf021a00c406e845908fa11dc238825319e233ac6768cdd03c201f4b62904919ae225460a9697070910260378cd7017e0434204845908fa11dc2388cf119d633b40f0807d2d8a1ca2204c06f0c0e18443a08fdb182a3c2466e840919c23f7c1c283dd2d453f7eb6390c72dc909261eb83cf04911cae23092d919e9102601881970e560b0c2044f099fb6305430386110e8209647848ce101621caa7edc6070ee22044015910707b60f541ef8cdb19da339c67785972dbe513c670872b2dba5a4a784c06f04ba33cc1ee83d304930e14124460780de335c7848ce51fb602f40e9872b19b633848838c1524ca0b3c3034fdb9e1233940378cd7021a0094015814b112a30541c2815d07ba336c6798db72d6d3c260378cd7021a4b3244ad10707be5ae466d472b80de335c02f80bf021a225416382c3058a0b0467a8cdd19ca337c0ef807b1fb641bcb628ced07ae0f6467985f925a21cac1ed876f182a0e148eb476d8eda4b4244ac06f19ae02fc08680250056065c06f969f01c2041460a8cdb02ba074c0a590610ef718440018f088c0f01bc66b803103c207646788cd909ba049c30d8252881321e49268cf484db0b0c87441258ef6) (ReplayFast.packedGroup 6 0x18dc8754cf58c7219ac340939d276d33cea9785e499e312143524cef871e4dda676c3b326dd33ae2eb8021003e189c82c961301ba00e2674c71508ad339e0ff83670fba15443884ce582d2099a671d4db0d4d33861a2833d14cd337e5808af5090a2b5a66ed6692cd5336e042847919f1336624b821899af33447b3869b1e25334634c869d1e3532a60f294d8989b07c47c54c35995230d46c08167189930d60b0815b1869305eabc865c982b334466a871b196d2256333862b0b9a1a9495885e29123383c747488f82f61db243cc67f1e1d21b63398283256a465a3fec11321811fce1a894948f2b44d40e2477b868651523b6c01d0272526a3acc67704fa19823aac413233d188605080fd1fdd1876062902b020e57bc229461b81fa028230ac67d2ad9184e22f81e3108918261698d7c8bb3046caf1447f81e218721c2c3512b810e0e22f80e9084214740b8877d20ae1ff43a58405000e023219dc71503990c6e0f795b8859303cc8d5426d8d2611ec3304229881a065e33a91ee80df10fc928400d801a0cec66e82af056a33841158cde801b08a4136806f19d2003406580c90186065c084887919da33d418d8cdd2dde33cc3068fa8845309b41648cdd04525baa18dc06f19d2117c2308cf119ea186418d406f84521174235846919da33d40378cf08593088400680c90452305412982c919c2097c67992e70c1e5b0467442c9801a03240cb810910f233b467a845d0c3233a2136c26d059240f466e42c984da182466b800d01c208a460a805d04b233840828cdb02ba074c1c188450e760b240029048870701ec03c948085930034070822900e23052136c60919ae00340708229182a017467281df059233840828cdb02ba0cec66e831304ba09b4679433b8592426c67042c98452305412c82c904423372164c00d019208a460a825920b23372136c26d108a418439d800500e109b6006860919ae03841148c1500f6002c66f814b272e1844673824d8e82431a115c29705dd05ce1158250801b05cc0068cdd04525ba2006c229182a05cc9e082ab0592337c110824d19da01ec0678069001a097c6798ce3067633a413693b30c26092219dc6150bb20c6c678426d99ce4f041268ced06e24ecc1148c1500ba00340cb85f507760554835826d19ad09369e082d119ea05cc1148c1504be33cc67183d907de0f946748cef19ce4294126424986123fca0b9cce1070633cc0b9824919ba185492f4249849233b4670817300d6065c23f833b08c2116c67a8ceb058e021406f433b99c20cec87c8cf48677338419d862119be0ad41248ced2d8a08a460a805d0c3601ec837879525a21d643d5821d070a0b14139835319c9186e6718ce123164cea23fc62119be087415a8229182a338c1248ced2d8a33840b9805d01ba116423e847f19e233d41c2933f03c2335a1c2c07b0eb21eac30d424999c20e0c67983d902e733a41c18cf3070a0f94673837102e633d4235833b0452305402e83c120d646ec3aa82f519ca336c16080eb04911d568d8838599d233b422e8229182a5b141c2833b00ba1d5466f82f519c60b14672933b27365a6a3aac1970b8f4bdc3aa433b8b8e337487c8cf50bfa0cec674438581ba0bd219dc5c719ba0e0c67990f919ea0af40cb806b07b20f741e98ced19ce1db43aa833b19be33c403d85d88677065c03587550452305401f8ced2d8a33bc2e38cdd08c20cec04280df09ca0b141c295e500e10cee67681971c52160c2cb833a8edb11f423b8cf119d601f42ecc3d319ce0f746778229182a420cb7145c78bea497a204c2c722750e0e1c1909b19b90e0e114825d182908a63b685f510da08a43bd8ce0845321b42e38cf5045233cc00d8065032e0e0c67684750bb10e0e436876d0bea0e0c67485c719ea08a4679801b00ca065c22e87f305a2037c23d840919d6202c1ba90ee90db032443693c119b921b61148cf30196032400d96ee8edb08a4679801b0eda337443680c901965bba3f9ccdd04521fca436c38319d208a4679876d19ba17ec985877b870633a42e38cf5045233cc00d910719b601940cb8125058e1cac67680df19d65b1422e848106ea33c41e0858f20d6202c2448c170edf01347d9476d8b8e53c467a45d981be0b44b6945c7870633a42ec8cdd0b8e580a310d3d919c117669d98383045233cc33f801b00ca0034310804b044200dc2ec93868c3b0acc837461b85e20a1c9d64383845233cc00d8065001a4414670825b19ba338c0258221006e0e0c184861b04a908a630e876d19c208a41f98ced2d8a441c66d860919ae181c1fa8cee8c0f11740e9815f0c0e003c656460782be181a3b6d10719b65a843b7876d19e91dbe1f98ced220e336c0cb96dd0e5633a4b4c8cea8edb0fb467383f319da441c66d83e119d241b4b4c8cf1243633aa395c47b058e5a7a30ec3e119d11826006819702a9181e0e9845089c711748a14409a20e336c22e847b090233ac67896990b1e569c679431b9f6e0952136d6c5059e0b241688ce519be33d40ef807b2dc109369d9824c8493337c0ea969a82e709240818c1502e63384679847524ca03243078692849305cc6708cf308ea065c1248cdd04b25b3c60a424985a2183c9614173858e46ba0a8c1d723590496084908680df3054037812525ee3382037c151032e01bc16390fe82a3))))) (q (q (q (ReplayFast.packedGroup 6 0x5afeb5f907cada70b8c1758b00ada31b4c36a8bc2a14f116c2108489214e023ab67c5130ab6133ab66cf79099922064408ea49e9b3d247a68d5926f63d42b65c4b920b50e5625c804507295b1e0c893d2ad8b1b3cb60c4b5096600dab5ecf450d3a3bd2890c0e7008244829c7c6c9271d5ae633e8cd88297074c0af814aad6f18f45f056b586a20d141bf56ab88c21a7424650298c8a40a2af4d5e909d95aa62e481eb0b815a9e2e895e523615a963ac847b0d055a8e10e82b504dd5a8633b85df04f61972b4fc27d0f514f1e32288fea13f1b4484f51f7a3ee473286ec083278d26b603c90dc865b07bc19689ac9f0f3e047c39414ad37017c0308dfaad3312b42765437a86e153c2a68a7ea7ef11849fb56979eca1a6c788569386b2520c86251218222066489052eba5d60712b3dcdeb06b159d67e7933ea5d74bac0c7566b80f60ab483747f9a64a1fe4982538188a64e042265669acd22e943388afaacd319bc3368ad6aca719a4446564f8826065ab26c6dd0ad61c82807d00f06cd555e1348326a33b0d2c8ce9556ac9707c40c54ffd9ffa48fab22c66716491f161a587c4ac5b12143565029874e465a80ed01d205158ae27b89a2ac431b6431a86eca4cf0d34850456986960bec7c093e724ce21f4443815703ae043cacb87c70fba1dac7ba832506ca1e3c03d82ad03264b2c07893610ad20822b0fc7672b2d587623d841aab5b20b441587cf114a56b2b0dcc3702c2360ab01c15f185557e61758aa8a1430d9c8509096abd7199c3348b50abd317140f38d98abcb1a448f7496f87b225baae6d5cd0f1d578e278838709dd407e1a8901ea1fb0d3487e55db80f2147423294feab9b1dac99f55c3894a1f0a6cccd99041e1712ae0c1f92b8550d62a59434a71f04ac9c755b9869a223444d907b0d724e5aad6d5ad272d56765a7854b14c555e61019604aaeb08147ab556d84063d5a6f7cf851b75369e6d389351bdd3a267448e830d363aa2744c6a30d323a22ab4cf251de61a74796552f97d213e45e45527840a07fc5344e258ace05247124a1582d6422a508ca110cce2852a8dc6590d9d0ade15d82b71d6153a6516820313ad53761a68738a9b74e44af585c2830f061c29c54d586a640528a6c1d1229952be33594aea41b19b4906508383a2420aa56c03f017d181e07986069d1b03cc7464f1d881e3c727f6c6671fd9524e03d964aa35307ac8d4548188c257a28b0c25922c14c962319324a89f107cb5850038cfa400a80cc29b20311cae042872aa83704248ca54198ac2546a13fc5db04fd5016076964ca7df038cb0f526188de49829f6c15b2ab9492e284924aa7cb1c949f74eb3837a3aca784c1b11e11465e3399196a7bf01dcb0e53cf894a59120c7c1ed031d4e7607e9674a2d7043c8b547a580c61e922bec4ad0af94e6e1a194dca4e719ac9394c7382b631ca9cbc33d2b3948ae2a4922aa70f160ca74536f8aae524a937c54124dd4db607c8ddea69303e49b6502380aa408a8a6c0e522994cfe0ec962aa67b0a24b16533b80ce02040f68494a4a707bc91450ab82be42aa817c55d0cf2125c1d3844c9fcf0fcc1f69326859f0b3c12b451f89fa3f9c81744239126494c41584230a3d008e2a48022a6571b942858700a6171efc18b53038dc6501497782d1278143de87b80c0a5fb19fc9f2521b8406486a97bd3b7289a42c297ad1dd09dd33c63348cf08b37081427c859aa4b34f34175925911454b9e64b9402a46f1b5491b475f8ebe1bb296cc6e70796506a968c68121d54b360ff8f56a41b15349064feb8e3e3fac35452c387961b9c25284e8a54f1b449ef52978fba5402943c5cd29a949961a3866b0e5949361a295daa4374f3497e9604924b249465251f38dce13ba8f3c57f1db93e461a380890aa23e4414a4cf585ca33d28ebc6e52377593c36751b18cc2196c8d6c2cd0d2522563408894a09f01ec82751abaaea3c9a813c5cf204d466e27781192a89180634093e32bf218028c9ce711be2057463b516f9d620c84763514bac26481419c82cf03de0d7a8a2d3ed1091450e25484ab1f4544ee37c8718a26b173467749e185d6278489a84f9227619144f3500fa01e0c5a89dc6290c8613e44f48667191a212ca56513593c20bac27a86290c8a190c56e8adf0b9a199c3408c970d4e500c43585670ad621643728ad925ea12b4b3c510f895a3f9287fc86b21e72164a6a49e18b062782877c45d091543a602183912c360232873c5cb0d6a4a5c32e50d98eaa1b24aa650cda0721c8a863c02700320902326c45d0c9943060e98208a14b05948af508782ca4542841c1632ad118862e887552576014414d8620a103183ca784a3f86860cf451f4187830e06340f885329983330c2108cc0a0e7007c0188146a0db03248c95069827e04e49c7506189fe206440e87eb0f1e0ee405e80b10411416e234858d077259ec27f504b8fda1cf41dc80b100e14116278902b07f104de25c8136a05711bc20d4423883e108c83940bf817e4b027efc16522be41148a84fdd822248527edc1c9009e071a7dbc05500a2072a08fc11f28313ea6b2991169e37046c0c44f09823607940c44eb381f23a3e02780a29c5312d42598fa29c1f55ec36746eb8c4e188c33f86290dd537565cb867115d915e62bc8edc9b0319d49954d7d806a0a14166938899f3) (q (ReplayFast.packedGroup 6 0x56de17f8239248605ec6f155858e4e57b2a8cc2ff2a3124860bf82ff0b3e24840fb90c4aafb08e401b557b86fe570444d55718a0e570aa8fc33f28a94e9620c865aa707050c9c193a4aa3b15641d254eb813e15940e4432586a63e1483d90150ace5334192531f8ad64c7aa6ed01f0f8a159ca66c16b1e1952469c184c8a91b1c9c7d0508b8f8e422cb1e948982d609a486c54838bae489aa3fc31d1e55510e347869101bd50867098cb702ba3a629fec66f2881208e41185249e770c1caa244cd899a12ac2548f3184723cbe11980369aa7032c06d820e9a9f14743fc4cc79aa6331c210841f1a9d331e79784291aa123164628cc7083e10a46114d539aa63cec2128f30921b24340e55257a4ae17229abc48326ad4f860f984f2a7934764a3f538382864e0a9c7c1ef29194e0e3669506a6c742240c4535da76e0b8c42987a12db9006600c96cca1bb006486e531980324f8298bc0192d894c3e00c96c0a58f00649c750238032408a95fc0192d25450e00c9142a4a70064929486d803221b2714c0191c51336e00c8cda823f006408f52b58032547a834c01920d1383e00c8e0ea0cb00648324ff380323fca124c01904914a9600c95ee824b0064092460980321822949c0192d15175600c85d4936f00644db527b80324ff2914c0192bf5488600c9490a0c700648314dc78032371a909c0192b6d15f600c857c9b1300646c4520d803256128e5c0192ae1462600c957a89270064249518780324b1a24cc0190931449e00c9482a18f0064a44504780324ad2802c019257d347e00c8d1e9fe300649144db7803236da72cc0191cb13f8e00c92209f4700648c34f798032462279bc0191f45037e00c80de892b006424a4037803200da77dc0191ef138361758dfb868a07fc1b64ce7868a339a6f1c92f0d05370618e8dea9b3b006404f89bf264e477c83181ca9aff117c2444c3589f630d2660c5d72ba932fe134865c994719d463dc7b5109e199c43185e504d2172c32e4c6b8db6427a61ad20d252530c613e94210eb1308614183329833129c0bf927b1832194419b4c198032154c0bf945725e610642d88fdb291126f6aca9042933b120488c49958cea104c3aa865f0bae45da4aecfe524e21b242ab84130eaa472c29b494780325b04afb803692771b3c497c019224d248611c892092574d64a6694ae90f309a443c487190e233c2490c01927923bc413c96c0921b56ec0e648dd83ca06c41074737873e1cda46cc32f0315235600c813f2af9233e08293d8918b330461048c198f617f465f48bb86e20e4245bcf371da217f47a248b1909617aa455c2591bf520f630892ec8e53092c31993828de319dc32e46258abe49722dcc2e50e9915a61878c3e886b155490942bb8fba52520fed4eb1b8100a60b381611afd009e7f885150d8a4e92012cc61033a306200cc0190cee00948634019804a00640138241004a07f4288890d26324c3c39285a31f1e00a2012c02505764c3c18e42bb92ba07f618e802481af0bfc86240d588ba0ee2069c5472885031628d817080d7050cb6d4069a6ba0daa033c0ad00e10196823933e80b719b42e6899c804b035c012806511ba231402d855b0a264604ae18625102e23041c688cf11a9016e0128065118a016c28493631862050c2b388b7243622c2032c02501ae2374012806500ce0d4445b406780b601ac033850d18624c4c2b385b924fe0aec46a406581aa13dc2c1802501a60314034806700ca085c45b8de31ce231ac7c08313186a221a06ac4f7004a081c0fe88b70db63e0443e887b10263e143dd80d5025a37ac45d833d0ad210d206ac025116e151c06a80d300d6019425e86bf06be4f34a0a856d06a23f8c65282bd0ea23c8221ad00510f63e1421a45ef83ae082221ad3cd116d0aee31888d8804b0354069806700ca26542f78025127624aa012c5ef00ca019c15d8947004a265400c8d9d028e04b444884f50e720d2421a94dd06a22484497859f85fe547215dc0650bde019c448850d00b60814635854709ea251c6ce812d107a167c0778de303c23834234806923260354069835f124a0aec189825d11561bc4394887d1026328a4a3c5ef00ce0194034919301ae035406989bd00b608146f1894706be0c4c4924c358fba09641b549bd8bde019c032850d112117be06980c5041e085c2af899500d601942868c31235216c41fc83ff0e3217bc33a8028932b034c062806700ca265410b820f0a26050c61a499580ce019428488909283050c952963e92770d7c1a8892481af23fc32180d501a60d7c4a080d70d26031417a899512761a0498b8efa932b23fc32180d501a60d7c4a080c505ea0d44b77494180d225044de835113295bbe1758ef2addb598490254a78b9a529aa12c5452be14bf66c086c91fc916e603580690b72509431492fcadd7173431585e2a96b015ca5a56e984fa490c19b86cb03ee5b968658682a5bb1b3c19891fc92b71b2c36386cd0c464b744ad56e380b2473ab6fc3a72d21390632283ab0a2e1c0438987151c815b763178f6eadb7158c26744c38d861b1428b84c2adaf10844374d1d9a3a06640ca8da29a3b00340c98d1c9e331a643518f18a7c302049f051f797ae15ac5f14cada3ee138a228ccad001e1142683c1d303be3a5a295c07700fa341a1c3c52b08f20e1ab6ac3331f15) (ReplayFast.packedGroup 6 0x3c6678c8f6b1e2e1a747b157b3ad820c42bd8c54f0a822a52bd7c107093d5eb618897ab80aa3ec287fd0ff19e151d62ad85191206129449e86e528ea0f4c8cd5715976615145445539ae2a54e2bd4d71114f55e9e2a485430aa22a32bd2ca430aa22b2abd1cfe31fb55e86bd085510a862912bd0ca410a8a2b32533d7a10aa2150c53357a1969a1514531579f8a8a150c53b571d953215145e6553bae3a294c2a18a56a88b54eca22579d955e151c559575f94b2151459645e3830a0ce225fc84b1026178c35d84beade70cf4b7948178aaa205aa70d75f29c215045e552bfa4264afc01b579b8ac20ec411b823f00315e661a5902c8e5f49f439757978a9a2b3abcac0ef00e15e4e2a48b4a84f30c1413c97918672307478d43a187423cdab4bd6cf04665a5abc7c3010621272e1a28343139552462b1814329215e3617590aeadc70e8cb71578b82c6099abc4c55b102d2a6e0ff8a9a8747250494483a324193d0e3238f42a57f05ec9c792beaf0f40f4b099204af0b09647795783a64e362430a56e382865b8c4a057818d8e5952bbfc33d06862af2bbed06d1cb15dee1a2834314855d26079947894a30d1419e8a50ae7b0d141a18a3ca84f5d2453a4a9b840a2a6a54bd427152d469607191a486031b3418055b798fa56dab77c6c32ddd5aae07a96aaa67b038c99e517f81e645fa326c0eb0c99450e9449142a94b1904a5256eba5125cf2264d289099123660f788d8a353199cb7544c38c8a130a78ec5571e39174e08391a88743174c1d0452b80f214aab68c6d12da1597e197965e9c63116c718461d812a1872679c66f19e5564602f9590a7ef0acc9fb51a580864692affc1dd2bfd4c0e31f930290db020c4364137808a04da7eec1671fb95a76078969c8593075c164438383ba0e0a949cf53252545fe22e917ea42b059c90a52219ea6488254bc9d3040a2a5abbcc343067a2772bbbc343067a2afabbac34315b95dce1a2833d139d5dc61a1834514815dbe1a2833d14c55d961cc8cd8ab6b1b9c365976523110f361e695b4aedb05641c2576b9fc6071abb4c3511e554f3eb4b928ca56b129481f93cf027a4ad2bb3cb3b0a8e2ca270ec1591c395d961e68626aec7151484f54198d9a50641805733964a151c59b4ced80660f34b99430186025b046769188aec33ddc2ca9358aa432d6429f8b5aa8b7516c2a39520aebf53845db5697875a0e6cb608efb09a1131e2639697099d5d761e586e7094a466c91c569789525b028b1c3fd22c60fda78ccf192d2d5d6e1a28a5c94d718ec5bc4a49949229ac1a38ac294930cfc1a08a48aeb30cf41a28a6aaeab1434baa57158a825c52b7cc5632df1450e0a191432c7d4e0e289938285ef0a8417b57578a8a2cca961c50925855546aa886ceaeab12b42ba943cae9314fc53b5691ad225d22ba9cb190aa2296aba8c63b16815d3eba78a890a962eeaba7c5470a9e2a6aba6c35113f15d2e705816119495d265c5855115115d1e2849238ae8b07bc86556fb875a0154267563ba40a30741af4e1f8dd20c7268bd3ab240a05dc14080de8307060c68b85370d9a568a68bc1830a71322e68b963b1916387a5c8cb91170e150c5d74a7994f25beab7cc14312794d7e9af96f917315beeb7d8a84ae870d141a18a4aae832ce427b8b2694533644514573f8ac65cdab9ec14312825cee1889739875a0e6c8c457378dce0f2c28484a5233624f2b9ad735162e153459157358a92151c589546ba3ce12b4998946aae6712bcaa256558d9a5952b98c8d523120c42b97c1f703e613aab96c343067a2aaab93d7270a96154458b4e159c2a2c8c2a58a548b0b1c3c2c24a798a9e153453c572b8236370294bd297110d5ca637383cb2626188ab93ca530a922962b92d7251626154452a57258a9e153452952038a26480ab91c0f9055156c633f932c8993158c0a195b1099212ac79b57218cfa4632b8fd71f14fa150c549571f8aa215145ca571d8aa2151458a571b8dae1c7ab8cc33d06862b1ab48c54f0a9a29f2a22cb210a862c4a70ac54f2889060698781811c29557e19e8343158551664ad83cd23114e1e9c394590a822b921d0c3a12d21114eaaf8146812f025c229570180a201540e64ad38cd619a456956dd8e265b72b33d701173615345dc54b1a9622eec2a48b8aa963151ca5844fdacce2eec27e8a1cae2f42a42e4849d21755c562a68b94ae27032406e849eae2315142a88b92982f498c60b570f803618a482385d50be55c3631a8b70ae170f54b0792eeae13585c0ff8203145544ce0f79132ae0f50e4154570586860d1452457038a7e151c5d857018a8e15245c44a29945213dc50c56ff8736472ab7ec03500420902b7dc551170d5be62a68bb6a3cf12b48f356f7806a0a1266ec63519b93ea625385551f515bd615f82b31e015bce1a18ac0ad830514b604a3f868a28fa5b2c5410a8e2d92b78c8d503995bbe364861709e5590eb2184c8adbb1c5c2e44fe98dae14fc2b58fe8ad9b120416380dead8b0e642264f918ce23e42b60c13d006d5af617190aead2704ec01b535f8a92151c5c3402f8cd200ba350c2b10c251a7e34f86a126bd5a2e31e8aa0abf70d146c655f7895e4ad2af7c11b028d57561a490e6ab87175c4bd4f67ad7a3cf2668ccd11ecd570620c8758ab77175c9fd4d9d8aca3672a3cc15728f1))) (q (ReplayFast.packedGroup 6 0x21429b49dfa1ca42e44ef50a781d2429a7b5cf6b0b91382633f8e08b08f144cc235849b0da6122c3ac3af073a484ac39c2691e1d61c61f283e90b8161be1a995d8b0db19ac3348aacb0d7154421b58698dce49ea533ca672a754e062098d8123625a5423a9380b0cf19b43378aacad132e340448ae2ab3b5a24ace58659e1e48cc14280dd25c15246a488abd0cd22b1a75fc25d1d7d531e06394c6afef614448680512fed618e579854715c1618624c8456b0bf19dc70e528f8186033c17a928eb0bb42a41ff585ba50a3cdac2cc073220a0aa2c2bc37d1c716156b8991aeb0a73e0ca0384eca86b0d14a1a54d38686534ac1cc66b30714d8e17f8339183a4d8ac28cfb729351db62ac817d0ed94c5e119823906124c5ac27d289028613341d6839b1e5d61362a4854715950bde02882f69733609c3348b98ae835d045c5867115c15d06335866915955246338866b16a9132628484c88f8b0cf43e25295ae824a521cfc31d073e5242ba0d741213d4fd69fa89f8a4eb1b6c17d9274b0972e9c3368beab0932ae43388b1c94ff612454a854314fd61262a88545172d52a693e8bfd295240ca963c6cb258d611e24a85c8b08b19b45c558438d92196a02dc38f00b561063368667163960fe336866716a95ece11c82332f6560f65f1820315451276854849d1f6560ee2d683f8af7b4224bde583985ca1d7ac1bc629232d60d66f08ad70cd22c02438c871004542f617590bcb0431b9c1e5946aad472434b5194b6afff5ffcc1058058cd66012c19c27d2f2160c696a8454b05f2a8c2a58be2aa97423caa581c8b04b0b4cc1257f9954e15445d4573baff228ea984c49507f1132e28484a52e76132a1c5c38b006d4be697c9308b05b0e34946582b978613e45f158298cba197c2ee841a9bc319c43358baa9b3707fc5084c339866366c63481591bc1609e5f0866d1739299e7ba8a66a61f013c0a3438ba61e0e2ac12d08f2ab214d29d2cdb1010624bc9d280369f533ea4b6046b58d6a50aac0fc4812361186e30d844cae2b199c3378afc94cb28fc56c8a652e2a153c2a08a9295b3607c2a7854515b15d5ebab8a5eb047608c333866f158d522678a94891ee9608e561866b16f15d0636c86db2e8160865f0866b15dd5a8e02997f68ef3074408981710ef25a8ac0fca430a822912c0ecb730a8e2d82c0dc54d16b55c0eb818bcd979a15045dc57cba9c62f3c2a08bba835307fc0d44a4d949a080cbff57c7af8e5f2ac0cc66d0e21605e2eb94a0953b07fc1028a9c9bcb31b40ac8de4b02b0d0c57152778da649dabf7c3432fdd604e4ec854b145d60462a69658b01f0d0c17394af215e54043408b0c94cb19ac173885f215e29926c6cd8d0fa960362a697fab0170d341a88b0e99df159c33f92fc90a30e3c4288ceeb013476486281f30669601e02b804f043160161a194b8a77f154404493beb007600c0b4815f189d600e63681611bc95956373850907965954ae155d38212574aa54c39b2d8133466688f6ca383385c0ab8e9c85e704248e094a905e5445687e854506a24452beec9331475362ebe48b010cce2bea620d7dd13b124d66c58935188160060b18dd090ab0d0c42a57ff8cde199c579449d893a1722b54d6a9041e1722324c5df0c915f1ebe3866713cd5ff62eb95e5191e1982bfdc351069a2c0a526c6670cde2932324c92f0c92020c6d852aba5564c3c29a57f7afee2432bfcc68114715fde05280c71f155fd61cc86750822125c75b57f3867a282abf8c17f0ab212cc20c8538a8470374a1157ed895e5122bf0c2ff18fa0cd468b81b70362042a42ac33d159117fe2e685ff10aa17927e5d7e12fda2fba6bec5dd1afa5f3a324c92f0caa19240678fcaa6171b7c38f930b11415fbe1a28a4e871710641c543c387020f0c8d857ed8cce19b45d557b1af622ed42a28a8aafd70d341a88b04afd328ec51c95f314695f9e7ac8f0104b63b6aba5d74b1e4d086624b8675043142e633790b8afcb1b4c36a8a18afc718ac51d57e18cd2199c5d24efb9df64f3abefc3512e4d5f761018a2e94232844334866d14655c961a89724afb7152c5c757d785fe46246be97d6a8571b4ca15513fa3b244fc19a57d99cfe3a7c34e8e969f5310647d457d78d965f3c8c457d596020d1c55457d3973a13dc5c557d1850a5eea136c2d304d94f8636386cd03ee4f827e5c5dd1b623f2c34957cf8822467abe6c50907360f141fe552f8da61b545e04ba3aa5e28ea568cba30cd619a43338ad097475f3457c867117455f36336866f15a95f2ebe389eaaf9319ac3378beeaf8f19ac3378a32af8b13b41ee84f2a37f46fc2775731846608e4b9855818606055270ed1832f85376e20c918899a7376c70e8cd29dd70224ac04eb9993a096c6404da79dd6096475c4d8b9b4e058c0ae8d8aa31b19d48c657c38bae57da012c02513211eb610e87acabef56acafb8036a6d74b848d84941821e4daa1cfd289073e250249ac93518b1292652492a6af830b148e257b3a3125ecabdfc56108a93ce676881611be117eebdf85f90bf63ce2bdfcecb0bee3b5abded3951b615eee136865c9bf30b341424db18cba197c042892e83fb36c412c81fc9b6336c40ac8df8af730a6c19c57b7806600840a357b58192036410850d1a1a20842bc7c03d007600327b5c4730b890e7e262839f2f1d) (q (ReplayFast.packedGroup 6 0x5fc0c1899c8b73439c2f241818302484a28fc66f28550c060b6926e857718ec37481150bc2265415d82ff130e449437485d71f521d5215dc9950bae1ba408a8675212e21ec7c285b906021c9c39887192e4214f428f92b9212e21f44128813254e0aec333897f12d51cc618085b9132a175c08a85e1147e4eec15d968d30464a9a180d09710f63e144ca85d706021cc45268a508e630c0484b887b1f0a26542eb8731149b299ca0a47318b72425c44387dd0dd20d6408a841d1c1242841b290eb24fe075c16b867f092e0c74ab48f25127e250c9fb43018b72425c44387dd10fa26542eb81150cea460c36985e1147e35f439882bb30464a9c532830125691cc651f85b9212e221c3ee87311c1240b4bab45b9932a175c2dc8114932b1ba408a8675149a44543938faf132a0bfc903827d1b36508c8a7865f058a1104b4f4995949a045437491150e4e3ebc29e972120061b5c376887b1f0a21f441288130a3e4ae4635866712d626544bf451f94a2147a88aca4d0dd2045488a82ff12ba4a6288ad1150dd20d642f086472a75445608a83290dd20d642f0864728fe382652890fd069a3822526c6e90dae1bb4441885b022a4454393912f0a7a1cc49e181150dd24454393912f0a7a1cc48c6929506a22934b374731ae7a1cc29ddc9150e61445637485e12776449437485e10c8e0d64a9d8a3f27761b5c37688870fba21ec7c288830e661cc4bab9115301e4f8c55b553b863a5da29e1c865304e5d0a9ddc32902294b2618095c2a57329441a2833d19c20d44aec8a68a53360cca835125a6c63ea618e96849f2f52246c087cf0cfe620a704cb0f160e199c36b976299df505467793cc9b3709f4b1d41818506488204bc5d70cea155c4ae8a6308263c74af281970eaa09ec01b81812886126404b4c8984ea037a53bc7df2261299e33f967f2cc9298e04e83a92575290633f8f0693bf4cb470492b8922b5d7c2a58914932b425c43d87bb1f0a1b5c1a982fb0576576418b85d704962f624bfc6d716d629bc5b0856b2c5649bc0c9897e8a3f4a9c333851e92d725ac5b9495d84fa481c4ca895c92d70aec4d485d717c916e625685b8922b14fc52b451f9666297c59d856b0a3e27f2398d09710fa51549538667157116e66c08fe5064719fcab742bba12e21f43e3835b2c7a07ee33f8269244d045631d82bb0cee178439885b90dae290484b887d10f61f1c7c281151f2e1af48738a7d04d25dbc191959d0d69045684b88870fba17842dc82bb148243ac33f927f08da1cc43868667022a17d4783966504d242841b281d701e20acc34687d103f6277c2c68a53122a298a0fdc96d12d61d6a08ac70d0bc216e415d8a4103f604544efc2032141045693f856f212e21ec3dd88830f3e43ac2368a5311d229ec7b7824b0d164b24aaa82e9022a0c520fdd09710f61eec441879f0bc216e415d8a4121d649fc236873112da29dc58b8b9b1ede092c345966f2aaa0ba418a81fb03fe045608a9048857718ec2f085b90e625dc44ef86b52e4e5f7c84b8585110e0aec56749df8bc2277c2dcc63b0b71261e13e8f070d2258ea2dcc7310b72261c644866d211a1b5c84b937510fa21ec2e5884b1f0a17ac53e838d068a299a644c6770dd219b435a853d2249261e2dc87310cda423484b88870fba261c35a8a3f2e860bfcae149878a921544bef9495148d16e6398866d14e61ad42dc86d70cda4dd4376887d10f6212c7c285eb071e29f44c34a67a12e21ec7c282332caa4a645338fa9086929f633b82ff241209f4aea4a6795322974548986f14d91cc631d8c890e6219dc36b909714824f0c43e887b110e43ac3e38f850fba19fc53e93bb211a3e5cbd490e71e0e09a45334a7d9912199cc208a7d1b3658129e1c731046608e42a98c890cee1ba452090eb24fe19fc2b393a506065904a8353bb8dae4a9c7cb976f0b965a92520c23906925bb4bfd473195a23224bb886b50dae425c43e884b14824eecbd0971f2a760d4439853bb8bd60e349dd4a41a7865a44b92873093bf5dc4337986714820d44b3781ff13bd322631d96cf04724a3c1198efb047219b436b909726ea21f42e5884b0bd60e3c64486b5130e0bfc13e96ed183a5b92644d69105d63222b67c0a90b72156c33686d7212e21f442585eb071a144cb678bfd2df60c3c9ca9363147e621a2dcc66d0dae425c43e884b0bd60e3cbbd979f084e16e2c43c3590cda1ad4376855110fa43f44258d4d085e17aab52c2ff04fa490cb528c1d006606222dcd6910b724f0ac42cdeb2d0a0bfcbc84def922e37bc4244319a8f20c62c41c8a7282962060ff931a991319b43a68427191161fe33f9664b04f1a0494357cf8c764a9abd2c2691ee55e7e33692a6aed7199cc1353c3af4a15342a78a40983330649e156ed84765bb2943c62f250d4aae2ac92aaa84f5e9ca134181803a0602b53c6732d4d390629f979e8e6f1774be744a989521cda261c4c31c8140761a0901cab730cf4adc570b8abe5daa490cc7d1241208e2a28822abb70774aed4fab81e63eaa718c3731c6118762b2861ca1730fb4b854181819a06024a3d0b9128d5a9e06e96a6a9b7046ca6d587d85ca3e42b52c7592d4a106ac3dc50d0b8555162869544b0f3159cc1058778bae3e3235ac6b5213d61b61c785eaa1cb0b3c9024ac3956a26a456150b98102) (ReplayFast.packedGroup 6 0x138e54d8639152d13860398d5d07e20fac7aa8cad1e9510ce2888432893b138c1c9862b21dd10ce219807309c2584485d90930192095c24e86f51b051276219807309c201246e4849d2176584438083e1115d3726039843309c2424c85d80c904ae584437d8d83967a5f9c0af8df304b637fa457c4ef09d612b47ea44e183f2360c8ec81c4886701cc0fc84e10e4a012c7d98519253e030c06480c702064f2c2e1830f0612360c0aa86e508661394c2b9089050e37240b28f4c89c307e428884e1061e360c8ec88af00e6364cb0b9345153513862708a97153618e43218b3c915f383c4578dd09c1f05940b48c369b07360c0ab815f1ba1360e6c181651c252cf67ac816902ca057c65d8dd32c22385a270c6e30c7e173c380871326060c2418786cf14c213849f44a61a1724ab24a5ce7f04b639ca310c56320665494b6d84ab2d450e7e5ed824b1669061e7db939483072d241cf818714c2188404a81828c430e7c0c38a610e62060a1cfc41309210d0604a8730830f2d245a18413032212b41a0954d1fca18842b3838d167a46a48fc8b470bae065c3738187066251ea0c3c94b1e3a061c00e8e0e8683199c369839f109e213443b926506822aec4ae8b10967b45d48cf8b430bae2d1c4ced07928051886aa68fe503e2159c209867512964dbc3108fef25762d0c24180fd01be57947f68b46873f152c1cf8b3d06522cd24b5c23f046e38720fdc66b068e26740fd8f928d73490c36587588bd31af4bd290e683072c4435c85e9157502562ac8675082625ac93881830d92168c04a5295a2ea5a9c647499d868e4a52248c3a70ba2502433c91b122ea48cc0658491133a113c0289354a1b31b54a2346b98d7208ec5a146b992422c4417586390cce1ae4353867f0d022d1c4b4d6650bae59fa35cc96910e510be369867110961ec442f9321085e0a522f4c33f069a52543ea87d30f621f1c7c285e91ee653dc19386b9168605ac3908237047e159c95545e9869a52543e98f850faa1f1c3d8884b063e0a1c13490d902d64e5c35e86b92ac61c8433f85671e1e4bf45a19669163e4acca8f842f0bd14366134831f06b20b8c1a68559050e4364c288b1f02860c3c3388b2b181e6042a7bc66f067e53dab46c33d10ed0e7e2a0854516560e7c53056778bae3eea997c513265d590631785cd0c05466e1e586e7233558fe26f84e71f8954ae6bd952b27190a9eb2382a70b45580e2eb865d2d0a32624efc87d10f620947c289de8e0f1b9438353f381ce59aa6bdc45b083e2262614c7670fd611a4614935a98e700fc038967101d639d2622c44730a130fe972969527e61a4a616cc3f1af630b46398165188930b66bd9603185958ae17582e313d5586e17582e315c157561a889f6ab832374ad9449d8abe1272a10d80328410a8e15182eea9a70b8ca69556b9cfe37fc0ae8c92a1cb584c8724a4b8496292a9f4d56b2c36059c0ad8c4e9d7307349f481ca99a7566406c8fac98b3264462c8cd302b6059c625825b188d334e0fe8eb898b3334c0ad816718b156b63928f8eaaf74b5420d556f86660b14b1d553b8aba44baa5cc0c723b552d636f957aa8ff30cc49a899118c2097c12d8157188d515e6d18c7102b237a2653c05d00c6329a9bdc715067642d60e581e52c1511d623a8692a04b4094577501b9d9611a4769495592aa2722757d22f216a0aa2744c2e32035372e7448ea71d5e1a74743438b87860e2a6cbc2e31f210ad623c8580843b087415a904e9a3b34747138d1d24d2365a6e4cdcf1b9200349bd8dcaa84f5c8cb83500b8ad6402c4d15009a01248429f4c1e52b31402680489a28c031b7430053cb8ab6611a9e1c3ab25194e0633c85d12701480e2a785450aa22f0c5eb920317494eee2e897ba830f155c2098186a5731b7446b52b58ba2360294ec66b0c661a04a5c52958cd652e2948c2e7270d305e1108c16a4531774ae09832860319dc20c8e09128d05b61a6856b060205b4ad6522789064f2a8efc5cb244d40e6386862b207236ea0a0c563028252d4b1f514597ce15245d4405b8da6153402d44cfa28a46a21d9c4a923960ecc0a084cea24b4a74a575079a0f246a288ad84d2f2e2b6a30dc5610c365efa720d7a71c81428633a8fe508263822720d4271c825f6a7ddd443244d22eeb3b88ba8753020c03f82a8813b02741d496b89ecf04e4bc14f45adfe48a27a1c6673095299e33a841107323ada191c2bb0dd2299c4d28322901f0c74b98432394ce125c33a82bb1dea1ba415d831d14ce4a441919107041a082c2f082ef0cea442cbde94430c8e31d2191c5e10576299c40784f50cea15942e197012f7a18ec1914f3d8bae510ca504ef58aca026c9f4480f94ce0aec374880f134b4a3c18e97f52e61203e374831d05de299c15d85e125223eec24b89a504160834407930d1e85203e79e8ef5083a17d42eb9443032e489c7a28f67081a4014b7a8461101e52024d2ca671f76125c15d85e10b86159c33a85652e022694bde4fbb8a1a299a04ac6751f76196c8cf809521b93826c0f865a94cf19d415d86e9291929962088036949b05ec6d8473192d61b243984a3f8cea1594ae791df08225cc24a3c5592662251a2b4c5691121267633a840d08ea3ada4cad1d909d90f0e1e383c292ff4e249138283006d25ae20994568e6315942098d8124e2)))) (q (q (ReplayFast.packedGroup 6 0x2714553823b12422d1c30a8b650a8e28e45ae4b65847628e45b74615968e18544e28aa71242607451cc09f2a8619f451c8239046619fc9d24b4784765d9cb998615938a2a9c38582eb0c72027c20992bb0c2a0e34913459f938a0d241a5859f157d2a9e5538aff84764d7a55fcabf30362d3a55fc5472f252a9ea589735138a24841a88359154e599c29e926d0bae1b8c31c8643262e3caa553cc9726712a6e9c38a9b154e0d44a2d4aa7af9627145d6823b29c2027c33e870b0e1e09f4b4f82d706ca1f543e9884b1f0a439c2f2823b0c72538254dc53d138a4e1c5d6867d0e3208eca70809f0e161c3c53e834d1536538c2a3853f05d618e481693450fb22a9c5d84a9ba70e29f44e28bad069a14f433e87190476538404f870b0e1e2a6c5dd82eb0c7240b49a287d9179a2a9e39986a70cfe2a9cb324a9ba70e29f44e28bad069a14f433e87190476538404f8541179e0bac31c9345154e2f34c3f8a9a954f09dcaa58c991de61bec7814a9ba70e15045e789c5175a29f41a6823b29c219f495b95f3179a175caca82d7138a2eb411d94e1235e18e4993838d273d29f65b2952094e72afc2a38ac094731b7c38783530e3e422c44f49c59c2a0d44a288a730e1e5d3c81686a98fa63e14677467b8e4e4c1a095cd5320da4c64886812a84db2a6ca7441fb84da08ec0fd426d8cf607ec1368aa7068a477c5bf8bed17e2199c4ae8bdb0a8a578444f86a88cf707ec33d86d304762fb233dcba903f62fc4334826d2ff2477c5bf8aa7068a594c7c2827d0cee1aa433d85d101925654b8346a983f609b4553834523be2dfc5f68a7d261a50aa0fdc26d154e07ec2a78bc70a8a2f6c25397f9138a5184354813d125e4282354c26d154e07ec2a78bc70a962f9c99797f883f72bfc1368aa7068a0b8c0fd8ba90d521f543d88eea8d530b8c1368a39154d07ee57f8bf105de07ec5f682e304da2a9c1a291df16fe27142dc86d518122f1c187979a8b7319ac49994c51f2507ee171826d154e17843698f9103f62ea2136c26d17ce2fc48178ba9090a2d1c2dc8aff05ce0d0c3548bed0cce1b4c7a6502f84da56127a6d30d24b52d1e3548bed04da271439395ed168e0e349d084cd8ac6050c2664b4797e209b45f386a9261a2fb433382eb23be2dfc39395ed175258b44338f8510d2212c53e93768d532fc41368be723be2dfc11d8aff068619ac1738b471e1e19fc7a68ba9090a1aa4aa488729e9b19cc136948c968f09a45f8823b15fe19ac1a1867304da1c9c8e18719178e14f436a88770f6a218a2dcc26d17ce477c5bf91450a7e1cc45ed43b385fe05ecbdc95a084db09b411d8bf115fe19ac1d982690b710ece1d98ba923be2dfc13682ff067205ec817841130b50ece8ef8b7f17e219ac17f83b304d2481419c834902fe2f6c2a1945d0daa306c5e343b397e219ac2dc426d97da0ecc5d4866d04da09a49818aff0b732d1ca69426d97da0ecc5d4866d0da6477c5bf82ff138a481419c834902fe05ec5ed854328ba2bfc11c95b70cee24bc13643b397da57b45f8930d0e26199c1d983491e9a2bfca4a94d30faa1f4c134884b1f0a16e27a6d1df16fe0bfc2af89c50472027cad09303256e307411982c51e994c0e8ef827d16fd0ece8ef8b7f17e22fb44e2859f240a4eac5ed8269050605ec0bb83b3178e15049818aff047209d47a653038cce0bac36983431f250ece2af89c50a0e0eca5a3c351168d4bf609f8f66a3bf477c11d834d067a477c5f8902d0fa63e143ea87c710962fb498686670bca19dc2f451df95fe5af43ea87b10fa63e145f8886304d2477c787867f282a2d1a8efd6bd0faa1ec45f8886304d219ac17187d90e66212c19e8bed261a37cc21785e50cfe477c5d452ef9816596233dc67b04fa4eea739c2011ce549c6369987c874306141d041fb97e20b94335834717da4c34a1585cb03f528e66fd8a38a4cb366c90482d32b6d460e8c19442a3f313a427584b1223d46a617f963aa31f0bfcab751719dc63c4412c8cc88d2f1c347c386972a0142e62979606a0f31b24365812a8db31b64a53942ea06701ec8c74795abae1e527f7c69909153cd68be83bf1e6a17f47644fed8a3a57fa7a7d19700b219cc11b94591c393d3624997829e97584c7874f2184760bba78ec6df062e558480a4e7389f2402270bc8a70fba40b2709c86929d937ce33794ee9ba318f4c1c4dc9aa7a462a6c1c2e315d53536b128fa70b8133a6bc78070995b3294763825d1e55327e74e8c6d04ba39ca59ecc9f167a097c12e8ebc967b324c12d8c788c4703e4a1c44e381de03ac74b44e180c601f4231906e893b0df481144338e2633a2024c04908660c72024c0731a9a039427083f107d63c9478f8043085201246e293530e921d3c83587e510220fd41ef8f2b1e420dc424e404987e23c940398d4d07d63c7c214804907ea0f7c7d98f2b1e420324080845d06e23bcc35190ef101641ac1e085f504ae58e2270cf2702ca057c6e296111c1510ce21984e10c5223fa270c04b1f66040c219807309c22cf41f083ed1e4e35347928f1f26fe3c82270c3f51e5510ce21985f50dc6012cb078fb30c86040c65684e32a220f7c7a792ef0c461384364828722a932b632186e307aa45c2271c643232e54a432186e300e607e4656870109c60c3c19d4cad8c86583c37183df22e1) (q (ReplayFast.packedGroup 6 0x3b241f48ed09cf303f476780fb1d765aac76b80f718ee0eec70ac5f52d29236607c8e7100c603f4767845f1016201c8358e7927620b22306ced30c1a23647668e151a4a39e607d8e789c2b3b4c30688d91d9a385463b81011cf339e475d4e1591b23b3473c8ebb020a385273cc2b3055a2f6e5ed8ed69c2b236476680bb01fa3b3c22f80e11c2a1cec3a1882f102239e27a6c1951c5d3856738803b00da3d3246cc0fd1d9e117c70a880b10121cfc3f7874711b23aec07d8105020234947388c7700763d369f796c31e99236607e8ecf05620ab47638eb11f2e349446c8ec907a64584817c3d518ed23669c691650a3614740c888d91c5d3e5e16b80f718ea03f476783d3289e3b2270ac0fd1d9e03842448421083e349476480fb1c2a3aea306c0fd1d9e3b4c22f84931a4a03dc07d80f91d76183463b8e7101fa3b3c07088c902d23d368c98d0b89b23b42464c05d1016201c39f82c9000601c2306c0fd1d9e5aacad38ed71daa1834b4a449381fa3b3c769845f01c201dc4648df100be078424948c981fa3b3c769845f01c2032c06480c3119239c407f96b318ee3aec02e8d0b135a3bae8ec8e2e9c2b569c6fec3d31da9342e07e8ecf01c2201c2449161085233ce1e98ec897e331dc01d805d1d7601dc07e8ecf08be03840648421214e12241438289100e3ac44d68613191e38bc1978ec691933b4c0eb807701fa3b3c22f80e11192124e42294ff100e146c244841d0842124a464c1f901fa017463b83df1da2170c46481652c2236aa5e6cdab17633024766449389e23b32233c19d209a565a081c71b1d8d03f607080fd0206349463b803b0926119c0384a7da72a3ac2233c1071ce229f4233477989ca3b2a233c73d0e8e1cec3b9810318ee041c73880fd1a4a042475d80c908ce36ac0ce91f1267a0a1c1b18eb1191e088c763831f1a1644a471744678ef21cf43a3873b0fd6119c76b810318ee03f469281071ce2042475d80e1018e2f345d88ecb17e20f9476493931da6302499e8bda981306440ca8e2f02364d925f8c73d0e8e1cfc63b805d07fa3e9c32b8eb12cd64cf480d81950a5e38ba5f6ce3517cf0a245edc6571d612ec6081810917612f3608181091d9a43c47658bb187b231d23bcc1071ce21de41eb8ecb0e761d9c24984671dae040c63b805d01fa34940848ebb1762118c80d8ecd0b4e135c6f8933f178f4ca47174bb18e761fac39f93f31d622eb69828b7f8cae3b32249c10318ee041c73881091d7605a476883ef22c1119e0818c7701fa349401d810701c2124c7688b7f1da6119c0388ba989ae464a233cba91d9611ac5bf8ed302123aec159810318ee017407e8d2500ee041c73880e10e76119c42281d11c5d2ea62498ed116fe13547694b7f89263b445bf81091d7619fc0818c7700ba03f469281071ce211b40eb92df20d61cfc4b7cc7727de464c26c8f351d95124e0848ebb0566040c63b805d01fa349401d8077020e39c407096c30e76124c769846d03ae2112249c0e10212040c07e8d25020e39c45bf8ec918ee00ecb61873d0e8e1cfc0b4805d1d76119c717819503a2469499e808b1fba4b7c7668eb1050e36ac23580551d961964328896f2729119e39e87470e762dfc76481091d760acc0818c7700ba03f4692803b00ee041c73880e108ce5a744228ec703a637c40908493084a3b342979217031e064499e832f1d61124e047808d051206446fe8eb088cf031c06480c308d6119c7658ecd25a614bc2498fd496ff042475d82b3020631dc02e80fd1a4a00ec03b81071ce203841e78ecb08d60f8c76896c30e76211453ec1d703a2074c7698a739c5e37c44e2c12123411de60eb81d31da61cc626b8df08d5339c463b919302c61e5c6d5459f8da6199c44645858b3e19d43bc8585050e271438786a90e620d4436f97cb25222a9c1b292ff2e061f5433f85d70f6254dc32e46a98d5229cc3bc85850e1e29f4a70834b0dbe0b8c5b2d021168f21e497f4a738ef21aa453e834b14e63c540b587790b3e1b7c2f086750b0a0a1c4e2853d0e1e0b8c97f867f1f6e5ef2539c7790b0a1f1c3ea87f28d531de42cf85850d521fca3bcc59f0b0a0a1c4e2945b0e6229ccb998b65168e19d43bc4a73938a167c2c2828728b61cc45394b658b0a5d9c173859f28b61c2c3878c8d0c5617344258cf310d2021c33a841326ae1ab25a3cb270a8e2ce255fd44d276d167e2c282e3175a0a1c4e2853d0e161c3cb9a859f06ca534c3ea82690f621f1c14a80871ac22afc78a816b03960bbc1ac8aff861e3bca553c6e106a21a0497f4a7388264a523bcc4132ff91b0e33f8df28c2b027c95d8a391b025a8436586c31fe516165538bad0a361854ad28a730b0a27140c8870f2e6a1b6c376887d10f61f1c3dd8921157e0d2c93a8f751e2a232c3bc966e954f1854539867d291a271254dd09724ce0d3443e888703f21f1c3ee94eb06ca0b5c0b59557256d16164e285852b4a19f4a4645858b0a2eb411d832329c116162c2863b15fd161611d8323138a1cc4b99858519de2dbc553889e94e727149c391150e6229cc54d85672f3a3f943648f969537185454d86d7138a4e1c88a873114e60d34390889f0f8e5224bce4a9b95c6151c57a46158c2a5e74c31870f138a2a6c88a873114e60d2c81687d5154f1f1ca444a3982fa12d4aa646159536) (ReplayFast.packedGroup 6 0x10f61b18eba869f075407d8d2500ee066c07e8ecf01c2017401d842d1da2165c0b496c30e761d043b388450f220adc1a7914d225a404471781911be20cc48f040fb81f603e475d83631ce110b626a904d1d9510ae1b18ec685170f4c63a419b833609be69280f91ce203ec75d83632a7a3b1a0cdc77d18ee1eac768826f01fa3b3c1458ec903363ce49bf877883370a2c764819b0186032c13780c9106639c468f8ebb0efa31dc07e8ecf27de38d439d874305121f7c4088eb121b63b5c32b944f1d990a2e0cd80c3019609bc06488331ce2347c75d877d18ee0a2c71a828705123ac402c93950be245821c3c45b1d990a2e061826f0efa31dc3d58ed11e72059c6d5811909ce137c24e419b8186032c13780c9106639c468f8ebb0efa31dc03b805d0ace03f476780e1180e1074210842b085a10a47668ec906f642e471783871dae1184159869d087a4fbc39d87f7108a1a340ed86dd11360a2c0cd888a887b1df463b87ab1da23ce40b38bb11b550e1e20e826f01fa3b3c2108ecd08523b241bd90b91c5e58941c3843d0186032c06488331ce2347c75d877d18ee1eac32b8eb1055a0a2453b82710f4e1cfc8b093ef1e7247545d8c0c70f2d29de18f8321304a3b1a419c77d18ee00ec3d58ed104de03f476785972d8605a439e87410e861d1c3c88811229a38bc4198ec914ee107421090e694ef03f476780e1018e4d4c04684891b56116c5d848338efa31dc3d58ed100765b0c3a188110e7a1d1c07e8ecf0b2e09bc063842922ca35ec9a98bcc8efb1eac768826f01fa3b3c07080c701ee03fc6928e710b2e20cc76484290efa06440ce81951b5638bc6048f1b1d9a146c22d8a7727191df607b8d2501fa3b3c4198ec908521df476587ab1da203fc738859704de03848b2874b0e9e1e444088489017a457c0af90a189ca37c2419c77d07aa3b2a3bec0f71a4a01dc07f8e7102023aec3d58ed104de03f476780e1018620cc764804d214210742108ecd06f60e1cb1290b90a3638bc0ca81d10efa05c408681131276139c6f8477d88ba018c3be9057102203041708e8ca14303f4767845d01fe39c43d58ed104de45fc405880920d61fbc3a38f97000e0ee27cbc0f71a4a03fc73893531b560384063808d214206440ca851b11b33c6c717483381fe39c407b8d2501fa3b3c21496ad22fd1eae07e8ecf01c223647658f971a4a1eac0808ebb10663b2421483f51daa1a8c8775145ad5a1222419c3eb0f573e5c69288d91d9609bc06580c9018631dc8a28e711a3e3aec41991610f5639c407e8ecf23be46643a451df8186032c0648d1f1d7603f476780e110de0b94877d6ad21dd4666835934a9067030c065826f019223647658f97228a39c468f8ebb18ee349407e88331d9d451663b80fd209a3b3a88ace2f21cf589c76650a181c2031c9a9808d264a2f327cbc26f11b203dc07c8ba91f2e3b2407d908b87d231d2826c4d71fdf19346f84f9781ee31dc76580e1007e01c439d80fd1d9e2eb63f5934a92df03ec63a48d989aa09ba44ec4611fdd09be07e8ecf1da609bc2c7858b1ce23b4407f810518ee3aec3068ecb07ba4582306c0c70192032c07e8ecf1da6163c7388e591a4a03fc63b81051d76162c768860d106710a476483e922c118363068ecd018e032406580fd1d9e163c7388e591a4a01dc07f8c7700ba041475d883305123ac432b8ed70ade4fda419c0c70192032c07e8ecf0b1e39c472c8d2501fe31dc0828ebb0b163b44437874920d645849a587ab87d23b22306c0fd1d9e163c73881051d76031c06480cb1cb2349407f8c7708be0dd430691992dad183607e8ecf0842038420387df100e0b94245426f81fa3b3c769860d1d96227469288331ce203fc0828c771d7600ec10d8ecd17e20b64853421b81fe31dc0828ebb12de03f4767845f01c2086c24488090e8e2f9c437421b820a3aec03b806301fa3b3c22f80e1018e10a432b8ec91d620ab410d90750f561d4c96b81dd11b1086e14482ad00c609bc10d8015254a4de49f981dd03c238bc0908df0906701dc03180fd1d9e117c07081d710663eac164906f100e3e5c2448c77085204047648ebb0d462dfe1f68ed4906725bc07e8ecf08be20cc63b81011d760ab47588b7f101641ac5d64b7f81fa3b3c070848908422dfa419c1d701fa3b3c22f80e101963e5c40588330912107421084291d9a3b24b6c92e09f2f01b40fc80c70e7e1aa49f74e159d9a26b61ba84212d9125be76b89ad1d7604040828e7100c603f4767896f0d0e225c405868b17b741acac3496f98ee00ec73881d71dae01dc07e8ecf08be03847d582c920de1a6439d906b1daa5b0c76883e912dd26b603b806301fa3b3c22f80e1018e0accb558807108a26b40f088d99c5e37c40908154913b183476580631da603f476780fb01f23aec73888d91d9a01f444e8ed705661a747d5489d9d9a03dc63b80fd1d9e3b4c5ed889d1d912f6e6bd88090fde513a44ececd01f239c40eb80fb1d7603dc63b80fd1d9e2f6c75882ad1c2a22725edc05301f603dc14d93950be231d246cc0f91ce2075c07d8ebb00c603f4767845f01c223643a1873f102259acb558bda9cf3195c76b48d981f239c40eb80fb1d76018c07e8ecf08be038446c95a72d563b5476b86571d6259ac7cb906b1cf13e5e07c8e7101ee31dc00383712d86))) (q (ReplayFast.packedGroup 6 0x3b243b7908a850b0a1c853426f89fa2e8a117c0e91a4602320cdcd2508520e3424180911ce204040cd826f232208ba137c0911ce202ec63b842904de0a1c8e6874f102222642c18cd284df024473891911d8e02ec63b805d01d201dc000826f032245943a282f105561e9c422426f812239c48c88ec7017631dc02e842901d201dc000826f1012201c3f782f10556211430981df03b63b4ca278df11c5e485c766426f9132160c868422f9d8e020404180851ea638bc758844f0642253a0cdc10118ee3aec692819b043710a43a487fb101621bca4082891dae3ac432b96b11d99066e75d8c77012239c48359161033636ac9a58ecb22560f7479c419b82ce056476881959be24d2c26c8eca8203012c07e40bb88c2117c76b8dc71da50246000809118ee02ec6f88157217636aa07ec0011f6503ee21490e88177024463b800101763b541fa80fc817702ec0488c77020203ec1f88ece8203024463b800101fb3b440b288611b5503ee07981ed09b20fac26b8ecb1d923b4c80d934b0b1e41ac40595a7112e122475d8699083e3b5c3958ecc8177024463b80bb1b56059476883eb1d9238bc6d5819309ae3b4c1f883df1d9e406c079858f06ae03de0398d248177024463b800110c102460fc806d02d2464c76884d9012201b40fc81691da22ea476981631b56464c765901b01ee03ec05d97ad098a3b2401f81f31d8e38bc03c81d701d601749d580fd20ee434c64c8d25050e0adc0ca90d681fb0dc403c81d701d6017475d82b120a502ee0f980d9019a3b4c0eb811901d6064426984db093a3b2480d8ecb0232134c26d80bb1a4a013c49d40fb80da07e435440f780da07e48ec9192818301dc1428657050e3b5c04582bf20e102ee763803b00ee0174000917d0fda41ac3a3906f01160ac414382f11d7502460b1877880030004137408f80ba01ec15682eb1f55000607d8ed3011e39c407e8ecf0b1e117c07080770182122440488070e8e02ec046800100760b2463b91051d760b6c04840bb81ee36ac0478e710176031c0c8819511b1030607e8ecf0852030476440f781fa3b3c07d8ed3011e39c42c7845f01c201040ce83571d920304a84808c818302ec07e8ecf0196107421092e11d99023e07d8ed30336032c06380c91cb204146928ebb018236ac07b8777011e0a1c14481011d6238bc0ee822f050a06640889148811f03dc3a480c70192032c72c8d2501fe31dc01d80bb01fa3b3c07091cd2dae023c7648ecd083a4b8207bc0c11b56031c06480cb1cb2349407f8c7701f63b4c835873f27de05640b38df11da21364765860d260a086a060c30d033502ee28d80bb018238bc07b8d25033236ac02a819b0a3602ec0608e2f01ee34940cc8dab01f63c340c886cb0d8e114a07bc0fb03361b3428d80c10a7638bc05d80c301f239c40c98dab009e376a060c19b01760644a5c40bb81fa3b3c07d8ed308be038407b8d2500ee139c73880ff020a31dc75d805d007602ec2c5860d1da23b2c24984d91be20304b148e2f02020cb40458ec70d421d12060c03b00ba01dc82b874b01820b64045432d820a3aec07f8c7703360cb408081b1111605646d5449381f618347658ed301fa3b3c2c58ed103c213646f840bb89ce39c408280ff01ee349407d8ed30efa02ec2498bf11d96086e10d8ecc8efb038407e8ecf01f63b4c22f80f71a4a139c73880ff18ee041475d8573007620c441a8747101a022c172848c89cf03dc69280fd1d9e03ec769845f0336038406381f90b1e075cac08df106ae3b242b988390f2608248c9815f09cd0d5e214950922c903de0cd80c72b0203f476780fb1da603e4738858f01ee31dc0708df1232643043c7878b0e7e30a4639835719e63b2a1a7c42106f63b3208ed0831c5d04060cd86cb0d8e1b34064828705121eaa07dc19b01fa3b3c07d8ec9023a040463b96710e761d043a187eb0ece1f7c3c8881126963b2c26a84e51da237c41a7933f1d8e38bcb3981df024e36ac3be8e711e12146c297938d1d991df62cb912d1af606449e98ecc8203047407d8ec9033603f476780e1018e040407b80ff0efa3aec6928e711d9601dc21484d509ca3b446f8859700be074c23393f71b563b5c3fb87490e961dac3c8933f218238bc0c891da8fef066c36380fd1d9e45948e68191032a0a247178eb12cbe4e4208ec11d01fe39c43be8ecb09aa1394768815f1be11df607d8ec901ee349402180fd1d9e10a49a587ed0fde1d1c7cb411d8336047407d8ec901fa3b3c63b877d1d964d2c3f687470196031c06491931cb2349421491de8efb13542728f3881f703f476780fb017a117422d8ecb1d9a0f4c26a84e51da237c41ea8c771e72032c06480c30efa39c468f8c748f574b74758477d98ee03f4767859706ae1cec3a087670f22053499f912d021a5b1c717435798ee4fbc4b78d2481f703ec0cd80c701920bfc1ab434f83364cfc90f8e2e823b048c8d040fb819603240618ec701f634941a78e7101fe347c75d82b1023a3b443be87a783b6077c71791d91be11df663b805d00ee066c07088450e764fbc0b38779861a36aa08ecec70186032c064834f1ce2347c75d82b101f6349407f8c7700ba01dc0cd80e109aa135c7658df103be11443ad81590fea36ac9828225023a4a94766434f869e3b1a273c3eb1da10d3e1a78c770202) (q (ReplayFast.packedGroup 6 0x218463b805d05ba225c244841d1bbe349403b93ef0e760b8416442dd81e6024440588c90e7e4fbc69282dd05eb41dc75d4211885a3b44767809100020bd4769858b08be084473883551be2218463b9671295a1d0c0c888110f4a22621aac1d701e6117c2c58091091e15cc28d83551c5e044c99f90ab0ee2064440887a509110d56048811b0d521e940c4848903de202cac88ec70ed60d540a746a9832206dc1ab8d24891f03cc0488835107220343c984890d524302108c00107060bd4769842d1da23b3c1088df10b160e3409d8091267e1de43b886111d9620843a085032ce231dc1f08ed52a223372108c00103ce218410842f5891e39c48548001091e39c40f58ecf042331dc17a8210891f0e342168001091e37c443084e507f1123e247877d898a31da247cecf085a3b442cb80f301220004b3887410e861e4440890c103221e9444c848f08c20bac76b90f91d751aa60c887a487773b541db8c77012241ac39f93ef00e234940038c75077617ec16390a2885b3b3c00086a9085a139a3bcd675269510b63bc8ec91ce203cc04896710e8620443be87a5085a3b4c2c78d7e8f4b000420e84291d1e34923bec0910ef23b24b3887410f2239c40798191234e34940db8e2f03a208242c7842d1da51de673880f301220fac1e88c771d961de40c8877d1be2135c76981d70b1e08243c892ec8efb0f4476583eb0c9a31da3bcc3d11d960fac63b80571ce204ec0a381191fdd1d3e63b80910ed61844837874105564fbc69290a318e91aa6767813b012200043548ec900ae0fac1e883e918ee3b2c3a7911b028e3ec4769810d1be220f49ad474f9daa006c7678c7701de02440c881bd1a4a00ec9f7873d0e8e0234927841d1d9a0dec90692ce8d531aa48548c768d53024400096710e761d9c17a821103ce0794350c2d91be10bd60488191037a469c69242e185560b8417a8eba8c1b3ec46f845ab8122111421c8d25055a3b3229dd055260913f63a0881f09fd112e04892ed0c9a1844738933f1e1238ba1fbd5e7070738bc0d88214865b165c2c58e711da607ac10b413b87061424768844b1d9e12dc048832d1d960fdc09d90c907da31dc9768611103e13fc2cb858b1ce23b4c0f581b11c5e4cfc0aa8df087ef112c2848383065a3b2c8c08ed11d9e12dc04880011d1e34941fb8ec907da31dc976881f09fe165c2c58e711da607ac10843f7a696010c21488ba865b460476784b7012200041f083d318ee3b245fe90c9007e59c42788e8f0e7a3b3466387e306590e0e284844b23020fdc1d5838329461c1c9868ed487071424225918107060fde7688ecf01223b242008bfd07ee13c4766841f141e165c2c58e711da607ac86494d889cf42ec63b44db89b659b451a44db8c5a5f8a262c0012175124eb38841f06e64c4439e444b8896124c7668ec906e612dc04893bd03863494021842507221f843f487eb0e864c149f78ecb093b0f6c63b4493a302114e000844e88974604000844b089f11bc24f444b87ce31dc8c08001079e3b2c2628ed1096e3b342258ed308e6127a225c3750122416c1568e7108873acc692432d86e60e4216dc2ad18ed0b6699f8e2e855b43c49f740c1abce37c2048c0911ce20ab463b82db01823b3c1f780911ce216ec1568c7722c2334c75d42ad8122441c73841bfa15239c2081c1031dad066e8e48df0818300040df80911ce2066c10780c100e6024473881e71be2030463b8f3902b216f46d58eb31f1e417a0cdc0c100e6066c76580911ce200040df821103ce37c40f28e2f00f207a476381cf1fa65ed422e8063018231dc07781591b563acc8de841d1d764fdc1588ed720de1a4c83593d0837f03040488e71000206f46d581bf18ee05646f881e7042e03040488e71037a36ac0df8c7702ce3b440e080010b7a1c64156844b1d910ab606080911ce206cc71781bd1b5606fc63b81671da216ac76985bd0b060ab4766851d2a550ab60488e710182070438c81bd0366110c62241bf80e603020cdc0c100e6030424180911ce231dc0cd81bf1b563acc0de905f0cfa419c79c82ad08821c642de8212855b417c7598889223906fe0df8c76833703040488e710002066c6d581bf82b2059c6858df0833706f410781e707a23ce2060c19b1d9203042278c771e720f4469280911ce206fc0f28e2f03d63b4c765832d1d9a07a476382ad019a02ec07482d91d8e38bc32b87a51d61113e0cd8ec9070700043b7432d8842353a0dfc0c11be20ab40cd8ec91a4a024473881bf1da23ce463b83ed1daa0f5419692491d8d0cb6765801b0176017c074807703be0cb47698dc71dae17ec5ed96e0865b3b2c074858b05b21cac70a42d98e363b5a0dfc19b1d920ab40608df100be349407480911ce200041f58c7702b236ac8c88ec7041e566446e8191037e16ac2de8e2f0e323b4c089845f0706414476686511d6103060488e7103ce066c76487971b56030426c8ed102ce40ba060cd25012239c40f387971b5601048ec8e2f03320ab40aa802b017603a4765806305b2024473881e70f2e36ac02091d91c5e06640aa810d00660074018832d1d8e076c8288eb10582431c060432d83ce055401594231b6d0c86163847b22190c369828eca855b066c76480911ce200043b78c77055a0b6e7688f3902ce44ac6d542d9a63a3b32156c0010336) (ReplayFast.packedGroup 6 0x3b344308c77295a4fbc769873b0e82168c3f587910412192c05e8f348087010c048800105c202fe4308c76811b06c473880b11be2010c0c880050b06024405f841d011a1d2c3c8820903ae110a05fc1b11ce2010c0c880050b06024405f808d0e8a1d2c3ef8791041202f40eb8ed325a65abc76640bf88521094767813b1d9902c600280430322024405f87f10e9602c48b2808d1d963b3c20e84251d9a13c428d813b1c5e07643fe413b83224b4c0d88ed31ce252b424e40bf832200142c180910c221e4499f90c11c5e06c473840b186e2010c2c1809126964e4c1dc93051d9e3b4c05e846b1d9a16bc76b8e7122f60a1ca0d8be71d7500160488001000a02fc76481c302760644108841d0876349402182e118ee0f6c4308ecb1be202c404687490e8a1dac614933f178e3b4a058c005012204ec0c88211083a070c21d8d25017e3b2402182e118ee0f6c765800110c237c405880e522fa39c43f881b10c220b62170d3ef01c6468a108c00508a6070a09dc1c3000a000409d843b1d1d04ee00084e71a4a00140e1846f017e3b2400082110c520f647658371093e015404893ef0e7a1d1c07180bf1d92010c09d8585180e107471a808d26460a1c1a385e10cde4e54758828904c21e7439642119a4a084400e8031012202fc00281c308de000424f841d1c6a0a1c8cb8240842304ec92341c382760b8408c9247017e3b2400082e110c231dc01f8ecd012206440e18d2527de038c21291a283870b841088ed109ae3b4c766800507ae3b2c23183ef1daa00044308c77017e3b2404881c3037a06dc7388e2f0a6e03ac28e91e90c662892108c3831a4a04ec170842d042200041708861017e13d41fe83831a4a31dc7648191037a39c4a56844389ca3b4a216c04f1f610e0e000813b05c2218405f8c771d923b3404891a503225eaa108c00105c2218463b8ecd000a02441ec8ecb04223b3400283d91d96118c05f8ec900020b844308c77007e017403e807f070606440de81b71ce238bc07596c3295a074439d8ed3108a11cc0fa84078556037a1c1c04f02763ec4170cecd017e3b240028091000237c41c183ef07b20fcc7688ecb18ee00fc17082ad260a34943f887f51d1e18443a1841d267e5b0c3fc8e2f1ce2146c0f285d8870737c476683831da201542034383800a02441f883d718ee3b2c15693051a4a1fc463a8611070641da203cdf11d9a02fc76480050122101c1ed8ecb260a1fb43f887470c224cfc717842d032206c40db8e711a4a010c072934e885b024400283db1d964c143f88611267e38bc09d95ee880f37c4766813b012231dc17083f70e761d9c99f95ef1c5d0fde63b809127de31d483b8d2485c302fc764803f012206448d28d25037a06dc7388e2f00ca5b0a05fc00501220f9c1e78c771d9602fc6f882e11d9a0ab49828d250fe24e743088383836e0b62170cc771d9616ac22940bf800a000405f8439089d02fe00283cf1d960f9c63b80911d9a02fc17081b704210b86048939d04230ab469240bf8276046402b8147000200141f28ed5003647247388e2f03a20f3c7658ecd08c60f9c63b80eb07c63b440488191017e3b4c23981f501be0aac3a840bf8a764b02002cecf085a3b4405f85971ce244ac1088ec90122001403f8085003634947668ed507da0f4c63b82ad1d9500166f88ecf085a3b4405f85971ce2001476982111d9202441708ecb07060fb463b844b25da146c308933f1c5e14bc76687f9055a107422143839be210b476882e11d9e02fc2cb985d1ce10d5624080de85c33b3c1088ec9017e10b476885971ce20d5422e80bb1d960f4c1ea8c74817f08447648ecf017e44ac6f882e108ba116c7658ecd07a60f5404280bb18e90b8605f800106aa3b2c17081d907050d560028ed303d608447648ecf012200041e983d508fa3b5463b801b01de037c15583f685c33b3c0488fd105ba1cec170979518ed0b8685480bf84223b242168ed11d9e02440008e71017e0f541f688611d963b546f8845d0c0e074c15582dd100e569c9d18eba85bb1fac3b383b9002641f205fcecf1ce208447648057085a3b4463b80bf05ba0b8469242dd81e60004747841d087e3b3422d84891016202439f87ef2d86001e0038406817f31dc7678e71000a3b4c1088ec9085a3b440488191033634940db8e2f03a2457c05f95cd1be1066e079809100764fbc39e87410e8e1e44046924f229a107488a40bf832231dc0028ed3085a3b447678091036e38bc0e8915f0f2213949768eca800b0844764842d1da23b3c00082dd032200146f8886118ee066c05f8e7083370004002819a817f162c04892c10f1e1e4c3c8881d10224bb428188971d9618f46fe400585ba0644767845f085a3b442c582111d9202440f0848f18ee0d543b386a920fa39c400280be891f10b40a485670422123c76442dd9d9e117c2168ed10b16159c1088ec900ae04ec16e8e711f6237c4354835518ee123e1ea84ea86ab02441aa848f1bfa3b2a354c1e101221d9c417933f0ae638bc28d8f08891f03bc22f858b100e2064246863d0a050d5607781e11fa230a49d742dd9d9e117c2168ed10b16159c1088ec900ae04ec04880f303ae0b746f8805f119a57bc2758e2f07a60f543a7933e85c304ec04895ef1e9a274216ececf01e6117c2168ed10b16084476480910002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b2404880652ce1013e0df8e2f05b61df473880071d92023c7688043000a160c0488001031a1d043c8914d1a4a01fc027946d1d1e051c25497b285b706fc717809100024cfc308874109ce086e0038ec90086001404880012ce24fbc7678d250b7e51b47c78e8e837f001c0478043037e3c245fe9246837f06fc0478ed1011a3b2c0038ec9008600142c180911ce2170c1ed8c77031a1d0440f84ff096e491a0dfc007011e010c00291dd0f86491a0c6c03f2d850236002808d000e55c2046c043011a3494027860d011e05240c6800100860234692946d0cfa0edc0038ec9000a024427585750af617642d18e2f0ef23b3a046c08f076e010c0028583012206fc767808d1be213ac2ba857b0b5e3c6c738821b1c5d02360c68005000e021c2ae808d0cea11520c6c18d1d9a00040218e8f1a4a024415684e6831b00040218e8f1a4a06fc76783b7000a160c048808d1be2063480d85af1ce2086cb2e8e2e843757348a6408d800e3b240218091273231dc9f7873b0fd64e4c76992170119063600080431d1e34940df8ecf000e3b240028583012245f43f887f50c2220d43a1933f27de38bc63b811b27a60fcc76981e10ae6146c8cb9885031906fe0038ec9008600142c1845d0f4a03a48a2403b81220ab2003c0430122001c765803b1d9e4e7469281bf1d9a0b6c01d80b0837f00ec76783e718ee0dec21c808500864e74692805701224fbc39d87410ece207c0df84b7076a3cdc08c811b0d4106fe0478ed1000a160c04884fe8077001c76580430122000401d880b0e7e344c76681bf1a4a4fbc27341bf887e3a3a01dc0071d9600ec0df808f08ba120c02b80050b06131463b80ef091210741da85f107fd06fe02197b680773b2c047845d008600142c1800100760dec2548ecd1bbe349407489ac807712dc765808f1da2117424180050b06024427f8819103a1fac40593051d9a06fc2ba803a837f50a42e1403b88f2581c971841d1a4a03a42444007a05e001c1e78ece800f001c692803b037e00142c1809127de1d0c40880bb083a1084766808508ee13c410d8d3105be3b5c34c8dfc85bf160c00083d31daa569c75d82c72186037a10dc45f0aea3b4a05dc09127de1d0c40887410f22038c02180050b06122422f846108b63b4c76b8ecd27a602145f68e2f1d76453405d8e70800f010c04880011d1e4e7421f841d1d9e3b3422d83d518ee03bc10d880b10121cfc3f7800700e106fe02180050b06000408c811b1be238bc02f807903b206fc6928e8f273a070c767421b80864e7476780011d1e00142c180ef017d070e21f8ecd08b60f541e98c771daa03bc05f8807108a0aac8518c90837f04646f8811b1c5e02441ea8c7700ca4fba07ec767267d023e0df8001008642ec63b808f1a4a00ec07180fd01220f5c1ee83d100e23b3c76a8ec90e861cfc3d288110436227475d91951dad06fe0478d2501fa000485d8c7701220a1c0df8ecf07a238d42148ec8837f0f5c07e408f800a00040218e8f0aba51b433e90bb18ee41dc14d81bf088e3aec75885b31da616f4767808f1ce106fe2d085a9088d03f67658001000a42ec63b80910a3203f476785bb07c6169c1f78e711d92406c76a80eb23d2465c26d40fd800a144c02197b7000242ec63b858308ba03bc07e8ec900ae0fa476a83bb1016122424695a7083a1a6475d83b51dae0b1c97840fd808600142c180910f4a59c48678898808700142c180910322010c692804f037a06dc7388e2f03a206fc76481c31d9e03cc104878f0e7e59c407e8c76838706fc76480431a4a06f473881b71c5e074400281910b0602440e18c77007e03ac16cc209054f1e3c39f807083870f6c0028ecb092e06fc76480431a4a06f473881b71c5e07440278191000a000405282a10b06024475d80f104121e3c8359393054e3b4a0dfc0431a4a06f473881b71c5e07440c88005037e0f3c0e1828b87ce31da0e1c583012203ac104879121da1114305829b054e3aec758901b292506fe0218d25037a39c40db8e2f03a201e40c880050b06024476780f304121e4c40881bf1d96018c22e9153017e123416f82f71d7506fe81780431a4a06f473881b71c5e074400285830122064476780f304121e4c408806d017e0bdc14540bf883a10fc1c38488808700140c8858300863b2405f8c77037e39c40e18ecf0337038c04893ef03361d0476987910bdd070e0e18e2f037e39c405f8c7700863b2400282d907c63b4216cc08101c606442c1809100024fbc39e87410e8e1e4410492c103aa3b4c763847324a63de4108ceb1267a3aea0e1c1bf010e00142af941c837f02fc0d88e2f037e44ac6f841bf82260764048915d18ee024439d93ee817f06fc0e18ecf000a010c76480bf000206442c1809107aa3b2c22e821110c237c2108c1d321820b743c541c3808604ee1f38ec8817f03a4058c3e71d9d010e02180e301ca06fc63b4043832200142c180431da202fc6f880b107e20f7c7678ecb08ba0d5a058c1910b06024463b91a71d9e16ec73880b1218102fe0218ed1000a06442c180910002135c769886118ee469c76785bb1ce2075c10480b18f1e1cfc9f74043800202c46f88043017e023671780050b0602449f787410f2245348958e70808702c46f8838d032200142c18091000206c4738808d1d96010c21484251d9e) (q (ReplayFast.packedGroup 6 0x3b4c2c581e0845f14bc23c8fcc83c700146d580910b060784769852f0b624f4c2d28033225e581a0f0c10f08ba078461496bf100e206424684890a0618c433492a68337100c04780051b563b4404880e503ae06742c6801304120f9c3c78ec920d64e4c0cac3db1d95023e63b80e3011b3b4476680051b5631dc01e8091011a3b3c2c5845f00e234c439d8741103e047404792251d9104763f58ecd08ee11ec7658ed70d02561a047ced1011a3b3c2c58c7708be02440028dab007a01c43a1881109121074970851b009f31dc7688ecf000a36ac048803d00e21cec3b393ed1be2023c3a18811105e1fac2c5845f1a62013c76583ff0c5203541df857306ee078c300404f809e37f2047c0051b56079c0f6811d1ce1023663b800108de023424f80051b5600f40488001083a10ec69282e1032206740cc8e71042a38ba046c49718ee06541f28c75079e0bdc7658d25011e023471741958b063b440028dab007a024476484b909fa01c207dd1671c5d004e11780fb18ea03ec75d822f18ee004c02c80910be2222c143828914f903ee1178195050e31dc0098059000a36ac07d81111c5e02040878df10012043476780e90082024400082e127de1074210873f1d9a0dec6c490b904463b4c758845f033639c419091b71dae3b1c0f19032845f004c02c80051b5603ec0878df1022238bc0f68ecf008200041f68ed51f6a0fac7388ed10b2e08bc34c86a31dae3aec39582c71d9a0a14178422f9d9e004c02c80051b560f54765845d07d63b447da8e7100820e0c1a7822e832b31dc048888a81f700146d58041012203ec63b90bf27dd03ee00983d51d9e03ec00983ed032a3b5419686a30727441475d432d9d9e3b2c22e80e9000a36ac02080912b15065676880010b060cb207dcecf01d200146d58041012203ec63b81951d9a444c9274195854e004a07dc3eb00273b3c76491650e921d848358091000a36ac02080131da204c40028dab021e0652009d1650e921d8407484b922a2004c07d4387810a00146d5804101224fbc170841d09e242e428d82111c5d0e0e22e80051b56010411784211d9a107407480910b2e3a344068791041245340eb8e2f21723b4a16fc0051b56024426c955d1be10b6e000843f1bbe02141bd973124a10a9e1bd80850122000403b83d107d60f8c1f48ecb18ee329c7678ed501de4fbc22e83bb0e76202c3f583b9077e004c2fd82a708f637c426b8ed3033639c416d910c833700146d5819d0b1e066a16dc6090556184c76342a781224bb4308845d010a00146d580010c9a4cfcb39935b1ce238bc7638ed319b642e47d182c5083a3b5c87a8eba84d701dc0028dab0122000408781e12092563c155876926321d1c9a98e70842300146d5819902221cec39e87730e8e08440b8421b8b76127a108c0051b56066400081dd03b63b4c7638479200a36dc108413b82760fc463b413b82763b2c0028dab01d6086c39d87410fd61e441358191033a34947e3939d0a5e3b2480d917c84d711bc000849f0122160c2d3820903ae3b4a10dc0eb000a36ac01e809100e104ee0028dab01220fc463b803d01d60a9c76583f118ee03ac0028dab007a38bc0c9809107c601c4764873b0e7e1fac3b381bf267e45f46f881f52035040e0028dab032604440488ed10206454409d8c76837f0004832846f000a36ac3bb9129037e3aec2e382c522dd06fe0028dab022207443bb81710a36000483281191dae02440788209037e3b4410d83d71d95086e0e8807900c611ac23f41bf9f4e3b240028dab0222024405d91510b1a1d7476987eb09ca3b2c235917c82330b1c169842b1d75040e0028dab03a2429476780eb1fba3b247d3851b210502ee0e880051b5604446f880bb18ee03ac8b58fdd0eee3b240b880fd8a363e9a05dc0051be236ac088809107ce3b248a880fd0eb9023e23785830002023c73881e526320aac05d81e11be2048488f40bb80ee11bc04280bb01ce3aec0928db7020502ee234806320de53fc835851b27263e9c764408f80ee11a403180051b56024400081d701ca06748a9820905561e3c832876b03da563c6f8408d800a36ac020807708d2018c2c18091022207740cc808d1da216ec73880e5229a45ec8a9878d050e0aac3ba81712252146c18f826b20565bdc758408d800a36ac0888469012257fc28d8fa71d9201969c994bb22a1013e00d8001091a569c34c8ebb08123b5a021c0051b5602440fa81eb03e237c47388e2f0326430201fd671219e35ea003cc772ce21cf43cc8134800b001402180071d92013c6f88119007e3b3c3d29571273231dc05d930f1a4900fe0038005007e55c40278df1000e3b240478ed100864e6463b818d043639c201fc73d0fc6023476580071d92023c021800500020f6c24b83d918ee3a3c76a8fd7007e3494032836f07020f1c76684251fb20e4a032c08d1d960f6476a801b009e37c408c80650d9a1b1c8114065811a3b2c0008043000a125c7478d250e821e4439f804f1be2023c2c1809100ca39c48a68e2f09ca013c6f8800526760aac02191e10002023c0468ecb00ca39c41ed8c77092e3a3c69280e300ee017476981d720de0a0423683332e8a3b5a032c1e70b5e16dc2df8d98809f023476580430122013c08d8e2f098a06fc76783d900ca0fda0dfc4c518ee013c08d8e2f000e) (ReplayFast.packedGroup 6 0x3b240488ed303ae163c05382090322478c63b967101461cea053c0a30f1502860478e71000e0f5c09d408f800e00040478d25014211bc21d821a81433b3c0328ec90122028c39d9671014231da051c0651d92001c3f5876726963b2c26a82df1da5028607b808f80ca3b2400380051b56023c0508ecb07e23b3c00980e908524d2c22e8191033241ac717880b06c232a2050c08f07be001a047c08700ca3b24003809118ee038c04784d51da60b7c308824c811f31dc0328ec9000e00146d580911d9633a439d87eb0ece45f405e901b2b1e1cc2046c01307ae001a032c00705b60a9c6924007811a0194003801587aa3b22003c0a1032201941c08477011a005471780071da607740028dab0222023c6928ed1012245443ae87670ee64fb40b88df10a36106c21d8ecf1fbe0312050c08f1a4a023402380071da600547178ed1000a36ac0488001014610ec21f8ecf1d92162c25c84ff000a36ac0888091103620643cc876722a24fb40c980fc80cb023c692808d008e3b440028dab00023b2c03280a3083a10ec21f8ecf02323b22032c0071da63b4476580051b5600547178111011e3494048819100ca0b6c764408d800e3b4c0478d25080631dc046810301da3b3c75d843b05ed001e0028dab002a38bc088808f1a4a3b4400080a7087610fc7678ec9000e027c0508c7701de02ec90a40a1814e023c692843f1d9210ec767841d1da200146d580a11d96046684c8bad0fc103f66f880c5a06a39c2050c0a7011e3494003809f000a36ac00a8e2f000241dc1f080a10177064c73881eb041d028675d808f1a4a029c21d8ecf1daa1a8c003809f000a36ac768843f1d9212e4b198a88800f00146d58ed1011e3494053843f1d9212e4022843b1d9e107400a8e2f022202440008007014206448a887650fd20e5c2f091ce800f00146d58ed10122011c00340a788f200146d580151c5e04440478d251da2024400081191d9202ec05380a52b9606440108c7722a23f7420d875d015a146c8b640bb811e349402881191d9203140028dab002a38bc088808f1a4a3b440488001014606448a8875d017639c40e08126817700146d58ed1002a38bc088809122a21d840e88fdf1d9e03f40fa80ba824f064471780050002071c66d82771d6205bc1ac8ec68233023c16d8d24818b00146f54015800a0464769852f03e200540c88deb031500560628ecf1da2023c69281191da611e429792e31d9200146d584b9008a07c4000808501be02440938df1021e45443ae87650f461fac3f4934b1d9613c420e8391002a04acb2581b31ce2165cba4412b85560c7c14082731d61049e08c89c51da504763f2880b22fd04660628ecf011e34947688403000a36ac048858b020604ac0c481b31ce2075c09380f304121e3c3c587930ed620449f68df103da04840cd8ec9087e225c08e80850002046406f419b81e6162c04881d704121e4c408878f0ec21e2c0428403000a36ac0009087112e0024005811d080e0b220c4c12b011e349420180c51d9e040c768858b0ace00146d591e3087e1104764963309722a0c2e185c10e4a3f045458a891be218f41178ed507c23b2a095c08f1a4a100c0628ecf02063b442c5845f000a36ac048819123c6107421f8ec9008a12e4095848910161f9440e839705761412095c0c51d9e023c692819101ea0bd2081cc7701de0232062c08f1a4a100c000843b018a3b4c081819123c64ea463b808d01d639c433b85ad0429040e08185310002023c69280c51da610ec768812b1dba07948f1939d1ce231dca568ec8825700040478d2508764194a1c81030002023c69280c51da610ec7688085080606cc9988e71024e046463b80eb0119046602395cb006e0464b5041278b1a00146d5809106de0dec1c08ec91d9612e483041038002023c69280c51da610ec2378ed1000a36ac0488fc725c613c420d81b31d923b2c1b796cb1ce1031621d852f03e242e401980210bba3e2c05286770d06168c842408f9da200146d580870082023c73880e5033a066c0098ed3018a38bc2978fa71d9212e40818df128f2160c9944103a42e47ac99440c5811e39c40cd8ed3000a36ac0ce80131da204440e880bb03ea03f43b0908702063b243c68fa70eea031207ec78f037d023e7688085000a36ac04881e118ee038c9f7808f1c5e06647ee8211002603f4764408f83c231dc0488ed1024e3b2c9f78741103e1cf43f1873b0fd6100c0478ed3000a36ac297812b1f4e3b2425c837122fa0ef4280839508d618b436c412b880607840478ed30a5e31dc76881271d9611e407180051b563b3c00981910342068c90b8fcd03c637c2093c40303c2023c76981eb000231dc042800504d638bc2978285002606447c18189024e04aa142c5af265109ae1c080051b5606641c341e183c20f6c0f083d51d9211dc04380051b563b3c00984290322066471781e51f8237c41358ed325a614bc10c858084d703a422f826a83c33b2c76880051b5602440f0848307ce3b2425c82851be2174c76993930fda1e649a88eea850b3b2c1b880051b5612e40fc80410122301c087822f050a45f405e8940850b12e402087ed0fe21f8c3cc881f0722454427f8549086206842ce422fa7da3f3c9c941e19d963b440028dab01223b3c00980e9032206640d081a31c5e3f046f881e3045e))) (q (ReplayFast.packedGroup 6 0x202c1ef87e520823b42021c0111d9601fc0508d2500123b3c2c781d7000e3b3403e80051b5600041e883d51da231dc02e804303860202008c07f014234940048ecf0b1e03cc0eb80071d9a0244000837501463b240478ed101aa1fc48358791101600448af40a3800e3b341ba800900fe3b3c2c780f308ca107c244880b20d60352047c07f014234940048ecf0b1e03cc0eb809100020fac1f483bb0f1e202c0088208810306446ef407f8012075c0038ecd000a36ac048807f1d920114040808f07e20f5c63b8ecb01d601c439f84e0811f3b440038ecd00fa01fc764800908ca075c04080a318ee00146d584b906e602441ed905b1d950206057808118ee00146d5807f1d9201140038ecd0012119404880710e761d043f5881f22fa3b2c1eb8ed10b1a4892040c0071d9a01fc7648373001200146d5809107b60fc476596cb1da101fe03f8e2f0102023c0f6828b000e3b3400480051b560244000805d007a03ac038873b0fd6054415580df08e20c32047c0051b5602446f883e718ee00f407580712c3e1cea03fc009000e3b340028dab0a3a420c1454043807a0056b61907f225900260038ecd000a36ac769808f1da200242318ecb002a31dc01e96c30e761d9c27295971be100560038ecd0012118c765845b018900260048ed7002a3b1c0ea808f1da23b4c0038ecd00fa00146d5800100fe31dc01e80eb2d8602f439e874105620adc3a387911d764374058804303e234942cb8e2f05323b3c0c98fdd21da3b2203fc0091dae0054763807f017e029c1588392817f3b4c0318ecb00be428203fced303f2001407980e501e23b3c6928ebb00fe04940f891b8814f3b4c0048ed70902005476381d5011e3b440038ecd00fa00146d580010ea61d1c0588d2500fe029c0c98e2f03e2037c163843c814f07540038ecd00fa1d4c3a388450f1602c4692906f0fca02441b1915f1d763b3c1f380a71d9102c60028dab014247c41b1828728363aea004c0151d8e07540478ed1000e3b3403e80051b560afc0048ec90162349402080e501420a2c05ec05d017902c600a8ec7057e07540478ed1000e3b3403e80051b5602c463b805d007a03ac05ed05d2d8502c60048ec9002a3b1c15f808f1da20f547658063016207540038ecd00fa024400080f30b2e58d48a988110023064405f8dde8013005476382bf03aa023c76880071d9a01f40028dab0972028c63b801100be00240318df11d9602f420f80c587b63b3a05ec0071d9a0dcc0028dab008a02441c887e10fce1f7c3b184050266146c0c88193280e38ba008c0071d9a01f40478ed1002a3b1c0ea82bf014631dc00880f301ca03c47678d251d760fcc76a80a70fc21fac75a8194814f001c7668373000a36ac25c80450722107417b4011800e3b3403e81d5057e028c63b8373000a36ac25c8045012241bc3a987610fca41d41c8841d084a349402391e32b960644143836322a23aec0088f95275a3ac2051c05d01d641740c64015811e3b4476980071d9a00146d5800103ee00542398ff11d62028c764804509720dcc0538c7700ba03ac0c6873d0e7e1f8c1c884251a4a01fc7d18ed7206607440e98a72814f00146d5808f1da2028c76484b91da6001c76680910002029c76b8fbd1f463494040842522e602ee0888e2e814f00146d580a31d92011476981f7000200542398ff11d6207e40038ecd0572029c7bc808100fe38bc0e28d011a4a22a42128f7a814f0fcc75d8eb105723b2476a869b032a3ad42fb94528147005414580eb000a36ac01e8ed303ee000400a84731fe23ac40478ed12d861cf43a380a31a4a0674045933d050e5f0475d40a38e7a1e6439d87a3000a36ac01e81f7000211cc7f88eb1012201fc876939d1f460a1c0c88ed7275a00440984015811e3b4476980071d9a00146d5809100023b3c05080f30b2e349403f8fa31dae005463b803d007e5b0c6988ec90e861a744088ebb017e0bda00ac0a11a4a023c7688ecf01e63b4c0038ecd000a36ac00a8ecb01463b2420f811d014d028e0478ed11d9e000476980a11a4a01fc7d18ed701e6005476580071d9a0dd40518b7e814f107c84c40a38d3234b4835880b1d190056000807f1f463b5c0fb80071d9a11f406f82c51d761a747188014811f023c76940a1800a36ac0ce8012811f135476580071d9a00146d584d7260a02f46f8408d8036000435186991d765b3476b4065a6461d0c40886391b51001e04680a11a4a023c73880051b56067400980651d9201140038091027610741f882e118ed02360478e71014234940028dab033a0232050c0a108763b3c0478e71014e3b4c2c7845f01e610740519130814f029c76584d5000d029e0478e71014210ec76780051b5601947648091018a38bc03c811103a2064c07b80bb014e021400082ab01be07dc76382bf1cf20ada07bc45d00c603cc02290f6818b02ec05380a108763b3c22e808f1ce203cc0038085012200040f880df0556135c6f881d308a102ee050843b1d9e0194764845d011e39c4079841d1da6163c8a240a7814210ec767845d011e39c4079841d000a36ac048847908163b4c05381d70b1e082424481910326201c7178c29280e37c2050c0a11d9e023c73880651d92001c0028dab0176135426b8ecb1be211748be80bd9f9e565a05dc08f1ce2028476780f300ca) (q (ReplayFast.packedGroup 6 0x4565848b75022a2dbc11d8ac10fe61f5c43f8e2316e504565ba85d718a62c2436d89570c760c8c08a86ed21d61b9c443867f0fba525456086770de2196cb0986270702203a095cb0916e60bac0958b750db604ee94b9282825704ec095851729f904ee5848b7305d6199c369806482672dcc31c8b0916e2092c2e68c530c0104ae50190170426549c2618b6f202e2dcc175863914d20d14584931b0fb21ccc33386ad09061a9c33f86d318a60d64b5a97d91d3a14f4ace82ef0df63eba093c6810c6251da074c0e906ad04960d9977c823b145c18e96ea823337e4c32411185d62632008c6450021040e388925b0fba120c1b681f92c29040650b95c913b103f6bc28ca481f70c0c79b40f78bae32fa077c183166903b6a218f0681ab081cacd80f506d903162e88759046a08f4b438419006d030625189de817f60a4a1188ac817b092c00040bb869a40b2057d0e321a6171a051c349240e3fe2050c6670cd60284be38add09f61b5c94188870fba1a5c55a40a18cd2199c38680a10dae4a0c44387dd05d640b48578349240e2d42050c0a101461b5c05e80af017628fa05ec66701461b5c94188870fba220c3cf863d14321c341758ce5263502ee3338985015e0e64b9840af8e1a42f4187941681470284051870b246221f440988870fba02ec1c684c1025a02ba05dc0b1015f26fc0fc80ae81630c3c51f40a7861e5cc2050c0910142028c9188883110e1e7c3ee80a70dae199c0588a8f03fe02ba058c70d0dde18f485e82eb2f1502be386931a814f48c444387dd0cce1a5c4fc40a38cce1c3427d86d72506221c17587dd215e0d947008a048143199c3868a19150a1b5c94188870fba6202048d0030dd20ca4393408f94be1a0452e408da7b2463a040c0990551019e2ae923480a74ecc000404f9776013c56d8053009e2b6c2c28b2305d6199c369965b16b6019c03fc297231d019e175863900fe019c0278adb047208cc4c083092f85019e03386431df101fe5918bb9009e2b6c11d8bb70c5e2eec17595051919019e0338bb7177a0c8c5c2866d16460d4415d804f15b6161431d8c6b21d60cf433f95b716b5019e027823b15b5014e11d8bb6809f2c8c0298b5b069616140338bb70da6013ca2e406785c62c8c0298b5b06960d0c36f8b6480a7013c1718053177a1b44591834300cb1614a2f405397760b9c3358b2306861614029945f16461b4c5db863f154e2ee2029c58506860a1c17782e70b721b4c6068bb72f0e18cc3398c05177209743718a6117e5013e3358bba808f0d0c171804386a24bfa01fcfd509d5006e3198bc88023144437280110036007425895f502461b3c2f691628037004448186e50a223f0c389801b007e4c4c457876f0be500fe00d804b1f66031c0aa401b8022144448186e500360ff41d383ff08e6127c06188af208e137c7e2401b802214441fe839d09d649ac79b40118a223f0c38a86e50022006cb4c91d9074900ee9998c8080373f0c38983c90796465c2e8902926d5004628887070dca13748ad919680135fac003c4f9070900164a58e9c800300140008ed2800b00fc7648011079e3b3c0038ecd000a10846928053083a002473893491c5e040463b80ef007614740274001801239c4002841d007e3b2400883cf1d9e001c76684211a4a014c048810118ee03bc9a48e2f07a63b5400d845b000207ac23e80df09ca0aac06040058122040463b80051b5600f4008803f1d920f3c76780ef00e21d0c40880071d9a116c1e98ed500763b440048e710912122c2c58ed303d6023201fc03b1da200146d5810118ee00f400880091ce2001c76680910972124c767847107b200fc39e93ef07ee349463a914105ee448c224403f800a36ac01d8ed1097202440808c77000e3b341b9803d001239c400087e30f320e4420e84251a4a50e40c881b30176454201dc10118ee00440038ecd01220f5c1ee83d11d9e3b5476480ef2ce2107c1b98064802704440cc8fec8023002473880071d9a00146d580911d96118c008803b0322004c01f83e71d920fc4768917d0fda1e649579150807f31dc0028dab007a00ec0c880071d9a3b2c1ba80091ce20244156904b1a4a1e640d980fa802700ec0048e710322004c6928ecf0022010c077803e8087001c7668ecb260a1fd43a1803b001239c40c880131a4a00440028dab0122560c01fd03518ed00ee0048e7100023efc008c0071d9a3b2c0089305000e3b341ba8463268100460028dab1be2001c7668ecb08c6024420e80111d9e00ec76484251a4a00fc63b804522fa1fc43fa86110e86019cac7403f800a36ac08780071d9a118c0048e710122011c8f1934907e206447178ed103b2454416e875c807737c40088ecf1d9600fc692828b000e00ec766403f9be2004476780071d9a3b2c23180091ce200146d58091273a06cc71781d9007e3aec1f38c77007a03b403882dd0e7500fe9ce8053054a4502008c41d000e3b340048e710002108420f8d251d92014c9b6925126920644717803f01ea004201fc1d9000a36ac0878ecb001239c40038ecd007e1da43b5877509c205c4155851d1da607ac72c84811dae0acc15c8ebb05323ac201fc1d9000a36ac048958e80230a8475d4009801201fc767858f01e6001c7668465000a36ac04880111d96010c764804506e6107c01f848918ee) (ReplayFast.packedGroup 6 0x24845a9903716a90f8e1e78b4c81ab13dc7c3867f2d4248c443d8f85279a15bc2b38885108658241a895d9110e1f743dd888310b60c8c15d93e701aa54040fc820505660f7c5c9824b2c82114418a43df8ab25c044a343dd8e062ab4565909706a213dc43e87390f8e159c2b58acd0ab212b477883a52efe285455e42978b0a0c8c10885e10bae0f2c37382970e062ab456892a706a25dfcbc38f8c852f175c0ca8323057619dc14b866730825f4c5c583512462030439c987917290a5e14b85852f9d0a5e0ca8323057618ec14b43cf85fe499214bc6770bae425c43d8f85052e15ac06094b2852f0cf414b8b0312422c5214bc351202a50542b3867f30423c1c5a64195864608442f08acf162e00ac1a88585052e06545ce863719f24a9c33f833d07533c1c08a429786462c5c3748b9b04960c7402942118576084414386e9063a5b8a08ec143023a188201cc2d3007108462c2866f0c760d0c35a41ed8aca19d475b845701360f52009c465002505460a1815082a74be4a2b41518ac653ec81f872724b9033618e82131d260f3c15d8a9681872f941258b3a805708441d683ab0a121294b7c82332952054401580c3019a3ecc0aa83a901860334107802b02aa0c7444888e10576234a0a8c2112e72570c9d9823304220e6cb6084cb2df21424a549181094a4f3c720893d2e720eb401b83ab071a054c14b829b04fa084c18e83590dca07b4367862907a60f741cb814902a22a5c0518e7f1b260e1a0a8c3590426054442488530f761f741ef8ff71b2629b4b0b8f5687bf0f7c1258c8b21fa0c521efca51308249da0a9c23304220e6cb6084cb094a4f3c1d680370a1252a418e893d0e2e0e6c8c083d10a1207b41e993132822054cb0390850cbd0ea63729475299d08462849571277a5d1c5fe82110e2e1c541f183a907be0c7411d97b3078a00fc32397cc807f451cb08803e87c75d1c9de871507be142488282112ae2460411d98550c8e10021efc30f0e090f6e01a83da87bb3ee4633907887b719dc2ef827b07a10f5e07580f119410f560428a6487a31974b0e8660879f2a7462043c7952e18e413643c380b2012c1fc43bf8d9a3cea1dec5cd0c5e147a1ddc6e719d90d560f58354876b0ed4317863314650ed65188639146d0e8e6658ee504b23c4a1d0c6690cda2d021cbd1d925ea13aa1cac4b12aa10e4e10d8b1c87233d847b285fd1dc509e613c9696805300a498a8c9c805300a40fe438785d62a821c1ce0502b232721c0c4b9026e14141bbc8210ec90d3e4e689d7069e27521bac5cd04350dce08d81b1248d0dbe31c94d686c30d1489e8dfa86af3a8c63781611bcd0d3e175919c86974224486432da5121332186c17b0e6e24bc33a92212e8a1972092c1250366354a170c2e10a220ae217ac6e30e690b8617a811505c20c344e7854b04265dcc101834b14124c6c3ea8321065a28121a5c38506b23a72196c64505710c863699136861b0c8418689dd295627ba190c30d13ba0bd417082b9202e28042c28a090daa601438d8932861b0ae411d8a05061a190c5038a09192e0e149f1430d8476281417a811505c227bc1c283591eb2282417586671e06430cacc8e9d0b1a165c92c42f5857254a45038385268a2822178c5091e890b861708a050c722822170c01105732824505863d14120bc4441873305c227fc15c8a0505ea0454678867f0d02529450342f585c227fc33482f110fa0ae45028a0b0da25e24500854d10be0ae4502823b2ef10bc684b8a0a85c30ae450285d10cf222fc11d82371afa08fc01b89ef01f656ac5038c1705bf092c16dc31d00010ae6505832305b6282c15c909710fa27fc16e96f914010b76336884b30d90b6e15d8a0a857318dc50442b785d608d2035c67f00d50ac655f949480d70d4ca4c402789861454392855b2512050cb75960100d60c24b7d96972a4a009c6a6949b0c424e5484486c930e205dcb6a91770cc5031694280c4855b1c94629412583ca0492023c6df008d0a9e36d8dd0854b04bc739428b8ac6613a117c343045d0a262a095c484531a3c11442858e5e1612139d5cf30c109ae25791be849b18cc87f423d867a537211ac6692c5906a61a281a8845f19ac90e421f9b2260aa10ec5dd0785086e2a68850842b175c32442118a125d72104cc7d1a2d081e8a183a30be20c3c0f6d4fb0e2a4caa0f1d5371e1d07861a685e883bb1f1cbd241d9895a5b9a0eac3511671070e35792fe838319fc86641bf81e208720d1c6e10d0206861a8912483371bb443e88830f621ccc0994199873a4ab20cad76b1731063619e87110f9e56e49cb8f5f0ae2087c8274189882619d4bfe85572c9e08fcbeb8e290c0a0e8429c41839c0e32840ac8dc2825752541a193b90fa902f69d980bc822b060c5b7811502562dd208ac18316de1ba41918115169e2dc4336908c830706540c18b75022a5c320c1c23b1582060c17196f3031206345844195847606245848ac12de60b8c0c192a716ea0636261804f0daa517a0c4c58509924604ace41838cd62dca099c86310f252ba095c12b026505462e585e6825705445b78b0916e6199c1758639025619fc0b8c6a72a8e219a095c12b0cee05be2eb86e30cba584c9f5412bade605440958b6e82a318fc5b9823b15825bcc177866b05c62c241a8835918163e948cb83ab0b09)))) (q (q (ReplayFast.packedGroup 6 0x1ec69c91ad015602e403e80770bea1864b5d8d28814f015c05340b38016003c04c80b500ae01dc03e807b1a72037429580db1f1604a4907908f1aaa02cc32a9448816701f403b80b2816b015c007800b016a037406d847b06ba02dc2068380816b015c007800b013203b405a93df029a05f495b90c302e905f61c093de82eb3e2c019811b1f5a26fc20d414d858e1ea205ac09927be003c05a90b70f5102d604c8057016903b6372800f0016195c076922f016e483c9c5951a816f015c04c807900ee343405b8d1081db195c04c80752d4203b42b29389029a23540e5414da7125a8404c807503ca05d49b88055006d03b602b800f00160e0402b800f013201e403b8d0d1a221c6c1ac8d0280af002c04c86e500ae036c0f881eb03ea14aca7585112bc5015e005800f01320ad4372852b1f16483c29680310d9e160403b807d01ba120423e85d700ae069a05bc71b1a05003e0078099240e0c6c924969e816b01dc03d8d3f1a7a1c6c69a40b39ada029e38d8d6880af47941298d28801f026403b807b04fa0c3c699400b9242002c04c867d00fa01dc03d841325764a6c69c961319320f9c6948d4304b2308a005d0170ab2026403c807700f6003c00581c919fa56fc6818021053214ac03c8077090a105cbd78d0880430d344af400b80fa029c04c807702f201ec69c922f1aaa002c68d91d1016a02ca007c58500f201ec4b68115009e269c334833d1ebe1b548ab400b86c607e40be8099014e12b42ac81cd00fa01dc2998d432126308c03e80771a3601d403d8d3904f619dc00588d5004217741e683008017003c0058003017201d403e807700ae085401b8e0906f217d46b183c10fe21fd43088743029a33dc26b96c31acd02d6297807500ee01f403d80991a7209dc2be827b0ab2497433b817d02f20644940800d2b32582c6a18c23016a357c02c8215274a382412c825f1a52183c6b540b58156002c03e8077242a359c37e8d5081673b04053c4190ab2026433b817d00ea029c13d957c814f0aa40538eb8815f2844adc4099813e0a1c05580b3016a02dc03c807d00f6026407680af04fe25b44c781150cd2150c7af818d0f9a1ac4905427f80f201f403b807b08121ffc21040af815e4912076c07900fa269c4cb923f0ad620ac45293cd1285026605780990ab203b413f807900f624844af8f5f0f9a210c80b8407074909fe049809f00f201ec490827f053e0a6c721429f80ea01e403d8485129a3d7c3e788a727c6069c8f386431e7909fe04f827f090a0a661a6894c84ff01e403e807b1cbe390c14f82990cae4bcc7268e690d36394c37d8e6681db498488b4099815e026404f896d134e19a4490807900f6045419e8f5f069a1f3c453954f034e03b4955856729aa24da076c67700f201ec13d827f17f638f4aac87111e1a1612057c0af0e2603b4202817902fa024c04c82150cb6198413d90dd128d101e4c485670b36236a202c0ed036606dc04f8287032201e403e807700f610140c7840708121ffc2158421a45625342108966885701e403e807b12be265c210cffd1ebd102603c807b20f610247af895288133fec03c807d247d101e0558003016602d405b807900fa25b44d3898f022a19a42a1818d0daa300c5fc947917ed101607680af0e2602640bd8225842a1d62076c0af26521c4c04c809f01da4cc44a38417042a08948eb40ed813e03b49948381831e13c4372933709e655ec06d938a81db024c04c807502ee05ec0768de32d02481a057c1bb24b90056b0c8014804f34bc6bc85fd1ac9005600a92410abe1c94a948519080e009c1c094b7080a02bc87681b30b9102be2af807d00ee01ec0e6820d0ede34e46119263015e34a412c8d42880b0dec3398e38870354a420380270a320054920855f0b06064403b807b080a072c00691d9070210243288d3a8813199403b807b0812194469b440980ee01ec25c8905125a0b8c1a8812a870301f403b8d5f1ace33dc0ad8380880b14640c880ab001601e403d95cb081206cc20286511b1e391471f921518b9102628c855f2c8e5852202c0ab001601e403e8404880f19d492044059cc2318c6ca92151cb50e2617188b4802b490433a87250a32157cb8b813f027249042c18191080e10140d885c51ed6005485c852f0712313417f91d6880f3acc92b440580f201dc03d8cfd0ca214aa00ac003016a01f403b8d671a36005461143ff834e01e403b807b19fa14ac7cc865719f634442fe85f91a0a0f6468743fd91f21b7cab943f7a956248a1f8c22f2a1e4d621f7c38f13710fae11d89b887d325744bc866d018a26e21f1c41d0ce22b4c57e43dd8cf2523216ec27d0cee30c435c97450cbd0a5e19e979883b72b2c1e78b4a81ab0aec37480d50cda06542c287270c76425c953887d110621ec3998f8505ba013c19e81db0cee0f3c97997eb160a57645ac41db856e3df20cad6f90575035615d96f9032a08442c2829705760c8c1ee80d517122c4c316942f06a221f493f87c70ace15ac5c1855912420e945a5816b1e29035619182bb09ee48c443e887b110a20947c2884301aa2c6c49389290c5a0f8c58a856b265a49bc7f492112c9a503434581db1d890f8e91888870fba2484bfd8b0321d61ce47ab867f0ace07e4b5083de81ab13dc918887b1f0a0aec36b832306a2576406a833d07c6) (q (ReplayFast.packedGroup 6 0x1ec7af8961138e0b9c335809512f243644c59431183100560018099123a01dc03d80148133029c4908003133202644148803000602ac4bc854300fa01dc4e38669086e0e34196823b07de262a055c0a70006003411d89b90156266404c88271052213439989c70cce3234a768a41034d02ae04f807502fe3fd4a75852b27be082c2058c88814f000c03a807d00ee258401387cd105602644cc834d014e25e404f84130c2a3554899852a814f000c013907b067a00ac4c586d50a9a594c4e34099800601e403e91fb00af00ac4c5402780f201ec7af400d800600344a44021868601dc03d8020802b08bc4e3400d800626ac03d8351001a266400a891d05c652ac8108567184e258200ac00306a200344cc8079124225843e2820511bd000e00a8002804319aca72400f86a2003603c807d247e4254aec400b86a224c2001d0170dca000c02b802102f605dc17f9809001e002c03a807d00ee003401381b32b3256f410b92e52c1646a408382831fe607b4abd8cf71a86308c037c1592c55009e17f831102f6602403a802700de06ec028892f01320ccc8cf953d0149026617f828320323fcc3399255232d01be03e807700f633dc68d8d3902ae0cbc45c83511aa9009e17f817b00ea4b5479b802726e255ecc2b80cb228e1444822402782f60bfc96a8f3700a240640c0830d284655ea006c00300ae00840bd82ff3012002c03a8077001a06cc028892f00de4b54013803680df01dc006807300fa01ec6c28db51b4230ec140815d20860e246de4057800600840bd817705fe003c03a807d00ee01ec09f85d90dca24ec02b8d390506047a02bc13f05fe05ec49792d511aa009e0c0828328460c348eb402180060bfc005807527560ce4862953d0506008409c813f11aa24bcbf64021a71e0c6c38b871500a24b6a007d5190007003c005807d00ee01ec1ac800311fa248c1a88eed1aaa257c173948b1df9000e005800f06b201e403e807700f63d7c1a687cb0f9e39547768d5518221ed445381b70366373474a800329aa009c010400380f201ec7af87cd105601f42b38003126e48fc76089308007159c03c807b1ebe1f3c45387cd10561f2c3da87c90f7e0d340c8807d0dbe505433f8003121e48fc760890880070bec19e80ab000601dc03d822f00ae16142c484b70631015e38886650cde08c4b5389b4801f003c2b3800b00f201dc03d802107ee3d7cab987cb0dbe1ed4013c22f1285008603c807b07fa23f2007c00b001e01ec010802700ae01dc69e81b31cfa01bc10288bc80df002c013805700ee01ec0108d3d036639f404c834d00dd026648782051169009e005807900f6009c48788fd1ebe1f1c3ea95751169009e03b807b004e04542b5895312be08bc3db88052402104c4a64027804e01be03c807b067e0c9c3e387d52d79009e1a8834d1245008602b941f0016195c328865900de009c0078099036626f40538511290a008466b8dcb1e32165c7b440a78ca206ec38c8659137a06cca0f86f90df63aac74885971e7d0266005865700de009c02b941f00ee356c6bc8d7100421a741778d48804f01bc32c86510cae015c93080771af2507c6ad800b1f320084ae98d490d3635dc03b80b307b2009c0d3406f8cb2002c32b8f9900ae01bc04c80a70016003c0bc842b01661a040d340b38dc64faa053d38b0cb2195c0538d81241e5122053d38b0cb25c4c37292dc8133026403786510016015c177800b001e507c03b80a70166163c05a938b016e1a7434c8d151a9606d489d40b780ee00843728d192b7a47f205ac07702f20794215869d1a2902ce03b80a70b16351c6ac869d0041029e03b871b1aad026603786590ca2002c02b81b70366498400789bd013206cc0db80b30a22029a059c58b1b463a0c1c4815b23b237b2053cea51d0a1a74215802102f248bc74c40998ca219644de858d0b1e14447428dd90712058c0398cc880df1964328800b0cae015c0078099037606cc9308719137a01bc2c7858d1eca1bf47a0406f80de10ac0108179245e3a7a04cc0570dca002c00786590cae01dc04c8d730b1e34840f295bd27164b7204cc05700ee002c007865701323484ade90628133195c03b858d0a2235d2037cea91b96162c37c8eac80af015c32b8057001601e403b86510cb201bc6868e6d0166498473289bd1c9e1a74053406f80ae002c7cc806f01320b048e240998132498403c807719f6343c12d8cfe8133002c930864307fd01be02b86590ca2002c03c80770132342473480b3014e26f4726869b1cce02d471380f9037a559c03786f92db6398c17389e0816b01e42c68e630dfe394a059c00b001d026602b86590016003c04c80a7aa3a10aa04cc58f090a02644808d810ad6242204cc07700f60fc202bc05700f601e472593df001649841778e431c761a74171891880af01e403d8e4727be002c23d865300ae4984721871327be01d403c807b001e26f42c7858b1c76388472280f90df218247248e3d0d46008202bd3df001601e403d864b2ace3884007858f24c2390a007c07900ee01ec08a890f1ebe1f2c3da822f134d002e0598099016a14ac03b807d00f634e4007800b1aaa4564929400b80fa02d403b80990016029c6b6400b8166002c0078099016a14ac0c7805700fa01dc8998d55016e144427540b780fa01dc295818f19ee) (ReplayFast.packedGroup 6 0x58044f686212da654fc02ec3430b71009e0a188e12832541a010ca1724e228ea00ac23904660bc2007c66f06860b8c3ee87b92d7a0d9414789c305c1002e030805d04c9000e001800b10fa008400a9621034e175c007889f0faa50543f9867f0d062462010c943002b000c005887d2475003e005887d0006003c84b801500f201ec00186d726fa002c3ea90af0d36250a00ac07b00061b5c005887d0f7a232c810825b212d003e005887d0006425c00786730041003e005889f1246505433f887d0006425c00a800f004318ec4ac400f8c5217449198f0f290e503c111800e802b002c43e80031246425c44f94150faa239c1a295010d36257a007c00b10fa000c7c084f50dd201d48e5895109f60ae2005c00300f201ec3e3800b001e3d7c04c8e231245003e001800f05fe002c4c38094801f002c3d8800324760082005c00b001e1ec4010400b802a003c00588010f62000c374807d00ee01ec1178727121e46349158900802b003c00588870fba1ec460d8014804301dc03d958d1231005603b807b002a21941468918802b01dc03d822f11c6383445a400f802a002c1198021001e37aa010c2ff00ea050c91496c0802b002c01587b100ee01ec00a958d11f900563e38026801f387c001400b801e005400580210476260a010c0030016003c1918964801721ec7c2800f002a209403c807d23f60084005809113260c8c00140918122000a005c7c7000601e403d86d71ebe253413e92070692002c4bb402184760056412807500f201f400a85d1004247ec05389011212155c95a8755059a323c1a081892701029e3d8807700f65632010c7b100ee01ecac68904802b1ec403b801500424acc4824021802a1ec403b92b300fa01e441291fb0f8e01ec48089091ebe23f41a0891911c6199cafd40158f6201dc03d8913045e26d2007c87b1f0a003c05380b50f620084489807d00f220948fd87b10042242420e87c700f63d7c47e801511c657ec3348918802b01d400a40b580fa01e441280a723f61f1c001807500f201ec11d82390146264cb8d8f5f0cfe25646f1827d05fe178a053c7b11306008411d8904804301dc03d83430a4d003e20e887b1f0a20043e387b1000601dc03d866d00420aec4968f75282a254433f800f120a0d0c149400f8cee09f44568921001d0256b1081a6804301f403b866d212100563b6800dafe23cda005c71f27c619fcb3281a6800700540058003068a003403c8077116a07fc47c96050faa1e048ff81ab034a243c2a2854f025a242491e8904802b000c1a2807900ee01ec1718021002a0a4438581ab0f0e1f6c8584021800607fc45c82e300ee01ec46d83510cd604aa00ac7b50fb242c2001c0030016238c03b807b05c623941a880150e1604aa00ac0030016238c00a88eb0daa00844794015800623cc001801511de002c47182e3068601dc03d822f0f6a1f64a2588b2802b000c00588e305c6003403b807b0e4a156c4728351243204aa005c00b002a003403c807d012a029c4c78545016e013c05a87830efe1efc7fd85230a4a4f142b386b70d7e1b9428584ed126e052473d40b58016029c00a8095131e15141a2807900ee02d40d540b7931e0d1403c807d00ee128c41180b583fe2332053c23b012a005405a8993002a0d1433b800d0e4a4974033855b12ce029c4be40b5801a1c9404a807900fa01dc05a8345016e49742ad89830946208c0ff88d0816f0d142a2807900ee029c05c8789035649740ff855b118d02d62a2807900ee0d1405a882d0f1206ac0ff8677001a019c46140b580f201f48fd8677001a1c9492e80670ab6259204ac0b51056025205ac015000623b403c807d23f600ac47540958006239433b800b11de005400687cd114a0254a0a827d0cfe019c05f400fa84660a2005c0150006002c476800f11c9002e1a2801500f201f48ff82030efe1e1c7fd87db247e002c1b340a780fa01dc336838f21b2200cc354015802a01e403d80a7068a152c8ff877f0f1241ec7af80b5016e25dc05c895f018a26d205cc6d3303102de05a807900f6005405391ff0efe41ec7af895d12bd02d603c807b002a029c8ff877f20f63d7c7c2878510061e242a5834500fa01dc91580ab016a25746778922816b2534062897081571b4c9ed40a7802a000c03e8077014e257447488f324561ffc7c282ff240e0d2400693e3034e1b940ec40a7802a000c47380950f8e1f547ab82051165005633b800d000600544ae80c5014e25b44cf866d11de0d142a886d300f201f403b88770e22200c3c48437035a0e341c7812d086a013a00ac677001a00540538114802b005403c807b1ebe1f1c3ea978c814f1c9471640158cee003400a8e2d134d026603c807b1ebe257a04ac00300f201ec7af88e6802b1c944d3400d800623d400a800d0a9615444d5832912f100364e3800311ea0d1403c807700f6025448e822f0f6e1e1c0064095802a271c00188f5068a026404a83e912c2009c3e387d50175026636983ea812b000c47a83451cba000c47a834500f201dc006405785d6517a00ac00311ea01e403b89990a8a0d1400689c700f201f403b807b0f0a1dfc3da8ffb045e47ec02b891c801b06ac0ff88de8007000c04a8999002a1ebc7fd807d00f247ec4c58c1b0019025600a87b50fb21ebc83d8003013224741a1800d00f2))) (q (ReplayFast.packedGroup 6 0xb8c1598a8f0cde1b4c0cd829329564d74a2f8567152254a4961858480af066c05c95290c86015c5498b33053e2f3a02bc02b058e066c05c95290526015c04885850461015e0cd80b92a52161416386670da60a4c02b8a5681730b1c0cd829301722a4c5ec8b33144a1b741a8824b03fe0d9c80f900f0fae159c17c82fb10b22dacb20920724860edc37285112e5e614a05cc19b058e02e414982f10c561a0418295ad27aa2452182c6670642384a180cf850b3d0bc616386670da602e40cd829315222cc417583512aa6517ca1a856727ca5c72163c19b05660b1a05cc19b056602e4163ca8f165e0adc160cbd306a24d145ea42b78bea190c03c829faaf2486c3e985671f0a1444a1d92d881730a7c72086d305260bc47208293179e2a4c5ca8b3301721f74abc429f83361c9494582c10c520adc3698293053e0b1c178c66706421f548168e0105930bac088945f160d0b1e5ca8bd900b62eca081c2eb02050b06481819a856f066ca948e4105260adc53a8b95171e080c11842b783361b4ca9482930cda217c43480b90fba0adc5468bcf01f2288215bc2c10c720ada160ca932af22cca0cdc19b05662f5c3698a9505260b04576866f05c6365c5cb91812f6207647c9834d04d24d8c5b642c18336003c015819b152a0acc5eb97b101f22f7215cc66d1f910ad61758d82856708ec0cd829300222bb454a8bdd002a0b94bd88bb50daa4a740fd94091f222e5a14fd3a717061544540429d81522fd20cdc2bb03350a660fc987a83675e848c08ad8833706cc36b819b151e4a0c175888714461f746fd419b8dae4a0c44387dd0c7a08ec149819b263629140ff89e283672f542e8823b0da22bac5498d831b2e2e540d99097110e1f746fd8a2485270a641498ce105370bfc4c3429985320d145484299868a295c1a8934515250a4e1a2834314890a460978bc282db177c0188283060a3f843aa942c82470a4c15d812302da1ba49868e890bae599413b82908527048c374930d0bae1a44148c6e9261a18a49e0949e82db05b41a286db2a024c04021867f0fae21fc7c0856709ea18a437492d9261905b615d968a824705b41a882bb0db61bb4875927f10f6221c33f87bb0fba048c1b297052eb20d147838a9e82470e1c159846d06a20d14b0281d701e2048c816868c82471f4441b81010246018418a416d85320aec1a882910bea1b6c374930d13662a8437690eb24fe092c1a2887b0d12488c3dd81d703fe05b4aaa83150ed60a4a14cc2bb06a20a442fa86db0dd24c3455086ed068a4a5a149c2fd26b50a4631892d0851f175c17a80b30e26584cb31428d84ee56543d440d1867a034213fc5590cfa027c207839908a909963398641255a0664436987511aa094e0bd953d284640143ca4231a63608563ee80aa83c718e419085870d590766369866f28b906f617395d0837718ac0d141b78c7a066a0dac283047e3872042c083010a467a0acc99102b222ac0c141b38c525b7a0d6c1c9258a07320d5c37d3061069e972910c834b39ac715858f1ccd063e451873329d906366ae8d2704ba307a0c4c63f120505f62e78f4b0c3d05e618e8ef882eb1b8c1df980923e64c4c27584ad27fe568c842405d85f63c7201dc05d0075000e001915282db000c23f414d80060b2209fc00329fd04f600196348257000c9b0412380064b5a08fc00320910406001875a81f3199c36982eb06c103b62af85c0818b57dc2e78240817f1524242866b068649cc43b867f0f6a078a05dd66303f502de6f582ff00aa0dcc9ca8338816b12bc1e29400814f18bc2ff40998822124204ac6d30daa2c92048c1ff0406288203ec0c90196461a03dc5d1232e5b7c1d5849b1f2501e65e995291795017602e825904be3b9a02ecebf1e2d00fe091911e80430a749ca401997be092c59b4015a50a492c252813d102e05142ea83ab251a46042848f37078a52fc01f83f9298e11bc3cb858109d5003e00782e12fe60d3400c8021143e28ec81687dd002a289c194805c802b003c170834d2fe628ec81687d50042287c00a8541064208ec51a405d942e19a403b40218056005200cc0150056287c517800f05c200644ec816d144e1b541a69435002a28ec39386692006285a00cc6d500ba005433b800f05c228eca4681110cd2285a00ac015143e1b544f6800f05c20d34bee8021002a287c02e85410652289a00ac021001e0b844f696bd0faa0d3400a89d9003228d4369866f05625094a6981fb144e09a42eb8754803300842b0801511c219e41d8823f046e006430d813d07a9008600782e113da5af43ee87d505c60d34bf98a170ce2008451a8077143e00544ec81010aa257c409586af168d01de36a91788043285c00782e113da5af43ea85e10ef600842a68a1e80eb0d0c1de4021946a00544ec802113d90176c0980150b09003e03b805d0cea01d451a89ed14760b9431c86670da60bfc1a1800f0b72214c439853d264253b47bb8719071a19fc241843300a25ef202ec075146a27b451d82e50da6285c7c889d9002a287c2a6805c80ef01d417f92090cee0d2411982391c3a5fa203ac0750ce60bfc4b58a3b00ee07ecb9d82e50c661a9c4338f851b760d24902826910d21ec44314077947619ac03ac23b13d9009e31c838f116221a415b40158286238451d8027099228d43698509002a) (q (ReplayFast.packedGroup 6 0x3dc1a180b9056a019405f800b06a21b7c36980570086517c980846d032203a480b953881d30d0c1b287d50f624acc3ec8733109618e40f1932101d24e6a07bc0b9017e002c575818f0d0219fc57485d701ee0bfc8a580b281ef02e400580bf15d6063c3408ae90c720ad4177835106b2190c781406580ae02e405f800b0da619d492082b501ee0d0c80b806481ef002c07b867f01722bac340816f15d103de05c80bf008e063c57540b980ae0f3c099805700160d4405c8b9503422f3c04f82870dbe06445b58359067a0bec09f8bb30a2208e4512820509f203dca96900f203e3a646ac87c70cfe091412385671ee63ed48b48c14834315943928fae8267002c28881330cce0d4436993450222063c33f828f0341065e005901700ad04ce02b800b202e002c09980568173002c02b80b9202e04ceb0c85848173015c00590170cda015c3698133022202e41c783cf16b102e61a893450cda1b4c088818f034219fc17580b9032d068602b83cf16d1065e00586e30c8657740cb9377109621a411a83a8832f002c32185cb2941063e0c79414826702e402b8bb3071e0ae419e83cf16d502e602b800b06a218a431c80b9027e2ecc1c78132827f050c28b828b09565492099c00b0dc657745e7841d0bc22ecc1e5851112b605d4512985706b213e47a440bf8cde199c575401d867a2a6a005c13f003a18f405f909710fa220c3d88733001608ec0998ab0801704fc175801d0c7a425c44387dd11061e7c005887b1f0a1b5c1a89415279a54041b586850d0e1c340eb874d0b1e065a09fc0bf0ba24a1400e8057166608ec57587f3008e1f5c33f887f1e1e425cb1082370c5260dc5ec82652dbe619205fc01d00ae02fc5ea8b330c761b6c376887d10f6221c3e38f850f761f74a0a93cd0fe611b457583cf16d626a47ba87ad119502fe175801d017e18dc05f81a1003a199c02b86d70ebe19fcadb801d01aa1b5c37688830f3e002c44387dd215e199c3af868710f63e143a684610b060c8c5838b4d06a24f34243836b03ae04fa0d0c01d0dae1bb443e832303422ac458a8343085d068600e80d50dae199c3af86870dda221c3ee887b1f0a1d34230858306a24f34b28836b03ae241c0cbc0f3027d02fe00e8b2f1c46221c3ee80bf29a2540205fcb2f003a388c44387dd017e0a5c5b340bf879e015a055c28d1fc501ee84b887d0f8e0d6c048963c803b007402b807b28ce306c24d407b817e2bb40cb8b6d067e01ec5eb801d172e19b43698bdd2a2e0b940558fc924b61ee42148294832f015c0cb96f91769065e03d8bd7017e2bb400e8b970cda1b4c2a69513299502fe05f8e01017e08cc11c82ff00f62f5c5ee95f330be07ea05fcb3500f62f5c00e8b97032e2ed41c7866d017e21240d140bf96da0d4c17d86df047208cc05f81fb13363e143dd871f062e19fc12195b530bd065e0a88056817f015c0a88b6d003a2e5c03d8bd70cda18bc48b884f0da6126cb46407b8476015c05f807b0daa306c5da407b832e2db45768bdd05ce0cfc00e8dd500f607ec34086dd037901ee2e88673033219041e8826900f502fe5e8867317ba2bb400e8b9700ae02fc39386d523862ed20cbc5d10ce600744cd80b10506065c0cc92ad075e61a20cbcbdd03f62bb400e805709922ed424d86d52a264a72058c5d10ce645d478783d103325a04902401d97ba00745eb823b15da19ac2e894092dbe07ec31482e50d021a9c435879d073e098204dc8d5257d00760588b6d0342015c00e87b1133606a40d981bb15da065c043809b0e4e08bcbfa8269224e060460e90ca832f065c0d041b380ae06840d481b315da06ee04f96b90e4d06ce0d08713035200743d88b350e4e06ec66c81fb010e598c134822e8353199c00e884b071a068ea8b85ea81630074425866703462bb402b9517013e19d42f285eb0b960e3414680b0834719d400e87b11096199c02b833f1f42545c1729321052a0e34043819784321c9a00ed51710d2199c02b801d032e19f499384830d4a02ec13b80b1816236720cbcaed003a21a433385e100ae1594a5782e50d5a120c33a80bb225e4064219401d803a2db41c681a304d2065c576833f2642539c7b84197834609a44348197003a2db4333827b00ae027c1c6856500b217ac424907b166a0bec1a9832b02d63d9c0e541a390d2199c02b81a315da027c33e82a905ae02ec35341a390d219d405d8df2832f0e3433384831f4e1a9444a867f032e07ea05dc67f0d0202ea00ec1a10e26015c43486670aca068c00f801d1dea5c0404d8fb700b2120c30e817708aa1a94832867f0d020a0405d41a383421c4c02b88690bc2266c0d18aed272a1cdc893833902f61b0c6d841a383421c4c333899b00ae027c13e969f0e6e0b5c89386a7248619fc52641a1abda015a0cdc16b035103de3ea9432812319fc07b40578336068402b90310e2a5cda02bc29300ae02440cd81a12a520acc0d18585036616141a881d915ca080c1188aea83672ac459682e328aa080ca3741a3856e2cba0d0c05705660a4c15a81a117aa2f4c5538b2e834302e4159805703461b4c15a8091052606cc5988ae917b25c5436f81a10fe6517c33f87d919465c420d9c05703662bac9ae8b328367015c1498cf50d0206cc18241a395ce2f545e981a3165d02e6317863917b1024652b8057148a) (ReplayFast.packedGroup 6 0x580c03e918282870e34374863b0db6035415d855f0dda21ec3dd8677251e08cc11c8359063a5cc418880330bba0be41c58317121a0a8403980fc823317842e585d71e861792069c6670db6034c175874d1c46221c3ee887b1f0a03542418351200e0dac2b3829881a718f453540bd873a17449428673046e3cdc46a876d07a2046412998748157158c8c096fb1e8a00d42ef816e811313ac1ec85c2810f2c5cbcc8b9c810302f40fd4077810e0224551808100ee0bfc11e924280ef021c0408089154601dc00589bb16f64fc419e8bef205a4d1433b87d50fba07ec3e385d71836081c0d98bc30a821c447e5809f29d608a4055408781120544551408181122a8c0a8808115f60b8c1a18089154601dc2af80d316f65af43ea8d8b0f62422414a80871219034e57d80891546034c10380a881a701dc00585430a822e948c08bc281032bec171834301122a8c03b800b025a050c0078bc32da2034c2a084a317c6068c6c59237111a1cb47d284f51ff620541a4828927560e3404084970a41068e0448aa3028601dc0058bc30a825b4457d82e316f64fc46c5965881530d0c6c594ca8113064403b800b001e07fc05481a301122dec9f881bb052240720d1c0770322076c5bd82ff253102a6054800f00ee002c5f182a51786460401596688153003c0ff8077001615141a28191035e47dc0d193f1015202220d7c00f03fe064403b89bb035e06ec044823904f23bea0ddc07700162dec9f89367203906be00781ff068a2f0cafd87d5037906a61a894b48153002c5f182a500562f0a044c07701522bec5f782e52f922a8c1a3800b26c61514134939501123e4c02c934d2da102a65f78afb2f922a8c1a382ff001e01dc00597910a8a09a40449181046a5b448398be3253a19d4c038e1d03f5022657d8bef05ca5f245518347174a02a404493bf05de2fd203bc1bb1546078c03b81a9045e06ec551834503da1f543c095fb1786129c0158afb240613448c0812d035e2e920f6c1bb15460d140ded31b17dd06a611281bb305e60f45f18aa3068a0d9c3ea8781045e50d40d196d10ace1554786800f02d651a4096893c80ef2dec0de8afb035201dc5f141bd96f606ec551807717c660f4ab687d503da57ec0de8bc283db2dec03b872720063f2a0ddc151037624845bd807780ee07b20ddc2450ab206ec5bd817f030e3582122c15117de0bac1a08b7b00ee42ba117cd8b12ba3f2a0ddc1bb17c62bec18f93f1045e306cb68893317dd08be5f18ba50a8615340058bc30a0e58020ddc1a915f5068e1b3837f2b5e1f4a0a8c15117c62d0c0d18b7b045e06ea0d1c15117c609140058559095a06ec2b3853502d6068c3e241bb8376407a122cbe302a215ac0d1901e843f4bec0054151946a0d0c57d8151067a2dec5f1822f0e1e0894102821f11ae1b7c5a1423d810205ec4dd827d0e6e3cc2040c0810e261894a9a800b174a150c5f78207048d0206a9a800b0102089411e408197de2e94a9a800b0a863f2c103816b18362f0c12291fb08060204123cafb126608961a88b42810305ec13e82250eb2197c04085d721bd09165d2800b0a8620ac4498343079e2bea11ecbef174a150c103893315f6146cb74827d0d72490c19b84f1060e4f840aa9336840f306cb6840d395f6034c1038aa31b1608d65e1812f04020d1c2c1821f0a8e5b4415282350e22002c2b38789287e46ca069cbef2cd22f0c57d80d3174908d61a392a2845f160c2b38c2723ed086625185470845081e2c18bc3040e56145d242079b162fbc57d80d3890a034a0f6d0af05d62fba03bc33d0fa61f748e98413174a3f2c03b8bc3064a2d0a0edc00b069a2a8c0158bc303b640740f1c1ff1469076e0978a34837b08f45a141bb840a28d20d9c16b1e2a2d0a0d4c34d0686160c17194950faa1f4c7c281a9174a06ccbe492a910be2a8cb7c858483670d3435796d10e4212942b38fe523ed06a63e98f850faa1f1c3ee834d0686160c338854900ee217c5e186af0d661c849cb8567299a47da0d1c205001d065e17581968343292c51e4197a9be40b20c4c6d327f905d608a94d5166d05be11183d0827f155c005413385c60bac56a40f796262e2c3f9829703b503a633398448147296c05181ff13f1028e0919097110e1f7436b8a5b068a488c85880a3156902fe1a880472b12534a059cc21252501e60248e8a80af19a43408fea8087175cc0b949f0d224f02005c04300ae065c5d780b30bea002c03c95290c862cbc1a8851107962f540ba82eb14460d6410284f91d32334c78040578166002c11d863f00ae242c7a7405780ae002c10380bf016618fc37180470cfe05f205fc00b016606245968b3304762ac43358b210b0a1b54a2089f48167002c00880b28173081473740b380860b045974043816602e402b8043079e2c1a059c04316661b4c0218ab10cde0d0c05c8b0729960bfc17180570c7202cc1a48335240a05ec13488630f661ee442688730bd61ab41c6842709060a0c0f68b148167010c558800b19ea2cc431c80b9160e0bfc8a582e30cde0d0c671867f0bae02ca05cc04301720d3418f80570da617841ac8ab10cde0b8cb5e945d0faa14f43d892b305de021c57f834a8173015c005813f008658642c280b90cce2cca05cc043067a0c7c36982c9166501961738351008e52ac34280e88087))))) (q (q (q (ReplayFast.packedGroup 6 0x19cc05295a11e6e5fc40588281008a12542d69412808b02fc339807d04764a14006855f047e0294ad08f37043a1c640229851039216f4aa0404580fa02fc11d9285001a157c11f80a52b423cdcbf880b1050217440bb80df082a52fa006c07d017e08ec942800d0016011433984f501560bfc08e84f709f62794374826f0086525c515411d80fa02fc9428043001a002c022867309ea02ac66e811d212d003605f807d04760d04006404580fa02fc918887d102601144d182ff09920476027887b1f0a21fc08e883e808b04b403e80bf246221ec7c284c9008a04cc027811d880656c49194045817e08fc021823b246221f4409811d0ce6174460b8039027612ec201838d008a124491996a72362465cb4a847508b202949748425083e35146958d6f04b20fd4462413382a204cc0b7807c82a301f40a8816f82f601f405f867305fe08fc11b84c92e1e013ca5e909682a3146c05f807d047617443398043038e07142b2856300a2029402780cb27564dac1a4983727f104ee09686e900fa02fc11d84bb071a60dc84b887d104a47ec0b587272bda04cc0e28051014a035e06380d682670bfcad9411d9e4202fe05f82ef0072010c374930d0c8e02fc7448178817f0f3c03e4097b09226a4a48407d80fa08ec02186d7012e5d0c09980bf156e04ec57e40bf80fa08ec04b86d702a217443398043017e1fcc1f1866b0fae2e9c43f811d212d054602181b7168904ce04b807d0476010c091c2e305d62bf204bc04327661ba416f809700fa08ec17180a385d62ae204bd621110e1f7431a807d0476010c8598097014606846fd89da8147025cb1088870fba525c52f8dfb13f9025e31a93d680fb00e403e86350246028a03ec0430072048c59f404382de010c18186c70d9a0f2caa24043826600e40b7807d012e2b442eb81750dce0f2cbaa897b00862e440a88629254e4fec34786910abe557c8d48c7d272a3f8cb804175826600e404b81752b8629e20bac097026601f45688175032a18a40214175af0e05d42eb949e82eb18a4099807d012e00e45689705254d05be04b807d026600e42eb86e715a2010c314817528c6065417f897b0d9e12b4514816e832b00e45244175826601f401c83cb0dce175cb9f8585145248c443d88851f0a210c0b784ad28d6156436791550ace0bfcb80897302e905be099807d0072010c1e586e70bae002c0a893fb0dd619fc2b58b3717c20a9c5774151a2164204675409782a204cc01c9181045219d42eb808500fa1b9c1e58cc10d2205bc24b97550a1a0e547fc8359012e0bbc7448fe31de6170c626830f2e1505be0a8867500fa1b9c09980390796330433f918102de065427b96b72bfa43aa0cac03917821aac56e416f82a219d403e86e702660f2c660867f246221ec7c2803926d23e242b395fd221e4cb40054151812604cc3748fa92351027633a8ef514ce0602049c5d7010a032406c82811f7501f614d809300fa0f6c08c809c828719dc2eb82772b2a1a4416a41198bae584c82c86910de10276099803907961b9c7fc987680fb024c09986e92302025c5068727028608a46ee8677013a3f8c03e89bf29d6046c7974097801600e40918a5b164a1b5c9fa40939bba175c049875514c6046404b4093826600e47fc8677012619fc875863d02a2048cba841518dd24bccbaa8726812704cc0a886c500721b44049812316162d0458c97530cd20442049c5d70cee196c20b84190de209dcb508ddd0dd2156497987271fc615e406f80932de105462eb86f12c264d1a0a1c5d7010a032406c82771f7504ce11f92850ce6066411b91892f8500363b69285001904761d3983681a7443c0054039832a18ec08e82bb00720c8c14380d30dae2c744ba86ed06a221f443d888721d649fc3e387bb0fba11b41e78b551e2a232c7ab8f75215e07440df40d3857600e41e79097110e1f7443d8f8510fa199c08e82bb00720c8c36897fb2e3649fc33f85672d42034c581833d1eae217c0fc83df2889034e3ee85e1052e034a08ec2bb00720f3c08e863b212e21f443d87c71f0a00e433b86d703c24dd208ec5e1023a2c140698b60823b18ec61a82e0823309fc13d8a39006d03cebaa800a81ab08cc1d9803680fb125c2ae84112d8900e601c807d042100e601c858301a900e6079863b0072425c1a688870fba0d9407b807d864601f207bc2eb15e503ce31d80f700721784563982311f60bac36b90970e9a1d7c95388870d0a1a1c3ee902d26361654079813d022a204486a807d857618ec374938327ba046401c86d110be03dc1ac85e100fa0474374831d1e565d54323411db01a5faa08cc5e106462b4207bc0f701a901f619194450db601f207bc2bb2a6a18ecb7c86d700fb1bb444387dd10fe17841918ad100721b4400595df213e150407b407b8a1a4c2201cc5e10dd20aec18e807b05fe54646f596852dfa015412082272c76488406e803880f75cb431d85e10db60c8c15d86ed10fa221c42587dd00f6047456885eb06a201f41c7977f02660d9203ed7772c360d9203dc3510bc21ba431d86db0646035415d86ed10fa212c43d87bb0cee4a3c119823902de0d6418b824b023201ec2f5838d028604e418788d51e560e2c323807d02a203f203dc70d307e19b4333807b174d05be35e82fb307e179203ed09d00fa451a0a8c6772186) (q (ReplayFast.packedGroup 6 0x21617387dd0f72050200ec085013a007402b80770cde1b4c1e781ed0686530a04ec0852b0900762c283cf05720a1400e4085801e157c04e850d05fe021438983cf1b823ffc0d8830f2e2e1714b1f8890813b0f3c06f817b183605dc04e855f01ae0c7405b4141aa46218a04ec6cb013a037c1988660813b027406fc2ff01090276201809d00ae01dc33786d302d6306c05283430a823e7206bd701272a36c48658332810b157c1e78084813b157c1e7809382fe0bfc042c1870671015e042850d00ad02161e780df032a049c06b82ff010a07ec9a28349066a48140bb828109320272042c3cf00ae037c0ca812701ae024c1148fe3281201dc31c821d0bae19d417f81ed2b56125c2e1809d1dea159c1a481c10109037e1e78127083a015c2af83cf05fe037c86295b3018e4af206fc3cf010e0bfcbc3866901be07ec06b817b2a1a3cdc03b818f0cfe56ea06fc3cf010e17d412590e505b500760bf801d0282158c0bf81cb1fc25a4ca4d40578e4e015a054d4f30b35015e1e7811d2bda015c01991c30ad6029404383512a1605ac17f93ab218a3724ad194c703da076c7894057879e0654332867303b60f3c08e8077024e021c1a882ff03da015c01381fb2b8604ca052c3cf0266010c17280a503f60914553813a814b02942af83cf0266010c019918501be068c2a180a90332223c79b40df879e04cc3358191281201dc032813a81535b4405440a580860f3c0998033009e15ac1728245260204ea019c17f18fa09fc38c803301be3f840e580a50d9a0a2419a8339006e0b2cbd140a584fe072c7f083cf00160a9c2d8829f03923f6c0f480a481bf0a5414d81ae806709fc06f8033053606bc15384813085037e1408339066e1b2cb41403384fe072c7f080df1fb6484c01b900d0065037e13f80df035e07ac88c40df84fe072c7f080df1f6e07a6a9e921281bf037c66d81e91e0a002a0e5c28b05320a9a0d7c17f04fe0aca0d5c9d5286a28aa06acc7d05fe19f42b2809f141a08e406a968f0355048633e948d01560d3404f85650cfa06bc007823904660b1c10591071d5e16b42da92fd2f06072c09093e8858f08cc04f85650cfa5d94b784241875a0902160c2bb168a18e459f42bb8c6618bc5a042b98a7e150c0ba42b78a3616020c5c51b03150ad628d8f8a801714d400542b38a6e002a153c53900150a7e209800a8537105c00542998832002a14ac57700150a4e297800a852314a4005428f8afe002a146c575001506160c2800a82ff05fc005428b8966002a144c4b5001509fe2ac800a84f7154c0054247895a002a02bc6dd00ad069eade81a683c30cf48ce40e581ca0782112c66729d907860ab84668377150480541b78d0240e2042c08512fd06ce36e81fa82f357ec3ea826e816706ec0db81790652002c2a281b30a0e12a496480b282f302cc0db9755048d02ce0dd81b7044a091c25393c303f601dc1128247037606dc29e817904f6129c0f0834924fa144c94696430736449c059427b844a05e403b81bb048e129c0fd81b70a261344946838d133a22542b3848329b63c32112d18103750786c1684ce82f305bc2a88178837706dc0f08329044906de0dd867b036d09e6ac9877b0f3509de07c800e84df37ec007408183fe003a006c00d010102a600680a880ef003403b40bb801a02ea077c00d01dd003e006800e8037003400d41fb801a07ea132c00d2d11094e0068954848f003453f4245801a605211ec00d2fdd08d60068de0845f0034c1a4227801a3f2a112c00d2f6108760068d8a84230034bea4207801a21520f6c00d2da5078e00695f883c30034a1b41db801a337a0dfc00d2ac906f6006957e83770034a3241b7801a164a0d9c00d11ed06be00689c8835b003428141a3801a2e320d0c00d163d06560068ad682f300345d54175801a2e7a0b7c00d155105460068a4e827700345954133801a2b8a093c00d160104760068af481af003448f40c1801a2fa205fc00d16ad02c60068ac8815700345c040a1801a2c4204cc00d16c5025e0068962810f003455d407d801a2d2203dc00d14e101160068a8a808700345e44039801a0e3c11d807680674cc4005401d894e002a006c033047600340219631212d003603e96f9110e1f74019800d00fa010c01c86e9261a021c03d801d16f202840224087801a010c01c8beb2f1a2dda03dc87b1f0a00e403d954f13522d0203dc00d00722de4af5804585d6049a019c033007201145a080450066010c01c8beb008a00cc006803913522de2022c04500660034021803915862bda022c0430dae4a0c44387dd001a00e401994972d7a2dda019c07b00fa01142af80430ba219cc942800d0dd208fc11b80bd0e325f4406480d9014a0c74906803307160874bfb81ad0b7a42a4c1d407ba50a01f400686e91afa0c74906404580fa1ba41ee86e900fa02f4c1b9097110e1f7443e800d0e4e19cc979800b099216142e8804527f20304bf54045801a010c36896f3022a217c043809707c5003603e80bf250a00342af823f046e011404c809a808b02fc03e823b250a003411b855f008a223c823404580fa02fc11d9285001a13242e88673008660dc84b887d110620943cf80450192031c06591b1080602ac0b5817f001613c48fd961b04ce01b403d40ab81ae011605f807d04764a14006823f0abe) (ReplayFast.packedGroup 6 0x841ac8deb05fe43140c2805502fe00540a340539e56090c12d8cad220a3bca015c00d004203740648007008a005401588ff0a2256f43218f271d16014c03c82e100fa28ac4fd8a37067a1634aa9407d84964d144fe407baee62a5cb84826d06024f8a03cd3ab1bd608240c292468043001c03e8079004200ac03d800105863bcc9d9824f023258aa03dc045002a1614121824b00f6001c60780450ad628b4499814313c901f600680c9008a008403c903d0002451c162824b18ea190c015807b8ad628aa03cc0d901ba011415b80071e5240f400082c51dee03248a3807a8043036406e8045056e0324003802b00fa3ca4162903d004100ae00680452b7a0364064802b06b2451c28880a9112100ae0038079005501f62b589f680f709646554021a28e55da003c00d278e00847fc804518a601ec00a97eb000e01f203fd2e70ead01f600680210c863fdc38293b3002a5fac288807d05de437c45b83d307b23ccc1c782a108665fea03ec00d0042190c7fb93b30a224cd4025800d0c860fd41f08fb32d2a22da03dc8ff001900860068511004101de0068c7d208e19148cb4021801a37ac02a8349240a088c9d5811b18fa008482386450baa523c38440219bd60bfc89f800d069248146f5805518fa4eac08d8223006e008417f80770de609aa03bc707001900861a492051bd6088c02a802118fa4eac08d80370e3200540dc97b680af0bfcae04045a5420032021c00d2a7a0d64bc386430073451c6304033801a14443219728803b059c1c2400d802a003200dc2d101ba036406483092766175cb3b86e72376198a007d43d1c4a4422006c033001a02cc007804302de1b5400d807f00ae02aa00dc033001a003c021816f03da05e2007c00d016600cc00782eb0036026400e8111215e19fc35996d10faa0774787401b801e0034022807f026600e400d81fa80730034059800f008a0d1403f813300720bbc17585b92812099414e403980665b44a65400f801a02cc01986d5001e078c088807b00fe08f42dc8150801f00ccafd800e803b00340228345016600cc04c81bd05d6070c088400f8faa0bac137400d832200cc006801d013202ac05086d5037e0bac007820701623e94a3980650a82153433f8077017e0a7c919400f8066003400e80a1015606fc39481fb05d60d6404b8099013601f492e86770e4e003c0b8867f00720b1c05f407d8c7202da01cc67723de0d640df831d2e620dec01c8f1e801f083410585ad28860c74b3188cf2ad10036019800d00fa04ec36a81110a82153407781a0801b02040078585063a021c0d185410019021e2c28543001b03cc006400f85f60cf418f8359037e00cc007831d181e217c1bf87bd03f2012436f92791249020618f8359037e00cc040808703da0bbc9774087867a0c7c11d807702420c843ea8296810316144d281ed0102049c02381e1204219fc0fd82692905020619e9473204209a433a80ba80af02040684033806608bc019823b044d00ce01980870e16010c10e807f0242003c055816f025e07fc1a692cd203a1f5409f8247053e0a9c3c0819a806700cc0438253013a02ac11d812703da5af46be87d701f6015a04ec07f013900ce043823b0cca00cc6be812704a6037c07d96bd05c61f5c02bc79d074e17448cb985b0c5256ac130805700f9037e33280330155021e33380770476021a06bc5670ad6034a043c66b0e1a07b406b808703f5035e1178667281201da066d1d90015030633e813f04e501fe06092072a7a0f3c13e8677230a01fcb83805102da1cdc89380372e56490a060d2072a7a462cb4f40a9ab026022052c13f053e113204ec09d014a01f418e800c814b027411e81ed03f602a436a80a50cd6021e5538086815302740fd8015008a04cc00dc01b0d02020449540a583da07ec059823d10ee1ccc4d7409d85fe02742e790272b56091c05282ff0ce606d204ec21d002a5b4403b82ff0dce175cad586cf048e029413480b3047a07b404e80a904ee0542054c0b3047a3e4a052c2ff01490276a65812680573a2c652892502c61e5c6e24015813a0054bc4965503f601dcab8838d005646041178509261a404c059823d24ed00560548509094a466c04e802b230208bc28481fb002a01dc98685cd202602cc06082110d0233d408e8195049a021a060c0770b9a50aa054c509094a549491c924b207e00ac04e80a90dce5452054c647261a0332052cc1d2c460ce204ec4c30dca129404e81450056455204ec50b2472130c37284a50056545204dc5650136089c11d822e8137027405480a50abe09fc38b80330ac6159405f811501321b5404d8218813b0d3405480a504fe158c04e86d50d5e010c70b8720813b14f444d81b30a7a22347c2889b0d6e0272054c0a50abe09fc38b80330ac6159429e856b02ea0454027834d0daa02a438887dd205a0302054c6690181029638b80330abe09fc054856b0e2e00cc2af80a9040e158c2b2827f067a02fc04c823b00ee0e3c052800e816f08ec03b40a9867a0452052c4f90151027629e87171f3e1c8c33f9656803b00743398032813713e40074057849607ea019c0570686461400e8057006619ac11a807d0aca08fc11b80470cfe4e2404d4033816e01f41e781ed0066027405285410daa16e402b40b7879e07b4019809d2a06029204ec0150039))) (q (ReplayFast.packedGroup 6 0x2941878dc9228e01040268991013607dc0f783a30ad64b2c0d28c6504ba38da04dc0a500020c3c1ac97872a7a451c6e48991021e160c8e3804103a60bfcc04815306be0aac04d83a30ada04ac08f80eb1935026e006835905fe4314a9e9147284626c415b86e50a22091c0c284011f8a0922026c00d2a7a0d640529787228e372400086ff22e2026c32286fb0dea18a417f94230b0616341d181f7056e091c86282910d9e05fc38c925d0b962a5c33289cb2855010673a934318e1007600e800d008201349d9903d2c1e426c3218cb51dfe02b612f8f54809b00340208001013a01341ac8f511db232d437f808a813b00340009147220a54f47a88ed91dfe1bfc12d8f54809b02d4026408b84ba3d52026c00d0a2245c2020c00d00020d24184830f00820134c0492050a22022a046c5110019022e7718dd71c360c4c0458f6304ba096c66491051e21022e0068645203235bc1158f1122e20b8c8838880809b00340208001061e314cbf583850a32375c09790fd24825b7488382a322e101060069787276654a4629401d81420074026808b0082056c0b0809c80830d641c28dcf021e02347a381ad1032207c3b387412b1e4cfc0568e57024a355c02080712b5232d2046c4b9026a0ddc27f408b86b202c468383851d2e373c0458cb500e603946ab408b86b202c41c28dcf021e3a5c17080b309c600f40b580710e761d9c0a593ed279a42b478a404d89ea5e1c02680b10116023405ac22b231d02360589405011a09646d78e75021e00f403891010e750236a0280b11d0636fc087803d00e21cec39e87670f32052c9f6819f0261022e00697870116451c0468c7118fe326c12d8ccd0c860d8c03e809985d628da045c2ff019258ec04c822b01150266006953d2f0e000463f80991db102c60ad815f1b45022e045800d2a7a000477f8c9b0133575404c890281170bfc064963b2a7a000412d808b01323d541b18ea68133003403982ff018e431437a864307c20264055d5d5145a4d145154099a3d60e5a045c00d021633343229018809b5e1c883804d187a31fc0ad810f01160414a9e8c9b196a0c4ca3e408ba20e0bfcad98125184a01040f2808d041e326c0c880e702621d843a482e30115013617f95b3024a0584bc78099011a47d4026409982c20384026c0710e82207c0d6401d8162007417f9787301237dc8838c5504b202ac0828e02803b02c405080a5003a43ec7da8e111b0e0134bf584b91c31007605880a1014a00740f3911f021a02d404c8dcf196a06b401e881b103e1e643a0813100e20644070820e816b0034372911f00220e1462982ad2fd63fe4a9489031fee583405a8c3d18fe04bc25c824b21fa330c03f855f0ace61c205ac00d02ce36bc12c8dbf211258648da401d9c22361c00e8c548163000418780a509ea02c405a82ff301244146f48e1106c6380a05ac00d00e6029405a80b718a65b74b0a85c32482319c68e90fc816f012474b40b5801a01cc1c282e11c223a5c6e791d924d20714bb989d12a520d3a058c0a5016232d462a8c3d18e247640b293ab070902c605284f5016a02c417f9787240a60246fb82590456380a058c0b123b202ca05ac16902ce368a059c3851d2e373c2718e57007a07440c982d881633844616838481570bfcbc398091bee02349b940a586b254f417f9787301237dc04691471c06096462a40a1861e000204dc2ff02b605840af809b2b66237404ed1071879026e63890bb1b45026604c8e1121f644ac65a81671b9d02660ad816102be373c65a90a91d2d025e0068001199a1bfc66440878cea0292040c3a130822c62029d06d1f59008e01185850a8a0182011c05300f22c945e08a19001a0d141a8902d0fb6210c3948bbf2aa607fc0079529009d003e00683510e522efc2eb86e50ad6035c1238b870d9e008c17c84f5001d01e6008800c80a71b4c1a280530cce0baca2f80f913e5014e029804f001a1c943698b29143a07fcb5a953b01d10186006850f0dca1c9413d8247051a57a2029c2030da60d1402a8b29203e5ad42b3856b00a5015610183450461014e06980e8808b5154a60402b8092313a010c56b048d00666e9825f186d001e65e8c930d3a32d2000c00d00424f04000953d06be0d646e491471bd60bfc60e8c7500aa1914b304001801a008402982570002001c607802b008a0054008858500c200645f2866703b20444578920702290186006851111fe001c03080fd07e6441c8d54061800e46bc7d691aa80a7003401080070c864f0402980008057003401085f504ae000400380450e0a23fc288871500564034793806117fe3cb474082bd07920f841e983d909ca0adc4db8ca52e963c7c7928e0b01c259c423095e70e7639443ef8293271a3c8a030c5f5000e036c0e781f103ea07ac86186931ca2382c7458ef31e5a3a04089815f01e20abc1ec811f08c23c92015c00d0a221b9401080b500564e144d8835f06b259ec7dc81ef1fc2015493d402b801a17d4015851111fe004438280150042095c0008007008a3c9c7408f2907c20f4c1ec8f1f1e4a162c0278019071e03f412590a308662c5a015c00d0e0a1c4c28880110dca008412b800100c2001c86f869308ea036ca1183c908f63c947938f231e523bcca0584e90cc2162c07a82af072a091cb4295db056a3942010c02b01b2) (q (ReplayFast.packedGroup 6 0xd4434585f527663b7c6e483592a7a0484761831f228e0ba464280a11b66056401e807104fa1cec6d387a304e104ae02f80790d021b742fa867f15f2092c9d98a3306a20284095806306b22de476d8dad05f60594807412b8122031a080c01515c1017e04e867f0d02017c36e824b012e0d442fa8af914665a8412a80151782018c1ac8b791db6078417d84f9201e2f840ff80f5070d018e33b82ff301209f46cd95b730b202848368c2c80bf173431483510dba092c080805f00c659f2080c14d04960d440a9831502921b4c2e6815105fa092c04b862906a21a2434586dd002a0584301885710ba216c40987dd11460d941b393cd05d207e40eb812b0ace04040ab815f040a20e42b989a30112013a0b0c149012e18a41db84eb0ace407c98093cd025622840ae879d04c5054e2e6824b06a21a2434586dd0f7a1f0411687bf1096216c45387d72c824f341b2836705d2075c08087f50c520ee41b885e682a31b7443a87bd2aa90536059809706a21b7425086bf0496555478e87c10ace216cb3c964081db15ac10f40b7816247e2041c083005a5a5416691ad187e0d5423a8d53016e03b20a5c3852fd613e4629401b9886316c0ad8cd48003006c0004147849200020a2d5310001005e00b8000816702cc00041438616000204bc0970001024604880008283157433a80e08047008c521402d814a00b208ec073215242d2016c001023a00b209dcc8319a104a61848000824f09fc92e411d8122031a089c0f1042500b60168239077600b405780bf016e084c2eb82331c664624afb402d802a00b201dc0b704261c54089402d815e02fc05b82131c6600b4ade82ed006a16140fc803b2c36011456e8ae1024e2aba022c343008a2c945e083510cd6302c1bf403b815e02fc05b82131c6600b409d95bd05da16140fc811d2b7a0bb41a1803525ca084c01d84f92c56276c4f589e7024f0d4431c8f0280770d0c19e803b0252567c780403baf0e082407f803a823b02bc05f80b71c6600b408e8141024e2b420a0c6d528e20dfc1a880a2824f5f1c27c80d70cce1a7c7448f1681af2ae406b901e823b1b54171836d0faa217ca2a866b023a035c568402d80021c5438980af0b9e049c0cc8f37061e00b4c28413b815e02fc05b95bd05da00d497282130b0a07e402786d5028204ec0a180af017e02dc62494f50cfe05f4bff414395e603dca39835128be1a547814141ade60d0cbc38209156603fc1a88b3c82772cec559866b293904d6b0d802881a740b44eb409f8002199c332809f14be27f407e801503fe2cec1098b29054a04bc27c829f027e034c1238719054e0a3c04882dd06d2369204fca0d013e1594000809101ea27f41e7830f06b22c3c9bd93c9069a4fa2099c0b7035104a617182eb158d049e04e96de824b00041fc809707f504860f980a906b1047e17280a2823b3a249808b408237117c0a688070919046605b85c4822744ac9e44035aa7a471a016c1292001007e01a802d003e0602018c031005a007c49782830cb902ee05d8000821b008c543410b848e13b200ec0150039040e1a889cc801b040c006410585ea0032033c067001903f6ad6800c81f740a400640f5ac320032079d615001903c6481800c81df4a7c00640eba4820032074d5290019039ea7c800c81cb500400640e1a46a003206fd3e50019031e7e1800c8183146400640bf8e02003205dc6fb001902de392800c81671bd400640b18dca0032057c6e3001902b628b800c814b190c006409d8c8a003204bc6ff0019024637e800c80df5914594405980462a22020c023150900860118a54803b00041878008802348241774009803a01042c185850042016403780091b9e00340398d571826160c883960f228e441474d80b71db2032406380cb1dfe159c17082b704b600447aa962b05c60fb40609121015d01be02c806f2c1e0272037c00d00b200842c185852fd61444006838500e6160c6eb812f21fa4dec17a806f0ad61c6c13f8f65187e0732037c00d00e6160c1c28dd7025e43f49bd82f51fee1b742cc883b1f0a1c7433f8fc307c2583c1c84059804201042c1805900de02441c280a5012e332464d825b18fe4f0416895bd199e054c38d84d71995029600680a50a223c42052c00d0002097c05286ff0c864ecc8b840a5801a14447b14091801a00047a88eff196a1bfc056406f801a010400084f500123bfc65a825f04b23d5476c86fb05ea4eca02cc0210082160c2c282d700de00246098dcf196a059c170805913e60cf47d286df03c2408497f86650122286a02cc00d196a059c2c1800109723d1c184909b00b23b6437a86fb0c8a190c66982a300fa615c74b8fa12e1101be01080410b0601bc935808b014a5fac058808d1d4902c600683850b06080487e93c904fe06ec0b185111991029600680011ea2373c65a8e970dee1bfc269816302e60162045c105034d01be0108041011a3d446eb8cc92eda386a02cc3851db2022c65a40218082029401082ff301248140068511009a08ac7888dd71992386c11c806e80430034052804127565e1c90282ff3012160c00084f5045601341e1805908021bec010800d07920bfc37281f1056e0a4426e87190c9e1b3a010c00d0dca13b401083a2814b010404dc04b240a013600680112cc101062c1953d238e0d64bc385850002) (ReplayFast.packedGroup 6 0x586c177804f040a003c02a82ff301202341c14055802a1614b0d82ef2fd60d64bbb8f0118163e9473f80910cca5d047d0821280873a6446b80ed06b1003e021800f2f0e19dc13e918f30b202b2007c0f1001d011e31c823b1ff1003e007811518a6010c023823b002a013c36a833d0b0a4d1481681110fa6199c7c28b3717be01ac4b4400f802a16141ac8047040a02e4bf58079002a015419e8f570faa1f4c3ed83211f0a210c592800f2029015600a8b0516ba1ca431c805516bd02e627c8205008e023406387152012035c123800b0ace166c41d88471f0a1f749e694031eae2c3202ac02d1d39011e02180471c02011cbc38055016a02b6050899080ab5e1c17f8055013b54f48a3405580860ccc0248275274602748548004808f0d64c0580ad21860b5c02380f12b31011ec05835900aa03c402340558142367a023c2051676045419e81e128e62f9433f98168087010c02380bd2f0e0b5c1718ab906a202e4a9e80f1002e03dc1028038808f0bbc0238054817b010c05e4047808601e40708b4115f2011c33f8031302e2faa070c079008603c431780150b0a038400a820503122b8457e84f901ad038600a85852a5e2bcc59d97ff0686517a021c0f1008501560508dc2808700542c2807900861b5402a866701c20b9c1a1877b28be21a402f822481c301e4021805505de0bac00a86670daa16140498ab312220d44a2f863901f2063c0db96f31b86291c33f8af12f0e41a49fd4093802a199c36a858509f20814804947101a20d1403f8a3d155609fc049407f840a13e4333835106d6019c3ea87d31096204c7c284bd282a1aec34c85e480ab1b547448045156a4094577835109f24d1406b8af6808b00542c2866b0686517c03f9470808700542c282ef00f2586c027820500aa2c94bba8add154e01145df953d002e010a02ac015009e08142c280550c720dbc0c482311486370c01a81b12eee050c19a40d7805a02348048da5048e466a066c2e52b3d02f61ac980b01730bbc056c0190092028404ed1071b3d006605080191b71023e0bf9242810b05fc13f81c8801702c44ca800a80d332e462793ed186d019e10280692459017e02f806700eb5e1c17f80310cfe01d406b89fa80eb6024019406780be5e1c63e80310cfe019c0428b4516822ae407493fb0da60d0c3378075299502161a4920504d20afcbc382ff006219fc342809d0da6199c31c95bb12722adc1a194cb10c602143d987b510a621cc3ce87d926423ddcbb095932636109c44c88110279019e02f978718fa00c433f808f023e019c04ed5bb167d019e31c95bb156e0d0c033408f968a2d0455c80e927f6076403ac5db0a7a16140568241098d017e018835900be0bbc03a8b4513fa2c3c55c802d069a0b8c73f80e9040a2cea03ac05f2e5a0bbc1ac80310cfe047c03a8ff7070a3fe401680a501d218e462982051d0d01d603a8b3f13f200b40748e7f00ff081459b40758c723c0c0528ab700cf40b43ea87d9085e31ec33a8b1a80bf00c433f805f12d22cfa02fc05f06b21b4c333867712d22c341608ff702220cf40cb853d0e32038404880bb167216447ac405f92d22d1202dc0150b0900c633f86dd0d0200c402f8629012e02ec033806d013a2d04369807500fe2c3c1a6833d05622ae433b8719002a2ca402d8b1d1f1e027c09f931f167501fe4fe82ff00c660241798ab905c658bc97b40758da600c4340805f0176025c33f807480cf017c05d809700621a0433f8067013a0f645a086d300eb27f403a92f71572018c92e8b0f0a7a0d3419e837f013e6102033c05f00621a0404e807f07e60fb4883808f00ce021e00a8b2880cf2d041c78b1d010e03bc2a08b3b0ad6019a047c07f220e017c1f683f300621a0404e8b410b9a24fc04b86290d161b742f3884910a63e143d0826304ce17f41748f5d1eb63a842cb836302361c8203fc0310d02017c04e8b410b9a251405d80b3012e18a433f807f071a179c42987a104c6564c2fe8ab9198a5a8400a8147165244447c789fd09f22cea03fc0310d02017c04e8b410b9a17d49d980bb0c520494460801516520e3c58e84970b0a09e455c809f141a50ac1a28a5e80eb00c4340805f012e17d40fc81ff040a023c59d96dd01d5017e00a8681006219fc02f8b291e1e465c07d86d504d22c742a6823b017a2ae4c24886505c63e4a02fc05f00621a045a0405f81e2005434080310b0a2ca459d805f00cf01d455c89fd040a13e495c8349240e01fa02fc5670ad6091c058808d018e13b438a80cc806300c41a1828706a21a0417182ef06ca4d7412581e10fae1e747b7862900f228cc5bc97871d7a03c4a9e801701722f82018c6810cfe017c033824b006219cc57c85cd0c5e04aa018d71905fe6024bc382ef123627ac43280eb00622bcc0588015011a09ac7be88d5020213e402581fd190104ae57c971905fe6024bc389eb10ca1c4c38b867501262b540638097016600547be9857071e128c10d8ee102b637d2080c20509f2060473b8071aa7a005a033c6810cfe017c1258015067a0d141a885f52d4201c412a80d706b22d8403384f9011a3b6a06bc08d00c501c64eb95b705c1019e53780f50229017e340812b00be27ac080807101ae019c57940d7840a035a038c62f00e10406317867500e32b5402d810080bf04ac317805f0496)))) (q (q (ReplayFast.packedGroup 6 0x317c065808923a201a2065c38506b20004058801709ea15ec146852d03160ad4277819102720f4c61b8137195d023603c80010c5200c4015871d13f2325c4fe4017811a005a064c62f276a245a03ac62f0055005e05e8075196e508c8a78cd5006202f403a8cb7019254f409080a1146e005c61640c980ea32dc1758dc9193901d61a480bd01920bfcbc392053012320462b831301960bac64e82ef21be01d466a40cb80f227f402f8cd5010615a2064c0bd30163fdc1758c9d21be00c466a40c7805627f2062c2eb168900b60168126802b00540a540bf802a04d2010c0150041025600a8094817b00b4082404f802a013a05dc01530ad02e6016925c815f0054bf240ad805a5aa204ec02d2bd9026e00a97ea812300b45064077805a039a037c015222101ae00a8b8880c700540864059802a2f02028c0151435013600a89f2809700545934049802a2b7a023c015177d010600a8bc4807b0054592403b805a170201cc015160900ce00a8b5e805b02ec000402b8062092c1a894152616228435e90f2804b19ac1a182e30dba00c494e89af125614f443381f902323e147cd4023935e4ac489a4019802a0bac02c400f819a602a004c0091c1e367c0b38c6c801332dcc008e98800b00c4091400385fe018c90382d31b35000600a80050006476409093ab070a00040048b3d01420bbc79082a101e2161466981c51b265dcc4eb80d3042a274a004c015000a000c09091d927560e14039961121f607146c9807901e25dcc4eb80d313a6161410a40018006584c93580008007000cb0780030252028481d93b32782088405780f1019e03740048051001e5434afb80372dde185c96382b72bea0a440488446801f01449e080cf04424ecc09480c48013005400180052f0e0e141ac909b01e21614017801905c20024b158dff1816324c73f8d41021e00f40ce81310ec259643a496488013426cb0982a90e26031a001c0050006002405a83848013000c88280150142000c79082ef050e37240028033076a374c76f8cbb00fa00f405a82a11932286c51b89fb14620b840c68eef0cce0a5c19e80e31b1a4382001c0a10056000c1a4920500f2406401180ad0056000c1a4920500f2406401180050206003c0124003806600540118005005a54f401c809d284600ac8a780792fca0ed4b4d83d7007628440208a1b146e27ec5188a1305d600240c7854d1c0e3b0c2c182bd0d0a49340e98002801300545098a37093e28ac24280088083001403e80311dd100ee00a80f10b0a00ec06a8a972e1257cc136403b802a00141da97e52c565f1c761945d00fa27a2016c02b01362cf2015c03306b200141c282e1067a00ac03e8a3713f60baca398f03204219fcc3983b480570d6400283851dbe3af41da823b2c55008e883800500460e141ac8b3c8047044c00281292b660794016817f02f6008c065820d2a7a041cb4a82b7003e01dc59e83b52baa00142b5813b1eda00c451b4023825256cc0f280f1042d003e025804c800300049e04005801e0104175802b000a04b40178047004600b4883803b0c6601247fb403b830600ec0634049a20e04a4c04808d00a9011e01783592a7a00d489c82ff301201ba017c02d2765008e8838b3c800b010401580230daa003c096804900d60d64002801505d602e461991d9038e157c2b28c5302965fec102802f1d0e0d0c023959e817301cc056c33b018d01ae015800f025a0bfcbc398090159012602082eb0056003c011812f025a04a40249787301251fc8a3804b019201348d4404986b243f473f81630092324a015c0bd0056003c177823304a208ec6e48023025e02d488290fd01e2327c0078163078e32ea015c00f025a0bbc4df9105016a0bdc01592eb008e24d2020c0410172602c035802b017b03c4669402b801e04b41778359137e441417b92eb1bca055c0b1802a80d7602c1ac806b000b02f40028b3c817b003c096960f017a4764aad80c6817b47046f2956b04be055c015406bb0160d64016806b27662cf2035c00f025a01cc078806a8173003c09682ff2f0e602405a80b9220e023462c40b9801e04b4020978705fe602405a80ad80de02b4a3f400580920012037c0c118b201cc88391ea8083003c011812f14be0d440209787016a01ba020c0150082003c011812f14be1b545378f7f03c24084a398aa504d219fc078858528be1994b314041801e008c0978a5f06a21b7c16b80b914de3dfc17d80f104da0104121900e81735e1c037c0f10083084c13680052a7a00e2011c01500820bac02c801500820b5c007802305d62ca41a883cf06b22d840378163040a0594024804f018232da037c01505f60cf41a886df2a5a403c0188243178a00b40024041802a03c4020804f040a1614011823b017201bc04a80d1079e2c1205cc01501e201040278205001e04b4011823306a20dac3e98f852bb209fc05c80bd005a047401a8255167902f610f83591cfd02e609693c91b923ae48818cd31bc9010600a804f040a008c11d821300420164020863906de0d446e48e9c804703c40114055825a0152011c0b1004501561c181672629008e011800f025a0154056c07300d74dec0634023802a013c10285852c360bbc011821300b23004335944080ab005402782052c360bbc007812d00aa13d40b39315017e00ec6344055802a) (q (ReplayFast.packedGroup 6 0x3ac33286d503f203441068145001a0d0c0008011016603041e284e509ba571c00a82eb0cee0bbc5628057005100564e08afd16fa015c11c801f257d00360008629018204cc0068b448023030401d811907b202da005c0c1051a091c005400980f2004402d80050002025c0048041008e013c10286d30312199c0688049000600ca004c0790002025c314801100b6001436a800917be2f9433380f905d6044454c811505fe0274c0481d51736032c02a962f06d60e3c25f87d4801301e4002805b0022081427c8001012e18a4004812d025e00541758019167e297402f818910e22adc0488b1a8033081436f835111ae019c2b3856b090a091c005827f027e29ea00ac011040a000404b805b000a2d1455286df06a2010c017803519a654ca004c00500b6004410284f9000202cc04b9009048e571c00a8b450dbe0d4446b85672f8a04840049532802b01e402d84f9040a402400981890daa199c17582310222024c03f8b0d2eb60bfc047401380f2091c1028001012e2cfc5f586df06a20bac46b80670ace1214005813f17410046002800780f2016c51580af1462014451b86670222033400982e0800b00140038015002e0044063401780f228ccba69344802b01e41da8007800a001c0078011002a6104337809f1571005603c800f0b9a000404b82bb0dba00c46f785e5014e602c42483b705fe60247c2871d0ace13aa008c667002226bc4d0886880230964478400f80f2000404b82bb012a2d049a282eb06923fe49038ab5004a0112003c005049600c4a0a835100562284453825f0f7e1f7418a815d06d5001603c8019000a160c00b84f5017a001c121978704ae53c400a95bd197a006c636805f05c2163402e40078032004400b84f5017a009c0038a37019a003a003c017000a13d40138007000202cc36e808d0ace15ac085402d80a200ac0264027800202cc00c8011000e00142c1801709ea13e406782130036005417f8c7d275605ec00f826b036200dc11c80be8037006400380d28033001c0028583002e13d4a9e91c7019e01e40028583002e13d405e82cf06b20d2402d80af00fa28dc0288a310cce004e013945d0356284c06a89e88023372400b80050b06004c00a82ff0021004e03c801709ea02f492f8007000a160c0008cd30c52600c636807d0b1a165c51b89fb1462199c92c400780f200142c1805b002e13d405e91d902424eac9358015000e004c0458c6d0b1a165c65c8cb503ea04242398797093e0bbc4df807a802700142c18017024247649d580151926001c09080050b06005c8ec93ab002a13d405e80010166583403e8098800f04840028583002e47649d5801524d613d405e84f9040a31b4ade92e501161a4c6498cbd05d600c40204005802e13d405e80b1000a02ac00391d902424eac629960d18f2030c004800f85d6324a004c1212186334c0714007802e13d405e80050156001c04e8213019d001e00b84f5017a00140558009006a30fca6495bd19a64b941098257000e003c62981d52fc200c400d400f800a002466994c9002e13d405e8c3f2b7a095c003803501a602aa004c01709ea02f400280ab001e0024067400f802e13d405e80050156036406d90c3298e1a4c12b80cf000f001400b84f5017a476409093ab18a631e400380c2800b0004314801709ea02f40348053000a03bc00791d9024200249d580d901b615ec34985c3023247b41f283d90abe09ec06e8c6d1926317c6578cb92c6e32c2007c0e1002d002603c801709ea476409081550f2e4eac037800901363fe4bfd838f18de059461c400580d2014c0518141000a079c007400580f2001400b84f500e202c46278c4b014204a41198239185609ac05d8c510972026c00c8c7d2425003e03480a300a60504002802d002e13d403880010c5202c405e91d9223e00fc89580a909621b3c33b80f50172509c06e86230b4a196460f8c5f186e32e40098cb2800b01e40388ad1000a079c05a4005802e13d405e8c4f000a003c0419204800b005c27a80bd18b6001462540b580f242240aa400f80f23fdc7fc800f0191014e02990c31b920bbc05180010c52005c27a80bd01de00b406b80b501ba313c071c7970011037604d90fd094604bc03c8ff71ff20dd4bfd40d781ea0bba016c02d00c1028e03c80b1002e13d40a4815f01ae0d2405182ef00a603bc61681430176482406e405385de03d402940a381ae005c0ad814909ea02f407193b3014230bc0148313018a0b8c051803101fa006c041867701ea509a071c14901c313d406740dd81363fe4bfd838f06ad035e00b814909ea034c03880ce81a7005c27a80a127d1033e0508c2c819737248c788cf284101a603c80b1002e13d405e81ad103620643cc876700d25e1c17f98090196033c03e8a3700a228c41758141142602ec1c78caf1b92325203ec01709ea02f403e8c792846453c0188c86819f01e405780010c52005c27a80bd2e9a077c066907d029e173417e811704961b8401886c0819701e400b84f5017a311c06580cd0496017c4fe8c5b05d6437c62540cd86a227ea065c01709ea02f4627807d1b923c2c51b406980f202bc00086290162005c27a80bd06b20e141708069189e583463c807d146e27ec518833d0cce065c0889553090614f4044c567007501a61c283590002005c27a8149267e) (ReplayFast.packedGroup 4 0x160c00380110027159c2b5824701c9004636e808c8017002c008807913f1004603c800b00ee003c59f400b80f201dc00580171461002e00484f9000218a403b86df0b06016c1a8802b040a235c2b58012801301e4004803d00ee0d44023934500b1002603b800900a218bc0164009800608142c1805b00120624031804900023f9c1f9804100d6121400e40098b0600c436e952d00120044005856b0e3a228442c92e7250e021a008c0750041002e001807304fe0474042400980ea00e2002c06d000701dc03c800500120004314800b0daa000c006ca371462199c06689fb001a14f42af924d13a900360068343017227a2006c2eb0182065c98084830111002e03c80630322011c020866701d6012c03286770091000e00286d50012030400580610a8200342b380df002200641b08aa514ba0444a2f8a6d00065d0a00cc0793096199c3348ba0801b01e42a086d50182005407e855d02465d0c00693012e2a2cfa00ac5410daa004400c8361002a2974ba1945e803301e438680812aa6612a00ac6d5002215041b08aa50222000c536401180f203141758351154a2e9cc258ce68017002400080c10abe00442bd800b019e157c8ec8797038d002e03c80090abe000400880b30182174c005978107f2050405d400b801200142af800b0a82))) (q (ReplayFast.packedGroup 3 0x8400785cd002604bc07c8392802701e40008629005602040108a5f14a600461758022801b000c06080110001002e001800b01820004006801187e6157c88380f2801b000c03c80630daa002c06080010c520fcc1f080090aba09ec0088015001900460608567016e170a005c079000e016c5ef8a2b00162a6407c8be4801701e4003805b17be07540ec8af1009e1b5459c8be50cce063c088867f2b6e0452004c003015a03fc0794007800600041f08009000e004c00580310dba1c7445288430b35002e003800300f200041f08013014a002c004859b108220ec3998f85279a017c1128b44800f000c00083e1014a) (q (ReplayFast.packedGroup 2 0x1e40028003000e0034004804f00b6002c000862900562cdc59d827905d6199c55980231fce2c5a006c079000e002c004800d00b60004314802b166e2cec07c8a58801b001c0554009800601e400580c1000218a41f9800d001214f42ae827b0056008404084a3001e005c4f8801113f9003e00086290056) (ReplayFast.packedGroup 0 0xee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40558 : (runProg 6 (evenMask 217) (s40558,get4 s40558 0) p40558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h32 h63 h64 h76 h82 h84 h90 h91 h94 h96 h100 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40558 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z771,(R Z4816 u76 76),Z771,Z771⟩,⟨(R u100 Z1870 100),Z6305,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2635,Z7241,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1064 117),Z5013,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2023 71),Z6814,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2830 63),Z7437,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4211,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5310 u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2266 u36 36) u43 43),(R Z6922 u28 28),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨(R Z3118 u122 122),Z7701,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z638,Z4564,Z638,Z638⟩,⟨(R u65 Z1698 65),(R Z5584 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2451 u127 127),(R Z7043 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3732,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z4876 u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1928,Z6723,Z1928,Z1928⟩,⟨Z2662,Z7295,Z2662,Z2662⟩⟩,⟨⟨Z294,Z3883,Z294,Z294⟩,⟨(R u82 Z1114 82),(R Z5044 u120 120),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2083,Z6837,Z2083,Z2083⟩,⟨Z2891,Z7461,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z424 65),(R Z4314 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R Z5465 u91 91),Z1461,Z1461⟩,⟨(R Z2318 u61 61),Z6945,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7734 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z669,Z4654,Z669,Z669⟩,⟨Z1744,Z5738,Z1744,Z1744⟩,⟨Z2481,Z7076,Z2481,Z2481⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u82 Z913 82) u84 84),Z4926,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1959,Z6746,Z1959,Z1959⟩,⟨(R u100 Z2695 100),Z7337,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4006 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z5228,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2162,Z6857,Z2162,Z2162⟩,⟨(R (R u57 Z2948 57) u61 61),Z7585,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z484,(R (R Z4358 u91 91) u120 120),Z484,Z484⟩,⟨(R u62 Z1510 62),(R (R Z5496 u91 91) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2354 62),Z6983,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3355,(R Z7762 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z693,(R Z4700 u120 120),Z693,Z693⟩,⟨(R Z1791 u43 43),(R Z5776 u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2501,Z7124,Z2501,Z2501⟩,Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),(R Z4964 u91 91),(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨(R u7 Z1987 7),Z6772,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7384,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z334,(R Z4044 u76 76),Z334,Z334⟩,⟨(R u32 Z1191 32),(R Z5274 u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u107 Z2230 107),Z6890,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u57 Z3033 57),Z7608,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z555,Z4415,Z555,Z555⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5548 u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u126 Z2391 126),Z7012,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3415,Z7823,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),(R Z4774 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1854 100),(R Z5840 u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2560,Z7191,Z2560,Z2560⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z780,(R (R Z4823 u76 76) u120 120),Z780,Z780⟩,⟨(R Z1897 u53 53),(R Z6493 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2643,Z7247,Z2643,Z2643⟩⟩,⟨⟨Z267,Z3866,Z267,Z267⟩,⟨Z1079,(R Z5018 u120 120),Z1079,Z1079⟩,⟨(R Z2052 u36 36),Z6821,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 Z2842 63),Z7443,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4223,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5424 u91 91),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u107 (R u100 Z2270 100) 107),Z6927,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨(R Z3123 u122 122),Z7713,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z647,(R Z4579 u120 120),Z647,Z647⟩,⟨(R u65 Z1704 65),Z5712,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2458,Z7049,Z2458,Z2458⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z4883 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,Z6729,Z1937,Z1937⟩,⟨Z2666,Z7304,Z2666,Z2666⟩⟩,⟨⟨Z298,Z3898,Z298,Z298⟩,⟨(R Z1126 u94 94),(R Z5054 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2117 121),(R Z6844 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2902 u64 64),Z7482,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4327 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u61 61),(R (R Z5470 u91 91) u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2325,Z6965,Z2325,Z2325⟩,⟨Z3322,(R Z7738 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z675,Z4666,Z675,Z675⟩,⟨(R u100 Z1751 100),Z5745,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2486,Z7096,Z2486,Z2486⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3775,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z924 20),Z4931,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1966,Z6752,Z1966,Z1966⟩,⟨(R u117 Z2746 117),Z7341,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4021 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z5233,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2185 u122 122),Z6874,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2961 121),(R Z7589 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,(R Z4363 u91 91),Z493,Z493⟩,⟨Z1553,(R (R Z5506 u91 91) u120 120),Z1553,Z1553⟩,⟨(R u62 Z2362 62),Z6989,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3375,Z7772,Z3375,Z3375⟩⟩,⟨⟨(R Z702 u94 94),(R Z4724 u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u107 (R u100 Z1796 100) 107),(R Z5786 u120 120),(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨Z2506,Z7137,Z2506,Z2506⟩,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3827,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z4972,Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z6782,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2786 62),Z7391,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4079,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u32 (R u20 Z1199 20) 32),Z5287,(R u32 (R u20 Z1199 20) 32),(R u32 (R u20 Z1199 20) 32)⟩,⟨(R u107 Z2236 107),Z6894,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3071,Z7632,Z3071,Z3071⟩⟩,⟨⟨Z564,Z4524,Z564,Z564⟩,⟨(R (R u32 Z1630 32) u64 64),Z5561,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2403,Z7024,Z2403,Z2403⟩,⟨Z3424,Z7847,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z739 71),(R Z4779 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1858 100),(R Z5850 u120 120),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2585 u18 18),Z7197,(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z806 u76 76),(R Z4853 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u117 Z1903 117),Z6577,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2647,Z7260,Z2647,Z2647⟩⟩,⟨⟨Z271,Z3875,Z271,Z271⟩,⟨Z1100,Z5031,Z1100,Z1100⟩,⟨(R u100 Z2057 100),(R Z6829 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u117 Z2864 117),(R Z7450 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4228,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5429 u91 91),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6931,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7723,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z652,Z4624,Z652,Z652⟩,⟨(R Z1734 u36 36),Z5726,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2465,(R Z7058 u28 28),Z2465,Z2465⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3752,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z4889 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1943,Z6736,Z1943,Z1943⟩,⟨Z2671,Z7323,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z306 7),(R Z3974 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R Z5214 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6849,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2936 57),(R Z7568 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4339 u91 91),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1490,(R Z5483 u91 91),Z1490,Z1490⟩,⟨Z2339,Z6969,Z2339,Z2339⟩,⟨Z3333,(R Z7743 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z679,Z4676,Z679,Z679⟩,⟨Z1755,Z5763,Z1755,Z1755⟩,⟨Z2490,Z7103,Z2490,Z2490⟩,Z3528⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3782,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4952 u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1973,Z6756,Z1973,Z1973⟩,⟨(R u117 Z2755 117),(R Z7353 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4027 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),Z5262,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2217 107),Z6878,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7593 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),Z4383,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5536,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u62 Z2368 62),(R Z6995 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3382,Z7787,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),(R Z4744 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1846 100),Z5821,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7141,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3613⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3831,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1047 u53 53),Z4977,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2010 71),Z6788,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2792 62),(R Z7413 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4103,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5293,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2240 107),Z6898,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7663,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z621,Z4531,Z621,Z621⟩,⟨(R u1 Z1663 1),Z5567,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2415 63),Z7028,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3430⟩,⟨⟨(R u71 Z746 71),(R (R Z4802 u76 76) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1862 100),(R Z5866 u120 120),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u82 Z2602 82),(R Z7217 u28 28),(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3725,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4862 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u117 Z1914 117),Z6718,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2658,Z7267,Z2658,Z2658⟩⟩,⟨⟨Z290,Z3879,Z290,Z290⟩,⟨Z1105,Z5037,Z1105,Z1105⟩,⟨(R u100 Z2069 100),Z6833,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2884,Z7457,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z415 65),(R Z4243 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R Z5458 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u100 Z2285 100),Z6937,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7729,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z657,Z4643,Z657,Z657⟩,⟨(R u100 Z1739 100),Z5732,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2475 u64 64),Z7069,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3505⟩⟩,⟨⟨⟨Z35,Z3757,Z35,Z35⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z4896 u76 76),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1951,Z6740,Z1951,Z1951⟩,⟨(R u20 Z2679 20),Z7329,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z3991 u76 76) u91 91),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1145 7),(R (R Z5219 u91 91) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z6853,Z2151,Z2151⟩,⟨(R u57 Z2941 57),Z7576,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4349 u91 91),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5489 u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2346 u125 125),Z6976,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3341,(R Z7753 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z685,Z4687,Z685,Z685⟩,⟨(R (R Z1787 u36 36) u43 43),Z5769,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2497,Z7119,Z2497,Z2497⟩,Z3534⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3787,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u20 Z976 20),(R Z4959 u91 91),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1977,Z6762,Z1977,Z1977⟩,⟨(R u117 Z2764 117),Z7367,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4038 u76 76) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 Z1183 20),Z5269,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u107 Z2224 107),Z6885,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u57 Z3020 57),Z7600,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z548,Z4399,Z548,Z548⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),Z5543,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R u126 Z2384 126),Z7005,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3388,Z7792,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),(R Z4749 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1850 100),(R Z5829 u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u121 Z2547 121),Z7167,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,Z5006,Z1054,Z1054⟩,⟨(R u71 Z2018 71),Z6809,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2815 126),Z7421,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4195 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,(R Z5300 u120 120),Z1235,Z1235⟩,⟨Z2255,Z6913,Z2255,Z2255⟩,⟨Z3114,(R Z7695 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z629,Z4547,Z629,Z629⟩,⟨(R u65 Z1689 65),(R Z5574 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2431,Z7035,Z2431,Z2431⟩,Z3446⟩,⟨⟨Z758,(R (R Z4807 u76 76) u91 91),Z758,Z758⟩,⟨(R u100 Z1866 100),Z6209,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2620,Z7223,Z2620,Z2620⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z774 32),(R Z4819 u76 76),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1871,Z6325,Z1871,Z1871⟩,⟨Z2637,Z7243,Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3862,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1067 117),Z5014,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2030,Z6815,Z2030,Z2030⟩,⟨Z2831,Z7439,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z367 71),Z4212,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5420 u91 91),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2267 u36 36) u43 43),Z6923,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨(R Z3119 u122 122),Z7703,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z641,Z4567,Z641,Z641⟩,⟨(R u65 Z1700 65),Z5709,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z7044,Z2454,Z2454⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z4877 u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1930,Z6725,Z1930,Z1930⟩,⟨Z2663,(R Z7297 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z295,Z3884,Z295,Z295⟩,⟨(R u82 Z1115 82),Z5045,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u57 Z2089 57),Z6838,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2897,Z7464,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z427 65),(R Z4315 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u61 61),(R Z5466 u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2319 u61 61),Z6960,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7735 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z670,Z4655,Z670,Z670⟩,⟨Z1746,(R Z5740 u120 120),Z1746,Z1746⟩,⟨Z2482,Z7077,Z2482,Z2482⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,Z4927,Z917,Z917⟩,⟨Z1960,Z6747,Z1960,Z1960⟩,⟨(R u100 Z2700 100),Z7338,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4007 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z5229,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2175,Z6858,Z2175,Z2175⟩,⟨(R u121 Z2955 121),Z7586,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4359 u91 91) u120 120),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R Z5497 u91 91),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u62 Z2356 62),Z6986,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3359,(R Z7764 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z696,Z4703,Z696,Z696⟩,⟨(R u100 Z1792 100),Z5777,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2502,Z7126,Z2502,Z2502⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u20 (R Z994 u18 18) 20) u28 28),Z4968,(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨(R u7 Z1990 7),Z6773,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7388,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4055,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u32 (R u20 Z1193 20) 32),Z5275,(R u32 (R u20 Z1193 20) 32),(R u32 (R u20 Z1193 20) 32)⟩,⟨(R u107 Z2232 107),(R Z6891 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z3046 121),Z7623,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z557,Z4416,Z557,Z557⟩,⟨(R u32 Z1614 32),Z5549,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u126 Z2393 126),Z7016,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3417,Z7844,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z725 7),(R Z4776 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1855 100),Z5841,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2581,(R Z7192 u28 28),Z2581,Z2581⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z788,(R Z4824 u76 76),Z788,Z788⟩,⟨Z1899,Z6497,Z1899,Z1899⟩,⟨Z2644,(R Z7248 u28 28),Z2644,Z2644⟩⟩,⟨⟨Z268,Z3868,Z268,Z268⟩,⟨Z1090,Z5019,Z1090,Z1090⟩,⟨(R Z2053 u36 36),Z6822,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z2843 63),(R Z7444 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z386,Z4224,Z386,Z386⟩,⟨(R u90 Z1317 90),(R Z5425 u91 91),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u107 Z2271 107),Z6928,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u62 Z3191 62),Z7714,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z649,Z4583,Z649,Z649⟩,⟨Z1706,(R Z5714 u120 120),Z1706,Z1706⟩,⟨Z2459,Z7051,Z2459,Z2459⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z4884 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1939,Z6731,Z1939,Z1939⟩,⟨Z2667,Z7305,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z302 7),(R Z3915 u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1129,(R Z5208 u91 91),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z6845 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2903 u64 64),Z7483,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z436,(R Z4330 u91 91),Z436,Z436⟩,⟨(R Z1473 u61 61),(R Z5471 u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2332,Z6966,Z2332,Z2332⟩,⟨Z3326,(R Z7739 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z676,Z4667,Z676,Z676⟩,⟨(R u100 Z1752 100),(R Z5750 u120 120),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2487,(R Z7097 u28 28),Z2487,Z2487⟩,Z3524⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3776,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u20 Z926 20),Z4932,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1969,Z6753,Z1969,Z1969⟩,⟨(R u117 Z2748 117),Z7342,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4022 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z5258,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2186 u122 122),Z6875,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2962 121),(R Z7590 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z514,(R Z4364 u91 91),Z514,Z514⟩,⟨(R u32 Z1554 32),Z5532,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u62 Z2364 62),Z6990,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3376,Z7774,Z3376,Z3376⟩⟩,⟨⟨(R Z703 u94 94),(R Z4734 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u107 (R u100 Z1799 100) 107),Z5817,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨Z2507,Z7138,Z2507,Z2507⟩,Z3594⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3828,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1025,Z4973,Z1025,Z1025⟩,⟨(R u7 Z1996 7),(R Z6783 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2787 62),Z7395,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4083,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u32 (R u20 Z1200 20) 32),(R Z5289 u120 120),(R u32 (R u20 Z1200 20) 32),(R u32 (R u20 Z1200 20) 32)⟩,⟨(R u107 Z2237 107),Z6895,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3092 u64 64),Z7641,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z599,Z4525,Z599,Z599⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5563 u120 120),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R u63 Z2404 63),Z7025,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3425,Z7851,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4781 u76 76) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1859 100),(R Z5854 u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2586 u18 18),Z7198,(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z807 u76 76) u96 96),(R Z4854 u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u117 Z1905 117),Z6581,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2648,Z7261,Z2648,Z2648⟩⟩,⟨⟨Z287,Z3876,Z287,Z287⟩,⟨(R Z1101 u18 18),(R Z5033 u120 120),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2058,Z6830,Z2058,Z2058⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7451 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4231,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R Z5454 u91 91),Z1358,Z1358⟩,⟨(R u100 Z2279 100),Z6933,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3201 126),Z7724,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z653,Z4627,Z653,Z653⟩,⟨(R Z1735 u36 36),Z5727,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2467,Z7059,Z2467,Z2467⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3753,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 (R u82 Z895 82) 90),(R (R Z4891 u76 76) u120 120),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1945,Z6737,Z1945,Z1945⟩,⟨(R u20 Z2673 20),Z7325,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u7 Z307 7),(R Z3975 u76 76),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u7 Z1139 7),(R Z5215 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z6850,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2937 57),Z7569,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z462,(R Z4340 u91 91),Z462,Z462⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5485 u91 91) u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2342 u125 125),(R Z6972 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3335,(R Z7744 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z680,(R Z4681 u120 120),Z680,Z680⟩,⟨Z1756,(R Z5765 u120 120),Z1756,Z1756⟩,⟨Z2491,Z7105,Z2491,Z2491⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R Z4955 u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1974,Z6757,Z1974,Z1974⟩,⟨(R u117 Z2757 117),(R Z7357 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4028 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z5263,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2219 107),Z6879,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7594 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u107 Z532 107),Z4391,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u63 Z1566 63),Z5537,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2377 126),(R Z6996 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3384,Z7788,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),(R Z4745 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1847 100),Z5823,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u121 Z2541 121),Z7143,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3832,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1049 u53 53),Z5002,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2012 71),Z6789,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7414,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4111 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5295 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u107 Z2241 107),Z6899,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3102,(R Z7688 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z625,Z4535,Z625,Z625⟩,⟨(R u1 Z1666 1),(R Z5569 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2423 u43 43),Z7030,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3441⟩,⟨⟨(R u71 Z748 71),(R (R Z4803 u76 76) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1863 100),Z5985,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2607 u122 122),Z7218,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,(R Z4863 u76 76),Z811,Z811⟩,⟨Z1919,Z6719,Z1919,Z1919⟩,⟨Z2659,Z7283,Z2659,Z2659⟩⟩,⟨⟨Z291,Z3880,Z291,Z291⟩,⟨(R u82 Z1108 82),(R Z5039 u120 120),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2071,Z6834,Z2071,Z2071⟩,⟨Z2885,Z7458,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z418 65),(R Z4244 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1366 u28 28),(R Z5459 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2295,Z6940,Z2295,Z2295⟩,⟨(R u63 Z3231 63),Z7730,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z660,Z4644,Z660,Z660⟩,⟨(R u100 Z1740 100),Z5733,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2477 u64 64),Z7071,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 (R u82 Z908 82) 90),(R (R Z4901 u76 76) u120 120),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1954,Z6742,Z1954,Z1954⟩,⟨(R u20 Z2681 20),Z7332,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3994 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R Z5220 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2157,Z6854,Z2157,Z2157⟩,⟨(R u57 Z2945 57),(R Z7578 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z473,(R Z4350 u91 91),Z473,Z473⟩,⟨(R Z1499 u125 125),(R (R Z5491 u91 91) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2347 u125 125),Z6978,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3351,(R Z7754 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z687,Z4688,Z687,Z687⟩,⟨(R Z1788 u36 36),(R Z5771 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2498,Z7120,Z2498,Z2498⟩,Z3572⟩⟩,⟨⟨⟨Z88,Z3789,Z88,Z88⟩,⟨(R u20 Z977 20),(R Z4960 u91 91),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1981 7),Z6763,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7371,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4039 u76 76) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u32 Z1184 32),Z5270,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u107 Z2225 107),Z6886,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u57 Z3022 57),Z7601,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z550,Z4400,Z550,Z550⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),Z5544,(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R u126 Z2386 126),Z7006,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,Z7798,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4769 u76 76) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1851 100),Z5830,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2548 121),Z7168,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1056 117),Z5007,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2019 71),Z6810,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2816 126),Z7430,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4197,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z5301,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2258,Z6919,Z2258,Z2258⟩,⟨Z3115,(R Z7696 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z631,Z4548,Z631,Z631⟩,⟨(R u65 Z1692 65),Z5575,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2434 107),Z7038,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3447⟩,⟨⟨(R u32 Z761 32),(R (R Z4808 u76 76) u91 91),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u100 Z1867 100),Z6245,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2623,Z7225,Z2623,Z2623⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 Z777 32),(R Z4820 u76 76),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1893,Z6405,Z1893,Z1893⟩,⟨Z2640,Z7244,Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3863,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,Z5015,Z1070,Z1070⟩,⟨Z2044,Z6816,Z2044,Z2044⟩,⟨(R u63 Z2833 63),Z7440,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z368 71),Z4215,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),(R Z5421 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2268 u36 36),Z6925,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R Z3120 u122 122),Z7705,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z644,Z4568,Z644,Z644⟩,⟨(R u65 Z1701 65),Z5710,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2455,Z7047,Z2455,Z2455⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R Z4880 u76 76) u120 120),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1931,Z6726,Z1931,Z1931⟩,⟨Z2664,Z7298,Z2664,Z2664⟩⟩,⟨⟨Z296,Z3885,Z296,Z296⟩,⟨Z1118,(R Z5048 u120 120),Z1118,Z1118⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6839 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z2899 u64 64),Z7479,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4316 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u61 61),(R Z5467 u91 91),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2320 u61 61),(R Z6961 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3302 126),(R Z7736 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z673,(R Z4662 u120 120),Z673,Z673⟩,⟨(R u100 Z1749 100),Z5741,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2484,Z7078,Z2484,Z2484⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z919 20),Z4929,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1963,Z6749,Z1963,Z1963⟩,⟨(R u100 Z2706 100),Z7339,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4010 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z5230,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,Z6865,Z2177,Z2177⟩,⟨(R u121 Z2956 121),Z7587,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4360 u91 91) u120 120),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R (R Z5500 u91 91) u120 120),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u62 Z2358 62),Z6987,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3372,(R Z7765 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z699 u94 94),Z4704,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u107 (R u100 Z1793 100) 107),(R Z5780 u120 120),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z2503,(R Z7128 u28 28),Z2503,Z2503⟩,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u20 Z995 20) u28 28),Z4969,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u7 Z1992 7),Z6774,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2772,Z7389,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z336 7),(R Z4063 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u20 Z1195 20),Z5285,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u107 Z2233 107),Z6892,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7624,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z559,Z4515,Z559,Z559⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z5559,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R u126 Z2394 126),Z7019,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3420,Z7845,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z733 71),(R Z4777 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1856 100),(R Z5844 u120 120),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2582 u18 18),Z7193,(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z799,(R Z4849 u76 76),Z799,Z799⟩,⟨(R u117 Z1900 117),Z6525,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2645,(R Z7250 u28 28),Z2645,Z2645⟩⟩,⟨⟨Z269,Z3873,Z269,Z269⟩,⟨(R Z1097 u18 18),Z5029,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R Z2055 u36 36),Z6824,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2848 u53 53),(R Z7446 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z387,Z4226,Z387,Z387⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5426 u91 91),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6929,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨(R u62 Z3192 62),Z7716,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z650,Z4584,Z650,Z650⟩,⟨Z1712,Z5715,Z1712,Z1712⟩,⟨Z2461,Z7055,Z2461,Z2461⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R (R Z4886 u76 76) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1940,Z6733,Z1940,Z1940⟩,⟨Z2668,Z7320,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z304 7),Z3947,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R Z5211 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6846 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z2904 u64 64),Z7485,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z440,(R Z4331 u91 91),Z440,Z440⟩,⟨Z1485,(R Z5481 u91 91),Z1485,Z1485⟩,⟨Z2334,Z6967,Z2334,Z2334⟩,⟨Z3327,(R Z7740 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z677,Z4668,Z677,Z677⟩,⟨(R u100 Z1753 100),Z5761,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2488,Z7098,Z2488,Z2488⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3778,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z943,(R Z4934 u120 120),Z943,Z943⟩,⟨Z1971,(R Z6754 u28 28),Z1971,Z1971⟩,⟨(R u117 Z2751 117),Z7348,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4023 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),Z5260,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2187 u122 122),Z6876,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2963 121),(R Z7591 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4379,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5534,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u62 Z2365 62),(R Z6992 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3378,Z7778,Z3378,Z3378⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4736 u76 76) u91 91),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u107 Z1805 107),Z5818,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2509 57),Z7139,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3595⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨Z1044,Z4974,Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z6784,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2789 62),Z7396,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4091,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5290,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u107 Z2238 107),Z6896,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7654,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z609,Z4527,Z609,Z609⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z5564,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨(R u63 Z2409 63),Z7026,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3427,Z7852,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),(R Z4782 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1860 100),Z5855,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u82 Z2596 82),Z7199,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z808 u96 96),(R (R Z4856 u76 76) u120 120),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u117 Z1909 117),Z6713,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2649,Z7262,Z2649,Z2649⟩⟩,⟨⟨Z288,Z3877,Z288,Z288⟩,⟨(R Z1102 u18 18),Z5034,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u100 Z2061 100),Z6831,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2879,Z7455,Z2879,Z2879⟩⟩,⟨⟨(R u1 Z401 1),Z4232,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1362 u28 28),(R Z5456 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2280,Z6935,Z2280,Z2280⟩,⟨(R u126 Z3202 126),Z7727,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z654,Z4631,Z654,Z654⟩,⟨(R Z1736 u36 36),(R Z5729 u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2469,Z7062,Z2469,Z2469⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z897 82),(R Z4892 u76 76),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1948,(R Z6738 u28 28),Z1948,Z1948⟩,⟨(R u20 Z2675 20),Z7326,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z308 7),(R Z3983 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),(R Z5216 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z6851,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2939 57),Z7572,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4342 u91 91),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5486 u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2344 u125 125),Z6973,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3337,(R Z7747 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z682,(R Z4683 u120 120),Z682,Z682⟩,⟨Z1763,Z5766,Z1763,Z1763⟩,⟨Z2493,Z7112,Z2493,Z2493⟩,Z3531⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3784,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4956 u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1975,Z6759,Z1975,Z1975⟩,⟨(R u117 Z2758 117),Z7364,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4030 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1177,(R Z5265 u120 120),Z1177,Z1177⟩,⟨(R u107 Z2220 107),Z6880,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7595 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4392,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u63 Z1571 63),(R Z5539 u120 120),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u126 Z2380 126),Z7003,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3385,Z7789,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),(R Z4746 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1848 100),(R Z5825 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2542 121),Z7158,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3615⟩⟩,⟨⟨⟨Z194,Z3835,Z194,Z194⟩,⟨Z1051,Z5004,Z1051,Z1051⟩,⟨(R u71 Z2013 71),Z6791,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7418,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4115,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5296,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2242,Z6900,Z2242,Z2242⟩,⟨Z3106,(R Z7693 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z626,(R Z4541 u120 120),Z626,Z626⟩,⟨(R u1 Z1672 1),Z5570,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2428 107),Z7033,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3443⟩,⟨⟨(R u71 Z749 71),(R (R Z4805 u76 76) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1864 100),Z6057,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2613,Z7219,Z2613,Z2613⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3727,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R Z4865 u76 76) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,Z6720,Z1924,Z1924⟩,⟨Z2660,Z7288,Z2660,Z2660⟩⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,⟨(R u82 Z1109 82),Z5040,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u100 Z2074 100),Z6835,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2888,Z7459,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z421 65),Z4247,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R (R Z5461 u91 91) u120 120),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96)⟩,⟨Z2310,Z6941,Z2310,Z2310⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7732,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z663,Z4650,Z663,Z663⟩,⟨(R u100 Z1741 100),(R Z5735 u120 120),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2478 u64 64),(R Z7072 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z909 82),(R Z4922 u91 91),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1955,Z6743,Z1955,Z1955⟩,⟨(R u20 Z2684 20),Z7334,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3995 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z5224,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2159,Z6855,Z2159,Z2159⟩,⟨(R u57 Z2946 57),Z7579,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4351 u91 91),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z5492 u91 91),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2348,Z6979,Z2348,Z2348⟩,⟨Z3352,(R Z7759 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z689,(R Z4698 u120 120),Z689,Z689⟩,⟨(R (R Z1789 u36 36) u43 43),Z5772,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2499,Z7122,Z2499,Z2499⟩,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3792,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z980 20),(R Z4961 u91 91),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1984 7),Z6767,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7373,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4042 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u32 (R u20 Z1187 20) 32),Z5271,(R u32 (R u20 Z1187 20) 32),(R u32 (R u20 Z1187 20) 32)⟩,⟨(R u107 Z2226 107),Z6888,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7602,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z551,Z4403,Z551,Z551⟩,⟨(R (R Z1603 u96 96) u127 127),Z5545,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u126 Z2388 126),Z7007,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3412,Z7799,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z720 7),(R Z4770 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1852 100),(R Z5835 u120 120),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7179,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1058 117),(R Z5009 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2021 71),Z6811,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2818 126),Z7431,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4199,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1251 57),(R Z5304 u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2261,Z6920,Z2261,Z2261⟩,⟨Z3116,Z7699,Z3116,Z3116⟩⟩,⟨⟨Z632,Z4559,Z632,Z632⟩,⟨(R u65 Z1694 65),(R Z5578 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2438 107),Z7041,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3449⟩,⟨⟨(R u32 Z768 32),(R (R (R Z4810 u76 76) u91 91) u120 120),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u100 Z1868 100),Z6269,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2632,Z7234,Z2632,Z2632⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u32 Z778 32),(R Z4821 u76 76),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1894 u53 53),(R Z6409 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2642,Z7246,Z2642,Z2642⟩⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨Z1076,Z5016,Z1076,Z1076⟩,⟨Z2046,Z6817,Z2046,Z2046⟩,⟨(R u63 Z2834 63),Z7442,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z369 71),Z4221,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1280 121),(R Z5423 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2269 107),Z6926,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3121 u122 122),Z7711,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z646,Z4571,Z646,Z646⟩,⟨(R u65 Z1703 65),Z5711,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2456,Z7048,Z2456,Z2456⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z4881 u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1935,Z6727,Z1935,Z1935⟩,⟨Z2665,Z7302,Z2665,Z2665⟩⟩,⟨⟨Z297,Z3886,Z297,Z297⟩,⟨(R u82 Z1121 82),Z5049,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u121 Z2115 121),(R Z6841 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2900 u64 64),Z7481,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4325 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u61 61),(R Z5468 u91 91),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2323,Z6962,Z2323,Z2323⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7737 u28 28),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z674,(R Z4663 u120 120),Z674,Z674⟩,⟨(R u100 Z1750 100),(R Z5744 u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2485,Z7080,Z2485,Z2485⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z922 20),Z4930,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1965,Z6751,Z1965,Z1965⟩,⟨(R (R Z2714 u84 84) u120 120),Z7340,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4011 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R Z5232 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2183 u122 122),Z6869,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2957 121),(R Z7588 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4362 u91 91),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1520 62),(R Z5501 u91 91),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2360 62),Z6988,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3373,Z7771,Z3373,Z3373⟩⟩,⟨⟨(R Z701 u94 94),(R Z4723 u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1794 100),Z5781,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2505,(R Z7133 u28 28),Z2505,Z2505⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3826,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u28 28),Z4971,(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨(R u7 Z1993 7),Z6780,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2783 62),Z7390,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4067,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u32 Z1197 32),Z5286,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u107 Z2234 107),Z6893,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7628,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z561,Z4523,Z561,Z561⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z5560,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨Z2401,Z7023,Z2401,Z2401⟩,⟨Z3422,Z7846,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z736 71),(R Z4778 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1857 100),Z5845,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2584 u18 18),Z7194,(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3694,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z4852 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1902,(R Z6533 u28 28),Z1902,Z1902⟩,⟨Z2646,(R Z7253 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z270,Z3874,Z270,Z270⟩,⟨(R Z1098 u18 18),Z5030,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R Z2056 u36 36),Z6825,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u117 Z2863 117),(R Z7449 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4227,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5428 u91 91) u120 120),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u107 Z2274 107),Z6930,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u62 Z3193 62),Z7717,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z651,Z4623,Z651,Z651⟩,⟨Z1729,Z5725,Z1729,Z1729⟩,⟨Z2463,Z7056,Z2463,Z2463⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3750,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z4887 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1942,Z6735,Z1942,Z1942⟩,⟨(R u20 Z2670 20),(R Z7322 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z305 7),Z3955,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R Z5212 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6848,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2933 57),Z7488,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z453,(R Z4338 u91 91),Z453,Z453⟩,⟨Z1487,(R Z5482 u91 91),Z1487,Z1487⟩,⟨Z2336,Z6968,Z2336,Z2336⟩,⟨Z3328,(R Z7742 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z678,Z4675,Z678,Z678⟩,⟨(R u100 Z1754 100),Z5762,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2489,Z7102,Z2489,Z2489⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3780,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z956,Z4935,Z956,Z956⟩,⟨Z1972,Z6755,Z1972,Z1972⟩,⟨(R u117 Z2752 117),Z7350,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4026 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z5261,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2188 u122 122),Z6877,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7592 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z518 u43 43),Z4380,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u32 Z1558 32),Z5535,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u62 Z2367 62),(R Z6993 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3380,Z7780,Z3380,Z3380⟩⟩,⟨⟨Z705,(R Z4737 u76 76),Z705,Z705⟩,⟨(R u100 Z1845 100),(R Z5820 u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2535 121),Z7140,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3830,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1046 u53 53),(R Z4976 u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2007 71),Z6785,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2790 62),Z7412,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4095,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5292,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u107 Z2239 107),Z6897,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7658,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z620,Z4528,Z620,Z620⟩,⟨Z1659,Z5566,Z1659,Z1659⟩,⟨(R u63 Z2411 63),Z7027,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3428⟩,⟨⟨(R u71 Z745 71),(R (R Z4799 u76 76) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1861 100),(R Z5860 u120 120),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2598,Z7200,Z2598,Z2598⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z809 u76 76) u96 96),(R Z4857 u76 76),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u117 Z1911 117),Z6714,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2655,Z7263,Z2655,Z2655⟩⟩,⟨⟨Z289,Z3878,Z289,Z289⟩,⟨(R u82 Z1103 82),Z5036,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u100 Z2067 100),Z6832,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2882,Z7456,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z402 1),Z4235,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1363 u28 28),(R Z5457 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u100 Z2282 100),(R Z6936 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3207 126),Z7728,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z655,(R Z4639 u120 120),Z655,Z655⟩,⟨(R Z1738 u36 36),Z5730,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2472,Z7063,Z2472,Z2472⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 (R u82 Z899 82) 90),(R (R Z4895 u76 76) u120 120),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1949,Z6739,Z1949,Z1949⟩,⟨Z2677,Z7327,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z3990 u76 76) u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),(R Z5217 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z6852,Z2136,Z2136⟩,⟨(R u57 Z2940 57),Z7575,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4343 u91 91),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5488 u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2345 u125 125),Z6974,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3339,(R Z7750 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z683,(R Z4684 u120 120),Z683,Z683⟩,⟨Z1765,Z5768,Z1765,Z1765⟩,⟨Z2495,Z7114,Z2495,Z2495⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3786,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4958 u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1976,Z6760,Z1976,Z1976⟩,⟨(R u117 Z2761 117),Z7365,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4031 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,Z5266,Z1182,Z1182⟩,⟨(R u107 Z2222 107),Z6884,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7596 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z547,Z4396,Z547,Z547⟩,⟨(R (R Z1600 u91 91) u96 96),Z5540,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u126 Z2382 126),Z7004,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3386,Z7791,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4748 u76 76) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1849 100),Z5826,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7163,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3839,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1053 117),Z5005,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2016 71),(R Z6808 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7419,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4116,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5298,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2254,Z6911,Z2254,Z2254⟩,⟨Z3107,(R Z7694 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z628,(R Z4543 u120 120),Z628,Z628⟩,⟨(R u1 Z1675 1),Z5572,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2429,Z7034,Z2429,Z2429⟩,Z3445⟩,⟨⟨(R u71 Z751 71),(R (R Z4806 u76 76) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1865 100),Z6145,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2619,Z7222,Z2619,Z2619⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z828 1),(R Z4866 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1925,Z6722,Z1925,Z1925⟩,⟨Z2661,Z7294,Z2661,Z2661⟩⟩,⟨⟨Z293,Z3882,Z293,Z293⟩,⟨Z1112,Z5042,Z1112,Z1112⟩,⟨(R Z2080 u120 120),Z6836,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z2890,Z7460,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z422 65),Z4248,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R Z5462 u91 91),Z1447,Z1447⟩,⟨(R Z2316 u61 61),Z6942,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7733 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z664,Z4651,Z664,Z664⟩,⟨Z1743,Z5736,Z1743,Z1743⟩,⟨(R Z2480 u64 64),Z7073,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 (R u82 Z910 82) 90),Z4923,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1957,Z6744,Z1957,Z1957⟩,⟨Z2694,Z7335,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z316 7),(R Z3996 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z5225,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2161,Z6856,Z2161,Z2161⟩,⟨(R u57 Z2947 57),Z7584,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4357 u91 91) u120 120),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1509 62),(R Z5494 u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2351 62),Z6981,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3353,(R Z7760 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z691,(R Z4699 u120 120),Z691,Z691⟩,⟨(R (R Z1790 u36 36) u43 43),Z5774,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2500,Z7123,Z2500,Z2500⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3818,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z989 20),(R (R Z4963 u91 91) u120 120),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1986 7),Z6770,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7383,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4043 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u20 Z1189 20),Z5272,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u107 Z2228 107),Z6889,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7603,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z553,(R Z4411 u120 120),Z553,Z553⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z5546,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R u126 Z2390 126),Z7010,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3413,Z7804,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),(R Z4773 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1853 100),Z5838,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7185,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3860,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1062 117),Z5010,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2022 71),Z6813,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2825,Z7435,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z365 71),Z4210,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5305,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R Z2264 u36 36) u43 43),Z6921,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3117,Z7700,Z3117,Z3117⟩⟩,⟨⟨Z635,Z4562,Z635,Z635⟩,⟨(R u65 Z1695 65),Z5579,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2440 107),Z7042,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3451⟩,⟨⟨(R u32 Z770 32),(R Z4815 u76 76),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u100 Z1869 100),Z6273,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2634,Z7239,Z2634,Z2634⟩,Z3671⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40558 ok40558)
