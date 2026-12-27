import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s15803 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 6493947543058389352456) (lf 286731) (lf 286731)) (lf 16040468655) (lf 55531981545509) (lf 1035926877187244076)) (node (node (lf 81605370723245044590002182) (lf 8191327221019652587528) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1581239) (lf 16712130791) (lf 981883682330198068)) (node (node (lf 10134659209) (lf 720660609754202138) (lf 10134659209) (lf 10134659209)) (lf 1663051) (lf 3187075) (lf 981890277923422272)) (node (node (lf 12953329821) (lf 7969903275824812474438) (lf 12953329821) (lf 12953329821)) (lf 4353854988144777773078) (lf 136347495497735) (lf 1117012562409111638))) (node (node (node (lf 7158066364012550996100) (lf 8191093033839028895752) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12282405043) (lf 66527500755045) (lf 6711476268)) (node (node (lf 2214731789) (lf 720652913172807692) (lf 2214731789) (lf 2214731789)) (lf 106115288670369) (lf 3162371) (lf 100061330079798)) (node (node (lf 50031738724379) (lf 972878685319921696) (lf 50031738724379) (lf 50031738724379)) (lf 5302214727) (lf 100064886702124) (lf 1116998268758130752)) (node (lf 12013887651) (lf 136354476007636) (lf 9329049686) (lf 1117015860944076896))) (node (node (node (lf 319495) (lf 765686710423339016) (lf 319495) (lf 319495)) (lf 99517749035156) (lf 62129856929839) (lf 1117015860944044076)) (node (node (lf 10134659219) (lf 8781587004781436207116) (lf 10134659219) (lf 10134659219)) (lf 14295801989) (lf 3326223) (lf 100063075024950)) (node (node (lf 15944730714125) (lf 936839988938145830) (lf 15944730714125) (lf 15944730714125)) (lf 15101206735) (lf 1116991672963498036) (lf 1117012562409111624)) (node (lf 11208532105) (lf 12913153249393488019486) (lf 126453166194790) (lf 6272523563778688778248))) (node (node (node (lf 1400971) (lf 7453367386077380771848) (lf 1400971) (lf 1400971)) (lf 136902151184565) (lf 64877763379250) (lf 954862082686779444)) (node (node (lf 10537312389) (lf 999880488116797460) (lf 10537312389) (lf 10537312389)) (lf 48933703852103) (lf 3162411) (lf 102261292859450)) (node (node (lf 1319071) (lf 999907981276201030) (lf 1319071) (lf 1319071)) (lf 48384216547396) (lf 102263910432826) (lf 116555346788436)) (node (lf 95668988559498) (lf 123710025113761) (lf 1008892084880998428) (lf 7305577260705321746440)))) (node (node (node (node (lf 1204357) (lf 7674539163777948139528) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 55531914428452) (lf 100060390408236)) (node (node (lf 1695889) (lf 6272559594774731063308) (lf 1695889) (lf 1695889)) (lf 1532079) (lf 16577781943) (lf 9150593965840568942644)) (node (node (lf 14563844233) (lf 972878684917268506) (lf 14563844233) (lf 14563844233)) (lf 14698504387) (lf 9060614155) (lf 1116998268757803072)) (node (node (lf 123708011454621) (lf 8191327255104513048646) (lf 123708011454621) (lf 123708011454621)) (lf 66526426882133) (lf 116557561380948) (lf 1117015860944044118))) (node (node (node (lf 1409392645) (lf 7305658325498614562824) (lf 1409392645) (lf 1409392645)) (lf 12550856883) (lf 66527500755017) (lf 116554004594732)) (node (node (lf 3288473609) (lf 828755799320117260) (lf 3288473609) (lf 3288473609)) (lf 13624713411) (lf 3318163) (lf 100062672257078)) (node (node (lf 120407194837147) (lf 891800694129475616) (lf 120407194837147) (lf 120407194837147)) (lf 14027448519) (lf 9328836652) (lf 116555346772040)) (node (lf 12148056227) (lf 51683154083866) (lf 119855828041818) (lf 126451354222692))) (node (node (node (lf 1368199) (lf 7674638242969750470664) (lf 1368199) (lf 1368199)) (lf 64874877435926) (lf 131407076245678) (lf 136347495825452)) (node (node (lf 12013723795) (lf 828747003763834900) (lf 12013723795) (lf 12013723795)) (lf 47834058006599) (lf 3162391) (lf 1008906379606097974)) (node (node (lf 88521223397517) (lf 936842187961401386) (lf 88521223397517) (lf 88521223397517)) (lf 5839167571) (lf 954863185889493046) (lf 1117015860944044104)) (node (lf 11879620745) (lf 15101321423) (lf 9329049706) (lf 7453115184498247565320))) (node (node (node (lf 24740957888517) (lf 7453376393276635529224) (lf 24740957888517) (lf 24740957888517)) (lf 1581241) (lf 1859795) (lf 98963160629300)) (node (node (lf 14295408773) (lf 101165136936982) (lf 14295408773) (lf 14295408773)) (lf 48933166964745) (lf 3211591) (lf 1008908577555529786)) (node (node (lf 14966579355) (lf 114361558171728) (lf 14966579355) (lf 14966579355)) (lf 117112149942421) (lf 105562176667712) (lf 1008922871475208276)) (node (lf 24741897609229) (lf 123709957996704) (lf 9150539909450900865052) (lf 8191020976244990836744)))) (node (node (node (node (lf 1335431) (lf 7305631303900850290696) (lf 1335431) (lf 1335431)) (lf 12953460881) (lf 57731273252903) (lf 100062672109612)) (node (node (lf 1302663) (lf 6272586616372495335436) (lf 1302663) (lf 1302663)) (lf 864793395251757214) (lf 8121139288) (lf 1035926877858742324)) (node (node (lf 14564139145) (lf 7305658338692754096160) (lf 14564139145) (lf 14564139145)) (lf 14027415693) (lf 85770967367708) (lf 1008911876090413120)) (node (node (lf 123708011454609) (lf 999910174930747466) (lf 123708011454609) (lf 123708011454609)) (lf 53332287332425) (lf 116557561544788) (lf 1117019159478976598))) (node (node (node (lf 9463472261) (lf 747672311913824264) (lf 9463472261) (lf 9463472261)) (lf 1482805) (lf 66528037642313) (lf 123151745466412)) (node (node (lf 11879456909) (lf 7305793435686459179020) (lf 11879456909) (lf 11879456909)) (lf 14161600707) (lf 3178765) (lf 8265096208204882935862)) (node (node (lf 6862900449933387776138) (lf 936838889426518052) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 14966972619) (lf 9329049644) (lf 123151745466440)) (node (lf 30239724199971) (lf 122060489244874) (lf 1117015861950873696) (lf 136347495825508))) (node (node (node (lf 1187977) (lf 891813890416492552) (lf 1187977) (lf 1187977)) (lf 12416639157) (lf 62129789796400) (lf 819754095341912116)) (node (node (lf 1220629) (lf 7305793440084505690132) (lf 1220629) (lf 1220629)) (lf 113263053914246) (lf 3326231) (lf 100063075188790)) (node (node (lf 86321998758028) (lf 891809490222497840) (lf 86321998758028) (lf 86321998758028)) (lf 14698586323) (lf 1008906381418037302) (lf 136347495727176)) (node (lf 96768164659336) (lf 1843297) (lf 136348770959472) (lf 630578721601978376))) (node (node (node (lf 10537279629) (lf 891787499989942280) (lf 10537279629) (lf 10537279629)) (lf 3959832618) (lf 2023543) (lf 8265096207105371308084)) (node (node (lf 117110136348821) (lf 7969885235038023893014) (lf 117110136348821) (lf 117110136348821)) (lf 44535120437257) (lf 3195211) (lf 1116994970223034426)) (node (node (lf 35736342749213) (lf 7969885260326791331908) (lf 35736342749213) (lf 35736342749213)) (lf 117112082825364) (lf 1116998269764829248) (lf 116555749556308)) (node (lf 24741830492172) (lf 6913040483) (lf 85769423978524) (lf 7231799291609604079624)))) (node (node (node (node (lf 1597579) (lf 720650714149552136) (lf 1597579) (lf 1597579)) (lf 3959857203) (lf 1108012517094375590) (lf 116553870278700)) (node (node (lf 1695903) (lf 6493974566855176880140) (lf 1695903) (lf 1695903)) (lf 4362469408) (lf 136905708208312) (lf 837769592020877366)) (node (node (lf 972878684649324680) (lf 765699904562872352) (lf 972878684649324680) (lf 972878684649324680)) (lf 1712269) (lf 85771236016156) (lf 9150593972437638709312)) (node (lf 11208532131) (lf 136904298930389) (lf 123154362794070) (lf 1117012562409193562))) (node (node (node (lf 13221666949) (lf 7305676339897124077576) (lf 13221666949) (lf 13221666949)) (lf 3557064724) (lf 58830449360938) (lf 136347495612460)) (node (node (lf 14027202705) (lf 7969885229540465754124) (lf 14027202705) (lf 14027202705)) (lf 1613893) (lf 3211535) (lf 1008906378532274230)) (node (node (lf 8043618172539877081226) (lf 7969885243834116915238) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1712209) (lf 98965106786356) (lf 136347495612488)) (node (lf 15503646887) (lf 1826911) (lf 7517011979) (lf 5534653800828964536328))) (node (node (node (lf 352267) (lf 999900281473581064) (lf 352267) (lf 352267)) (lf 16711622839) (lf 974899) (lf 8043645206227906461748)) (node (node (lf 12147925139) (lf 8191246162823429537812) (lf 12147925139) (lf 12147925139)) (lf 44535120453701) (lf 3244321) (lf 9150449853951027707962)) (node (node (lf 6375612447) (lf 107764488405060) (lf 6375612447) (lf 6375612447)) (lf 14698569875) (lf 1116992772475125814) (lf 136347495776328)) (node (lf 1400875) (lf 436900846807679008) (lf 9150422815860589019164) (lf 5903624711100845686792))) (node (node (node (lf 385041) (lf 909801898499457032) (lf 385041) (lf 385041)) (lf 12550824091) (lf 7986798679) (lf 1008905279020646452)) (node (node (lf 10256777031044682629126) (lf 999881587628425238) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 57730333810761) (lf 3342687) (lf 1116994970223198266)) (node (node (lf 10625756950164884652048) (lf 936856481612562500) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 52232641372183) (lf 9328951368) (lf 1117009263874408532)) (node (lf 3154468903) (lf 15504007331) (lf 1116978477548830748) (lf 675614717875765256))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 828747002958528520) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1433771) (lf 57731139018789) (lf 98963160465452)) (node (node (lf 1187979) (lf 972852293282758664) (lf 1187979) (lf 1187979)) (lf 1581231) (lf 16712130743) (lf 9150566944242804670516)) (node (node (lf 14563860629) (lf 6494019610548032061466) (lf 14563860629) (lf 14563860629)) (lf 58829979607107) (lf 3219847) (lf 1008911876090298432)) (node (node (lf 15100813469) (lf 909835983359918150) (lf 15100813469) (lf 15100813469)) (lf 1777753) (lf 136348502523976) (lf 123152013983830))) (node (node (node (lf 872488965) (lf 8781388844198808289288) (lf 872488965) (lf 872488965)) (lf 12550840499) (lf 57731273498697) (lf 7114129452)) (node (node (lf 3288473613) (lf 7453223273088327909388) (lf 3288473613) (lf 3288473613)) (lf 106115221553312) (lf 3195139) (lf 1008906378532159542)) (node (node (lf 85231410240267290920763402) (lf 7305793446681575456800) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 6375989323) (lf 9060286508) (lf 116554004594760)) (node (lf 15235113123) (lf 1794139) (lf 136348502523990) (lf 9150621011627589025888))) (node (node (node (lf 581639) (lf 7231916385199915925512) (lf 581639) (lf 581639)) (lf 101167217803412) (lf 13503521126143398363182) (lf 136347495727148)) (node (node (lf 10403094675) (lf 999876090070286348) (lf 10403094675) (lf 10403094675)) (lf 116561454579844) (lf 3178773) (lf 1116992771199778870)) (node (node (lf 18143888187405) (lf 891813892698193962) (lf 18143888187405) (lf 18143888187405)) (lf 15101206673) (lf 837769595577647158) (lf 123152013983816)) (node (lf 12416589991) (lf 12913148743045081579550) (lf 126452897808486) (lf 6493884492663606050824))) (node (node (node (lf 1663115) (lf 7674728314962298044424) (lf 1663115) (lf 1663115)) (lf 1515701) (lf 2023651) (lf 98961818452020)) (node (node (lf 12147990677) (lf 6272586621870053474326) (lf 12147990677) (lf 12147990677)) (lf 57729796874311) (lf 3244331) (lf 102262098165818)) (node (node (lf 14966595743) (lf 108864000032838) (lf 14966595743) (lf 14966595743)) (lf 48384216547348) (lf 1116994971498381370) (lf 116555749441620)) (node (lf 102266259726474) (lf 123709622460577) (lf 85768618442780) (lf 7453151213295266594824)))) (node (node (node (node (lf 1335429) (lf 7969687068957837836296) (lf 1335429) (lf 1335429)) (lf 62126769446957) (lf 57181383196708) (lf 954863182198259756)) (node (node (lf 1302667) (lf 828743704692031500) (lf 1302667) (lf 1302667)) (lf 1532063) (lf 2039929) (lf 1035926877187637300)) (node (node (lf 14564139157) (lf 891797395594592282) (lf 14564139157) (lf 14564139157)) (lf 981897982089117834) (lf 819740903416971292) (lf 954868679890862144)) (node (node (lf 12953329809) (lf 972886378143219782) (lf 12953329809) (lf 12953329809)) (lf 53332287348809) (lf 981901276328181844) (lf 7114358870))) (node (node (node (lf 2483134469) (lf 7453232278088559411208) (lf 2483134469) (lf 2483134469)) (lf 12282388627) (lf 66528037642341) (lf 1008922871206674476)) (node (node (lf 3288604689) (lf 891813890684928012) (lf 3288604689) (lf 3288604689)) (lf 14161584323) (lf 3178761) (lf 100063074910262)) (node (node (lf 102814874558611) (lf 936836690403262496) (lf 102814874558611) (lf 102814874558611)) (lf 14966989007) (lf 119855827861548) (lf 116555749425224)) (node (lf 12148056197) (lf 50033282596890) (lf 1117012563684425818) (lf 1117019159478976612))) (node (node (node (lf 1630343) (lf 8191147077034557440008) (lf 1630343) (lf 1630343)) (lf 12282388631) (lf 62129856913457) (lf 7822239241346715402292)) (node (node (lf 14161207443) (lf 6272613642368306118676) (lf 14161207443) (lf 14161207443)) (lf 56630687899719) (lf 3211543) (lf 9150593966940080570422)) (node (node (lf 720662262378037388) (lf 999892582744703018) (lf 720662262378037388) (lf 720662262378037388)) (lf 6107603027) (lf 100064618528822) (lf 126450683117640)) (node (lf 12416491657) (lf 15101321375) (lf 136348502524010) (lf 7674476113383164837896))) (node (node (node (lf 80999653353768227677749252) (lf 7674737322161552801800) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 16711688377) (lf 1859763) (lf 98963563282484)) (node (node (lf 14295670933) (lf 7305793441184017317910) (lf 14295670933) (lf 14295670933)) (lf 57729259986953) (lf 3260743) (lf 102261292974138)) (node (node (lf 1302679) (lf 118759604682840) (lf 1302679) (lf 1302679)) (lf 119311307415701) (lf 105562445103168) (lf 1008922871877861460)) (node (lf 26941055082509) (lf 1013431976446263456) (lf 1035913683047989276) (lf 666607518621007880)))) (node (node (node (node (lf 1597575) (lf 7453205256490795139080) (lf 1597575) (lf 1597575)) (lf 105564995960976) (lf 4353927054535982596166) (lf 1116992771199516716)) (node (node (lf 1433735) (lf 828747003226963980) (lf 1433735) (lf 1433735)) (lf 1581121) (lf 8121024600) (lf 9150620987438333214772)) (node (node (lf 828750302433935496) (lf 747685506053357600) (lf 828750302433935496) (lf 828750302433935496)) (lf 13624713357) (lf 85771235803164) (lf 1035933474257289280)) (node (node (lf 8265006124671624773776) (lf 972891875701358672) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 66526963769429) (lf 1117009265149542484) (lf 7517061206))) (node (node (node (lf 11074084997) (lf 8781397851398063046664) (lf 11074084997) (lf 11074084997)) (lf 3557179428) (lf 61030076604459) (lf 6711590956)) (node (node (lf 11879456905) (lf 7674728317161321299980) (lf 11879456905) (lf 11879456905)) (lf 15235342531) (lf 3195149) (lf 954863183272247350)) (node (node (lf 8043492070650799079562) (lf 891813892429758502) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 16040714443) (lf 136347495268359) (lf 6711590984)) (node (lf 56628540137507) (lf 122060489244826) (lf 1117015862219309152) (lf 1117019159479009382))) (node (node (node (lf 1138699) (lf 909828288926007304) (lf 1138699) (lf 1138699)) (lf 12416639157) (lf 62129386946608) (lf 819754095744565300)) (node (node (lf 46732801187861) (lf 882786897804951572) (lf 46732801187861) (lf 46732801187861)) (lf 126457193447558) (lf 3195163) (lf 1116992771199942710)) (node (node (lf 87971467526284) (lf 936845486496284720) (lf 87971467526284) (lf 87971467526284)) (lf 14295916739) (lf 100064887128118) (lf 126451354222664)) (node (lf 101166211170440) (lf 53332689952801) (lf 1116978477548273692) (lf 8781280757807751200776))) (node (node (node (lf 10537246853) (lf 8781541966586139164680) (lf 10537246853) (lf 10537246853)) (lf 3959832602) (lf 8121147495) (lf 954862084565925940)) (node (node (lf 117110136283269) (lf 891795196571336726) (lf 117110136283269) (lf 117110136283269)) (lf 57730333745221) (lf 3211615) (lf 9150593969139103825978)) (node (node (lf 53328528793629) (lf 891820485338775620) (lf 53328528793629) (lf 53328528793629)) (lf 118761551593620) (lf 1116998270033264704) (lf 1117009263874310228)) (node (lf 26391299260428) (lf 7181475939) (lf 1116978477548732444) (lf 7305586267904576503816)))) (node (node (node (node (lf 1335443) (lf 6272631650169745866760) (lf 1335443) (lf 1335443)) (lf 3959873587) (lf 1108016365720617126) (lf 5771952172)) (node (node (lf 1695919) (lf 828750301761896460) (lf 1695919) (lf 1695919)) (lf 4362469408) (lf 2023647) (lf 9150422830154240180278)) (node (node (lf 972878685320429704) (lf 7305703374689027883040) (lf 972878685320429704) (lf 972878685320429704)) (lf 1613965) (lf 1116978478823964700) (lf 1116998268758032448)) (node (lf 11476967587) (lf 15101272277) (lf 123154631229526) (lf 9150621008329054142554))) (node (node (node (lf 1105927) (lf 7453250292487068925960) (lf 1105927) (lf 1105927)) (lf 101167217918116) (lf 1957999) (lf 1117012562409111596)) (node (node (lf 1543675923) (lf 891789699013197836) (lf 1543675923) (lf 1543675923)) (lf 55531042054213) (lf 3244303) (lf 100062269718582)) (node (node (lf 1286173) (lf 891803992664358950) (lf 1286173) (lf 1286173)) (lf 53331750412361) (lf 954862086109429812) (lf 119853479051336)) (node (lf 8486322024707295297670) (lf 53332690034775) (lf 9329049700) (lf 5682227753418909384712))) (node (node (node (lf 614411) (lf 101164197412872) (lf 614411) (lf 614411)) (lf 16711622839) (lf 811091) (lf 8486367063997741006900)) (node (node (lf 14295408787) (lf 891794097059708948) (lf 14295408787) (lf 14295408787)) (lf 48933166964805) (lf 3162407) (lf 954865381221662778)) (node (node (lf 2080595991) (lf 909835988728627270) (lf 2080595991) (lf 2080595991)) (lf 981901281160872082) (lf 102263910105146) (lf 136347495825480)) (node (lf 58827831877675) (lf 53332220182560) (lf 864776895194464284) (lf 6124985639985762959368))) (node (node (node (lf 647185) (lf 7969930263337716285448) (lf 647185) (lf 647185)) (lf 12550758555) (lf 7986798647) (lf 98963160743988)) (node (node (lf 12282159251) (lf 6272613645666841002010) (lf 12282159251) (lf 12282159251)) (lf 48933703852041) (lf 3285391) (lf 1116994970223247418)) (node (node (lf 123705863954589) (lf 972885278631592004) (lf 123705863954589) (lf 123705863954589)) (lf 65427317907479) (lf 9329000520) (lf 1008926169741606998)) (node (lf 7449468967) (lf 126459072495778) (lf 98960878764076) (lf 6051225685288554807304))))) (node (node (node (node (node (lf 1106053) (lf 7305604282303086018568) (lf 1106053) (lf 1106053)) (lf 1433767) (lf 57181383442500) (lf 98963563118636)) (node (node (lf 1187975) (lf 999873891047030792) (lf 1187975) (lf 1187975)) (lf 1581215) (lf 2023655) (lf 1008905279691817012)) (node (node (lf 12416458901) (lf 828755800259641370) (lf 12416458901) (lf 12416458901)) (lf 12175256455500754599946) (lf 100064886702087) (lf 105559827742784)) (node (node (lf 106113677893777) (lf 7969930297422576746566) (lf 106113677893777) (lf 106113677893777)) (lf 53332287348821) (lf 136348770959432) (lf 123152416637014))) (node (node (node (lf 1409359877) (lf 6272640657369000624136) (lf 1409359877) (lf 1409359877)) (lf 12148170915) (lf 66528037642343) (lf 7516782636)) (node (node (lf 5435957261) (lf 7674584201973245181964) (lf 5435957261) (lf 5435957261)) (lf 4765294659) (lf 3227907) (lf 100062269603894)) (node (node (lf 85232590831888008332066826) (lf 882793494874718240) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 6375989319) (lf 9328721964) (lf 1008922871206674504)) (node (lf 1351717) (lf 52232909840411) (lf 136348770959446) (lf 1117015860944126048))) (node (node (node (lf 1122439) (lf 7305703361494888349704) (lf 1122439) (lf 1122439)) (lf 30239992635415) (lf 16040911055) (lf 1117019159478976556)) (node (node (lf 14161191059) (lf 675621314945531924) (lf 14161191059) (lf 14161191059)) (lf 47833655337027) (lf 3195157) (lf 9150566945342316298294)) (node (node (lf 17594132414484) (lf 101166479114282) (lf 17594132414484) (lf 17594132414484)) (lf 123159329751184) (lf 100060390408199) (lf 123152416637000)) (node (lf 11879637129) (lf 123710025195727) (lf 1117019160485757030) (lf 7231754255613330292744))) (node (node (node (lf 1155085) (lf 7969876220142187741192) (lf 1155085) (lf 1155085)) (lf 16711622837) (lf 2023635) (lf 1008905279020531764)) (node (node (lf 14295474325) (lf 720658410730946582) (lf 14295474325) (lf 14295474325)) (lf 44535120453641) (lf 3178801) (lf 1116994970222919738)) (node (node (lf 10671579287) (lf 111063023288394) (lf 10671579287) (lf 10671579287)) (lf 46734747664404) (lf 105562176553024) (lf 1117009263874195540)) (node (lf 26941055131685) (lf 123709958062288) (lf 85769423749148) (lf 7674512142180183867400)))) (node (node (node (node (lf 1597573) (lf 6125039683181291503624) (lf 1597573) (lf 1597573)) (lf 11215908654132681342992) (lf 1892455) (lf 100061329932332)) (node (node (lf 1433739) (lf 7305586270103599759372) (lf 1433739) (lf 1433739)) (lf 1499311) (lf 66528373178456) (lf 98963563511860)) (node (node (lf 14563942537) (lf 7305649331493499338784) (lf 14563942537) (lf 14563942537)) (lf 14027415749) (lf 85771235688476) (lf 9150539929242110165056)) (node (node (lf 15100813457) (lf 999907975907491910) (lf 15100813457) (lf 15100813457)) (lf 66526963769431) (lf 1008922873824018516) (lf 7517012054))) (node (node (node (lf 2483200005) (lf 7674593206973476683784) (lf 2483200005) (lf 2483200005)) (lf 12550824099) (lf 62129454227529) (lf 1117009263874179116)) (node (node (lf 5436088337) (lf 972878683977744396) (lf 5436088337) (lf 5436088337)) (lf 15235326147) (lf 3211529) (lf 1116992771199664182)) (node (node (lf 120407060603027) (lf 7453250307880231714852) (lf 120407060603027) (lf 120407060603027)) (lf 16040730831) (lf 6711246859) (lf 1117009263874179144)) (node (lf 98967120789636) (lf 122610245066955) (lf 123154362826848) (lf 7517061220))) (node (node (node (lf 1122313) (lf 8781442887394336833544) (lf 1122313) (lf 1122313)) (lf 9076626847213796245654) (lf 62129454063665) (lf 819754093999734836)) (node (node (lf 12013756563) (lf 828750302298767380) (lf 12013756563) (lf 12013756563)) (lf 98531217785703672605851654) (lf 3227927) (lf 1116992771199893558)) (node (node (lf 87971467575444) (lf 891813893100847152) (lf 87971467575444) (lf 87971467575444)) (lf 6107619411) (lf 100064886964278) (lf 7114358856)) (node (lf 828759099600830600) (lf 14967070927) (lf 136348770959466) (lf 7969624018563054534664))) (node (node (node (lf 9887580933094851559428) (lf 7969885227341442498568) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 2039993) (lf 1728691) (lf 1116991671688036404)) (node (node (lf 99516339626117) (lf 882787997316579350) (lf 99516339626117) (lf 99516339626117)) (lf 48933703852101) (lf 3293511) (lf 1035930175722405946)) (node (node (lf 1826975) (lf 130854232637544) (lf 1826975) (lf 1826975)) (lf 118761551708356) (lf 981890280943468608) (lf 1008922872280514644)) (node (lf 26391299309604) (lf 123709555343520) (lf 1116978477548617756) (lf 5903633718300100444168)))) (node (node (node (node (lf 1204363) (lf 7674566185375712411656) (lf 1204363) (lf 1204363)) (lf 1466419) (lf 1108016365720846502) (lf 1116994970222805036)) (node (node (lf 1695879) (lf 7305604284502109274124) (lf 1695879) (lf 1695879)) (lf 532528) (lf 16712122584) (lf 1116991671688314932)) (node (node (lf 972865490509791368) (lf 828755800662294560) (lf 972865490509791368) (lf 972865490509791368)) (lf 1712325) (lf 1008892087498440732) (lf 1116998268757917760)) (node (node (lf 2617548835) (lf 999917871512141912) (lf 2617548835) (lf 2617548835)) (lf 66526426865737) (lf 119855827861590) (lf 136347495776342))) (node (node (node (lf 10000375941) (lf 6494019600652427411464) (lf 10000375941) (lf 10000375941)) (lf 3557179412) (lf 60480320979018) (lf 7114244140)) (node (node (lf 11879587985) (lf 882782499758440460) (lf 11879587985) (lf 11879587985)) (lf 14161633475) (lf 3244301) (lf 9150539923744552026166)) (node (node (lf 8043618172539944263818) (lf 101166210678822) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 14966972615) (lf 136348502523948) (lf 7114244168)) (node (lf 10847144907794593103878) (lf 122060489179290) (lf 7114358795) (lf 1117019159479058534))) (node (node (node (lf 106507) (lf 936849886690279432) (lf 106507) (lf 106507)) (lf 136901614297269) (lf 974947) (lf 9150404814656219037748)) (node (node (lf 10182836931262867980292) (lf 7674737328758622568468) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 126457663250566) (lf 3244315) (lf 1116992771199991862)) (node (node (lf 2214846491) (lf 891820490707484740) (lf 2214846491) (lf 2214846491)) (lf 14295916691) (lf 100064887177270) (lf 1117019159478976584)) (node (lf 101166882275464) (lf 53332622901328) (lf 9150395794262824747036) (lf 5534689829625983565832))) (node (node (node (lf 702640716170477700) (lf 7674755336560062316552) (lf 702640716170477700) (lf 702640716170477700)) (lf 3959767066) (lf 8121147479) (lf 9150539922645040398388)) (node (node (lf 1237015) (lf 936831192845123606) (lf 1237015) (lf 1237015)) (lf 48933166948361) (lf 3277151) (lf 1116994970223149114)) (node (node (lf 53328528777233) (lf 909834883848290372) (lf 53328528777233) (lf 53328528777233)) (lf 52232775720983) (lf 119856096297032) (lf 9150621005030519259220)) (node (lf 3288719399) (lf 7181492323) (lf 9150620974244193681436) (lf 7674521149379438624776)))) (node (node (node (node (lf 1597587) (lf 7305649318299359805448) (lf 1597587) (lf 1597587)) (lf 3959840803) (lf 9076870067985174806694) (lf 119852807815212)) (node (node (lf 7600842271574581133446) (lf 7305631306099873546252) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 12953526433) (lf 1958111) (lf 9150449851752004452406)) (node (node (lf 972878685320413320) (lf 792721502327144480) (lf 972878685320413320) (lf 972878685320413320)) (lf 114362766885004) (lf 98965106622508) (lf 9150620994035402981440)) (node (lf 12013838499) (lf 16711885013) (lf 9329000534) (lf 1117012562409242714))) (node (node (node (lf 73735) (lf 7674611221371986198536) (lf 73735) (lf 73735)) (lf 101167217918100) (lf 62129856929895) (lf 123152416636972)) (node (node (lf 1812111379) (lf 8191291194421656813580) (lf 1812111379) (lf 1812111379)) (lf 55531042021381) (lf 3260687) (lf 1035927976699150390)) (node (node (lf 18143888236565) (lf 7674755353052736733222) (lf 18143888236565) (lf 18143888236565)) (lf 62128917192777) (lf 98962757812235) (lf 119853881704520)) (node (lf 11879637157) (lf 53332690001951) (lf 136348502524004) (lf 5903588682303826657288))) (node (node (node (lf 1155211) (lf 1071957875511640072) (lf 1155211) (lf 1155211)) (lf 12953526453) (lf 811059) (lf 864790091615698996)) (node (node (lf 99516339626131) (lf 936830093333495828) (lf 99516339626131) (lf 99516339626131)) (lf 57729259987013) (lf 3260711) (lf 102260353335354)) (node (node (lf 6375596055) (lf 936857586492899398) (lf 6375596055) (lf 6375596055)) (lf 1744981) (lf 102263910219834) (lf 1008922871206690900)) (node (lf 90067113590792198824411146) (lf 123710025179345) (lf 9150449837458353291292) (lf 828743704423596040))) (node (node (node (lf 385055) (lf 8191291192222633558024) (lf 385055) (lf 385055)) (lf 102816283967642) (lf 7986667575) (lf 98963563397172)) (node (node (lf 819742003734659206) (lf 828750302701420570) (lf 819742003734659206) (lf 819742003734659206)) (lf 57729796874249) (lf 3342703) (lf 954868679756546112)) (node (node (lf 15100813471) (lf 999906876395864132) (lf 15100813471) (lf 15100813471)) (lf 65426780905495) (lf 9060614216) (lf 119853479051350)) (node (lf 11879702695) (lf 57731139264581) (lf 954862082686615596) (lf 6125012661583527231496))))) (node (node (node (node (node (lf 1138821) (lf 7453178234893030866952) (lf 1138821) (lf 1138821)) (lf 1958063) (lf 57181383442468) (lf 1116991671687872556)) (node (node (lf 1302673) (lf 1071931485487693832) (lf 1302673) (lf 1302673)) (lf 1532087) (lf 2023607) (lf 1008905280094470196)) (node (node (lf 14563942549) (lf 891813891624452122) (lf 14563942549) (lf 14563942549)) (lf 14698537163) (lf 9328836615) (lf 105560633049152)) (node (node (lf 123705863938193) (lf 936857581124190278) (lf 123705863938193) (lf 123705863938193)) (lf 48934106603593) (lf 116557292945492) (lf 123152819290198))) (node (node (node (lf 2483101701) (lf 7231871349203642138632) (lf 2483101701) (lf 2483101701)) (lf 12148170899) (lf 62129454243913) (lf 136347495497772)) (node (node (lf 2214731785) (lf 7674593209172499939340) (lf 2214731785) (lf 2214731785)) (lf 5033746499) (lf 3293443) (lf 1035927976699035702)) (node (node (lf 102815008792731) (lf 7674737335355692335136) (lf 102815008792731) (lf 102815008792731)) (lf 14027448523) (lf 9060401196) (lf 116554944118856)) (node (lf 55528894341157) (lf 51683154083914) (lf 1008926172627337306) (lf 1117015860944175200))) (node (node (node (lf 1237127) (lf 7453277314084833198088) (lf 1237127) (lf 1237127)) (lf 64874877435942) (lf 16040911023) (lf 136347495776300)) (node (node (lf 10403111059) (lf 6272586620770541846548) (lf 10403111059) (lf 10403111059)) (lf 56629748359235) (lf 3227925) (lf 1008906379203444790)) (node (node (lf 88521223397525) (lf 882798992432857130) (lf 88521223397525) (lf 88521223397525)) (lf 1728595) (lf 100064618414134) (lf 123152819290184)) (node (lf 12416589989) (lf 15101321435) (lf 1117019160754192486) (lf 7305541231908302716936))) (node (node (node (lf 24740957921293) (lf 882780300735184904) (lf 24740957921293) (lf 24740957921293)) (lf 16711622837) (lf 2023603) (lf 98962757976116)) (node (node (lf 12147925125) (lf 891813891356016662) (lf 12147925125) (lf 12147925125)) (lf 57730333745223) (lf 3350935) (lf 9150539925943575281722)) (node (node (lf 1302683) (lf 972891881070067792) (lf 1302683) (lf 1302683)) (lf 119311307530437) (lf 105562444988480) (lf 9150566961834990714964)) (node (lf 26941055131661) (lf 123709958062240) (lf 1116978477548503068) (lf 7969660047360073564168)))) (node (node (node (node (lf 1204359) (lf 7231844327605877866504) (lf 1204359) (lf 1204359)) (lf 12953460911) (lf 61029942616135) (lf 1008906378532012076)) (node (node (lf 1695883) (lf 675616916899020812) (lf 1695883) (lf 1695883)) (lf 1499295) (lf 8121139304) (lf 1116991671688265780)) (node (node (lf 14564139169) (lf 738678306798600224) (lf 14564139169) (lf 14564139169)) (lf 1712331) (lf 954848892238331932) (lf 981890277923536960)) (node (node (lf 15101075617) (lf 936859780147445834) (lf 15101075617) (lf 15101075617)) (lf 66526426882121) (lf 1008922874092453972) (lf 136347495727190))) (node (node (node (lf 4630683653) (lf 8191102041038283653128) (lf 4630683653) (lf 4630683653)) (lf 12550824083) (lf 66527500738633) (lf 119852807929900)) (node (node (lf 9731940489) (lf 101164465848332) (lf 9731940489) (lf 9731940489)) (lf 13624729795) (lf 3227913) (lf 954863182332723254)) (node (node (lf 120409073885339) (lf 7453277329477995986980) (lf 120409073885339) (lf 120409073885339)) (lf 13893198023) (lf 7113900043) (lf 119852807929928)) (node (lf 1368103) (lf 122610245066907) (lf 123154362925152) (lf 136347495776356))) (node (node (node (lf 1188959098322862084) (lf 882806691161735176) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 106115288719541) (lf 62129789796432) (lf 8264961099116549947444)) (node (node (lf 14161240211) (lf 891813891221798932) (lf 14161240211) (lf 14161240211)) (lf 98531217821735768159698950) (lf 3277079) (lf 9150620988537844842550)) (node (node (lf 87971467575436) (lf 7969885249331675054128) (lf 87971467575436) (lf 87971467575436)) (lf 5839151171) (lf 981884783653765174) (lf 7517012040)) (node (lf 101166882275492) (lf 1008928926708908190) (lf 136348502524016) (lf 8190984947447971807240))) (node (node (node (lf 9887652990688889487364) (lf 8191246156226359771144) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 1531963) (lf 135255098540210) (lf 954862082821095476)) (node (node (lf 117108525670533) (lf 7674737329858134196246) (lf 117108525670533) (lf 117108525670533)) (lf 57729796874309) (lf 3162443) (lf 102262098280506)) (node (node (lf 1318945) (lf 7674737355146901635140) (lf 1318945) (lf 1318945)) (lf 118761551708308) (lf 105559827677195) (lf 9150593983432754987092)) (node (lf 26391299309580) (lf 1859683) (lf 9150593952646429409308) (lf 6124994647185017716744)))) (node (node (node (node (lf 1335435) (lf 8191075019440519381000) (lf 1335435) (lf 1335435)) (lf 3691421747) (lf 1071983720075411622) (lf 1116998268757737516)) (node (node (lf 1433759) (lf 6272613637970259607564) (lf 1433759) (lf 1433759)) (lf 532512) (lf 16712122552) (lf 1116991671688364084)) (node (node (lf 972878685320429716) (lf 7305676353091263610912) (lf 972878685320429716) (lf 972878685320429716)) (lf 14027366541) (lf 85771235917852) (lf 9150566950839874437184)) (node (node (lf 2886000675) (lf 1071978764487688286) (lf 2886000675) (lf 2886000675)) (lf 66526963769417) (lf 119856096297046) (lf 136347495825494))) (node (node (node (lf 11074117765) (lf 828755799051681800) (lf 11074117765) (lf 11074117765)) (lf 29140413874196) (lf 60480320978986) (lf 7516897324)) (node (node (lf 14027071633) (lf 7674737324360576057356) (lf 14027071633) (lf 14027071633)) (lf 15235375299) (lf 3162383) (lf 981884780365398070)) (node (node (lf 8043618171440365453450) (lf 7674728331454972461094) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 16040714439) (lf 136348770959404) (lf 7516897352)) (node (lf 12282290339) (lf 120410617757850) (lf 9060614244) (lf 136347495825514))) (node (node (node (lf 221195) (lf 972878683709308936) (lf 221195) (lf 221195)) (lf 1515703) (lf 974931) (lf 9150422829054728552500)) (node (node (lf 10182981046450943836164) (lf 7969885233938512265236) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1035941177349128326) (lf 3211553) (lf 864793387868880954)) (node (node (lf 2214846487) (lf 936856486981271620) (lf 2214846487) (lf 2214846487)) (lf 14698569923) (lf 1116992772206690358) (lf 7517061192)) (node (lf 101166882259080) (lf 53332622901280) (lf 9150404801462079504412) (lf 5682263782215928414216))) (node (node (node (lf 253969) (lf 7969903241739952013320) (lf 253969) (lf 253969)) (lf 32438948806682) (lf 8121147447) (lf 981883680853770292)) (node (node (lf 10256632915856606773254) (lf 972859989864153110) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 57729259970569) (lf 3318163) (lf 9150620990736868098106)) (node (node (lf 53330676293661) (lf 7969930296323065118788) (lf 53330676293661) (lf 53330676293661)) (lf 48934106488855) (lf 123154362794056) (lf 1117009263874359380)) (node (lf 7449485359) (lf 15504007363) (lf 1116978477548781596) (lf 7969669054559328321544)))) (node (node (node (node (lf 1597603) (lf 7674584199774221926408) (lf 1597603) (lf 1597603)) (lf 3959840787) (lf 62129454243941) (lf 123151745351724)) (node (node (lf 1140957193) (lf 8191075021639542636556) (lf 1140957193) (lf 1140957193)) (lf 12953460897) (lf 16510730462) (lf 954863182198407222)) (node (node (lf 1269787) (lf 891813892027105312) (lf 1269787) (lf 1269787)) (lf 1695823) (lf 100064618266668) (lf 1116998268758081600)) (node (lf 15235063971) (lf 16711950553) (lf 9060614230) (lf 1117012562409291866))) (node (node (node (lf 188423) (lf 8191120055436793167880) (lf 188423) (lf 188423)) (lf 828761849185206420) (lf 62129856929871) (lf 123152819290156)) (node (node (lf 1812127763) (lf 936825695286984716) (lf 1812127763) (lf 1812127763)) (lf 14295802051) (lf 3293455) (lf 100062672371766)) (node (node (lf 18143888236557) (lf 8191291208715307974694) (lf 18143888236557) (lf 18143888236557)) (lf 53331750363153) (lf 98963160465419) (lf 119854284357704)) (node (lf 12416508069) (lf 105784551419033653416149022) (lf 136348770959460) (lf 6124949611188743929864))) (node (node (node (lf 1269899) (lf 7305793433487435923464) (lf 1269899) (lf 1269899)) (lf 12953526453) (lf 679987) (lf 9150449850652492824628)) (node (node (lf 117110136283283) (lf 972858890352525332) (lf 117110136283283) (lf 117110136283283)) (lf 40136939708425) (lf 3309863) (lf 1008908577555415098)) (node (node (lf 10805829787) (lf 972886383511928902) (lf 10805829787) (lf 10805829787)) (lf 48933972254741) (lf 102261292744715) (lf 116554944135252)) (node (lf 837765199679471754) (lf 123710025179297) (lf 85767678918684) (lf 7231790284410349322248))) (node (node (node (lf 647215) (lf 936823496263729160) (lf 647215) (lf 647215)) (lf 1581243) (lf 2040055) (lf 1116991671688151092)) (node (node (lf 10805764245) (lf 7305631313796454940698) (lf 10805764245) (lf 10805764245)) (lf 57730333745161) (lf 3252619) (lf 105558888218688)) (node (node (lf 10805813393) (lf 1071964470836527172) (lf 10805813393) (lf 10805813393)) (lf 4353854988144777773126) (lf 9329049672) (lf 1035947767908483158)) (node (lf 1450159) (lf 57731139264549) (lf 981883680853491756) (lf 6272586614173472079880))))))
set_option maxRecDepth 524288 in
private def p15803 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x63c52c8269073622b42cb838f0ae9144e23b85191446145a287c18f054504fe292850d04d2299c2878513027e163c0ed821b0af609da09fc1db0436017403082770b1622a409f818f1229162e23b8a130b35144e28985908af7048444b858a8a2711dc24883950af5143e28784771426144a286c05d00be23344648a6b08ee12441cb850c94d7017402f8a69919a142a533c05d00be23360c0814e91932324466854914b2153c0908a6593ba1532466c8c9119a268c1c68588919b086c52c82730242268c1c6859691930e4c4d18393092211d42a6488b919a232409f888a8a4b148423b84910a520e3c2924a6388ee123a530c2170469297602e805f14b9297e06881509197069c4ec48c787e6101a44bc06300be0f1c1da488980c2231c444813f0282232a444c8c700ba0184444813d112d29760c4814e94b3018c02f8a5894b7034411a4a5986a20eda47dc339089d231e02e806100be224447d8143118d295e10d8a5294ab017402f88fd1126050c4644a53824209ca490c015011603f2484c34b06c522b602e805f121222b409f89208347076c13841a18342068c23744a188de068c13e4041808206542504a5180b60c8c25b47bd814602ac3de4a4f82ce09ec0984a4d82c202720b1c16301390b5619b82d48ea710bc21587529497109421484210e9d29261a583a8948f0fcc2044a458c761e7c521c20b0529048e0ad80bf024527c604f802313e204ec0364081894612b201fc03f010129060f3819703b90cbe1fb848908dd0abe19782ae937309ec4dc4a3f873e26a251ec349070a0d8a51dc3f1080d28e6132823c946f09ac4d44a3581c608f2519c0eb04be08f2518c0c302610abe15782d6945f015402c81a703e128b6105833d085a114a515c35106dd28a6111827c944f0d441b84a25844208fa511c42b091d288618483b0943f04bc1d94a1d88aa1012077c0ef06e1286e23a849082f7061c0bd809c94330e0c50bc0e506dd285610581ee94270e242484a11843209da507c05b00b22822506c25d0485282e238849094130fcc21c4a0786661122502c34b0755000625d80010369280e4dd809d00ba053a4f8c0b713e1280610089ff865a11224fec0cd044604c24fdc0c302be051c0984135826204d406783b0894f129c0da49f987460f3a4fbc1ff04250ace15982b108dd0ca619482d693eb088411d49f3808e05ac04e49f187c2064a4f2c1ff02da27924f7c0c101f9135e0bc806d0966135a4f6c2ad058527ae19a82d493d3131c25a49d793ae05e24f0c33505a1277e10d827293ab03e426484c293630a44103849e93370a4c1484503895e013a271c4e3009d1396272804e855b0ab4155846e8a03085c11941e38082078a0aac0a102a90b3e19182ce89ff1c0c4cd44fd82ae27a227dc15713bd13e602a89e0859b0bec4d8412380ae048a037c05500dd049602b81248087010c166406b80aa01aa07cc03f01f103de01f80f6860b016c182406d80aa01b2001c4ff0005131e27f84c6896f140425b44a18a021282277c50109dd139e27384fc89eb139c27c44a589f613d2251c5030945000e25280028947128c00144a18942000a4dcc0611371269e02589a6837701240dd41df80c2077a0f0c06103c103f602380fc80eb017403a478780be1e1a099c05f026504c602f8130826f017c09b42d380960b4a16ac04b05a926ae15789aa89bf02a44ea42d780960b5a253c003094e137a4f4c0bb01ed279e10c8460836b01040da49e581720cac04e49af841e0272027c03d009d13c628184f0810302044d780f88617018c18549e388fa11824f0c02300dd138e25784e28983130404049df807a03e225bc4b70101078e0f181b4804f00f4013804e897312e404049dd869a0eec1d441dd80b2077201bc05d016200da27bc18f07d9129e27b84a693b7086411a40af843209ca018c0af006100d6043808b0069276610c823289c3140427049d789b212be27f84ae93ab0104012804e8967140c2594037806e01d24e9c1890545274602089d082ab055409f808100da12dc28084b0806301740188074897712ec04049d1832e06d2167c2a706f20b3a4e7c327013912f625e8080899b13fc26649af899a13fc25d44bd897a26bc07b44c98a02132226ec04f0102273c25544db8a02136a269c50309a504d602f8134899f133c27d84dc89cb132428084aa898b140c262413980c204e2254c4a909bd12fe1f9843483c7137c04084a9097d04e610181e2818f017c0638138841b083404084e5139f140425b4035806a01d24e6c05f0271272e218848c939311fc1358496938f082414a49c5871a12424e1c34906c50dfe23c82cb06fd2706110823c833b067401049bf82ee0a5a4dec263044603ac11e49bb830a01c40a749b98406077a4dbc38706920d824dac27d033701840cd820303c126ce4d9887b05c621b24d9c9b110fe0b9c43549b185f20b8443842d180960b424d7c4fb099d26b6111823a833b06740cf846e9357012c19782d0935311fc24c49a786520b424d2c0c5019e05323c3c0cf02651db64d2876d07121e1a4d2c38d07261d8a4d1c477092126861a983550041267e24884590465267610584528e23086c13847038e220e341c787028e231bfc1cb87108d471a8c35083970d711a8e1c6838f0d45266e38a871907161c224ccc20b03d9) (q (ReplayFast.packedGroup 6 0x12ee08284bb05d60ba446f44bb8096235c17f88da820b06cc0fd804b0fba12ec1dc8095010a04123eec3b9012a02143ee8105820a0f9c1a247dd80960114428885705ce216a26ec04b008a213c26e45ad8b5a25c417f89728b5b0bd42d6459f85be0bac174897a83f7012c02281fb059a1f742cf886a8fbb0b9c174887e83f707ec414859e83f7012c02289b3110506ce0d981fb0fba213c17482eb05be0c544bd484f85d220a617582e513251f760d981fb009614240d981fb00961f744c582f7062a25c23f4c1f913a11f760fd82ff05ea012c18a89728b4f173c10585708b3f012c28441fb8366012c02281fb136621c4025804509bb26cc441804b008a26cc170887e897b21c416d886683f706cc0258045062a07ec20dc86d10ca0b7444141fb862a012c02281fb10be0bcc43841fb808a0b6c1738866836707ec26e80450366106c1ee810b10b1106e26e81b3083612f4022810b10b512f602282e30979106e0d985a709b906ce0fd84dd08360b7c17b82f10572012c0d983dd131906ce025810b0365106e0fd84dd0096106c1ee810b0b3e25743c9c2eb12d1167e02582e50b1b0bf44b1444385fa25ca20dc04b0836042c4b0441b85d6106c1b5897c883725f419dc013000a0b0a0fdc4dd083607ec2218575008a0cec085846390b60b7442744438aea012c085844283f7106c0fd82e505d6118a0fdc1fb0aea16c404a8085009601142cc838f11060d144d9441b83f615d42d8804b008a106c2cf858d072a22b443689710b5b0bdc4c5459f8b5a13742cf841b0096042c19f45ad89ba167c2d3c04b008a042c428459f88360254048804b0b3e26242d3836c883707ec2ba85b109ba012c20d85ad067215d42d8804b008a16341ca83a10f25106e0fd85750b621f742c683950742106a3eec1fb09ba15d42d8804b0b5b0dac2d6842f0b3e262a3ecc4590469167e0fd85750b3e16c23c9c86d0a13142417d82fd131514264c282ff130d1376025804509ba1f8428488d50c6f0bf446d450989ba14222cfc38f0b311426022804b0fc2236404a808511b60bfc27c88d689bb025404284dd05ca0bac17488df11ba238427cc3dd0689137602287e9008e1f543ee81fb09ba1f6408787e705c20ddc3f283e10b31137602287e9008e05bc08a84f907ba137227cc0450b2213763c987e483f70f442ba81fb09b9139e16e886289bb02d41ea44bd821621520aac05702a9118e04a808505d20d144c9441b812a021402583451309105e20d8463082d008e01184dc897712ec17f82e912c512ee4af82eb12d5110e1d0836b067f0cfc17b82df12c50cfe4aa82eb12b106ce4ae82df12ad02d62ba804b008a167c0d9885105f618dc4af80b5119e0cee1b583a0816b06cc025859f008a214417d895f0c6e258402388e706760cfc2ba809101a2009405d8443095612b425984c5097622ac25e8113016a04ec06b835d074112f6023804b11ce011406880491266021401d8005129a07d403a831312b6016c25b815b0226052448344bb808a012c428802501a20244023801100da13e409d81430282247c48389b9016a250c0f3894c888701140258851004a013a1a7c143112106ce0d98575067a0bf417d834e86ff0dfc47f814111390dfe0a1813d11290d3e24985ce836715d40d981fb872e0e2c2d141b3867a167c022804b10de14240248829008e1fcc19d833f0aea0254048803b10da042c08787e1102202ec0ab88c907420f3c1d1835106e207ec25e84bb0972130427884e7093a21cc22181b306fe0d3c0018305005221a418987c683f70124025804503f620a2464c0450096011c3f9815701760124414803f03f707ec24e88728b4f0d441e7459f867a169c024804b0b3e0b2c2e1c5c3090a127420d48ad8aea0e82454c34b06c1224603689e901ad2216025804510a20b8c42d4793809601143f582e30fc1096612c813e8ddf012c02380450ff20b8c3f946c18096011440c82e3102118de17282f112a9169e02580450b4e263417e886e8b4f0b9417188848b23025404283448b17001400881ac8af7085c1a489e28aeb11fc13684968ab706540fd81b4816b02d414f819307be0462092c0bd028204921d7c3af1399032e06580fc8aab06441a183e88aa7054c06189cc8aa311d423b86c1050e1544377454f8dde153c3c945518f2611642a7c1a30c6d15360238045031e04522a4c1210751150e23f84948a4b121424f45218576145e1f984048a1b115c1b1450b84a62702282c40708aa123a191c39b1455014e02989c90ac615842a18477091e10c42ad406984d228fa029c053139214dc034821b03461732181c47b07ea118210fc0d106c50876031805f076904fe23f849680d309a4031805f00d2154409f854f14b215242a6821d07720ed210ec05d00be0e141a483d702de0d8c068814b0a1604f452a413f80ba017c534812114ca1542034c0530ab209a40348a5d0a16048428b852080d309a4031805f0a9e0edc2328067873e1262029c269124214942868a67027e142c2a8857500a6225c2a740538a9204841a58a0507520c8c090850500ba014c030805f0aaa154c0ed83031122238c13b806700d2057422e821f043a10dc2518441097115d652c854f0242145e030805f120a076c2a94513831e045a09fca670a26086c529850d027e299c2898a590b4e) (ReplayFast.packedGroup 6 0xa862cc8397036309b42d1419781a20dea0bcc10501a2011c022811500d6137403581050b2202ec0488045001e0f441f0888102ba0c941bc80ad09a2060c27a8511077e0e8c099880b02820e943e6831110ed03de022817901ee221442a40f7812a02140cb8344800700a402a80bb02ae01dc05084b50962133400184b7036203da0cbc2cf020a0344023804507c604620bcc06b00960b941758179013e0cfc4b48317115d05e60828025009e01ac17582e5020a0094049804b0092011c01d8011095a0cfc49a88e912d202ec1868965054e0dd40f08944815b05741bc80f880d7012c03580ad067e01ac02580ad12c60bf418a895c815b02b4035804b032e0dfc3ee837f054202b4082806b0886012c0bc4443888602a4048804b009200ec28484d7061a136417f893b130607d426f84ab095a12cc14e89f1098e263226cc0a90122012c024803b127226040fa84df053a12ac25684b313e2131c4c444d791760bfc45c44c782ba2942221c04b008e1f9a1bfc10f01590a86056806b0096043c2d641fb84160a6a0cbc2a1032d077622182f105ee261a0cbc093010a084a0bcc509062e16b2056c06b020a012c056891f03f6246c0bc804b09ae24a20bcc04b004a227404f819702f212d403641798096227404f8178832f012c44e802502760dfc0078091026209bc0258a4f122e065c0f481c71219065e024804b1222065c0fc809f09c607720fdc105009602b4024891100d6024400784df03ea12ac27081fb0276131c44e837f149e04c448b826f1481131e082806b015a07ec09d84c689af0bf417b8927062e248a0fdc04b0092244426f84ad096602a401281fb124e135c49182f71251135e025831700da22720fdc04b05fa24a2056c0ad016a01ac17e84d9020a029c01284d703f502d61e880b483f7012c02388f2815b1364056806b020a012c4ae8047009623bc0ab80bb014e00940fd804f078212b41e884c501ae0d743c944d9815a0414042804b000a04ec0a184d900ea22da26cc105027601ac17e81430096131c45d44d782ae0f021e9c0b50a290b3e08280d1008e011408940ad815a055c0358105008e012c053802511e60bdc475804f062e12b444684b300ed02b6056859082f3009428140ad80d604140538025015a140c26c40ad87a201ac053817900960414035831902860c5445882f7117501ae0258045020a011c42887f301760b3c035881102ae03e426684d907a602b443585870142135a2c3c3d1008a012c02387f302ae05e40a184d786321f1a056c3d1008a012c02387f302ae02ec07c84cd09b2021400280ad02f204ec0a180750f8d0f4e022804b008e1fcc0828851059e01ac4088157017603e426684d90b2221ac05680b502f204ec0a184c70f8d02d61e980b4898f0214002807480ef050c03b437580b2065c251427b805201de050806c80d7012c022806b021e21b2035c045009601ac1ae835f0676217a035c0450096011c1c180d10122003c1ba806b0f8e01dc40281330292045203bc045009603441ba806b0f8e02140028075008a012c02387f30176056c07c84cb098a01ac3e3813b01ae00bc18d885e80d7011402580470fe602ec035880502b6275426a406b8052011402580470fe602ec048800f0266273409d80d70986131c26484b501f201dc13d806b0f7a20e21bac3831456161a167c04500960dd443582cf059a21b226ac0290282035a231c4c709a90b3e022804b059e21441cf810f059e0dd41f48049009601144388463085210c42e144a58286135a1bac2cf020a03441ba839f009601144388463085e10c42db44638096011443885cf085a16f21bac37506f701140238114869f02841a74375808a012c02387f307c20f8c437837510d90b3e2c88045009621441368045009621ac42880470fe60b3c436810f102212941e9837b08c616c2252c2cf0aea02d42d8847508c7272c2d742cf87160e3c0d9c5750b61042e02580450366042c42f41b389ce219c16c887e821721ac1778870820b0b3c0d9804b008a04142318850820b0b3c082804b008a129408587e08f7b079c0f48845038e2072260c16f008a00ec3ea84c10f7a02843e147d583ea1f523ebc32502b20f4442b44e785c6139a252c1b3059e129408247d583f220d231bc047008a16363f882dd0ff11296252804505ba042c3ef44a5808a042c3f543c193ae013a167c4a505ee0b3c1e088910096236a1e0c1b3078113ae0f5806e8887110c4b744a5809606cc1678955020a042c46843c180960cfa167c1b300960cfc08281b305be0bac08588d283671634082810b036618dc44a87d70faa0b3c175831511b90b3e1bc815d07a20c94024804500761f943ed87eb061a10443f182cf09d612941e047d5808a011c3ea82eb11891f5e44a81b30c6e163408287d705d60254042834511b91f5e022832501220124023803b001e1f943ea87db061a0c5c3f182a70fd6104416784e909e20c141d183a50fae04cc0878152912b18dc02282e505c61faa31bc04b008a0c5444a88d50c6e1f8244ac58d1123042c082471183b61c423c9c26d0741163618a80450b1a22443c9885491231634172888490af13d41e0458d808a012c428858d12b920a60bb83da8fcf23c417f88f28fbb253c17f895089770b9c179885e820b012c022810509761f843f382e70fd5))) (q (q (ReplayFast.packedGroup 6 0x10ac2f240d58576291a067c26903a902f62168520817705dc19e83da816b05dc0a240ad867a114a055c38b0ec102a61c88393070a1ce2053c391072619b2050c2bb0a71000e0508002809f0ce402740a5817a135204ac02b09d5024e17584e68103167c2d6407f88421d4a03ec41f147500b60b4802c80f7038c285407781ca0dc202bc05700ed01e60c783e680b706241f44059825e00a202bc07900aa016429685b90b6a07bc105856f00ae016c02c843908ba09dc13f855e80f328bc507852e80ef14fc507853c80df27bc08e406d92ca25b4219894480d710b421384310f55013e17281dc807f00fc4d94041807e21fc1668882807f213c284403b883e10b42158754805f1d44525874a805b033c1d7402986a20eca013c3f9004100961338496801f06640dd4005842e1182000c04700d60004002800f05d20bac47b400f808e01143fb82e70ff100160238045000203dc0358005001e043c3f6400f85d6011c08788e4800b0014023800100d6003c17282eb0b2223d2007c1050002011c022800f0f72050c0b7800501a2054c1e985910fe9003e0228001008e01ac0078045008e0c5c2c64005800201ac0828005004e0bac1ee83e3008e0094014815911f100a602388e4804b0bac1f1804711ca0bac16f8047004a23b40238317111d0096053802507a2050c1e04027800a000403583150c6d0016023804500020014007c6ef0fe900160358001008e0b9417588f4800700a42524001804e0454000839b06750006035810501ee04540008027005e000c08786c1020a01ac07b81150002009c0178003016a16641be806b020a03dc08a8001004e00bc00182e3070602d42ba848d0b61000e08780bb008a00ec009800505860d741cd8003009e0c5443a881500b60a9c0078079015621240e3887f103e10440168195094d003e0ab82a70642016c05d8045007e21240e3887f103e104401681950082078c26181f901ae003c41e403f82ae0a9c190805b012a0244022803b03ea00fc036837909e221f44fc8304809f0124022882d062e1efa001c00500260b0c1ae80bb009201140148003069e2032001c095010a011401d8003068a2052001c02900aa02ec0ab80a1000601da017c115004e0c3400080f7021e041405d806b0092011401d8313009e00bc037882d102a055c0a180a104f6000e25a84b3099a01b407c807f058a000a037c1050052000408a80f7021e02943608157016a1292017c00100d60114017404f808a0154017c7cb05c61f42013c001022a03dc0878105017601ac02480450076013c037807d0102009c0ab8311005e209c42187c503ea02ac0a1827b096601b2017c31102ae02ec022803b054a00bc16e809300fe01ec03684b300ee1f42049c311008a1f4402480450076000c418408180d60454000806f00fa013c07b810f020a02ec0498049008a00ec0088081102620ac430884702ae0a9401780ab03ea01b42698375107626e40ef880704de04f4091403f82ae02ac01f408180d603dc08a800100de013c08283190b2201f4087804507ba02040ab815d102d020615383210126011400881e101020b7440c8049008a20c41538321008a00ec00184c10f9e0de43eb40818092011401d8827101e000c3e2407d80fa016c022831110c20b7443c407d80aa01143e282dd0fa101b6265806d097101be000810a801f0114007813b027a293c404406d859203e2027c0f7012602141348212804f011440782dd1031000608a80f7021e01ac16f82eb0002009c02783171249013e013806b05d6045407b810f0092244c013806b020a009408a80f70176013c175810f0076228404f807d038e243a027c0270002045407b810f00d60414027809f01522262027c10f01760254042806d09be12ac26480ad009e13e444f404f89be12b42598025009e01ba036c2eb1239013e26f84ad09660bac012801100da079c0a0890113722462013c00100d60bac16f8105022a16440ab80a7004a02ec1e883dd009e129401380ad1185013e053831709ca02b44be4027814e1392000c06b020a009408a80f7021e065c04080a7004e000402782e505be012449b80bb012a024425584c909de02b427d893f058a0b2418983cf127a0e8c18240018002029c17582e505be009405d803b12f224c40278195095612b4264831309f6263c162805b0945000601d800105ca0bac0e389528003055c05380bb09be07d425584af0992136c27d82cb05920002013c2e505d6009c45f82eb05ca01244a081a5014e009406a4027814e0bac17280250176012401d8027128201f44984027814e0b9402488a7114a009c25584c909b602b427d88bd0596156c24e88c081ab013c0a18025017600ec25584ad0992131427e80d5048a08ca03ec05500f9020617282eb125501f60ca807d004e0b14040407d832a015404f80270956132426d804101f20b1c03e81b4832f0f4408782e505d60214002892b032e04ec0a18075117d065e0ab80a7004a0f020bcc35b08dd045603584dd020a01140688047022a065c1f0806b02f20ba417580f70366124c0d841b380d60bac1748994832f01ac07b8197036606c61bc81b0836701ac0cb81b302f20ba408282e501a2011c022811502de0f620cbc06b02f20ba4175849282f304140bc806b06ee03dc068819702de0a842a682970ad1) (ReplayFast.packedGroup 6 0x296c0a843138942029c1f98059042a11b4260415186e20c4c0a844a180b2088c25043d393460efe1c7861e80b30f4c1df823100b20a1c27d848f085616b2013c3f7004d0efe2ba805907a60a1c1df445b899200821e9c3d308b601642af84fd8cf20e3c33243d3814e01642ba83d3050e13f2284c9a109cf0afc1b8445b80b215d434480a707a703c411cc2630479016611c805908b60e341e9863506f60a1c35f423980b2116c1cb838d07a6029c30d8383034e08e452380d1035d12964d1861088b70f4c02c84a5050e112e50d89a30c190f4e1e9855f0aea14ba1e9c28700b2157c116c509091a10ac1e941f1834e08e411980d108ba16641b8405984fe0a1c02c41af85720dca02cc0590aea157c25081af023e07c20d7c3a3045a112c0d38639069a06ba116c45b07e608b43ca444b874614042d841f18aea157c02c84a104fa07640f883f30896069c30985870c7107c632381f10da5112e250857507e6231c21b844b0a02184a225c1ed089614f2250c5750c0e197c34b8a2d0cd9016614385750abe128402c812f09cd0166053857500b2132a250c0a70aea1a0c097805986a2016424d84a084df06a40d58020814f029c137857b0ed2048c3c1426f8af6029c1378287072616be4d18a1b0d7509be13782870d6509be13789a28af7029c13f85598aea14fe321871b14861ec2269c4d30d2914f634b837b0da9139e265868287830d8c1b080d108060f040a944e588aa101a0f2c8c708a207942c542c981da06ac120422d835e0fcc4ee879c835f167c2d740a78aca029c11682c9035e0a1c091863106f61ae20d7c565014e08b40d782c88803268c32742c98aea1e943c4868905920a1c36542c986920fcc2cf422d850e08b2053c2c9014e0e4c200899f034e268c09182870c1910062b282c9014e0a1c29f40e193461942053c2c90aca15d407080a708020e143ca8639034e291c1af8238880315d405382870996139c45483f308021392273c4cb06960d8c06884e70a02167c0d3863889cf1b0c2d883bb023e139c1eb40a78cfe1a0c05383bb07ae292451e816f0a73047c29c40e1859215942ba82870a7a13542ba8565059214f414383f301c2069c31c857b0c2503862ba812f050e14042ac855702fe11b407083b68a7b0a1c32a867f0d2a11f41a483f308c208540bf42c98aca15d42da82870a7a16dc0d386290592182a2dbc99f071a1404357417f825e05fa2dac62d0cea069c14385010d6916c636185af93ba1b122d6c5ad0c7d04ae00d812a8b5b1b241bd8686845b19c4315837b0d610386097830901c208b20f8c1a703e1167e10b89e289eb069c03e4311823e053211bc23709ea0c422ccc2b908110c4607283108b230fcc23044a18942131a070c0e100e60542077c0ef057e08b22c5c3f3086d080e0228049010a162c10981d082ff16442a384c704fa0044101828b02fd16461e68307076916362118a3a8b0f085c1a689e28afb099409f41a1898e09f400d801f06b606822b7c0e304810986130813e8ad300042be45658446157e1318a348ab710f42a6c20b08a114f632582c90cdd14e6068814c87a7268c32941af824619e2054c1af042e11dc123404187a602a4020853887a715341e9853c8a9b1d743b7838f0e49151e02f8017098d14fe1c985148a7b1d241c387888a731d941c5872c8a5f14bc1cb838b0cfd14be336852d871a198a28ac509092114461fa843d086d13f627e86888a1311dc23a864c845f08b4010812b8256131a116c22d045e0082281c05f00ba054227ec49109f711d423b86b889f3039425644db868e117c26d444388ea110a27ac46506ce1252277c419082a13ae19b82d089b7296c1b84237873a136a0f8c21703e105fe0bf809c83e308dc0f8806514bd139e0b7814c87c3082c1f044e58a021b4a271c4e3085610c43a644e38f5a10bc3ab44e18706124a26fc475091d07ce0d281f289bb0dec36344db81ca0dca26cc39d146d135e1c683970e69135632384d386f61b4a268c1a7148d13360e284168983069c26044cb8d8a0dec31d44c989120fe423744c784fa080c0f044c381a2130a173c2f905e60b9c4b744c1846e130420444c58572145a261c7d90921130615c80d106e112e653089a301a20e0c1b744b7869a18a225ac34d0ec912c61a584af86921e02256c18102a512ae0c183e887fb0ff423044a785760d82252c1a7133d03560d380d48947069c4634443871e124221cc3830a850f860bb829a87b3122412643d387120e5439843c180ca07ca1dfc6cb06f619020bfc07102fd0ebe51e878e8723108c290437f885e145a1bec6b50c5a0dee0d3850086ef29843654375834a102a1a7c217069a118219fc42b085e19aa19dc42b085e1792192c42b085a1d62077c2c101dd0c461ce836e859f27ec1f342cd872e0e3c3c242c9871a268a163c0011346151a162c0010b050a9600085648543085c11b427b82de0a5a137c38d0ebd05fe0bf814e84cf0adc185424581a6276a0fac38f0ec5078e1c483950e69077e1c38794838f02dc1a241b58856124a0d9c7d9091d06c61f8800483330fc420f840480830e341cb8722807f00fc020419782ee0f5a037c06f0235065623a89c482af0b2c2094145857626da091c389143504561c883850e69042e22d8360820b063c1f440f788ba034c11a40d78bce)) (q (ReplayFast.packedGroup 6 0x137c35f43c183220df21d5c39b06dd0e6618383b086fb0a14141809c80f30e6c03c435b878e0fa2197c05f00c60eda189c08108350b2607d824c856f12240dc84ee852f06240a9426781ca140a117c0e503060e6c1f3814b005a0dba116c1a30f29079e110832e807f00fc1c483950dfd04b6451892f03ce24b2050c12d014108a6111823c8407076c0f641f182ce27320f1c1db1421072e1a784af0ecd055e17182fd10a1049e06e802081ab08941138020814f038c12140a186b20eca005c2870015004633e838f0cd5002e008800b0706016405080e5030608bc1b940a18aca01cc05080a7072a0e24350837b0cc5029e053842f071e128c33740a7824e1982050c0a1072a0e2430d40a18c520e3c30c407383c61ca41c78760807f1bf41c7870a8023002c1c1803f039614d429b80730022029c236836c80e718b431c83870c4d00fe2b2800b0396134c02c838303e200fc06a820308da055c0508319069e060c1f3814f077201ca101c059007e0b142a3828b051203ba01fc03f00b107c6008846d06da0b1415c80a70b9a13442a041cb8872002a01fc3830459002e005820303e211b40e5836f098607c41148203007e14520f8c2870396080c16381f084cb1084215869083e3151c02c828b051207c2117c31507d908b60c183ec8407002c0e5801108da285a008c28b051201642a381f10022131c116814706de1194101422d87ce126c101c495058907c607783e507da0f240bd41cb80b20e6c00541a18d2e10b4336412b88461ed201fc03f0016088c07882410256151c03d82c9058e07c201fc00b044603c4120823d0256151c02c820306de0dcc0d08353062a0f2416881cb04ca09bc01f85828407088c07882410256151c02c839905920b140f8c1a90a1209ba0d0c373062a0f92005c00b002606d4005417f89ca12320a4c26f0475004e2a884908017002c0a4801281ab18b40f88674802709fc1148223042a11b402c8157034213540d0837d09960d3c0c180d5002605fc10583c1094507c61bd86b483431a0c34a867f0caa0d3c0cfc3f313c505fe1a583f311520aec30d859f0c11055e1e38a1e82930164233814882a310f40ab4149873e1252093c37b0d3d038632481a70d2d035639080bd0e11028631d868301aa1d02039c11f0751004e29e8648801705fc050800b08fe08b41a7827f08fe121c23880130c8e184c1f98004802705fc23f822d090e01642a381a70026047c09383ab060201cc15c828902920dec2ab407386c2291c3bb401388fe121402c8547098e0a24145849b002207c2005c27f014203840bf80590256151c14381a10026049c237828907de0544101800b0a4e167c28f400b80b2151c095817f0342004c23783ef024e0a240a88203056e01cc1fd800b033d080e1a584b6833f047c1d58301058605220a8c11f0462069c20482b90466080c22f814906020eaa070c0a102fe038414384ca81c301641cf8542814303840a8819f04fe02820cfc47f090a1a54303869303ca1a5a050c0e102a205fc02c812b0a8e068408f8127002611bc14480a10c0617f428e8605056e01cc300841f0a2e08bc50240a180b2151c095817f0342004c144846f024e047c050819f0cfa19cc1a688a9075608be15c83010291028629d80a11151067e093805902fe151c15b8073148619740f2865a80e7016409380ef07f208bc039819f079205ec1338153007205220cfc49f07d211140bd415184fe067c23f848502a2172c29a85cf03ca17120a8c297024e047c242847f00b2151c189862d0c8e1924322841f0a2e281415c830102a10c4e14b812700b2151c189434f869612d2189c48508fe0a2424d81f183e203bc0b783e8852f121423f80590a8e26d4263824105120a2c24d801101a203bc1f4816f03e2242431641f1852e0c4c390419f80b205fc09585470342004c0f8819f0ae214d42d38294833f01642a3812b02fe06840098289059211bc09382b7045e067c2b742b7855a0adc0a443138e3e079438e41f183e20a9600085690a46290c15240e182fe0384340827f0bfe290c32c40e184fe05fc11680e10a5615b452185a8845b11fc242879d0f3e18ec3cd81e5883e10f40f240e180b2151c095817f01c2004c0f887170f3a1e7c3b3863b0f02082c1a4829b06c605bc06883c10482069446341f188de049c0bf854700b20a2451c80ef01da051c1f483c904ce27b40a44013824e11941ad8013055a0ad40a8c289029303bc18e814900e20fa41e4809c81df0d0c1a0809c81c3068423f8a450e2d029e23680ee80b3016405380e10aea1e84097c783071e1d0a070c059014e15d43d08a1b0f05029e14380a700b206542d783970e65029e13f855900b3038402c8223014e1a1431e822909b9029e02c846d014e28640a8812f014e0fcc07080590452085423684c10c1e0f4c318415180b2088c070812f04521002097c57501c20164111868908da029c320821502a1038602c846d014e286402c812f01c207c411482150466069c25241f181c204bc2ba8647014e016423681f081c304bc02c82230aea1a5411480e0825f029c09783f300b208a410a846d045a1304225838d072e186a116c12f00b208a411185750a5e08b20a8c3f3098104be13f857509420fcc02c82290626184c31c847d025e0d3c31d412f814e0854236812f076e) (ReplayFast.packedGroup 6 0x160c2de85a307b60f5c20582d905e20ef41dd88050fc202943e3445b80921064246847508ee152a20cc419005d091e1e68028831709a40c5404f809e21fc1238986835b03ac0d6443581d628cc236836e877f0efc31841638e9a068c310404f809e058c4384429946611b427344258df610b4372432589c61ebc19287b685bb0e84020896a85230b74148442392f6262c16c8992878b11bc1ac835700410d161f3805507c909e63b687a70f2e0e143bc413182ce09e4098433f810e02641a2415d92fe251c219897482b305640ae88e486770e3c1ca862885d302e41a242df88ce11ac20a42a78572136a0eac16113610686017896a82d30cfc0d04165867617c205fc9df04e202fc26787e88193032407e40db85a20cd416984eb0a4902de06d80e90041015605b805482c70b8c153415b861205a2092c3d102c501fe05c807e818f05940634033808a00ca007c00f03a902960928463014902fe0ad80be807b00f416f82e905c20b6c431403d807a0f1417a82ed10d50f164b782fb10bd00f601e8970813f027c34a826d078a027c24b8694878b027c23f86948197032c4f7836e813f19ec23a8491071e19a202ac32d040100f61e289848047015401e809f0045105e10281ba882308ec23384988317062c207440788ba101a207c21105450c1624283c9088a127a06ec0ed01ba009a0c9c0830116064a0f3c26301d60dbc236835306aa0c12099c22103ce116a095c0c3026501ae15982d2805f00bc035812b085e10a43d4412b80d61ec4035812a8663098c05342b786a60ada160c2c106e1039e110825301ce08fa12ac16308ea1dea0b1c47502c60cc433b84770d6e11c4239877f093e0f2c140870f037209442cb859507920a3404e805104a90cc623a877d0e5e10bc0a8862e82c711d40b183310aa21dec21d88fb088a111c23a840f079616542cb809d09260e0c260440f89c20f92198c47508e61dfa0b1c551086211d4397406380c60cc40b143c585be0bc443643c3884e113a16bc509004108061038a4c80ff0804109402f805e01fc01d875a8097012c16b809c874b0ecc18540fd82d603f21c9c0450166027215ac33105690b7e16f886505ca25da16fc2d905be21ea1bcc1411115003e00781d686431c342ee80d30cbd04c60668130860b09bc11f42a785ca0b64433429185de261212ac9c703a9052e0788502800f001c0a5421d8242078a0f5c2531449077608481d68387076c50a41bf837e0e241c9859a837f16241c6858e800f001c21784310b75052e003857f085615e204ac05d00be052c28c8095111106b60f4808c809b0eec1ea4007800e023c00ac01905a1001e003804d002a095421185c6809b001c046804d0afa15ca046c12d00a501360468007025a022c4cd4015800e15f400a804d000e06b40968060835b04b42b18251037207540e985370412069410185cc800f15d40df8007050215ca003c293037e00542ba804d011a020c2e88213000e171c20f85be800f001c00b81b9035906fe2ba81110ae6174414a820b0a6d010e17581dc802b010c00a411184fe014a030c08d01160442021c06100850446029829080c3150c088813e808716fc2e8842d0b09005600a804300c20964211406184b2171a00ac043078a023400b81bb00c6018400a81c3105606fc419840f0b81005600a81c3882215d42e34015802a022c04680170376070c07e87ee8387023400b81bb0386127441741c380be1ff40ad806310560a9c1908379074a0f0c27984f1060906fe41284331065010e021813f0b9a018c030883710a606fc219885c837f010c031885300be200c09f849d043a12bc2d5412d80c2017c514404384da010a04ac5310b92076c2b04043878a16fc2e683f3025a10ec2e8842d086a1734096849d043a16ac206805d06420a9c02184e909da12cc25481eb0fd2105c1d287cf105e06fc0e18821012a212a20bc05d00be1ff43dd81bf03861fec04a880083d7018c030805f0ffe20fc1d284a4825b01740308417037e070c29b812d084a10cc3e0881b03d620d2212c7d3109a07ac411412d80c6017403087c9025a20ea1e2c575078a127421243c580be201403183c4894b0ed42d5442580c220e4031886910e610cc2e644238b7e108c2c243c5876a12942d54169803a0d5c1db816907610c1e18383c507610996132868b084a1a3222ec45d0465132e531869e85af006416b44c981a6179a0bec17d02da0f9a261c5ef01a61dba260c18d07d912d621d858a875b076c4cc42b5856a0eb41854151834e14120a1c42702a105060a181410969031606180c5076512de12889f48287050c25ac89b027a224a0a0c14111f903e62df8537034e150205fc0bf01f112be1d28858894b21bc1d288688943124424ac477090711d4350416982d204c2225c39b07d910e61e383b2884303ac121441b81aa008406c823c84ab0954241849682ff10ac0bf424f870606d20f4c24f138104b60ec81e90259057e0af805f016e273a1f7c15f02610746023804507dd06b60d681d08803119424d8a1e87df0604072811284b704844ee424785be25e20cec2690235028e10d8246800300042bb409581460252033c48304b6019a019c03303390f4e1e984010d7e11d435483ef0921100613686d287df0e3c35f43d3947e1b4c36883d308621aa21e9ca3f0da6)))) (q (q (ReplayFast.packedGroup 6 0x11d44df8730832b17840ca85de849f08cc0a980d70e9e1d443a1826f049d035e0a9800304ce035c2bf86e30eb615442f2873704a61cfa06bc00304ce054c13980d707a2095437285850e721d04090834d0a92277c1dc86ad090e07ce0f9849e84ab10ac247845908ea095452986dc81af179c06b84df0bbd09ce001826702a61b842bc85e30ea21ccc39d826b88ea094e1a68549091e0ee401781f30a49093e2f18253049e1d0a133c351145610e41e382ce849f05dc414844d053508ce127813f0466054c11b823306c209ac270424f84ae000c1ce815304660e0c25082378e121d244df85e684670e6c001419f81ca067a117c28100c205ea0cfc19f06a20d540c081f10299067e1b8831b095905961a3859e82a705940018059002703940c1839b0026054a0b2c003046e000c133822f033e0594127836102d209ac1194271948e0c92135c42b04831d1c0ca8736846708641208232816702cc4fb4165833e08bc138826b02ca09cc0a883bf071a186a139c52d0cc909ae0cf826b04e308bc3a8874304a609be1c6873284d7124c15e425389261d420b2c1650dc90906120866c833f000c078c55f044a089c07883310356067a127c2030dc9092623482b68483069c313422f8006080611780e50736060c009c373062e0fb2001c01304fe000a0cbc211032d011602283c483e701141a240b7808a02da02ac04500a9079e02281e680c701140314027808a009a099c0450265070e0228200833f011416b4197808a26ba0bdc04506f905c602283c082bf01140af416f808a106a06ac04501a903be02280ee827b01141374135808a05ea091c0451405037602289e4813b011404e4021808a008205fc0451341000e001857501b9000e2ba8003008202fc09a8003027a0104009834902460d8c068826b0cda098c11440bf8006010405f4135826a1ce209ec00300b2004a09ac1b50e6d000e0098249026a000c39c87370e6a10ac53188c7027a1a840d2822304a5000e1a4800302461d6433683f30b3e065a001c04506920f44111812d02461d6c38485e70c4e082c0fd816f02e20a24001836307060f9c1f683cb01dd000e068800303e609020cbc2870d5904f639c87370cc610ac16c41358492002c00940bf817e1d4206dc35d0e85028e06989c280cb04d41da40138aea036c05182c500260a643ad872d0e1204f43a4819f0772010439c83d7032e28f40b785e701a2054c03287590386189a0cfc749033e1ab4243849f0876093c336862703f605dc03d85e6849f02bc08f83b506021d620cfc21b13be047c1d98739068e067c3ac413d8e121cb413885e7049e11c422c82a504e604f41c1850c827b04f40fd862684e301141e38585067209d2127c0450e12161412786ad090e0524103828f01de09ec1ad424f8436277c08f8439068e16443ac4013849e1cac1388012849f093c0208364849f028c162824f01460b14215836507060e24152848714c61a821b2c1b505890c0618084be849f10ac531869f090e093c15243618e861d441aec1950e650ce6146828f01de12aa162c2490e4d036e2ba80da82cb19b44658626814715d40514163834e101a051c0a302c61cac396872708561cb414084ca82c7028c0b2816305321b920b1c20302c610ac31282810d56086c0d1875682c70a04352821b02c5080e370842b0dc50596051816504060a6215ec66d0c4e128c3ac4299850209d635686270e221d62101c203014509c61c4873684070a04531848306b9059637282c508ea1b72051c0a301bb1cac393872d0856123c23a87228147036c051873b0e7e1d04380873d0856145c15c861d0416076c4ce81ef14120ce403283010639028e06d834b049209c4192802f077a0fcc051875b05321ab40dc86270416076c1018437034a100c0d3843b06ca19b416f80d104a208fa051c045005e121420683f3000e10ac05186ab03720af40b4862503b609d421b8121087603740b242bd869608642a8846084e3036c12482710b021d6c38487590a2e0af4313854d0416076c0fd8275087e11040aa81ee84a7094c11d42998436068c3134271849209c4383803f036909c61388551091d09c606d824906960a6424382d906c210ec24f83b9074e06d4039843304e2116424743618a9a17ec31188c7034a12da16cc429143a123a14cca630d5215141b085170d4e0af416c843b087e110429286090772082c0ed81ef05320554524442983660d7c0da42d98a9a1822124c75105b202fe50d87328147086c23b80a3024602fc124441988ea1cca06dc0db0dc11056355842b0d590ef6383842b0e110eee0d9848f06be28721b0c6ad08e60d7624683890d41036e37186e501b606d2162c2c50919037628580dd08290b663a882c787121cca162c3890db90a9602283c7112e0d140a4426b89921cb20e8c0d9028506b60c6835a82930f1c24f4143808a0522093c3c707cd036e36e83890db5033e15f836c809301140768126808b0a94022826b027e0112023c3f50285011616280cf00920a940238045053e0672067c383054a0a041634049854a012402280ce814b112424f4091887a027a042c3fd06c100ce1a88786800309a41ae8a33141a10d40d681ab138211b4233846b044e06941c1839b073a10a4137803301b6011c024808501220744000811300ea27f40b7841908b6) (q (ReplayFast.packedGroup 6 0x122c011818f05b9008e02e81a504be079c011896b118e0592011c1ab00ba079c12f848b0742143c01b81bd0336008c064831507d21274036402384be122c1d0804f0206143c1078191007e079c1408003011a0a14098831f079203bc02189ab05aa064c0ae814103420bc40ac8023129207e44a040c985520b0a027c23d0192044a021c043009d06860d082f105fa22d20d0c8bf05ee22ca0c9c879108210cc4434157810212f20a0c997129610cc4c840df82ae037a08dc36b057e064a06fc85b12d20b944b140b181be08f202ec0b100ba03b612f850f03fe063c140828500de072411d8467011a046c1c983c907d6280424f405d8162000c142825f04fe03b414081a10706019c287818f038e01742d2811a80bb07d421d805d04520d240a080bd0be505060a0836284531dcc37383f3086e076c31641f5890a14940a483b903ea02f410fc5f303fb1bd43668a570f3107d62f486e70ece0d3c2a441c7805e071c3b285210f1d071e0e3843d059625b416a8962838f1dd429087aa83430e0c033825f0a1e063c2fc879703ea1de2033c25f0a1e019c1cf8411039201ba058c26103420e84020825f0162259c0e387490ede1e9c05e87a0838f071c0efc33d000502c613380b0838f01043ad87970ef20d2425387b08343097c1d08041034102c617481c70545017602e80b1008904563ac81df0eed02ae05587350e520e143a240ab815604541c38784815702ac3b541f5843e08a4121824f006e0de2085c2bb02161012012c481004907ae2438148835b0a3c182828d01de06b404e41d188e611d4389409583d6025413983d2812b079c1398095091e124c1208475092a1484357409583d60e6c0e880eb012a0dca0e8c27303ce07ac1cd848f08ea19340d980d103a107ae13986a302e10746137837281db27f4076409381260e541c7866e82cb091c0b241cd878e14920c9c193047905be23a816e832b00fc0ca41bb807e094a0cec1fd03750656124848c832711b413d417f84460672098c27f045d032612580c8823b0d4c273404788f2011a05fc46d026210e204ac2b903ce0742022c44502f500fe0228281007e01140f380950aa205fc246811d03ce000c039852103e9025614381e7012a1db4246845908ea153a04ac28700f603ac05f8193012905fe13181e701520e6c0ca85ba815b04040e6403f890a01140dc80ad053608841288281050e09340f3803f02fe069424681eb08ae11d4068810301fe04041b183ed07ce07342c480dc807f000c0f3838f072a00fc19d80730ebe082c1bf82ed08a50a6e128826b81d62702056c0450442121412881b9050e0a04126800304d60a6c12881e702fe12340d2845708ea07ac068810106c607343ae820901590a6e001804504a20a1c140826b01d628940d2817e817f09440758a250352039c05f813282ff079c0bf848d08b211d4375863303461e2a135c48b0e0601041c78397059a0efc07586e903b628940d28998808b1214135800d825a088c1458263033a157c4d6801f001a0fdc4da846f008a1e1a14cc46d09ce09ee11280df0582035213ac3c703aa0d6a0a1c26301aa050a139c1e714c509be15c81d084d7079c247845908ea11dc30686bf03461a620e8c48f08aa11d423b84050d7505c60f3849282df079c247414382de006c0a1411b860a05c2060c11b018203f20cec26303a208a2037c263031e01bc0b5819c84cf0cac196852484af1214152425586560cb424f411d8ee20e243c640c1823a030408d4253892209262398248849f04c40b380ed946208f2024c0ed035606a402440ed8476090c07680d48093012406a823c849311d423b86bc83e3122c02040938cc20e2433140438086024c42f82ef10d5055e0ab885505d62572094c1f102520f1c4d8417182f605c42074247871e0e543af42418d4a0e5435941e3823e078a10fc349043d08de1cd84f6826f135c3a240f3851a027206fc0f301bd02de1fc846907ee02dc1b740c3818604da0f3c1e7085e000a042c349010908ce50d867c845706340e140df81be0082099c4890372095c10180e70265080e11582c883cf079c3c684430e9d079e2188002804f009c02241b586ae2882073c1ab01cd06460c8840e82d309a42874165858e1c9a0a9c0eb0645036e0c1814d018e045a06bc21914a502a61cd81e68007000c05484d901ae02a4001800101b619ac0a986ab06f618920a9c2810151036e00180a902a6036c2f382810d5a16140c5827f02f61b944ef811f0242091c3a040db8152035c140842b049d035e3a880a9046e035c13f820281af1d4406b86670152000c4ed80d1046e00bc06d82690736063c03c83ab0796045c12480ca81af02a4001800181d60002054c2330a8606d40b2866b0eb61d3c06b800302d200bc14380a9082905a653182870d5505960da824101ae08cc0018253085605a414386ad0a0229841ff80d106de059439c4253850e093c356866d06f6189a127c495091d09060da86670ea2035c0018237005e0a1c35280a9890a12e42348353015213ba11bc419091d06d606b89bd0005035e119854301ae1c1c3828709046e13fc0da423781ae1c2436b81530bb6159c119800304ce1bfc135870081af08cc2a180d6832b03ac1b7837308da0ae41ba823e81af054c11980d7046e093c119815301ae0654120842b091e) (ReplayFast.packedGroup 6 0xf1c1ad810f07c9000600f8485001a007c01280610442000400b803f00d6098c00f81b9090a080c07389c101a200640d4805d004d0066110801f037200641ec406b803e0d4452c813280c3005c030800101fe04540208003057626dc060810a80c300fc0758a2704c628ac52c811a807f005c000803f00f6018403580d1028603ec02080b280d7142c01f4061853600fe00b8263007e018405381a501fe0454033c003057602c2030c017007e0004050403f80c203ac14c80eb0471000600f803f0002012644b81ac8003019c00f803f0372098c11083d900020c1414680170ae60122033c03f04c6007c11081b907b2000409c8305051a01ec06380170092020c28d85370ac617342d585d113ee04840ed820b120501260b589f301de06341f68103047900fe0008067009200fc2af404980ce007c2428263000228d407180db044e0122033c01f002e0004242826300ce01ac12b80bf04ea225c0a483c702b601fc4d8816708720d6409e81dd047d01ae05580ff022a01ac03980bd000501ce1e985f714ae1e72035c0850de1019e0008263002e02a421085370ac615cc2e885cd034a0eb2024c0ad0252053200fc57d0092088c2af80490446005c0008067003e0294131823d047603440d289b5023e05640a180b50f4e01f43d1401f8092088c096826302fe08f400f8097078e06d2024c06b00f601ac071801700d602ec2818263047a090c024846d042a06940398309076e047c07f808d028201f44ef86ce811b1bec32481a30f6d01ce08a84b101fe05740468073017211f41fe40bb80d6052c07840b380de0472050c115002e12c410f804100db129c001406b80da005c035815b02ae02cc06880eb0142056202ec5a50b2601744e1406b80da088424380170166030c07580bb034a01aa05dc4b700d902ce285806c80d7050403580b30b1a000a059c7910eea02160a2800280d717cc3d587990f1e0484001802f00d605e2036c06d034a02cc0ad8017000202ec06c80eb027a225c04240bb80da069400b8001023202ec042c0850e361c7403e8720810b050408a80ff02a61ed43cb86d504f228ec23c821b0109054e03e85f50c8a0f843d141418dee1bd403e86fa8177046403681a50166005c0008a2b144e000c01783830572102c38d85f30f6202ec3d0411980da0694059801702a6046408a80b901030aec001406d80da034413184210166005c000808102b2050c0a087150e3228f43864141822a05043cb8a3d0f4d05060c887a3083e05020c8c177147a07ec31c41418f4619042ad87a48143000c01783a100820b4c085898b0eea0b2c3b2408181a2098c210815b002e00040a083c70706042408383e9014202041a0834714620e9403241438bd217b451e85ee823b1d943b3825b0edd03ee37386f1147a1bca059c01700ce02ac0a1800301f607f40cc82bb0dce1ad452b8766815717e437d86d514ae1e7a036c263047e089420b8001015602cc0e74067802e098c075811d005e10840d281a90356019c2e6806d0a6e171c0f285be82f30b2c485417181be000a0aec6cf00fa1b52039c07300d905663c78773147a1e820a1c6f70bea1e6c52b86ce82331ebc3d887ab0a22035606a87ae81ff03fc36641178666127a07fc7af0dea1c4432140fb8bda17a40a285f281430d8c08a403f878e02842368467007d02e62048a4707e21eca056c3df03a90296390871b022e1c7201fc129087100861998064803304040e94017812a098c135803f012a0a1c131809502e20e0c24380fb04420464010801700320fec0bc4021823202541318221051a121c0b88383000200840d481b7144a093405680ff02d6084c05c808907da0f3c0524021812a121c110826302e20e0c07d80e700420acc156828d051e07c40f983c9013a000c028804e81f7088406c80fb047d046604a807b02e2122c0ab805d01ce01ec0ad814281f703ec10181c1023102b6056824c82af0a3c1e381eb051a281c0324141817e049c152823f025711944fd8438812f131c095809703c203f208bc71f03ca185a08ac7770c5a1b9c38886b481fb059c13e40ed87ba0c3c1d840ab815608fa06ac6f503b6190a064c0d505ce03244bc82e112e50356211829112ee0b8c4b840c985da0b6c4c340c1885a1e5a058c271081502ae11281d7033a074a046c6f1045a18e2040c097001e025c043821280e7231c03e87b280df12c41b1406d8f6e231c3d8405d837e164c2d983850b4900de01b805d05fe0bcc17c8862809f0c4c04084bb02ad00de02e803705ea0bb443f403790ce0bec4bc4023803a0b0a000c04f006e097402780230002274c0e480a68003008c00080e304ba008c0f4823d044e060407e8116809f013c011400180020e8202ec05d00da0bbc178888280db21ec17b8992809f0604071804e80470004011406781aa02c202ec97b12ee0bf4432403980720b0a027c25f009d00de12f89a9092e04242338a388047008c01b806700ba0c94001806d09261dda036c32500ba124c3ca81450f5d01760398114806f008c055857507420c9412e896a80470174011825f006e090c08481e7091625ac0768040806f097c0f3848b0392143c16e402384be008c4fa805d03ce122c01b818f0082065201bc05d04be008c4fa803700de0e0c0dd403784be27d424583a10181008e12f805d03ce))) (q (q (ReplayFast.packedGroup 6 0x7c29b4093803e1852046c01f0df5022e00f86e68107007c36a407b803e1772039c01f0bb101c600f863880df007c3034063803e175202dc01f0bd9016600f85e880ab007c3bc4047803e000404f8029008e069c3234049809208da023c01f008e1c7c02a827f0df1015600089d9013d002e00f800b0051011e00f87b71486191a016c351008d00ae1c38002805314fc000868f0b7e09fc37a80290be6016406a818100561e840168a1101ca0c42015c05b07920f2c1418055013900a6014802b008e09fc09d800100c500a613f86f500021a3c32187b1005a000c19e878f04b60e2c02383d507721ebc0f1802880b301643d0802d06a213e418d807680b30f44015402d8c86000434787b107a200b42f980590dea01bc521871a80df0604039402d8ee6000434780d3005900e61b48038807b00f400140658aea007c38a40098012011a031c7af0d1e17cc37a821d0c8501862eb847d0bd901763d880e1118d011e2ba801f0f3e18ec0018799085a00040b186828083007c3b2402d875e1dca00dc01f01490016002802d00360d041a18130803700b4002849b020900162438095005a002423f81cb090a012c00084710082001432f8091003615343034005812a012c03d8047000a1b32023c095009606c420f809507a61a7421e854d0c25010623f8485090e010404a8047012a012c00080610d1d011e3d886d506f61922020c02d0012000423f8487090a11c4020804b039619d435a81b10ee501062438094805b00b40208a0a805b010423f8485009600b402e806300ca1e24023874880cb11fc242804b087a000c19e83c280c7012c1d08759014e02a4213898a80bb11fc3bc847f0f6e018c02e847f090a012c10b830306921e5a02ec02d00c611fc02084870d6a1b4c23f848500960fd424386c3069211c402e840113ce1a6a016c47f090a012c03d80630082121c03886b500ca01bc10c869b00b200b2032c47f090a012c03d81cb00c901ee1f883f50f5d01c6031847f0396085c032c47108c1018e23f848500960004008868f0c0e079404f4061813e0e44336405d8d86028c2eb404188fe010202bc7b101c228ea02ac185137601c42a94049860a0d0c0bd4015802a013a021c2b5093d00fe01f801f0e1900fe12c80950aea1c32013c027041900ae00487a0803f079c00f8492804f000402b402386ee0072010c9ab134e0c7200fc095050200fc04a816f003e0a1c283859d0b4215740158528803f008c0108383012a121c0f983b9001205bc0f3848f08ae11cc09283a9004e0a1c3768201003d00fe04a8023004205bc0f3856b091e0744013c027004b06341a1844a804305bc00081e7004a0594049851703660d7c010402583ce1e2c3b083bb013d008e0f8802301a200040f381b3007d008e1c181e70046017409781af0a2d008e1cb8002804319bc0a886288033092400c401180221a5a00ec01d0aea1a2200ec1e7091e11d433c40178e421e9c41485f8801f1b7c2ba86f308861ba2004c009039a111c1828897001e0a2c0778016801f003c1e38009039a0c142428897045601241ad89b102ce0c3c1da401784560d6a006c647087a1922004c009024e0d6c006846501d900361e3800901160182004c897078e00240068187028e10e41da84650116018c046400d878e0024062800f001a00740ea801708ca008a00ec3c7003a11941d8843900420f94144815e8043041c004401d8012041c152400d83d60f1c143828f112e060c010822a8013063444b83c70012070c02a833707ca003408681708013058403282890292119421c83c707620abc191818307de0024086830f07c9002600e800907c60c34012400980060024021406582921194041400f878e1554098800f06820d6a007c07b0132026c1e3828104fe0624032832707ca0a7414f810d001d0246048869681531d641658794812f00b432a4011802208ca00dc2650035023e2ba808f012a1dba015c20b03b6079c22881ed091e10fc220845903f607bc13b802b02a9023e3ae825902de1dba046c1350117081c0a4407f87460c2a018c0310639017e3788765048a19fa025c04b0e3a1ed452186448097191402582810d9e0dec3d5404b80021a4a016c5d701a61ad200dc0970d1d005624e8015041e000c0c0808d0096017c045801b04fe02644e6802d00fd006e0c0820f0006012c266808d0116006c00e80cd134a0fec24d846e8117060404581090299022e0c080c90636053a02fc20f015a060402f808b011d012e0e2820f042209a40c0833502da1274025401581520cd400a80ae815309a410781810006037c046c16d01520372025c04b032e0b7c02f811101560232057c335015b05b40cb40ab82020532054c05f011f023c09140a5814a181a042c2050109009e182802680470f7c1f783b28013002401140a793d60abc16982b10761029631680d30ba502860d383ac812f1a5c20f8692811b06e41ec40858136081c168841c81070cbc183809c80ff0f341cc406380c6045a03dc3cd088a149202dca5d00b615541a0817a809f09a4027407393b614e4057406b86a6033a030c49f13fe0fa202ec2cd026d013e0c082a2807f13f41cb852c806f010c0014027851e03ca012c003009e0ca401b8002803f04842f5401980321b0c23c86ce803311ec23e8790802f049c09582a4801b) (ReplayFast.packedGroup 5 0x334062800d00e6067c038809f01b201e40608047052602c41ed801508a605d40b9843f03ee009a00cc029118e011a00ac079089d002603884f501790016002800100ae00240564005800a002613f8008800b005400d800f0116001400c401b8012014400a827f00c6022a00ac219002a08d4002800900a2007a00ac015000a08c4052801b147a01c200ac2190346011a002c02b0012001400582810052014c00a818b009e127c0228209087600ec2284011802203344ec402b8002015401480cd00cd002601f800101ba011c00483f30051002603e802b011e01f401580590012030c020859f014e0a1c06b808a805700ac22f8349046a01f4069805a805701f402f80d300b600ac036802880bf01f402f806100b5017e0008a6100c2017c14380ba807f000403e80af00f600fc07b8081007e019400080af0692167c14380a88103000403e80af018e276c059407d8016020c040807d01650206000804700ae00a446580810149020e005808d000200444ec8001019a00a2040c08101c101f614a820b0125006600c8a3d0171007600e88cb013d015e000805680f3028c0ef809e80e7069c067406f80520334041801080d30fc420481990199012646580a2808b011424f400d8092003202bc0ab00dd006603980d301150036025802907e20004017800d050202d400c80db0122104a006c029009600bc02b807d034e0fc414080710032036c006841280af000402b40638172018601589c2807b00c401e4051831e01a406580d104d2021c004834b00c6034c02d82810056018407183b9079204c4028811301ea0e02031c00100f2032c13f8063015a0a0404b8a570011021e0b48079017e021c0cb83c901c5021e04c808702f5038e0828555068204c2065c0d1052e062400a831907d101e603c83cb04d20344140839b0196144a070c3f30812145c06a80cc81070a8404140df865627e206ec06f14860042001c2ef0005036e165800281b30e2c00140d5885a000a01cc2ab0071033e05680ab808e033c14087110155033e0088a43015d026e05881770135023e047803f137e016200fc01f098500a600f802880c3007c030405d803e017202bc01f00ad003600f800c812f007c04b4023803e008a048c01f0121005e00f80168097007c025405f803e017a066c01f01c1032600f8424818f007c19040c5803e03e2061c01f069d030600f8532817f007c2c940bd803e1e5a05dc01f0d8502e600f86f0816b007c33f40b3803e1b62058c01f0ba502be00f865e815b007c32b40ab803e1952054c01f0d39029e00f86b4814b007c31640a3803e192204fc01f0c81026e00f8616812b)) (q (ReplayFast.packedGroup 4 0xa4001802f0016004400081630125000601480010016000c0258011001211e410c83f1000a01a415384608007002c0008029001a000c03280b5017202f403880a1008d000e001800b005200440238007001e128c04f807901b20134002802d098a01da007c0c901aa0122003c0050026000e0058005005200440238003004a0e6c0358015000e128c04a4003801600040148003003a003a001c00d0016004401480d9000603540ef84a301360f6a001c02900020034070805d0006005a00ac305073605f424280b7010a0272008c00100ae02b2005c0290016001423280010021002e0028015005a0d4c00c839b06ce006c0148047000a0d4c016800b003e127c4f0816d01be00c401b401f8876162c0ec801e803300140008029008e00641b982b901c10066002801506a600b4236800b005203a401c801f03b2008c00c85470512009a00cc353011201d4010801904aa00f2013c047000a01fc04e82d1007a009406f84b5093d008e04c817d067e00d403f831c803f11b407e803304f9006e03f80198666010a00ac001000a00a4008c01106da0ae4070804680230034002839b070600040058029008e038415c837101a20a1c011806f03be0f6c06a809b133a231c0d380ae801b09fc0008029001a032406a8010801b00a400080050032) (ReplayFast.packedGroup 0 0x304da0002001c13f0003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15803 : (runProg 6 (evenMask 217) (s15803,get4 s15803 0) p15803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [2, 4] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h95 h100 h102 h107 h110 h116 h118 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u117 := (R u126 (R u118 (R u102 Z2806 102) 118) 126)
  have u120 := (R u126 (R u118 (R u102 Z2812 102) 118) 126)
  have u114 := (R u126 (R u118 (R u102 Z2815 102) 118) 126)
  have u86 := (R u126 (R u118 (R u102 Z2818 102) 118) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s15803 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z6768,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u71 Z1165 71),Z2570,(R Z5203 u86 86)⟩,⟨⟨(R u7 Z317 7),Z6878,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u127 (R u95 Z1586 95) 127),(R u121 Z3046 121),(R Z5394 u120 120)⟩,⟨⟨(R u76 Z574 76),(R Z7305 u116 116),(R u76 Z574 76),(R u76 Z574 76)⟩,Z1871,Z3866,(R Z5590 u100 100)⟩,⟨⟨(R u76 Z796 76),Z7819,(R u76 Z796 76),(R u76 Z796 76)⟩,(R Z2212 u171 171),(R Z4505 u100 100),(R Z5794 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6803,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u121 Z1265 121),Z2668,(R (R (R Z5252 u86 86) u100 100) u114 114)⟩,⟨⟨(R u7 Z336 7),(R Z6944 u116 116),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1649,Z3317,(R (R Z5445 u100 100) u107 107)⟩,⟨⟨Z609,(R Z7449 u28 28),Z609,Z609⟩,(R u7 Z1990 7),(R Z4196 u86 86),(R Z5650 u120 120)⟩,⟨(R u65 Z854 65),(R (R Z2289 u100 100) u107 107),(R (R Z4612 u107 107) u120 120),(R Z5841 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6827 u116 116),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1339 u94 94) u122 122),Z2829,(R Z5296 u86 86)⟩,⟨⟨(R u65 Z415 65),Z7030,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u102 Z1756 102),Z3390,(R (R Z5478 u107 107) u120 120)⟩,⟨⟨Z657,(R Z7625 u116 116),Z657,Z657⟩,(R u102 Z2058 102),Z4308,(R Z5685 u100 100)⟩,⟨(R u84 Z999 84),(R Z2426 u63 63),(R Z4696 u117 117),Z6719⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6857,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1433,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5353 u100 100)⟩,⟨⟨(R u76 Z477 76),(R Z7170 u116 116),(R u76 Z477 76),(R u76 Z477 76)⟩,Z1823,Z3517,(R (R Z5526 u100 100) u114 114)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z7751 u28 28),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z4412 u120 120),(R (R Z5757 u107 107) u117 117)⟩,⟨(R (R Z1072 u86 86) u117 117),Z2489,(R Z4995 u100 100),Z6741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6774,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z5210 u86 86) u100 100)⟩,⟨⟨(R u71 Z322 71),Z6889,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u127 (R u95 Z1594 95) 127),(R u121 Z3059 121),Z5401⟩,⟨⟨(R u76 Z587 76),(R Z7358 u28 28),(R u76 Z587 76),(R u76 Z587 76)⟩,(R u102 Z1902 102),(R Z3963 u120 120),(R Z5596 u100 100)⟩,⟨⟨Z800,Z7827,Z800,Z800⟩,Z2245,(R Z4556 u107 107),(R Z5800 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6811,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u121 Z1274 121),Z2674,(R (R Z5268 u86 86) u107 107)⟩,⟨⟨(R u7 Z340 7),(R Z6972 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u65 Z1692 65),Z3326,(R (R Z5450 u100 100) u117 117)⟩,⟨⟨Z629,(R Z7472 u116 116),Z629,Z629⟩,(R u71 Z2010 71),(R (R Z4220 u86 86) u107 107),(R (R Z5668 u100 100) u117 117)⟩,⟨(R u84 Z892 84),(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4638 u120 120),(R (R Z5854 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6834,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R Z2874 u117 117) u120 120),(R (R Z5310 u86 86) u120 120)⟩,⟨⟨(R u65 Z427 65),(R Z7058 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1770,Z3422,(R Z5491 u120 120)⟩,⟨⟨Z680,(R Z7680 u116 116),Z680,Z680⟩,(R u57 Z2086 57),Z4332,(R Z5691 u100 100)⟩,⟨(R u84 Z1008 84),(R u127 Z2435 127),(R (R Z4712 u117 117) u120 120),Z6725⟩⟩,⟨⟨⟨Z264,Z6863,Z264,Z264⟩,(R u84 (R u76 Z1437 76) 84),(R u121 Z2961 121),(R (R Z5359 u100 100) u117 117)⟩,⟨⟨(R u76 Z481 76),(R (R Z7255 u28 28) u116 116),(R u76 Z481 76),(R u76 Z481 76)⟩,Z1827,Z3644,(R Z5552 u107 107)⟩,⟨⟨(R u71 Z746 71),(R (R Z7761 u28 28) u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2171,(R Z4434 u107 107),(R Z5768 u114 114)⟩,⟨Z1082,(R (R Z2504 u110 110) u128 128),Z5019,Z6745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6786,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z1225 84),Z2623,(R (R Z5218 u86 86) u117 117)⟩,⟨⟨(R u71 Z327 71),Z6920,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u95 Z1600 95),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z5409 u120 120)⟩,⟨⟨(R u76 Z592 76),Z7416,(R u76 Z592 76),(R u76 Z592 76)⟩,(R u102 Z1954 102),(R Z4086 u107 107),(R Z5618 u107 107)⟩,⟨⟨Z804,(R Z7840 u116 116),Z804,Z804⟩,Z2253,(R Z4576 u117 117),(R Z5809 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6816 u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1288,Z2683,(R (R Z5278 u86 86) u107 107)⟩,⟨⟨(R u71 Z363 71),Z7009,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1700 65),Z3372,Z5466⟩,⟨⟨Z646,(R Z7559 u116 116),Z646,Z646⟩,(R u71 Z2018 71),(R (R Z4244 u86 86) u120 120),(R (R Z5673 u100 100) u107 107)⟩,⟨Z928,(R (R Z2342 u110 110) u125 125),Z4666,(R (R Z5860 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z6841 u28 28),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,(R u84 Z1422 84),(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z5323 u117 117)⟩,⟨⟨Z440,Z7145,Z440,Z440⟩,(R (R Z1813 u100 100) u107 107),Z3430,(R (R Z5503 u117 117) u120 120)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z7716 u116 116),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u121 Z2115 121),Z4344,(R (R Z5696 u100 100) u114 114)⟩,⟨(R (R u84 Z1019 84) u116 116),Z2454,(R Z4724 u120 120),(R Z6729 u116 116)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z6867 u116 116),(R u102 Z288 102),(R u102 Z288 102)⟩,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z3018,Z5375⟩,⟨⟨Z485,Z7274,Z485,Z485⟩,Z1831,Z3663,(R Z5557 u107 107)⟩,⟨⟨Z761,Z7799,Z761,Z761⟩,(R (R Z2187 u110 110) u122 122),Z4462,(R (R Z5776 u114 114) u120 120)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R u57 Z2509 57),(R (R Z5044 u114 114) u120 120),Z6756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6791 u116 116),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u57 Z1242 57),(R Z2663 u116 116),(R (R Z5248 u86 86) u100 100)⟩,⟨⟨(R u71 Z331 71),Z6935,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R Z3120 u122 122) u128 128),(R Z5422 u107 107)⟩,⟨⟨(R u76 Z596 76),(R Z7432 u116 116),(R u76 Z596 76),(R u76 Z596 76)⟩,(R u118 (R u102 Z1966 102) 118),(R Z4112 u120 120),Z5636⟩,⟨(R u65 Z840 65),Z2280,(R Z4594 u107 107),(R Z5826 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6822,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z5283 u86 86) u107 107)⟩,⟨⟨(R u71 Z370 71),Z7018,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1712,Z3384,(R Z5474 u107 107)⟩,⟨⟨Z651,Z7614,Z651,Z651⟩,Z2030,(R Z4266 u100 100),(R (R Z5678 u100 100) u107 107)⟩,⟨(R u84 Z952 84),Z2401,(R (R Z4683 u114 114) u120 120),Z6714⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6845 u28 28),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u84 Z1429 84),(R u57 Z2941 57),Z5344⟩,⟨⟨(R u76 Z469 76),Z7155,(R u76 Z469 76),(R u76 Z469 76)⟩,Z1819,Z3471,Z5519⟩,⟨⟨(R u7 Z714 7),(R (R Z7746 u28 28) u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u121 Z2128 121),Z4364,(R (R Z5703 u100 100) u117 117)⟩,⟨Z1023,(R (R Z2479 u64 64) u176 176),Z4977,Z6733⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z6872 u116 116),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u95 Z1485 95),(R u57 Z3032 57),(R Z5383 u107 107)⟩,⟨⟨(R Z515 u12 12),(R Z7290 u116 116),(R Z515 u12 12),(R Z515 u12 12)⟩,Z1835,Z3757,(R Z5582 u117 117)⟩,⟨⟨(R Z780 u12 12),(R Z7810 u116 116),(R Z780 u12 12),(R Z780 u12 12)⟩,Z2207,(R (R Z4492 u100 100) u114 114),(R Z5786 u120 120)⟩,⟨(R u7 Z1141 7),(R u121 Z2548 121),(R Z5054 u120 120),(R Z6762 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6769 u28 28),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u95 (R u71 Z1169 71) 95),Z2576,(R (R Z5204 u86 86) u117 117)⟩,⟨⟨(R u71 Z318 71),(R Z6879 u116 116),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u127 (R u95 Z1588 95) 127),(R u121 Z3048 121),Z5395⟩,⟨⟨(R u76 Z576 76),Z7332,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1888,Z3868,(R Z5591 u100 100)⟩,⟨⟨(R u76 Z797 76),(R Z7821 u116 116),(R u76 Z797 76),(R u76 Z797 76)⟩,Z2242,(R Z4506 u100 100),(R (R Z5796 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6805,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 Z1268 121),Z2669,(R (R (R Z5254 u86 86) u100 100) u117 117)⟩,⟨⟨(R u7 Z337 7),Z6953,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1658 u94 94) u128 128),Z3319,(R Z5447 u100 100)⟩,⟨⟨Z620,Z7461,Z620,Z620⟩,(R u7 Z1992 7),(R (R Z4206 u86 86) u100 100),(R (R Z5663 u100 100) u107 107)⟩,⟨(R u65 Z856 65),Z2295,(R Z4614 u107 107),Z5845⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6831,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1340 u94 94) u122 122),(R Z2850 u63 63),(R (R Z5301 u86 86) u114 114)⟩,⟨⟨(R u65 Z418 65),(R Z7034 u116 116),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1762 u100 100) u114 114),Z3412,(R Z5479 u107 107)⟩,⟨⟨Z663,(R Z7645 u28 28),Z663,Z663⟩,(R u102 Z2071 102),Z4316,(R (R Z5687 u100 100) u114 114)⟩,⟨(R u84 Z1001 84),(R Z2427 u63 63),(R Z4698 u120 120),Z6720⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6858,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u84 (R u76 Z1434 76) 84),(R u121 Z2955 121),(R (R Z5354 u100 100) u107 107)⟩,⟨⟨(R u76 Z478 76),Z7176,(R u76 Z478 76),(R u76 Z478 76)⟩,Z1824,Z3521,(R (R Z5529 u100 100) u120 120)⟩,⟨⟨(R u71 Z740 71),(R (R Z7752 u28 28) u116 116),(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z4416,(R (R Z5758 u107 107) u120 120)⟩,⟨(R (R Z1073 u86 86) u117 117),Z2498,(R (R Z4996 u100 100) u114 114),Z6742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6775,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1197,(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z5212 u86 86)⟩,⟨⟨(R u71 Z324 71),(R Z6891 u28 28),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u127 (R u95 Z1595 95) 127),Z3071,(R Z5403 u114 114)⟩,⟨⟨(R u76 Z588 76),(R Z7381 u116 116),(R u76 Z588 76),(R u76 Z588 76)⟩,(R Z1923 u117 117),Z4064,(R Z5608 u107 107)⟩,⟨⟨(R u76 Z801 76),(R Z7828 u116 116),(R u76 Z801 76),(R u76 Z801 76)⟩,Z2247,Z4560,(R (R (R Z5803 u107 107) u114 114) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6812,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 Z1277 121),Z2677,(R Z5270 u86 86)⟩,⟨⟨(R u7 Z342 7),(R Z6994 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u65 Z1694 65),Z3351,(R (R Z5451 u100 100) u120 120)⟩,⟨⟨Z631,(R Z7481 u116 116),Z631,Z631⟩,(R u71 Z2012 71),(R Z4222 u86 86),(R (R Z5669 u100 100) u120 120)⟩,⟨(R u84 Z904 84),(R (R (R Z2320 u46 46) u61 61) u173 173),Z4644,(R Z5855 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6836,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u95 Z1379 95),Z2885,Z5317⟩,⟨⟨(R u65 Z428 65),Z7070,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1773,Z3424,Z5492⟩,⟨⟨(R Z700 u110 110),(R Z7685 u116 116),(R Z700 u110 110),(R Z700 u110 110)⟩,(R u57 Z2089 57),(R Z4334 u107 107),(R (R Z5693 u100 100) u114 114)⟩,⟨(R u84 Z1010 84),(R u127 Z2437 127),(R Z4714 u117 117),Z6726⟩⟩,⟨⟨⟨Z268,Z6864,Z268,Z268⟩,(R u84 Z1438 84),(R u121 Z2962 121),(R (R Z5360 u100 100) u120 120)⟩,⟨⟨(R u76 Z482 76),Z7265,(R u76 Z482 76),(R u76 Z482 76)⟩,Z1828,Z3647,(R (R Z5553 u107 107) u114 114)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z7764 u28 28) u116 116),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,Z2177,(R Z4436 u107 107),(R Z5770 u117 117)⟩,⟨Z1088,(R Z2505 u128 128),(R Z5024 u107 107),(R Z6746 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6787,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1232 u86 86) u120 120),(R Z2634 u179 179),(R Z5220 u86 86)⟩,⟨⟨(R u71 Z328 71),(R Z6922 u28 28),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1606,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z5410⟩,⟨⟨(R u76 Z593 76),(R Z7421 u116 116),(R u76 Z593 76),(R u76 Z593 76)⟩,(R u102 Z1957 102),(R Z4088 u107 107),(R Z5620 u107 107)⟩,⟨⟨Z808,(R Z7844 u116 116),Z808,Z808⟩,Z2254,Z4584,(R (R (R Z5811 u107 107) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6817,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2735,(R (R (R Z5279 u86 86) u107 107) u114 114)⟩,⟨⟨(R u71 Z366 71),Z7011,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u65 Z1701 65),Z3373,(R Z5467 u114 114)⟩,⟨⟨Z647,(R Z7590 u28 28),Z647,Z647⟩,(R u71 Z2019 71),(R Z4245 u86 86),(R (R (R Z5674 u100 100) u107 107) u114 114)⟩,⟨Z932,(R (R Z2344 u110 110) u125 125),Z4668,(R Z5864 u117 117)⟩⟩,⟨⟨⟨Z194,(R Z6842 u28 28),Z194,Z194⟩,(R u76 Z1423 76),(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z5324 u120 120)⟩,⟨⟨Z459,(R Z7150 u116 116),Z459,Z459⟩,(R (R Z1815 u100 100) u107 107),Z3443,(R Z5504 u117 117)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z7725 u116 116),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u121 Z2117 121),(R Z4356 u117 117),(R (R Z5699 u100 100) u120 120)⟩,⟨(R (R u84 Z1020 84) u116 116),Z2463,(R Z4935 u86 86),Z6730⟩⟩,⟨⟨⟨(R u102 Z291 102),Z6868,(R u102 Z291 102),(R u102 Z291 102)⟩,(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R u57 Z3020 57),(R Z5379 u120 120)⟩,⟨⟨Z486,(R Z7276 u116 116),Z486,Z486⟩,Z1832,Z3752,Z5570⟩,⟨⟨Z762,(R Z7801 u116 116),Z762,Z762⟩,(R (R Z2188 u110 110) u122 122),Z4464,(R Z5777 u114 114)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R u57 Z2512 57),(R Z5045 u114 114),Z6757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6794,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1248 57),(R Z2664 u116 116),(R (R (R Z5249 u86 86) u100 100) u107 107)⟩,⟨⟨(R u71 Z332 71),(R Z6936 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u127 (R u95 Z3256 95) 127),Z5429⟩,⟨⟨(R u76 Z597 76),Z7437,(R u76 Z597 76),(R u76 Z597 76)⟩,(R u118 (R u102 Z1969 102) 118),Z4116,(R Z5641 u114 114)⟩,⟨(R u65 Z843 65),(R u76 Z2281 76),(R Z4596 u107 107),Z5830⟩⟩,⟨⟨⟨Z88,Z6823,Z88,Z88⟩,(R (R Z1336 u94 94) u122 122),Z2825,(R Z5290 u86 86)⟩,⟨⟨(R u1 Z389 1),(R Z7020 u116 116),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1726,Z3385,(R (R Z5475 u107 107) u114 114)⟩,⟨⟨Z652,(R Z7616 u116 116),Z652,Z652⟩,Z2035,Z4274,(R (R Z5681 u100 100) u114 114)⟩,⟨Z969,Z2402,(R (R Z4684 u114 114) u120 120),Z6715⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6846 u28 28) u116 116),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u76 Z1430 76),(R u57 Z2945 57),Z5347⟩,⟨⟨(R u76 Z470 76),(R Z7156 u116 116),(R u76 Z470 76),(R u76 Z470 76)⟩,Z1820,Z3498,(R Z5522 u100 100)⟩,⟨⟨(R u7 Z716 7),(R Z7748 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z2131 u107 107),(R Z4376 u100 100),(R (R Z5705 u100 100) u120 120)⟩,⟨Z1032,(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z4979 u100 100),Z6735⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6874,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u95 Z1487 95),(R u57 Z3033 57),(R (R Z5386 u107 107) u117 117)⟩,⟨⟨(R u76 Z522 76),Z7295,(R u76 Z522 76),(R u76 Z522 76)⟩,Z1836,Z3823,(R Z5584 u120 120)⟩,⟨⟨Z788,(R Z7813 u116 116),Z788,Z788⟩,Z2208,(R (R Z4500 u100 100) u117 117),(R Z5789 u107 107)⟩,⟨(R u7 Z1148 7),(R (R Z2556 u114 114) u117 117),(R (R Z5196 u86 86) u100 100),Z6765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6772,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u95 (R u71 Z1172 71) 95),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z5205 u86 86) u120 120)⟩,⟨⟨(R u71 Z319 71),(R Z6881 u116 116),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u127 (R u95 Z1589 95) 127),(R u127 (R u121 Z3055 121) 127),(R Z5399 u117 117)⟩,⟨⟨(R u76 Z584 76),(R Z7333 u28 28),(R u76 Z584 76),(R u76 Z584 76)⟩,(R Z1893 u38 38),Z3914,(R (R Z5592 u100 100) u114 114)⟩,⟨⟨Z798,Z7823,Z798,Z798⟩,Z2243,(R Z4508 u100 100),(R (R Z5798 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6806,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1270 121),Z2671,(R (R (R Z5255 u86 86) u100 100) u120 120)⟩,⟨⟨(R u7 Z338 7),Z6954,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u1 Z1663 1),Z3321,(R (R Z5448 u100 100) u114 114)⟩,⟨⟨Z621,(R Z7466 u116 116),Z621,Z621⟩,(R u7 Z1995 7),(R (R Z4208 u86 86) u100 100),(R Z5665 u100 100)⟩,⟨Z864,Z2310,(R Z4616 u107 107),(R Z5848 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6832,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1355,(R u127 Z2868 127),(R Z5305 u86 86)⟩,⟨⟨(R u65 Z422 65),(R Z7051 u116 116),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1767,Z3413,Z5486⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z7650 u28 28) u116 116),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,(R (R Z2081 u100 100) u120 120),(R Z4321 u100 100),(R (R Z5689 u100 100) u117 117)⟩,⟨(R u84 Z1002 84),Z2429,Z4702,Z6723⟩⟩,⟨⟨⟨Z247,Z6859,Z247,Z247⟩,(R u84 Z1435 84),(R u121 Z2956 121),(R Z5356 u100 100)⟩,⟨⟨(R u76 Z479 76),(R Z7200 u116 116),(R u76 Z479 76),(R u76 Z479 76)⟩,Z1825,Z3545,(R Z5530 u100 100)⟩,⟨⟨(R u71 Z742 71),(R (R Z7757 u28 28) u116 116),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z4422 u100 100),(R Z5759 u107 107)⟩,⟨Z1077,(R (R Z2501 u110 110) u128 128),(R (R Z4999 u100 100) u120 120),Z6743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6780,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1203 u20 20),Z2613,(R (R Z5213 u86 86) u107 107)⟩,⟨⟨(R u71 Z325 71),Z6910,(R u71 Z325 71),(R u71 Z325 71)⟩,(R u127 (R u95 Z1597 95) 127),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z5405 u114 114) u120 120)⟩,⟨⟨(R u76 Z590 76),Z7404,(R u76 Z590 76),(R u76 Z590 76)⟩,(R u102 Z1951 102),(R Z4076 u100 100),Z5615⟩,⟨⟨(R u76 Z802 76),(R Z7830 u116 116),(R u76 Z802 76),(R u76 Z802 76)⟩,Z2248,Z4562,(R (R (R Z5804 u107 107) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6813,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 Z1279 121),Z2678,(R Z5275 u86 86)⟩,⟨⟨(R u7 Z343 7),(R Z6997 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u65 Z1695 65),Z3352,(R Z5452 u100 100)⟩,⟨⟨Z632,Z7506,Z632,Z632⟩,(R u71 Z2013 71),(R (R Z4231 u86 86) u114 114),(R Z5670 u100 100)⟩,⟨(R (R Z915 u86 86) u114 114),Z2332,(R Z4650 u114 114),(R (R (R Z5857 u114 114) u117 117) u120 120)⟩⟩,⟨⟨⟨Z141,Z6838,Z141,Z141⟩,Z1391,Z2897,(R Z5318 u107 107)⟩,⟨⟨(R u65 Z430 65),(R Z7072 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1788,Z3425,(R Z5497 u114 114)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z7690 u28 28),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u57 Z2095 57),(R Z4336 u107 107),(R (R (R Z5694 u100 100) u114 114) u117 117)⟩,⟨(R u84 Z1017 84),(R u127 Z2441 127),(R Z4716 u117 117),Z6727⟩⟩,⟨⟨⟨(R Z269 u38 38),Z6865,(R Z269 u38 38),(R Z269 u38 38)⟩,(R u84 (R u76 Z1440 76) 84),(R u121 Z2963 121),(R Z5361 u100 100)⟩,⟨⟨Z483,(R Z7270 u116 116),Z483,Z483⟩,Z1829,Z3649,(R Z5554 u107 107)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z7768 u28 28) u116 116),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,(R (R Z2183 u110 110) u122 122),Z4438,(R Z5771 u120 120)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z2506 u110 110) u128 128),(R Z5027 u107 107),Z6749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6788,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1235,(R Z2661 u116 116),(R Z5233 u86 86)⟩,⟨⟨(R u71 Z329 71),Z6925,(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z5413 u117 117)⟩,⟨⟨(R u76 Z594 76),(R Z7424 u28 28),(R u76 Z594 76),(R u76 Z594 76)⟩,(R u118 (R u102 Z1962 102) 118),Z4094,(R Z5623 u107 107)⟩,⟨⟨(R u1 Z814 1),(R Z7849 u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2256,(R Z4590 u107 107),(R (R Z5812 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6818,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z5281 u86 86) u107 107) u117 117)⟩,⟨⟨(R u71 Z368 71),(R Z7014 u116 116),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u65 Z1703 65),Z3375,Z5471⟩,⟨⟨Z649,(R (R Z7595 u28 28) u116 116),Z649,Z649⟩,(R u71 Z2021 71),(R Z4246 u86 86),(R (R (R Z5676 u100 100) u107 107) u117 117)⟩,⟨(R Z940 u20 20),(R (R Z2345 u110 110) u125 125),(R (R Z4679 u114 114) u117 117),(R Z5866 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6843 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1424,(R u57 Z2939 57),Z5325⟩,⟨⟨(R Z461 u12 12),Z7153,(R Z461 u12 12),(R Z461 u12 12)⟩,(R (R Z1816 u100 100) u107 107),Z3445,(R Z5506 u120 120)⟩,⟨⟨(R u7 Z707 7),(R Z7741 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u121 Z2119 121),(R Z4360 u120 120),(R Z5700 u100 100)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z2475 u46 46) u64 64) u176 176),Z4950,Z6731⟩⟩,⟨⟨⟨(R Z294 u86 86),Z6869,(R Z294 u86 86),(R Z294 u86 86)⟩,(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R u57 Z3021 57),Z5380⟩,⟨⟨Z493,(R Z7285 u116 116),Z493,Z493⟩,Z1833,Z3754,(R Z5575 u114 114)⟩,⟨⟨Z773,(R Z7806 u116 116),Z773,Z773⟩,Z2196,(R Z4484 u100 100),Z5781⟩,⟨(R u7 Z1135 7),(R u57 Z2518 57),Z5049,Z6759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6799,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1253 57),Z2665,(R (R Z5250 u86 86) u100 100)⟩,⟨⟨(R u71 Z333 71),Z6939,(R u71 Z333 71),(R u71 Z333 71)⟩,(R u95 Z1638 95),(R u127 (R u95 Z3257 95) 127),Z5441⟩,⟨⟨(R u76 Z598 76),(R Z7442 u116 116),(R u76 Z598 76),(R u76 Z598 76)⟩,(R (R u102 Z1972 102) u110 110),(R Z4190 u86 86),Z5645⟩,⟨(R u65 Z845 65),(R u76 Z2284 76),(R (R Z4608 u107 107) u117 117),(R Z5833 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6824,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1337 u94 94) u122 122),Z2826,(R (R Z5294 u86 86) u117 117)⟩,⟨⟨(R u1 Z392 1),Z7028,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1732,Z3386,(R Z5476 u107 107)⟩,⟨⟨Z653,Z7618,Z653,Z653⟩,Z2047,(R Z4291 u114 114),(R (R Z5683 u100 100) u117 117)⟩,⟨(R u84 Z997 84),Z2408,(R Z4686 u114 114),Z6716⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6847 u28 28),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u84 Z1431 84),(R u57 Z2946 57),(R Z5348 u117 117)⟩,⟨⟨Z472,(R Z7165 u116 116),Z472,Z472⟩,Z1821,Z3503,(R (R Z5523 u100 100) u107 107)⟩,⟨⟨(R u7 Z723 7),(R Z7749 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2136,(R Z4388 u107 107),(R Z5754 u107 107)⟩,⟨Z1044,Z2485,Z4989,(R Z6738 u28 28)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6875,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1498 u94 94) u125 125),(R u57 Z3034 57),(R (R Z5387 u107 107) u120 120)⟩,⟨⟨(R Z545 u107 107),(R Z7297 u28 28),(R Z545 u107 107),(R Z545 u107 107)⟩,Z1837,Z3825,(R Z5588 u100 100)⟩,⟨⟨(R u76 Z791 76),(R Z7815 u116 116),(R u76 Z791 76),(R u76 Z791 76)⟩,Z2209,(R (R Z4502 u100 100) u120 120),(R (R Z5790 u107 107) u114 114)⟩,⟨(R u71 Z1161 71),Z2563,(R Z5198 u86 86),Z6766⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6773,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u95 (R u71 Z1175 71) 95),(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z5206 u86 86)⟩,⟨⟨(R u71 Z320 71),(R Z6883 u116 116),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u127 (R u95 Z1592 95) 127),(R u127 (R u121 Z3057 121) 127),(R Z5400 u120 120)⟩,⟨⟨(R u76 Z585 76),(R Z7355 u28 28),(R u76 Z585 76),(R u76 Z585 76)⟩,(R u102 Z1899 102),(R Z3938 u107 107),(R (R Z5595 u100 100) u120 120)⟩,⟨⟨Z799,(R Z7825 u116 116),Z799,Z799⟩,Z2244,(R Z4554 u107 107),(R (R Z5799 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6810,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1271 121),Z2672,(R (R Z5256 u86 86) u100 100)⟩,⟨⟨(R u7 Z339 7),Z6966,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u1 Z1672 1),Z3325,(R Z5449 u100 100)⟩,⟨⟨Z628,Z7469,Z628,Z628⟩,(R u71 Z2007 71),(R (R Z4218 u86 86) u107 107),(R (R Z5666 u100 100) u114 114)⟩,⟨Z882,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4624,(R Z5850 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z1363 u28 28) u31 31) u155 155),(R u127 Z2869 127),(R (R Z5308 u86 86) u117 117)⟩,⟨⟨(R u65 Z424 65),Z7056,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1768,Z3415,(R Z5490 u117 117)⟩,⟨⟨Z679,(R Z7665 u116 116),Z679,Z679⟩,Z2083,(R Z4322 u100 100),(R (R Z5690 u100 100) u120 120)⟩,⟨(R u84 Z1007 84),(R u127 Z2430 127),Z4704,Z6724⟩⟩,⟨⟨⟨Z261,(R Z6861 u116 116),Z261,Z261⟩,(R u76 Z1436 76),(R u121 Z2957 121),(R (R Z5357 u100 100) u114 114)⟩,⟨⟨(R u76 Z480 76),(R Z7250 u28 28),(R u76 Z480 76),(R u76 Z480 76)⟩,Z1826,Z3613,Z5549⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z7759 u28 28),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,Z2164,(R Z4424 u100 100),Z5766⟩,⟨Z1079,(R (R Z2503 u110 110) u128 128),(R Z5000 u100 100),Z6744⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6785,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1213 84),Z2619,(R Z5215 u86 86)⟩,⟨⟨(R u71 Z326 71),(R Z6915 u116 116),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u127 (R u95 Z1598 95) 127),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z5406 u114 114)⟩,⟨⟨(R u76 Z591 76),(R Z7409 u116 116),(R u76 Z591 76),(R u76 Z591 76)⟩,(R u118 (R u102 Z1953 102) 118),Z4084,(R Z5617 u107 107)⟩,⟨⟨(R u76 Z803 76),(R Z7835 u116 116),(R u76 Z803 76),(R u76 Z803 76)⟩,Z2250,Z4564,(R (R Z5805 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6815,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1280 121),Z2680,(R (R Z5277 u86 86) u107 107)⟩,⟨⟨(R u71 Z361 71),(R (R Z6999 u28 28) u116 116),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u65 Z1698 65),Z3353,(R Z5464 u107 107)⟩,⟨⟨Z635,Z7516,Z635,Z635⟩,(R u71 Z2016 71),(R (R Z4239 u86 86) u117 117),(R (R Z5672 u100 100) u107 107)⟩,⟨Z917,Z2334,(R Z4662 u120 120),(R (R Z5858 u114 114) u117 117)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z6840 u28 28),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1421,(R (R (R Z2899 u54 54) u64 64) u184 184),Z5320⟩,⟨⟨(R u65 Z431 65),(R Z7130 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1791,Z3427,Z5501⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z7714,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u57 Z2097 57),Z4340,(R (R (R Z5695 u100 100) u114 114) u120 120)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z2449 u107 107),(R Z4722 u120 120),Z6728⟩⟩,⟨⟨⟨(R Z270 u38 38),Z6866,(R Z270 u38 38),(R Z270 u38 38)⟩,Z1447,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5373 u107 107)⟩,⟨⟨Z484,Z7273,Z484,Z484⟩,Z1830,Z3661,(R (R Z5556 u107 107) u120 120)⟩,⟨⟨Z758,Z7798,Z758,Z758⟩,(R (R Z2185 u110 110) u122 122),(R Z4447 u114 114),Z5772⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z2507,Z5040,Z6751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6790,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u57 Z1239 57),(R Z2662 u116 116),(R Z5245 u86 86)⟩,⟨⟨(R u71 Z330 71),Z6934,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z5415 u120 120)⟩,⟨⟨(R u76 Z595 76),Z7427,(R u76 Z595 76),(R u76 Z595 76)⟩,(R u102 Z1963 102),(R Z4100 u114 114),Z5630⟩,⟨⟨(R u1 Z823 1),(R Z7852 u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2259,(R Z4592 u107 107),(R (R Z5814 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6819 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z5282 u86 86) u107 107) u120 120)⟩,⟨⟨(R u71 Z369 71),Z7017,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u65 Z1704 65),Z3382,(R Z5473 u107 107)⟩,⟨⟨Z650,Z7607,Z650,Z650⟩,(R u71 Z2022 71),(R Z4248 u86 86),(R (R (R Z5677 u100 100) u107 107) u120 120)⟩,⟨(R u84 Z945 84),(R (R Z2346 u110 110) u125 125),(R (R Z4682 u114 114) u120 120),(R (R Z5869 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6844 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u84 (R u76 Z1428 76) 84),(R u57 Z2940 57),Z5338⟩,⟨⟨(R Z462 u12 12),Z7154,(R Z462 u12 12),(R Z462 u12 12)⟩,(R Z1817 u107 107),Z3470,(R Z5509 u100 100)⟩,⟨⟨(R u7 Z710 7),(R Z7743 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u121 Z2126 121),Z4362,(R (R (R Z5702 u100 100) u117 117) u120 120)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),Z4964,Z6732⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6870,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),(R u57 Z3022 57),(R Z5382 u107 107)⟩,⟨⟨(R Z514 u12 12),(R Z7288 u116 116),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1834,Z3756,Z5579⟩,⟨⟨Z774,Z7808,Z774,Z774⟩,Z2198,(R Z4486 u100 100),(R Z5784 u117 117)⟩,⟨(R u7 Z1139 7),(R u121 Z2547 121),(R Z5052 u117 117),Z6760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6801,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1254 57),Z2667,(R (R Z5251 u86 86) u100 100)⟩,⟨⟨(R u7 Z335 7),Z6943,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u95 Z1640 95),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z5444 u100 100)⟩,⟨⟨Z599,(R Z7446 u28 28),Z599,Z599⟩,Z1977,(R Z4194 u86 86),(R Z5648 u117 117)⟩,⟨(R u65 Z847 65),(R u76 Z2287 76),(R (R Z4610 u107 107) u120 120),(R Z5835 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6826,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1338 u122 122),Z2828,(R (R Z5295 u86 86) u120 120)⟩,⟨⟨(R u1 Z398 1),(R Z7029 u116 116),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u102 Z1743 102),Z3388,(R (R Z5477 u107 107) u117 117)⟩,⟨⟨Z654,Z7624,Z654,Z654⟩,Z2048,(R Z4299 u117 117),(R (R Z5684 u100 100) u120 120)⟩,⟨(R u84 Z998 84),Z2423,(R Z4688 u114 114),Z6718⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6856,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u76 Z1432 76),(R u57 Z2947 57),Z5350⟩,⟨⟨Z476,(R Z7168 u116 116),Z476,Z476⟩,Z1822,Z3505,(R Z5525 u100 100)⟩,⟨⟨(R u71 Z733 71),(R Z7750 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z2151,(R Z4399 u114 114),(R (R Z5755 u107 107) u114 114)⟩,⟨(R Z1070 u86 86),Z2487,(R (R Z4993 u100 100) u107 107),Z6740⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z6876 u116 116),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u127 (R u95 Z1583 95) 127),(R u127 (R u121 Z3045 121) 127),(R Z5388 u107 107)⟩,⟨⟨(R u76 Z573 76),Z7300,(R u76 Z573 76),(R u76 Z573 76)⟩,Z1838,Z3854,(R (R Z5589 u100 100) u107 107)⟩,⟨⟨(R u76 Z795 76),(R Z7817 u116 116),(R u76 Z795 76),(R u76 Z795 76)⟩,(R Z2210 u171 171),(R (R Z4504 u100 100) u120 120),(R Z5791 u107 107)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z2564,(R Z5200 u86 86),Z6767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15803 ok15803)
