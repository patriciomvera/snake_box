import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s37896 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440993) (lf 6125057707475405668378) (lf 155653)) (node (lf 123708011454623) (lf 8486276978811053899804) (lf 123708011454623) (lf 123708011454623)) (node (lf 6778626117) (lf 918834386253217846) (lf 6778626117) (lf 6778626117)) (node (lf 13208400242012120989734) (lf 7453223270889304653832) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 352267) (lf 10469212171) (lf 8191264183819008819232) (lf 352267)) (node (lf 1384489) (lf 136349911810076) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 8265105220901695832128) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192074449) (lf 7010429357724455305228) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013707411) (lf 12080734260) (lf 8191264187117543702566) (lf 12013707411)) (node (lf 131954281611408) (lf 11275108392) (lf 131954281611408) (lf 131954281611408)) (node (lf 981902380672499858) (lf 123159932829786) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3178761) (lf 1044939576550342668) (lf 3178761) (lf 3178761))) (node (node (lf 6862900449933387776138) (lf 117656804687958) (lf 7969930296323065118788) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 7896026217641687826484) (lf 34638576050203) (lf 34638576050203)) (node (lf 999919527894007962) (lf 972891876976427088) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522861) (lf 7305604289999667413014) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204359) (lf 3309935) (lf 8781415875692177211418) (lf 1204359)) (node (lf 15235063971) (lf 7084369465202851627036) (lf 15235063971) (lf 15235063971)) (node (lf 127007486173379) (lf 8634085132875273601078) (lf 127007486173379) (lf 127007486173379)) (node (lf 8781695141208057757862) (lf 7231889363602151653384) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112711552835717) (lf 92368305684520) (lf 7231979450987862016036) (lf 112711552835717)) (node (lf 1400875) (lf 8855247895680004816936) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 9150639008433912496192) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 7674521151578461880332) (lf 2023651) (lf 2023651))) (node (node (lf 10537312389) (lf 1035927979182309430) (lf 7453367404769078444074) (lf 10537312389)) (node (lf 6863008549520194945170) (lf 9150395803058917769260) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511405016791359471638) (lf 126458870415456) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326223) (lf 1044949472155140108) (lf 3326223) (lf 3326223))) (node (node (lf 10478020867438799912972) (lf 1035951068658057312) (lf 1044953874094030918) (lf 10478020867438799912972)) (node (lf 4094124061) (lf 7527136372163099492404) (lf 4094124061) (lf 4094124061)) (node (lf 123710025162959) (lf 8781280757807751200776) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309887) (lf 7010510428015306260502) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 1044949473094664218) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 7527136358968959959068) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973254153) (lf 8486367067296275890234) (lf 5973254153) (lf 5973254153)) (node (lf 13355992209000575549514) (lf 7674728314962298044424) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1187975) (lf 918828891312324652) (lf 7674755351953225105444) (lf 1187975)) (node (lf 33538124898341) (lf 8855274917277769089064) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436465229) (lf 9150621000632472748108) (lf 5436465229) (lf 5436465229)) (node (lf 16712130743) (lf 7231844329804901122060) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782210711) (lf 1116994971229945914) (lf 7453367415764194721854) (lf 118209782210711)) (node (lf 3691307031) (lf 7527136367765052981292) (lf 3691307031) (lf 3691307031)) (node (lf 9076770979996205891734) (lf 9150639029324633423974) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293467) (lf 8781343814799604269076) (lf 3293467) (lf 3293467))) (node (node (lf 6375612447) (lf 1080990363466727526) (lf 1071984269562069086) (lf 6375612447)) (node (lf 864796144299327646) (lf 8265105214304626065460) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1585320401054597152) (lf 7231799291609604079624) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162443) (lf 1044939577221431318) (lf 3162443) (lf 3162443)))) (node (node (node (lf 73735) (lf 819740903148535836) (lf 8781397864592202580000) (lf 73735)) (node (lf 30239724216359) (lf 9150566931048665137180) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314784459) (lf 9150593969139103825978) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503516619794991923246) (lf 7969930263337716285448) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9731940489) (lf 864790093830291508) (lf 8191210143922015158310) (lf 9731940489)) (node (lf 7449468967) (lf 8265105207707556298792) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 9150593984532266614870) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007677) (lf 7305658327697637818380) (lf 1007677) (lf 1007677))) (node (node (lf 118757994430600) (lf 12886040640) (lf 8191291221909447508030) (lf 118757994430600)) (node (lf 4362526761) (lf 8486511174787770613804) (lf 4362526761) (lf 4362526761)) (node (lf 16711885015) (lf 882787998591647766) (lf 16711885015) (lf 16711885015)) (node (lf 3309861) (lf 7453340371076686266388) (lf 3309861) (lf 3309861))) (node (node (lf 14966841503) (lf 6862945485923151052828) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 12080414772) (lf 13624713411) (lf 13624713411)) (node (lf 6913024067) (lf 8191047997842755108872) (lf 6913024067) (lf 6913024067)) (node (lf 3359063) (lf 8781559988681230073878) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155659) (lf 3391845) (lf 7010510430214329516058) (lf 155659)) (node (lf 106113677893777) (lf 6862999529118679597084) (lf 106113677893777) (lf 106113677893777)) (node (lf 112163408068740) (lf 9150503894947532996662) (lf 112163408068740) (lf 112163408068740)) (node (lf 131407277777095) (lf 1044925282630533128) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1400971) (lf 810740301231980584) (lf 1044953871543894048) (lf 1400971)) (node (lf 2751766537) (lf 7084324435803647606824) (lf 2751766537) (lf 2751766537)) (node (lf 14027432133) (lf 117660629778496) (lf 14027432133) (lf 14027432133)) (node (lf 132507124957392) (lf 7674512144379207122956) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14161207443) (lf 864791188308672523) (lf 8191291208715307974694) (lf 14161207443)) (node (lf 3959873587) (lf 9150638995239772962856) (lf 3959873587) (lf 3959873587)) (node (lf 186922882973764) (lf 126458467762266) (lf 186922882973764) (lf 186922882973764)) (node (lf 3293449) (lf 7674728317161321299980) (lf 3293449) (lf 3293449))) (node (node (lf 8043618172539877081226) (lf 14362402902) (lf 1044953873959813188) (lf 8043618172539877081226)) (node (lf 94905178115550791936065562) (lf 8855256909476329340980) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1843405) (lf 5534653800828964536328) (lf 1843405) (lf 1843405)) (node (lf 3178809) (lf 7010483406417541988374) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335435) (lf 3457393) (lf 8191210137324945391642) (lf 1335435)) (node (lf 12013887651) (lf 819740900799725596) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 1080963973644058678) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803303) (lf 1044928581165465608) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7527046286980976582794) (lf 1080956278606266408) (lf 1044939578160955428) (lf 7527046286980976582794)) (node (lf 90068884478223274941366282) (lf 7084369471799921393704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 136352327729216) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 6125012663782550487052) (lf 1859763) (lf 1859763))) (node (node (lf 810733704834072708) (lf 1116992772206690358) (lf 7674737340853250474026) (lf 810733704834072708)) (node (lf 4094074901) (lf 7896026213243641315372) (lf 4094074901) (lf 4094074901)) (node (lf 135804653084887) (lf 131956428636256) (lf 135804653084887) (lf 135804653084887)) (node (lf 3277077) (lf 1071984264059142156) (lf 3277077) (lf 3277077))) (node (node (lf 86322065875085) (lf 1117015861950873696) (lf 1071984267951456326) (lf 86322065875085)) (node (lf 4094074925) (lf 8486367063997741006900) (lf 4094074925) (lf 4094074925)) (node (lf 1008928926708973774) (lf 6124985639985762959368) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3440961) (lf 7674593214670058078230) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 1071984264998666266) (lf 4630814725)) (node (lf 99517413499043) (lf 8486367050803601473564) (lf 99517413499043) (lf 99517413499043)) (node (lf 1477229061658427400) (lf 105565599039546) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 129207851638955) (lf 8781532959386884407304) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695883) (lf 94567328940076) (lf 7969930278730879074340) (lf 1695883)) (node (lf 1351112876580225036) (lf 8265006128515753967656) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 7583965261) (lf 9150666036628746534988) (lf 7583965261) (lf 7583965261)) (node (lf 1117028512710705334) (lf 7969714092754625363980) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14563860629) (lf 918839886428602432) (lf 1044942878440718398) (lf 14563860629)) (node (lf 105015642841239) (lf 8486367059599694495788) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288983) (lf 131957099724906) (lf 6510288983) (lf 6510288983)) (node (lf 3473693) (lf 7231844334202947633172) (lf 3473693) (lf 3473693))) (node (node (lf 4228112407) (lf 1117021359777448042) (lf 4228112407) (lf 4228112407)) (node (lf 105015844192414) (lf 9150548929844295155764) (lf 105015844192414) (lf 105015844192414)) (node (lf 123710025113761) (lf 7969669054559328321544) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293515) (lf 7674728322658879438870) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1122439) (lf 963856091224653852) (lf 7674701306558673305632) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 1035913683048103964) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8043708269824413548682) (lf 1116994970223149114) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411994831) (lf 8191327221019652587528) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805715081) (lf 981883684142137396) (lf 7453367402570055188518) (lf 10805715081)) (node (lf 16174653609) (lf 9150548923247225389096) (lf 16174653609) (lf 16174653609)) (node (lf 1080987069898653840) (lf 1117010363385938006) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3195139) (lf 8191102043237306908684) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 1008918473160097803) (lf 1044953873557159998) (lf 50031738724379)) (node (lf 8120705077) (lf 1053936877919043628) (lf 8120705077) (lf 8120705077)) (node (lf 52232909840411) (lf 127554355683364) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260711) (lf 7969876226739257507860) (lf 3260711) (lf 3260711))) (node (node (lf 53328528777233) (lf 756690506016423964) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161600707) (lf 128654940913716) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 6125039683181291503624) (lf 15772442819) (lf 15772442819)) (node (lf 3490135) (lf 8781587010278994346006) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548883) (lf 3539301) (lf 7674593216869081333786) (lf 548883)) (node (lf 8265006124671624773776) (lf 8264952078723155656732) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1630279) (lf 8486466144289054965814) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 7231871349203642138632) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 80999653353768227677749252) (lf 837761898996252712) (lf 7305658340891777351716) (lf 80999653353768227677749252)) (node (lf 11342766217) (lf 94569274638376) (lf 11342766217) (lf 11342766217)) (node (lf 936861435992506508) (lf 9150593972437638709312) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974899) (lf 8781316788803793485836) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 963870384875814966) (lf 1044957170481479718) (lf 1220629)) (node (lf 12550840499) (lf 136350717116456) (lf 12550840499) (lf 12550840499)) (node (lf 186922882859028) (lf 136354072559706) (lf 186922882859028) (lf 186922882859028)) (node (lf 3260685) (lf 7453376395475658784780) (lf 3260685) (lf 3260685))) (node (node (lf 33537319477275) (lf 1053962168901124186) (lf 7674755370644922777670) (lf 33537319477275)) (node (lf 104466155454634) (lf 7527109350565335220276) (lf 104466155454634) (lf 104466155454634)) (node (lf 1826911) (lf 6124949611188743929864) (lf 1826911) (lf 1826911)) (node (lf 3309881) (lf 1044923084546768918) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597603) (lf 3391859) (lf 1044942876024799258) (lf 1597603)) (node (lf 55528357404707) (lf 7084387479601361141788) (lf 55528357404707) (lf 55528357404707)) (node (lf 5436399685) (lf 8855491097756464660534) (lf 5436399685) (lf 5436399685)) (node (lf 136355549880550) (lf 7453340364479616499720) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 385041) (lf 1116985074618007563) (lf 7969876235535350530084) (lf 385041)) (node (lf 129205167038635) (lf 819747497869492264) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 8486511192379956658252) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 7453178237092054122508) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777044239291965446) (lf 12214951990) (lf 7969903260431649685546) (lf 10256777044239291965446)) (node (lf 99517816152213) (lf 100067101294636) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 1117019159478976612) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227927) (lf 7305586274501646270484) (lf 3227927) (lf 3227927))) (node (node (lf 10805813397) (lf 15033524320) (lf 8191327257303536304202) (lf 10805813397)) (node (lf 35738356244535) (lf 105565196386356) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008928926440472734) (lf 7674512142180183867400) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162439) (lf 8781397859094644441110) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 1044925284241145888) (lf 13221568645)) (node (lf 99517413499013) (lf 105563585773596) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979639883) (lf 963872581550260282) (lf 58829979639883) (lf 58829979639883)) (node (lf 129207784521898) (lf 8191246156226359771144) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 927828394321723526) (lf 1116987274916986924) (lf 7305676356389798494246) (lf 927828394321723526)) (node (lf 11611234445) (lf 7896125290236420390952) (lf 11611234445) (lf 11611234445)) (node (lf 7583965201) (lf 981902373222563926) (lf 7583965201) (lf 7583965201)) (node (lf 136905775456473) (lf 7231862344203410636812) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805747849) (lf 1008911878976176192) (lf 7969885257028256448574) (lf 10805747849)) (node (lf 855784546461073558) (lf 105564659515436) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769431) (lf 882780302010253320) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244321) (lf 7453223277486374420500) (lf 3244321) (lf 3244321))) (node (node (lf 10805829783) (lf 16107233392) (lf 10805829783) (lf 10805829783)) (node (lf 1441187619047702560) (lf 8486511179185817124916) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 123709622460577) (lf 5903651732698609958920) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490125) (lf 7453376400973216923670) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122313) (lf 1008892087766876188) (lf 7305793446681575456800) (lf 1122313)) (node (lf 100616656707747) (lf 10469802012) (lf 100616656707747) (lf 100616656707747)) (node (lf 8634058124478159274122) (lf 128655343566906) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957436235982) (lf 8781650052977196253192) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14027071633) (lf 98962757812235) (lf 1044942876830105638) (lf 14027071633)) (node (lf 12953395345) (lf 1008898682219397160) (lf 12953395345) (lf 12953395345)) (node (lf 680003) (lf 9150621006130030886998) (lf 680003) (lf 680003)) (node (lf 3260675) (lf 7674611223571009454092) (lf 3260675) (lf 3260675))) (node (node (lf 85232590831888008332066826) (lf 1035940073541779532) (lf 1071984267414585406) (lf 85232590831888008332066826)) (node (lf 11511308769138041061416) (lf 9150620983040286703660) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 12765696388194831515674) (lf 909820591472197674) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162411) (lf 7674737328758622568468) (lf 3162411) (lf 3162411))) (node (node (lf 10625756967207516225564) (lf 9150341751067296202780) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8338874188302428700867) (lf 7084387493895012302902) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848542276) (lf 7674566185375712411656) (lf 195719848542276) (lf 195719848542276)) (node (lf 3473755) (lf 6051252716781923729434) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 7010528444612839030810) (lf 1138821)) (node (lf 2886000675) (lf 8855247889082935050268) (lf 2886000675) (lf 2886000675)) (node (lf 56630151012419) (lf 117659958689846) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407143297191) (lf 7969741112153366380552) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017453136196747268) (lf 963862688562855976) (lf 8191102056431446442020) (lf 81000834017453136196747268)) (node (lf 15637749925) (lf 7896017203845363302440) (lf 15637749925) (lf 15637749925)) (node (lf 6376005711) (lf 1116998268758032448) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 6272568601973985820684) (lf 811091) (lf 811091))) (node (node (lf 10182836931262867980292) (lf 100064618643510) (lf 7674701312056231444522) (lf 10182836931262867980292)) (node (lf 12282388643) (lf 7527082324569524437036) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 1117015860944076896) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211535) (lf 7969903243938975268876) (lf 3211535) (lf 3211535))) (node (node (lf 33537319477269) (lf 14630469643) (lf 7969930297422576746566) (lf 33537319477269)) (node (lf 855786745484361882) (lf 8633913994989921583156) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690001951) (lf 7674476113383164837896) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162431) (lf 7674584207470803320854) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1409359877) (lf 3539315) (lf 8191264180520473935898) (lf 1409359877)) (node (lf 55528894341157) (lf 8633913981795782049820) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436399625) (lf 136351656640566) (lf 5436399625) (lf 5436399625)) (node (lf 1117024664621465768) (lf 1044939576281907208) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 647199) (lf 11275427880) (lf 7674737337554715590692) (lf 647199)) (node (lf 1053944578930204810) (lf 7084387486198430908456) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16040714439) (lf 1053954470105088076) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 6051252709085342334988) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429708439) (lf 1008908580172857402) (lf 1044953872214982698) (lf 14429708439)) (node (lf 12148048020) (lf 8633913990591875072044) (lf 12148048020) (lf 12148048020)) (node (lf 135804116066455) (lf 15704342628) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162395) (lf 7010456383720266088468) (lf 3162395) (lf 3162395))) (node (node (lf 1302559) (lf 136348502524004) (lf 1044957173300052048) (lf 1302559)) (node (lf 106115691405495) (lf 8486421107193269551156) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332689952801) (lf 6051207670890045292552) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408201) (lf 7305766419586253045782) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 7453232291282698944544) (lf 11074183301)) (node (lf 810740302977712260) (lf 963856088875843612) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 99740291233317385788735498) (lf 8634058113476532584506) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929839) (lf 7969903241739952013320) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5435957261) (lf 837768495797583924) (lf 7231979452087373643814) (lf 5435957261)) (node (lf 3154468903) (lf 8633995053186144632872) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353743) (lf 1008923970986836054) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712007896) (lf 8191093036038052151308) (lf 16712007896) (lf 16712007896))) (node (node (lf 87970997764232) (lf 1080969472745799744) (lf 7674755366246876266558) (lf 87970997764232)) (node (lf 1107989974220062870) (lf 9150548925446248644652) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 991321) (lf 855760903269236748) (lf 991321) (lf 991321)) (node (lf 3178789) (lf 7453232284685629177876) (lf 3178789) (lf 3178789))) (node (node (lf 12819095707) (lf 16644137080) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 123157382692916) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 7305604282303086018568) (lf 7181475939) (lf 7181475939)) (node (lf 3424597) (lf 1044943975268007958) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11342585993) (lf 1053928084040663068) (lf 7453376406470775062560) (lf 11342585993)) (node (lf 1035920284480454790) (lf 9150638988642703196188) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 42336231399437) (lf 7896125303430559924288) (lf 42336231399437) (lf 42336231399437)) (node (lf 24696987758) (lf 5903624713299868942348) (lf 24696987758) (lf 24696987758))) (node (node (lf 1812127763) (lf 1116991672963498036) (lf 8191246172719034187814) (lf 1812127763)) (node (lf 105564660367504) (lf 9150593959243499175976) (lf 105564660367504) (lf 105564660367504)) (node (lf 14430134467) (lf 128657222615126) (lf 14430134467) (lf 14430134467)) (node (lf 3416479) (lf 7231979437793722482700) (lf 3416479) (lf 3416479))) (node (node (lf 102814874558611) (lf 1117004867103031372) (lf 1044943978355015748) (lf 102814874558611)) (node (lf 1405189058732654632) (lf 131952938975276) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 14698569883) (lf 891820486613844036) (lf 14698569883) (lf 14698569883)) (node (lf 3309867) (lf 1044953870738587668) (lf 3309867) (lf 3309867))) (node (node (lf 10805829789) (lf 6862963500321660567580) (lf 10805829789) (lf 10805829789)) (node (lf 6778560579) (lf 8265006136212335362102) (lf 6778560579) (lf 6778560579)) (node (lf 1892455) (lf 6125057697579801018376) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 7453205266386399789082) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 7453223280784909303834) (lf 286725)) (node (lf 10805813393) (lf 8633850931400998748188) (lf 10805813393) (lf 10805813393)) (node (lf 6778560517) (lf 8486421108292781178934) (lf 6778560517) (lf 6778560517)) (node (lf 131407277777123) (lf 7674584199774221926408) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 614411) (lf 10470121500) (lf 1044946174962384928) (lf 614411)) (node (lf 2751782949) (lf 6641602578033813061672) (lf 2751782949) (lf 2751782949)) (node (lf 14027432139) (lf 8486466149786613104704) (lf 14027432139) (lf 14027432139)) (node (lf 16175194345) (lf 7231790286609372577804) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161191059) (lf 837769595309211702) (lf 1044946175365038118) (lf 14161191059)) (node (lf 1466419) (lf 8634112146776456478760) (lf 1466419) (lf 1466419)) (node (lf 5973368901) (lf 1080983764853358682) (lf 5973368901) (lf 5973368901)) (node (lf 3211529) (lf 8781505939988143390732) (lf 3211529) (lf 3211529))) (node (node (lf 8043492070650799079562) (lf 1035945571099918422) (lf 8191291225207982391364) (lf 8043492070650799079562)) (node (lf 32439015923739) (lf 8264961099116549947444) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843419) (lf 127557308473424) (lf 1843419) (lf 1843419)) (node (lf 3424565) (lf 7453178242589612261398) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335431) (lf 3342703) (lf 7231979445490303877146) (lf 1335431)) (node (lf 11476983971) (lf 7527091322972686172188) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 9150593966940080570422) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076843046387410583718) (lf 7453250292487068925960) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 6346382602072256233604) (lf 1035920282332479528) (lf 7453340379872779288612) (lf 6346382602072256233604)) (node (lf 32438747504683) (lf 9150395800859894513704) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 128655746220096) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 8191029985643268849676) (lf 2023635) (lf 2023635))) (node (node (lf 12147990677) (lf 1053942377691824182) (lf 7674728333653995716650) (lf 12147990677)) (node (lf 1482805) (lf 98967589650476) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 9150639026026098540640) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178773) (lf 8781587004781436207116) (lf 3178773) (lf 3178773))) (node (node (lf 88521223397525) (lf 1035951068926492768) (lf 8781623065464292442182) (lf 88521223397525)) (node (lf 4362575925) (lf 7896071253637961613364) (lf 4362575925) (lf 4362575925)) (node (lf 123710025162911) (lf 5534689829625983565832) (lf 123710025162911) (lf 123710025162911)) (node (lf 3350935) (lf 7231871356900223533078) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 1044953871141240858) (lf 4630618117)) (node (lf 88255274414894044227608580) (lf 7896071240443822080028) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5973352457) (lf 8633941019886220738618) (lf 5973352457) (lf 5973352457)) (node (lf 13355992209000575549482) (lf 7969876220142187741192) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1302673) (lf 963864887317676076) (lf 8191264186018032074788) (lf 1302673)) (node (lf 24741897609229) (lf 9150422822457658785832) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 126457528238156) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577781975) (lf 7305631306099873546252) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026205551422750854) (lf 1116994971498381370) (lf 7674728344649111994430) (lf 7896026205551422750854)) (node (lf 7986405415) (lf 7896071249239915102252) (lf 7986405415) (lf 7986405415)) (node (lf 9076798002144061472918) (lf 128658296356966) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326235) (lf 6051252713483388846100) (lf 3326235) (lf 3326235))) (node (node (lf 2080595991) (lf 1117019160754192486) (lf 2080595991) (lf 2080595991)) (node (lf 105565935583414) (lf 963869283015376948) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101321433) (lf 7305586267904576503816) (lf 15101321433) (lf 15101321433)) (node (lf 3195211) (lf 8781505945485701529622) (lf 3195211) (lf 3195211)))) (node (node (node (lf 188423) (lf 819740903416971292) (lf 7453250305681208459296) (lf 188423)) (node (lf 56628540153895) (lf 1008892085149630492) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416439491) (lf 123157785346106) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192090855) (lf 8191291192222633558024) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10805715085) (lf 918833289358835764) (lf 1044939578295173158) (lf 10805715085)) (node (lf 7449600047) (lf 8486466136592473571368) (lf 7449600047) (lf 7449600047)) (node (lf 1080978823360118928) (lf 123159664394326) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 25502367804) (lf 7453232280287582666764) (lf 25502367804) (lf 25502367804))) (node (node (lf 1269787) (lf 963882479503720524) (lf 1044949475510583358) (lf 1269787)) (node (lf 8120705079) (lf 8634085127377715462188) (lf 8120705079) (lf 8120705079)) (node (lf 16711950553) (lf 909811795379175450) (lf 16711950553) (lf 16711950553)) (node (lf 3162407) (lf 1044939577087213588) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140627843104918) (lf 7084306414808068325404) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161584323) (lf 8855473082258443518004) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 1044919785072312328) (lf 15772475619) (lf 15772475619)) (node (lf 3408215) (lf 7969930271034297679894) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286731) (lf 3424613) (lf 7231871359099246788634) (lf 286731)) (node (lf 123708011454621) (lf 7084360458003596869660) (lf 123708011454621) (lf 123708011454621)) (node (lf 13222035588) (lf 112162400469046) (lf 13222035588) (lf 13222035588)) (node (lf 131407277777063) (lf 8781388844198808289288) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1663115) (lf 819747500218302504) (lf 1071984265401319456) (lf 1663115)) (node (lf 1333088032240467976) (lf 8264916056523206393896) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 114912724033677) (lf 119859653066816) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007735) (lf 7969660049559096819724) (lf 1007735) (lf 1007735))) (node (node (lf 12013756563) (lf 864791193341919286) (lf 1044949473899970598) (lf 12013756563)) (node (lf 3691405347) (lf 128654135607336) (lf 3691405347) (lf 3691405347)) (node (lf 186922882973716) (lf 128657491050586) (lf 186922882973716) (lf 186922882973716)) (node (lf 3178765) (lf 7969876222341210996748) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 14362435670) (lf 8781623064364780814404) (lf 1286173)) (node (lf 105015911276715) (lf 9150404814656219037748) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843357) (lf 5682227753418909384712) (lf 1843357) (lf 1843357)) (node (lf 3211577) (lf 7231844335302459260950) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597579) (lf 3482023) (lf 1044939577489866778) (lf 1597579)) (node (lf 15235113123) (lf 8855256896282189807644) (lf 15235113123) (lf 15235113123)) (node (lf 1035945575395639430) (lf 1116992771199893558) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404841) (lf 8781415865796572561416) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7527046286980775231620) (lf 1080956278874701864) (lf 7305793448880598712356) (lf 7527046286980775231620)) (node (lf 90068884532267570048622602) (lf 7527091329569755938856) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448519) (lf 8265105227498765598796) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 6272586616372495335436) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 1116992772475125814) (lf 1044943976610185258) (lf 1237015)) (node (lf 3557072917) (lf 8264961094718503436332) (lf 3557072917) (lf 3557072917)) (node (lf 122610110881943) (lf 136354475212896) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293461) (lf 6124994653782087483412) (lf 3293461) (lf 3293461))) (node (node (lf 10537361557) (lf 1117015862219309152) (lf 8191291228506517274698) (lf 10537361557)) (node (lf 4094074909) (lf 8633941016587685855284) (lf 4094074909) (lf 4094074909)) (node (lf 8265145767599913156766) (lf 7231790284410349322248) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3506497) (lf 7969741119849947774998) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 6125057710773940551712) (lf 9463472261)) (node (lf 99517413531813) (lf 8633941003393546321948) (lf 99517413531813) (lf 99517413531813)) (node (lf 1477229061658411016) (lf 8633995063081749282874) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 130857656139978) (lf 7453376393276635529224) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1302663) (lf 1053936880133685292) (lf 1044949473765752868) (lf 1302663)) (node (lf 11068316684945203691532) (lf 864783494143279144) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 62128917192781) (lf 131955086458956) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 1044923083875680268) (lf 2039929) (lf 2039929))) (node (node (lf 10805764233) (lf 963875882433953856) (lf 8781532989073698357310) (lf 10805764233)) (node (lf 100617327796375) (lf 8633941012189639344172) (lf 100617327796375) (lf 100617327796375)) (node (lf 729175) (lf 136355146301546) (lf 729175) (lf 729175)) (node (lf 3522845) (lf 7305631310497920057364) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 15704612970) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 117659824472116) (lf 1581121) (lf 1581121)) (node (lf 15101272273) (lf 8191029983444245594120) (lf 15101272273) (lf 15101272273)) (node (lf 3342667) (lf 7969876227838769135638) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1237127) (lf 963856087935844363) (lf 7969849211738563002400) (lf 1237127)) (node (lf 88859811120682653817520134) (lf 1053928081826021404) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634004080183119200394) (lf 12483067962) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957436268774) (lf 1044953869933281288) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1187977) (lf 1008905281637974068) (lf 7674728331454972461094) (lf 1187977)) (node (lf 12953428113) (lf 117659019165736) (lf 12953428113) (lf 12953428113)) (node (lf 1728595) (lf 14362116182) (lf 1728595) (lf 1728595)) (node (lf 3219847) (lf 1044926382410612748) (lf 3219847) (lf 3219847))) (node (node (lf 32437673615379) (lf 1008918476045942860) (lf 8781623061066245931070) (lf 32437673615379)) (node (lf 8120606761) (lf 1116987273641754668) (lf 8120606761) (lf 8120606761)) (node (lf 50033349713947) (lf 855775196920397862) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309863) (lf 8191237155624174780436) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293661) (lf 8486258964412544385052) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 9150666023434607001652) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 7231844327605877866504) (lf 15772442787) (lf 15772442787)) (node (lf 3359067) (lf 1044953870872805398) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548899) (lf 3359079) (lf 7969741122048971030554) (lf 548899)) (node (lf 1335331) (lf 810733701544968220) (lf 1335331) (lf 1335331)) (node (lf 6912794691) (lf 8634040096878999814198) (lf 6912794691) (lf 6912794691)) (node (lf 131407143526599) (lf 7305658325498614562824) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000833945388945089052676) (lf 864783491727163403) (lf 7453232293481722200100) (lf 81000833945388945089052676)) (node (lf 15637749927) (lf 6715425583125804515368) (lf 15637749927) (lf 15637749927)) (node (lf 1695823) (lf 123158187999296) (lf 1695823) (lf 1695823)) (node (lf 1007715) (lf 5682272791614206427148) (lf 1007715) (lf 1007715))) (node (node (lf 1946329107) (lf 981884783653765174) (lf 1071984265803972646) (lf 1946329107)) (node (lf 12148170915) (lf 6715425585324827770924) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 1035951066443448416) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 7674737324360576057356) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 1117012563415990362) (lf 8191264204709729747014) (lf 15944730714125)) (node (lf 104466155454618) (lf 7896044232040197341236) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690034775) (lf 7231754255613330292744) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359035) (lf 7231862349700968775702) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 7453376403172240179226) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 7527109337371195686940) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973270597) (lf 128655075131446) (lf 5973270597) (lf 5973270597)) (node (lf 1117024664621465768) (lf 7674701293364533772296) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 647185) (lf 1116985075893731368) (lf 8191237164420267802660) (lf 647185)) (node (lf 129205167022243) (lf 8633895973994342301736) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972619) (lf 9150593979034708475980) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 7674539165976971395084) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279781031942) (lf 864793392365174842) (lf 8191264189316566958122) (lf 84023517546408279781031942)) (node (lf 12148162724) (lf 7084387488397454164012) (lf 12148162724) (lf 12148162724)) (node (lf 122609976631495) (lf 15435874404) (lf 122609976631495) (lf 122609976631495)) (node (lf 3277079) (lf 7453160227091591118868) (lf 3277079) (lf 3277079))) (node (node (lf 10805813389) (lf 126452897726564) (lf 1044953874362466378) (lf 10805813389)) (node (lf 34638576148511) (lf 7896125296833490157620) (lf 34638576148511) (lf 34638576148511)) (node (lf 1004422578034032798) (lf 1044916486537379848) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211591) (lf 7453250300183650320406) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 7010510433512864399392) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 8633995046589074866204) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99739700883462732043010058) (lf 9150548933142830039098) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071985919098699946) (lf 1044943974328483848) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187857) (lf 11543863340) (lf 7453250308979743342630) (lf 1187857)) (node (lf 95119232770189) (lf 8043699242826365239336) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298487312) (lf 8855419057754612645974) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712122600) (lf 7305649320498383061004) (lf 16712122600) (lf 16712122600))) (node (node (lf 14563942549) (lf 105562176782400) (lf 8191246185913173721150) (lf 14563942549)) (node (lf 1107989974220161190) (lf 9150503889449974857772) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901719) (lf 909801899774525448) (lf 8120901719) (lf 8120901719)) (node (lf 3277089) (lf 1044925283435839508) (lf 3277089) (lf 3277089))) (node (node (lf 12819112095) (lf 16107266160) (lf 12819112095) (lf 12819112095)) (node (lf 12953575585) (lf 8634085131775761973300) (lf 12953575585) (lf 12953575585)) (node (lf 1013431976446263456) (lf 6051225685288554807304) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3342673) (lf 7674737329858134196246) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2751602697) (lf 85770967482396) (lf 7453367399271520305184) (lf 2751602697)) (node (lf 127005875314855) (lf 8634112140179386712092) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 9150666026733141884986) (lf 1679437) (lf 1679437)) (node (lf 131407344877774) (lf 1071984263790706696) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1712273) (lf 1035926879402246196) (lf 7453376409769309945894) (lf 1712273)) (node (lf 16174817449) (lf 8486511172588747358248) (lf 16174817449) (lf 16174817449)) (node (lf 6107619411) (lf 126458199326806) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 7969759128750899150860) (lf 3293443) (lf 3293443))) (node (node (lf 85232590957989897477251082) (lf 1053954472319729740) (lf 7674737355146901635140) (lf 85232590957989897477251082)) (node (lf 1405189058732671028) (lf 126455380754476) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 14967070923) (lf 909831586588475454) (lf 14967070923) (lf 14967070923)) (node (lf 3195179) (lf 7969885233938512265236) (lf 3195179) (lf 3195179))) (node (node (lf 87046201075363972919820304) (lf 92369446043676) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1613893) (lf 837769592960401462) (lf 1613893) (lf 1613893)) (node (lf 195719848542244) (lf 7969714090555602108424) (lf 195719848542244) (lf 195719848542244)) (node (lf 3490139) (lf 6125039693076896153626) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 7453250302382673575962) (lf 1204357)) (node (lf 11208532131) (lf 9150395794262824747036) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 981884781036519478) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 8191102041038283653128) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 86321394720901) (lf 981877086803935272) (lf 1044926384021225508) (lf 86321394720901)) (node (lf 128104447385737) (lf 8264952085320225423400) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449747535) (lf 12885721152) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 7231799293808627335180) (lf 811059) (lf 811059))) (node (node (lf 10537312403) (lf 100062269456395) (lf 7969849217236121141290) (lf 10537312403)) (node (lf 12282388627) (lf 7896017206044386557996) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 15033204832) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 8191264172823892541452) (lf 3244303) (lf 3244303))) (node (node (lf 33537050976269) (lf 14630871130) (lf 8191291226307494019142) (lf 33537050976269)) (node (lf 4362575931) (lf 8855274923874838855732) (lf 4362575931) (lf 4362575931)) (node (lf 105784551419033653416149022) (lf 7969624018563054534664) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211583) (lf 8191093041535610290198) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 1044946174559731738) (lf 2483101701)) (node (lf 55528357404677) (lf 8855274910680699322396) (lf 55528357404677) (lf 55528357404677)) (node (lf 5973270537) (lf 7527136375461634375738) (lf 5973270537) (lf 5973270537)) (node (lf 136355549880488) (lf 8781505937789120135176) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 647215) (lf 810742500255236140) (lf 7969885242734605287460) (lf 647215)) (node (lf 8633913990596238000266) (lf 8264979106917989695528) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040845519) (lf 1080976068271964236) (lf 16040845519) (lf 16040845519)) (node (lf 7986667575) (lf 6125039685380314759180) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 1008908580441292858) (lf 1044957170749915178) (lf 14429905047)) (node (lf 1499191) (lf 8855274919476792344620) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 16107044964) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195163) (lf 7231817312605183361044) (lf 3195163) (lf 3195163))) (node (node (lf 2214846491) (lf 136348770959460) (lf 8781650092559614853200) (lf 2214846491)) (node (lf 106115691405471) (lf 8855355988668131672116) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332287299617) (lf 6124994647185017716744) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424585) (lf 7453340372176197894166) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 7674593220167616217120) (lf 13221666949)) (node (lf 810742502000967812) (lf 8855401011470265925660) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 113813212455107) (lf 119859250413626) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503521126143666995278) (lf 8191264170624869285896) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 2214731785) (lf 837768496066019380) (lf 7305766428382346068006) (lf 2214731785)) (node (lf 4228243499) (lf 8855355982071061905448) (lf 4228243499) (lf 4228243499)) (node (lf 132505178579089) (lf 8486511197877514797142) (lf 132505178579089) (lf 132505178579089)) (node (lf 1007723) (lf 1044925282898968588) (lf 1007723) (lf 1007723))) (node (node (lf 118757994446996) (lf 1116998270033264704) (lf 7969903271426765963326) (lf 118757994446996)) (node (lf 4362526773) (lf 117659287601196) (lf 4362526773) (lf 4362526773)) (node (lf 8120967257) (lf 882782501033508876) (lf 8120967257) (lf 8120967257)) (node (lf 3195173) (lf 1044926382947483668) (lf 3195173) (lf 3195173))) (node (node (lf 14966579355) (lf 6346436651858344083484) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 1035926877187637300) (lf 5033746499) (lf 5033746499)) (node (lf 6778806339) (lf 7453178234893030866952) (lf 6778806339) (lf 6778806339)) (node (lf 3473749) (lf 7674755344256643710998) (lf 3473749) (lf 3473749)))) (node (node (node (lf 756683911430455428) (lf 1080949681536499740) (lf 7674737335355692335136) (lf 756683911430455428)) (node (lf 8486322021408760414342) (lf 128653330300956) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388872717) (lf 8486421113790339317824) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317723713616) (lf 6051198665889813790732) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5570256915) (lf 12080021511) (lf 1044943976341749798) (lf 5570256915)) (node (lf 131954281644200) (lf 123156577386536) (lf 131954281644200) (lf 131954281644200)) (node (lf 14430134419) (lf 131955757547606) (lf 14430134419) (lf 14430134419)) (node (lf 3482023) (lf 7453340366678639755276) (lf 3482023) (lf 3482023))) (node (node (lf 120409073885339) (lf 1008923973335646294) (lf 8781541999571487998020) (lf 120409073885339)) (node (lf 1531963) (lf 136350985551916) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 936856482887630916) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326251) (lf 5903651740395191353366) (lf 3326251) (lf 3326251))) (node (node (lf 106113677910173) (lf 7084324429206577840156) (lf 106113677910173) (lf 106113677910173)) (node (lf 630853) (lf 864791190724673590) (lf 630853) (lf 630853)) (node (lf 61029808136231) (lf 6272631650169745866760) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342687) (lf 7674566195271317061658) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 1044925283838492698) (lf 548869)) (node (lf 12953329821) (lf 9150359765465805717532) (lf 12953329821) (lf 12953329821)) (node (lf 13691822274) (lf 8633995060882726027318) (lf 13691822274) (lf 13691822274)) (node (lf 128108608643271) (lf 7969732104954111623176) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1155211) (lf 774711504212951080) (lf 8781559994178788212768) (lf 1155211)) (node (lf 22542605918217) (lf 6715389554328785485864) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980293) (lf 8855401031261475225664) (lf 13758980293) (lf 13758980293)) (node (lf 16175194321) (lf 7305577262904345001996) (lf 16175194321) (lf 16175194321))) (node (node (lf 10403111059) (lf 837769595577647158) (lf 8781559997477323096102) (lf 10403111059)) (node (lf 3691421747) (lf 8855473075661373751336) (lf 3691421747) (lf 3691421747)) (node (lf 5570600981) (lf 1117012562409193562) (lf 5570600981) (lf 5570600981)) (node (lf 3227913) (lf 7305793435686459179020) (lf 3227913) (lf 3227913))) (node (node (lf 8043618172539944263818) (lf 1053959969877868630) (lf 1044949475913236548) (lf 8043618172539944263818)) (node (lf 94905178124558541550665770) (lf 819754094939258932) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794253) (lf 127557845344344) (lf 1794253) (lf 1794253)) (node (lf 3506485) (lf 8191048005539336503318) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597575) (lf 3408241) (lf 7453340374375221149722) (lf 1597575)) (node (lf 12013854883) (lf 7896026204447548293148) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 123157516910646) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 7674611221371986198536) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7526974222789667537028) (lf 1035920282600914984) (lf 7674701308757696561188) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 98967321215016) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 9150666030031676768320) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 1044917586317459468) (lf 2023603) (lf 2023603))) (node (node (lf 12147925125) (lf 1080963975187660854) (lf 1044942877098541098) (lf 12147925125)) (node (lf 3557187605) (lf 6863008545114027376684) (lf 3557187605) (lf 3557187605)) (node (lf 119311441748119) (lf 128657893703776) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195157) (lf 1044953870201716748) (lf 3195157) (lf 3195157))) (node (node (lf 88521223397517) (lf 1053965467436007520) (lf 1044957172628963398) (lf 88521223397517)) (node (lf 4362575917) (lf 8265006135112823734324) (lf 4362575917) (lf 4362575917)) (node (lf 122610245099727) (lf 5682263782215928414216) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375425) (lf 7305658333195195957270) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3473785) (lf 8781623041275036631066) (lf 2483200005)) (node (lf 95119098552483) (lf 8265006121918684200988) (lf 95119098552483) (lf 95119098552483)) (node (lf 1477229061658427460) (lf 8855301948771138011194) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 13355992207350703931434) (lf 8191237149027105013768) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 1695889) (lf 981879286095626284) (lf 1044946175230820388) (lf 1695889)) (node (lf 33538124898317) (lf 102265856147496) (lf 33538124898317) (lf 33538124898317)) (node (lf 6510223439) (lf 9150639015030982262860) (lf 6510223439) (lf 6510223439)) (node (lf 16577781943) (lf 7453205258689818394636) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805764245) (lf 12483354682) (lf 7969876249829001691198) (lf 10805764245)) (node (lf 34638307581975) (lf 8265006130714777223212) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 131956831289446) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3391773) (lf 6125039689778361270292) (lf 3391773) (lf 3391773))) (node (node (lf 4228112411) (lf 15436144742) (lf 4228112411) (lf 4228112411)) (node (lf 105565935583390) (lf 8486466143189543338036) (lf 105565935583390) (lf 105565935583390)) (node (lf 123710025179345) (lf 7453160220494521352200) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244363) (lf 7305793441184017317910) (lf 3244363) (lf 3244363)))) (node (node (node (lf 319495) (lf 837755301926486044) (lf 7231979448788838760480) (lf 319495)) (node (lf 56628540203047) (lf 9150593952646429409308) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206509461699) (lf 1053944574500438074) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090831) (lf 1044949471886704648) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1187981) (lf 963869285364187188) (lf 8781505954281794551846) (lf 1187981)) (node (lf 12953428137) (lf 8634040089182418419752) (lf 12953428137) (lf 12953428137)) (node (lf 8855446076609906966672) (lf 1053959967663226966) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3162371) (lf 7674593209172499939340) (lf 3162371) (lf 3162371))) (node (node (lf 32437673631771) (lf 963882476215304203) (lf 8781587032269226901566) (lf 32437673631771)) (node (lf 8120623145) (lf 9150593961442522431532) (lf 8120623145) (lf 8120623145)) (node (lf 136354476007638) (lf 882793496149786656) (lf 136354476007638) (lf 136354476007638)) (node (lf 3211559) (lf 7305793440084505690132) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 7527028272577902870556) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 9150620987438333214772) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 8781343808202534502408) (lf 15504007363) (lf 15504007363)) (node (lf 3424599) (lf 8191291199919214952470) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548875) (lf 3457381) (lf 7305658335394219212826) (lf 548875)) (node (lf 12953329809) (lf 7527082315773431414812) (lf 12953329809) (lf 12953329809)) (node (lf 112163408068740) (lf 8265105215404137693238) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805324288199) (lf 6272640657369000624136) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1155085) (lf 819747494782369803) (lf 6272640672762163413028) (lf 1155085)) (node (lf 11342766245) (lf 8633850937998068514856) (lf 11342766245) (lf 11342766245)) (node (lf 14027432077) (lf 8486511185782886891584) (lf 14027432077) (lf 14027432077)) (node (lf 974947) (lf 8191020978444014092300) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 918834388602028086) (lf 1044953871946547238) (lf 14161240211)) (node (lf 3691405331) (lf 9150666016837537234984) (lf 3691405331) (lf 3691405331)) (node (lf 1531272257321074708) (lf 9150666044325327929434) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3195149) (lf 1044942875085275148) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 1008926172627337306) (lf 1044957172494745668) (lf 18143888236565)) (node (lf 105015911276699) (lf 100067638165556) (lf 105015911276699) (lf 105015911276699)) (node (lf 1679517) (lf 5903588682303826657288) (lf 1679517) (lf 1679517)) (node (lf 3227961) (lf 7305631311597431685142) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1335443) (lf 3506545) (lf 7453367395972985421850) (lf 1335443)) (node (lf 8338730055520019054755) (lf 9150404801462079504412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035945575865442438) (lf 12214632502) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136904835915945) (lf 7231979435594699227144) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 139275) (lf 1116985074618007559) (lf 7453367401470543560740) (lf 139275)) (node (lf 90068884532266470469812234) (lf 7896026211044618059816) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14966989007) (lf 963882477154910284) (lf 14966989007) (lf 14966989007)) (node (lf 135255098540210) (lf 7010456379322219577356) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10256632915856606773254) (lf 12214919222) (lf 8781541985277836836906) (lf 10256632915856606773254)) (node (lf 33538661720085) (lf 819749696892747820) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415303) (lf 1053968763756265572) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162391) (lf 7010438369321756573716) (lf 3162391) (lf 3162391))) (node (node (lf 10537361549) (lf 15033491552) (lf 1044949476315889738) (lf 10537361549)) (node (lf 4094009373) (lf 8855301945472603127860) (lf 4094009373) (lf 4094009373)) (node (lf 1008928926708973726) (lf 7305577260705321746440) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3547567) (lf 8191102048734865047574) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 7453223284083444187168) (lf 10000343173)) (node (lf 95119098552453) (lf 8855301932278463594524) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663051) (lf 8855355991966666555450) (lf 1663051) (lf 1663051)) (node (lf 130857656139946) (lf 7674737322161552801800) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695879) (lf 1080958477629521964) (lf 8781587017975575740452) (lf 1695879)) (node (lf 1351112876580175884) (lf 9150449844055423057960) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 7584096337) (lf 136353133035596) (lf 7584096337) (lf 7584096337)) (node (lf 8121147481) (lf 6125057699778824273932) (lf 8121147481) (lf 8121147481))) (node (node (lf 14563942551) (lf 981890281211904064) (lf 7453376422963449479230) (lf 14563942551)) (node (lf 105015642742935) (lf 8855301941074556616748) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901719) (lf 136355548954736) (lf 8120901719) (lf 8120901719)) (node (lf 3178785) (lf 7453205263087864905748) (lf 3178785) (lf 3178785))) (node (node (lf 6375858207) (lf 1117024658043895920) (lf 6375858207) (lf 6375858207)) (node (lf 4362592289) (lf 119858847760436) (lf 4362592289) (lf 4362592289)) (node (lf 15101272225) (lf 1044917586049024008) (lf 15101272225) (lf 15101272225)) (node (lf 3440973) (lf 8191237156723686408214) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1368199) (lf 981870490002604060) (lf 8191210140623480274976) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 1080949679992897564) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634058124478226456714) (lf 126456320278586) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1080995317913796814) (lf 8781623031379431981064) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14026940553) (lf 1008905281906409524) (lf 7969876236634862157862) (lf 14026940553)) (node (lf 16174817453) (lf 8634058103580927934504) (lf 16174817453) (lf 16174817453)) (node (lf 712787) (lf 8634112172065223917654) (lf 712787) (lf 712787)) (node (lf 3227907) (lf 7231889365801174908940) (lf 3227907) (lf 3227907))) (node (node (lf 50031738740763) (lf 112159246549068) (lf 1044957172092092478) (lf 50031738740763)) (node (lf 8120705065) (lf 11543543852) (lf 8120705065) (lf 8120705065)) (node (lf 12765696389844703002698) (lf 909818392448942118) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326247) (lf 1044942875622146068) (lf 3326247) (lf 3326247))) (node (node (lf 10625612834976808796176) (lf 8633832917002489233436) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 131953475846196) (lf 14161633475) (lf 14161633475)) (node (lf 1053968771877191842) (lf 7305631303900850290696) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3391835) (lf 8781623039076013375510) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 8191102050933888303130) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 8486313007608072929308) (lf 2617548835) (lf 2617548835)) (node (lf 6912860231) (lf 8855401025763917086774) (lf 6912860231) (lf 6912860231)) (node (lf 127008828350631) (lf 7453232278088559411208) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017446539126980612) (lf 918826692020633640) (lf 7674593222366639472676) (lf 81000834017446539126980612)) (node (lf 128104447402121) (lf 7084360464600666636328) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465227) (lf 1035933474257403968) (lf 5436465227) (lf 5436465227)) (node (lf 1007699) (lf 5903633720499123699724) (lf 1007699) (lf 1007699))) (node (node (lf 3556941843) (lf 1008906381149601846) (lf 7231979454286396899370) (lf 3556941843)) (node (lf 12148170899) (lf 6862999537914772619308) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 1053965465221365856) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326221) (lf 1044943974596919308) (lf 3326221) (lf 3326221))) (node (node (lf 33537051025429) (lf 1117012563684425818) (lf 1044946177512521798) (lf 33537051025429)) (node (lf 104466155389082) (lf 8264979113515059462196) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690034767) (lf 7305541231908302716936) (lf 53332690034767) (lf 53332690034767)) (node (lf 3506491) (lf 7305649325995941199894) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3473779) (lf 7674755346455666966554) (lf 1089541)) (node (lf 55528357437477) (lf 8264979100320919928860) (lf 55528357437477) (lf 55528357437477)) (node (lf 4765294601) (lf 9150666024534118629430) (lf 4765294601) (lf 4765294601)) (node (lf 131957033582760) (lf 7969849198544423469064) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 385035) (lf 11275395112) (lf 8781532974780047196196) (lf 385035)) (node (lf 837764100167843978) (lf 9150404808059149271080) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714443) (lf 123158993305676) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 7969687071156861091852) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 963872584167505978) (lf 1044946175633473578) (lf 12282159251)) (node (lf 12148162708) (lf 837764095402262572) (lf 12148162708) (lf 12148162708)) (node (lf 118211661586583) (lf 1080992560946430052) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293463) (lf 6051225691885624573972) (lf 3293463) (lf 3293463))) (node (node (lf 10537312397) (lf 131950455947364) (lf 1044957172897398858) (lf 10537312397)) (node (lf 96111964126363120197550110) (lf 8265060178308352278580) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 5682272789415183171592) (lf 1843297) (lf 1843297)) (node (lf 3260743) (lf 8191120063133374562326) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 3473789) (lf 7231871362397781671968) (lf 11074117765)) (node (lf 810742502202319010) (lf 9150503880653881835548) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 99740291179273090748661770) (lf 117660227125306) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 8781541966586139164680) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 819754091852234763) (lf 1044928583178731558) (lf 1140957193)) (node (lf 11611185293) (lf 8265060171711282511912) (lf 11611185293) (lf 11611185293)) (node (lf 123709085573325) (lf 9150566962934502342742) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712122584) (lf 7453223273088327909388) (lf 16712122584) (lf 16712122584))) (node (node (lf 14563844233) (lf 1035933476472012864) (lf 1044943977952362558) (lf 14563844233)) (node (lf 1107989974220161174) (lf 112161729380396) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 794713) (lf 972852294557827080) (lf 794713) (lf 794713)) (node (lf 3293473) (lf 7010510426915794632724) (lf 3293473) (lf 3293473))) (node (node (lf 14966595743) (lf 16644104312) (lf 14966595743) (lf 14966595743)) (node (lf 12953567392) (lf 8855446060660679245876) (lf 12953567392) (lf 12953567392)) (node (lf 1859683) (lf 6125012661583527231496) (lf 1859683) (lf 1859683)) (node (lf 3375445) (lf 7969885235038023893014) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740061023700435124228) (lf 85768618082315) (lf 7674728328156437577760) (lf 9740061023700435124228)) (node (lf 127005875298467) (lf 9150620974244193681436) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 131953878499386) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 5534689831825006821388) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 1053941278180196404) (lf 7674737338654227218470) (lf 1543675923)) (node (lf 16174620817) (lf 8634085125178692206632) (lf 16174620817) (lf 16174620817)) (node (lf 6107586627) (lf 8855491115348650704982) (lf 6107586627) (lf 6107586627)) (node (lf 3318163) (lf 8191120057635816423436) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957988797898440714) (lf 1080976069815566412) (lf 7969885260326791331908) (lf 85232590957988797898440714)) (node (lf 1405189058061565992) (lf 9150638997438796218412) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 14967070875) (lf 972881981371777086) (lf 14967070875) (lf 14967070875)) (node (lf 3244331) (lf 7674755343157132083220) (lf 3244331) (lf 3244331))) (node (node (lf 10625756967207516225552) (lf 6641602571436743295004) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6778560579) (lf 8633913996089433210934) (lf 6778560579) (lf 6778560579)) (node (lf 1603336999258325028) (lf 1044923083607244808) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539291) (lf 7010483408616565243930) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 7969759136447480545306) (lf 1335429)) (node (lf 11476967587) (lf 98966515908636) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 119858981978166) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394310) (lf 1044926382142177288) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 95118293082253) (lf 1008898684568207400) (lf 8781397866791225835556) (lf 95118293082253)) (node (lf 15637749897) (lf 810740298614734888) (lf 15637749897) (lf 15637749897)) (node (lf 5302214727) (lf 9150620994035402981440) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 7305586270103599759372) (lf 679987) (lf 679987))) (node (node (lf 12147925139) (lf 100064887078966) (lf 1044939578563608618) (lf 12147925139)) (node (lf 12550824099) (lf 8264952087519248678956) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 8634112177562782056544) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260687) (lf 1044946173620207628) (lf 3260687) (lf 3260687))) (node (node (lf 10478020867438799962132) (lf 123154362826848) (lf 1044949476047454278) (lf 10478020867438799962132)) (node (lf 4094124085) (lf 9150422829054728552500) (lf 4094124085) (lf 4094124085)) (node (lf 12913153249393488019486) (lf 8190984947447971807240) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244351) (lf 1044925283570057238) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 8781559990880253329434) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 9150422815860589019164) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352517) (lf 8265006138411358617658) (lf 5973352517) (lf 5973352517)) (node (lf 1925227) (lf 7305793433487435923464) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723245044590002182) (lf 819749699509993516) (lf 1044943976207532068) (lf 81605370723245044590002182)) (node (lf 1053944578863022218) (lf 837761896379007016) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092566125297862) (lf 13691027532) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130791) (lf 6272613637970259607564) (lf 16712130791) (lf 16712130791))) (node (node (lf 100615985488019) (lf 102263910334522) (lf 1071984266072408106) (lf 100615985488019)) (node (lf 4228309031) (lf 9150422824656682041388) (lf 4228309031) (lf 4228309031)) (node (lf 8191327264458147414166) (lf 16643981412) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244315) (lf 7453178241490100633620) (lf 3244315) (lf 3244315))) (node (node (lf 2214846487) (lf 1106020) (lf 1071984268622544976) (lf 2214846487)) (node (lf 106115691372703) (lf 9150503893848021368884) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315920) (lf 6272568599774962565128) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457353) (lf 7969849206241004863510) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221798021) (lf 756690508633669660) (lf 7969741125347505913888) (lf 13221798021)) (node (lf 810742502202318980) (lf 9150548916650155622428) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 129206509478091) (lf 8634085135074296856634) (lf 129206509478091) (lf 129206509478091)) (node (lf 110620845065368920025317422) (lf 1044946173351772168) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435957257) (lf 864790093561856052) (lf 7453340380972290916390) (lf 5435957257)) (node (lf 7449468971) (lf 9150503887250951602216) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353681) (lf 8634085150467459645526) (lf 132506252353681) (lf 132506252353681)) (node (lf 1007707) (lf 7010510422517748121612) (lf 1007707) (lf 1007707))) (node (node (lf 118757323341960) (lf 12886007872) (lf 1044946176975650878) (lf 118757323341960)) (node (lf 3691421737) (lf 119858310889516) (lf 3691421737) (lf 3691421737)) (node (lf 136904298930391) (lf 972854493581082636) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227941) (lf 7453250299084138692628) (lf 3227941) (lf 3227941))) (node (node (lf 12819095703) (lf 6641584557038233780252) (lf 12819095703) (lf 12819095703)) (node (lf 97322144410151951708749891) (lf 1080962874132430900) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6778806307) (lf 7674539163777948139528) (lf 6778806307) (lf 6778806307)) (node (lf 3490133) (lf 8191264178321450680342) (lf 3490133) (lf 3490133)))) (node (node (node (lf 106507) (lf 1116978478555529244) (lf 1044943975939096608) (lf 106507)) (node (lf 1035927981128999046) (lf 9150666010240467468316) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1495239061920104516) (lf 9150503900445091135552) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 202317723713616) (lf 6124985642184786214924) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10134659219) (lf 12080701492) (lf 7674755353052736733222) (lf 10134659219)) (node (lf 131952939434128) (lf 1080956277062664232) (lf 131952939434128) (lf 131952939434128)) (node (lf 14698569923) (lf 136353804124246) (lf 14698569923) (lf 14698569923)) (node (lf 3514795) (lf 7674701295563557027852) (lf 3514795) (lf 3514795))) (node (node (lf 120409073901723) (lf 1008923970718318603) (lf 7969903274725300846660) (lf 120409073901723)) (node (lf 34638710399003) (lf 7084369478396991160372) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245001371) (lf 972885279906660420) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375405) (lf 6125012669280108625942) (lf 3375405) (lf 3375405))) (node (node (lf 12953329823) (lf 7527046286976412385308) (lf 12953329823) (lf 12953329823)) (node (lf 6778626117) (lf 9150449851752004452406) (lf 6778626117) (lf 6778626117)) (node (lf 13208400242012121219142) (lf 7231862342004387381256) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375457) (lf 7969714100451206758426) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548871) (lf 3375461) (lf 6272640667264605274138) (lf 548871)) (node (lf 15100813469) (lf 94568469331996) (lf 15100813469) (lf 15100813469)) (node (lf 112163408068740) (lf 8855355989767643299894) (lf 112163408068740) (lf 112163408068740)) (node (lf 128108608643239) (lf 8191093033839028895752) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1269899) (lf 810740300963545128) (lf 1044949473497317408) (lf 1269899)) (node (lf 2751782921) (lf 6862963506918730334248) (lf 2751782921) (lf 2751782921)) (node (lf 13758980237) (lf 9150548936441364922432) (lf 13758980237) (lf 13758980237)) (node (lf 16175145169) (lf 7453151215494289850380) (lf 16175145169) (lf 16175145169))) (node (node (lf 12013723795) (lf 864791193073483830) (lf 7969930279830390702118) (lf 12013723795)) (node (lf 3959857203) (lf 126455112319016) (lf 3959857203) (lf 3959857203)) (node (lf 5973254165) (lf 14630551642) (lf 5973254165) (lf 5973254165)) (node (lf 3260681) (lf 7453367388276404027404) (lf 3260681) (lf 3260681))) (node (node (lf 8043618171440365453450) (lf 1080981567373705302) (lf 8191327254005001420868) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 8486322028001467220020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794205) (lf 5460866824533992112136) (lf 1794205) (lf 1794205)) (node (lf 3522869) (lf 6125039690877872898070) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204363) (lf 3441009) (lf 7969849208440028119066) (lf 1204363)) (node (lf 15235080355) (lf 8264961085922410414108) (lf 15235080355) (lf 15235080355)) (node (lf 963883583311200390) (lf 1035927976699265078) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870067985174806694) (lf 7969759126551875895304) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 1053934681110429736) (lf 7969849213937586257956) (lf 7527046280383705464964)) (node (lf 90067113590792198824411146) (lf 6863008542915004121128) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 131954281152576) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 6051225687487578062860) (lf 1859795) (lf 1859795))) (node (node (lf 99516339626117) (lf 1080963975456096310) (lf 7453376411968333201450) (lf 99516339626117)) (node (lf 4094074917) (lf 7084369473998944649260) (lf 4094074917) (lf 4094074917)) (node (lf 122610110881991) (lf 9150666047623862812768) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227925) (lf 8781650055176219508748) (lf 3227925) (lf 3227925))) (node (node (lf 10805813403) (lf 1080987064931844192) (lf 8781650087062056714310) (lf 10805813403)) (node (lf 4362575901) (lf 864790091213045812) (lf 4362575901) (lf 4362575901)) (node (lf 122610245099679) (lf 5903624711100845686792) (lf 122610245099679) (lf 122610245099679)) (node (lf 3408193) (lf 7453232285785140805654) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3506553) (lf 8781650062872800903194) (lf 4630683653)) (node (lf 99517145063587) (lf 864776897073512476) (lf 99517145063587) (lf 99517145063587)) (node (lf 1477229060987322376) (lf 9150449853951027707962) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 131407411765419) (lf 1044942874816839688) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302667) (lf 1008900883859898412) (lf 8781559996377811468324) (lf 1302667)) (node (lf 1351112876580225060) (lf 7896071247040891846696) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 6510223437) (lf 128656551526476) (lf 6510223437) (lf 6510223437)) (node (lf 16577650871) (lf 7674566187574735667212) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659209) (lf 12483387450) (lf 8191237178713918963774) (lf 10134659209)) (node (lf 105015642841255) (lf 864785693166534700) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 136354877866086) (lf 1777753) (lf 1777753)) (node (lf 3440925) (lf 7010483405318030360596) (lf 3440925) (lf 3440925))) (node (node (lf 6375596059) (lf 15436177510) (lf 6375596059) (lf 6375596059)) (node (lf 105565935550622) (lf 8855401024664405458996) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025179297) (lf 7674521149379438624776) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260747) (lf 7453367393773962166294) (lf 3260747) (lf 3260747)))) (node (node (node (lf 581639) (lf 918820095219302428) (lf 7453340377673756033056) (lf 581639)) (node (lf 88858040197222780681601030) (lf 123155772080156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314768067) (lf 1080966172667314234) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192058063) (lf 8781587002582412951560) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14026940557) (lf 963869282075574283) (lf 7305793449980110340134) (lf 14026940557)) (node (lf 11611218065) (lf 8855401018067335692328) (lf 11611218065) (lf 11611218065)) (node (lf 1080987069898670224) (lf 1080981565830103126) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3187075) (lf 7969741114352389636108) (lf 3187075) (lf 3187075))) (node (node (lf 32437539397651) (lf 981896878281670732) (lf 8191327250706466537534) (lf 32437539397651)) (node (lf 4362510377) (lf 123156845821996) (lf 4362510377) (lf 4362510377)) (node (lf 1794139) (lf 936836691678330912) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 7674728321559367811092) (lf 3227943) (lf 3227943))) (node (node (lf 35736342732817) (lf 8264898035527627112476) (lf 35736342732817) (lf 35736342732817)) (node (lf 13624729795) (lf 126455917625396) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 6051252706886319079432) (lf 15504007331) (lf 15504007331)) (node (lf 3473751) (lf 1044949472826228758) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 286739) (lf 3506533) (lf 7453232287984164061210) (lf 286739)) (node (lf 15101075617) (lf 7896017197248293535772) (lf 15101075617) (lf 15101075617)) (node (lf 13691822212) (lf 963870382527004726) (lf 13691822212) (lf 13691822212)) (node (lf 135805324288167) (lf 7010510420318724866056) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 42334217805837) (lf 819747500486737960) (lf 7231871364596804927524) (lf 42334217805837)) (node (lf 128104447402149) (lf 9150359772062875484200) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758931085) (lf 8855446067257749012544) (lf 13758931085) (lf 13758931085)) (node (lf 974931) (lf 1044916486805815308) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 918834388870463542) (lf 8781623047872106397734) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 131952670539816) (lf 12282405043) (lf 12282405043)) (node (lf 186922480205844) (lf 131956025983066) (lf 186922480205844) (lf 186922480205844)) (node (lf 3244301) (lf 8781532961585907662860) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 119856096378970) (lf 1071984267817238596) (lf 18143888236557)) (node (lf 105015911211163) (lf 7084387492795500675124) (lf 105015911211163) (lf 105015911211163)) (node (lf 123159933714588) (lf 6051162634893771505672) (lf 123159933714588) (lf 123159933714588)) (node (lf 3277113) (lf 7453205264187376533526) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597587) (lf 3359091) (lf 7674728324857902694426) (lf 1597587)) (node (lf 1351717) (lf 100066027552796) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 126456051843126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803241) (lf 7305766411889671651336) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 253969) (lf 1116985075625295912) (lf 7674728330355460833316) (lf 253969)) (node (lf 90068884532267569981440010) (lf 8264961092519480180776) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 1008918473428697164) (lf 16040730831) (lf 16040730831)) (node (lf 2023543) (lf 7231817308207136849932) (lf 2023543) (lf 2023543))) (node (node (lf 10256777031044682629126) (lf 12214255627) (lf 7674755355251759988778) (lf 10256777031044682629126)) (node (lf 11363464594523139899412) (lf 8855256905078282829868) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 119311441649815) (lf 1080990361923141732) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211543) (lf 7231799298206673846292) (lf 3211543) (lf 3211543))) (node (node (lf 88521223348365) (lf 15033171979) (lf 8781587038866296668234) (lf 88521223348365)) (node (lf 1564735) (lf 9150449850652492824628) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 7453151213295266594824) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457347) (lf 1044926383081701398) (lf 3457347) (lf 3457347)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 7674584212968361459744) (lf 11074084997)) (node (lf 99517145063557) (lf 9150449837458353291292) (lf 99517145063557) (lf 99517145063557)) (node (lf 58829979623499) (lf 112162668904506) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857655943338) (lf 7969885227341442498568) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695903) (lf 1116987274648551468) (lf 1044953871812329508) (lf 1695903)) (node (lf 11611234469) (lf 105564391079976) (lf 11611234469) (lf 11611234469)) (node (lf 6510223377) (lf 8265123247394833252438) (lf 6510223377) (lf 6510223377)) (node (lf 206716307161176) (lf 6272631652368769122316) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14563860617) (lf 1008911878707740736) (lf 7674737351848366751806) (lf 14563860617)) (node (lf 135802505322647) (lf 9150449846254446313516) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288983) (lf 666607519896076296) (lf 6510288983) (lf 6510288983)) (node (lf 3211553) (lf 7969714097152671875092) (lf 3211553) (lf 3211553))) (node (node (lf 10805829787) (lf 1117024658312331376) (lf 10805829787) (lf 10805829787)) (node (lf 4362575905) (lf 1008905279289163828) (lf 4362575905) (lf 4362575905)) (node (lf 15101206689) (lf 8781325793804024987656) (lf 15101206689) (lf 15101206689)) (node (lf 3457357) (lf 8781532967083465801750) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1630343) (lf 1008892084880637963) (lf 1044939577892519968) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 1116978477548732444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058123378647646346) (lf 9150639005135377612858) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131957436268750) (lf 1044957168468213768) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1319057) (lf 98965107015732) (lf 8191237165519779430438) (lf 1319057)) (node (lf 16174653585) (lf 119858042454056) (lf 16174653585) (lf 16174653585)) (node (lf 745555) (lf 8855473100950141190230) (lf 745555) (lf 745555)) (node (lf 3252619) (lf 7453250294686092181516) (lf 3252619) (lf 3252619))) (node (node (lf 85231410240267290920763402) (lf 112156897542155) (lf 8781650082664010203198) (lf 85231410240267290920763402)) (node (lf 1405158271735988264) (lf 8855473077860397006892) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 12765696389844703002650) (lf 127554489901094) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3408169) (lf 7453376399873705295892) (lf 3408169) (lf 3408169))) (node (node (lf 10625756950164884652048) (lf 8855193845887406506012) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235375299) (lf 136351522422836) (lf 15235375299) (lf 15235375299)) (node (lf 55531981545509) (lf 7453205256490795139080) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440987) (lf 1071984264730230806) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 1044926383350136858) (lf 1106053)) (node (lf 2885984291) (lf 8633886960198017777692) (lf 2885984291) (lf 2885984291)) (node (lf 6912925767) (lf 9150548930943806783542) (lf 6912925767) (lf 6912925767)) (node (lf 135805726941383) (lf 7674593206973476683784) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000834017453136398098442) (lf 963862688294420520) (lf 7969741127546529169444) (lf 81000834017453136398098442)) (node (lf 11342749833) (lf 7527082322370501181480) (lf 11342749833) (lf 11342749833)) (node (lf 5436465223) (lf 1080969471202197568) (lf 5436465223) (lf 5436465223)) (node (lf 1007667) (lf 6051207673089068548108) (lf 1007667) (lf 1007667))) (node (node (lf 3557007381) (lf 1008906381418037302) (lf 7453340383171314171946) (lf 3557007381)) (node (lf 12550856883) (lf 7084360466799689891884) (lf 12550856883) (lf 12550856883)) (node (lf 52232775720983) (lf 1080987063388242016) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162383) (lf 7674755338759085572108) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 14630838362) (lf 8781560015069509140550) (lf 18143888187405)) (node (lf 102816283967642) (lf 837768493448773684) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690001999) (lf 7453115184498247565320) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522875) (lf 7453223278585886048278) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3506547) (lf 7969903251635556663322) (lf 872488965)) (node (lf 55528894308389) (lf 837755299309240348) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973352519) (lf 131953610063926) (lf 5973352519) (lf 5973352519)) (node (lf 136355080093864) (lf 8191210127429340741640) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 385055) (lf 11274616843) (lf 7453376408669798318116) (lf 385055)) (node (lf 1053936882281627786) (lf 100066832859176) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14966972615) (lf 1035940071327170636) (lf 14966972615) (lf 14966972615)) (node (lf 7986798679) (lf 8781343810401557757964) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282224791) (lf 981886982677020730) (lf 8781559999676346351658) (lf 12282224791)) (node (lf 99517749035156) (lf 8486340038001930223660) (lf 99517749035156) (lf 99517749035156)) (node (lf 122609976533143) (lf 1117021358502264932) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326231) (lf 6125012668180596998164) (lf 3326231) (lf 3326231))) (node (node (lf 720662262378037388) (lf 131950724382820) (lf 1044953874765119568) (lf 720662262378037388)) (node (lf 11732417495893667069982) (lf 918833286741590068) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690018337) (lf 5903633718300100444168) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342663) (lf 7231979443291280621590) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 7305658338692754096160) (lf 13221601413)) (node (lf 774711505958748292) (lf 112160655638556) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 99740291233317385855918090) (lf 981886980059775034) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929895) (lf 7674755336560062316552) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214731789) (lf 819754097556504628) (lf 8781415882289246978086) (lf 2214731789)) (node (lf 95119165653132) (lf 918826689671823400) (lf 95119165653132) (lf 95119165653132)) (node (lf 132505178595533) (lf 119861129461846) (lf 132505178595533) (lf 132505178595533)) (node (lf 136905708339416) (lf 7674584201973245181964) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 14563942537) (lf 1053947875249963072) (lf 8781541996272953114686) (lf 14563942537)) (node (lf 1107986125593821334) (lf 963864884968865836) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120967257) (lf 666609718919331852) (lf 8120967257) (lf 8120967257)) (node (lf 3326241) (lf 7305658332095684329492) (lf 3326241) (lf 3326241))) (node (node (lf 10671579287) (lf 16643981323) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 9150593965840568942644) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 6272586614173472079880) (lf 6913040483) (lf 6913040483)) (node (lf 3391829) (lf 8191246163922941165590) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11342520453) (lf 1035913685262712860) (lf 1044942876427452448) (lf 11342520453)) (node (lf 819747502366670982) (lf 126454307012636) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535388921869) (lf 136351925076026) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317723713616) (lf 5682263784414951669772) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1812111379) (lf 1080962875676033076) (lf 7969885243834116915238) (lf 1812111379)) (node (lf 16174817425) (lf 8855446054063609479208) (lf 16174817425) (lf 16174817425)) (node (lf 14698602707) (lf 9150639020528540401750) (lf 14698602707) (lf 14698602707)) (node (lf 3350935) (lf 1044928581433901068) (lf 3350935) (lf 3350935))) (node (node (lf 102815008792731) (lf 1117004866834595916) (lf 8191246189211708604484) (lf 102815008792731)) (node (lf 1405189058732671016) (lf 128654404042796) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 14698569931) (lf 127556100513854) (lf 14698569931) (lf 14698569931)) (node (lf 3260715) (lf 8781559987581718446100) (lf 3260715) (lf 3260715))) (node (node (lf 10625756967207516209168) (lf 6715389547731715719196) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5167947843) (lf 7527136373262611120182) (lf 5167947843) (lf 5167947843)) (node (lf 195719848296484) (lf 8781370829800298774536) (lf 195719848296484) (lf 195719848296484)) (node (lf 3277151) (lf 7231844337501482516506) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1044928582373425178) (lf 1597573)) (node (lf 12013838499) (lf 6863008536317934354460) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 1008906378800791606) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870068535266394278) (lf 8781397851398063046664) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95118293049477) (lf 92368037249064) (lf 7453250307880231714852) (lf 95118293049477)) (node (lf 1044928033423917192) (lf 8486313014205142695976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6375989323) (lf 126456722931776) (lf 6375989323) (lf 6375989323)) (node (lf 13651140118577370775602) (lf 7453160222693544607756) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 99516339626131) (lf 1035927978913873974) (lf 8781505956480817807402) (lf 99516339626131)) (node (lf 12550824083) (lf 810742497637990444) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 9150621011627589025888) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293455) (lf 8781559983183671934988) (lf 3293455) (lf 3293455))) (node (node (lf 10478020865789331144716) (lf 123154631262304) (lf 8191327255104513048646) (lf 10478020865789331144716)) (node (lf 4094124077) (lf 102266661453876) (lf 4094124077) (lf 4094124077)) (node (lf 123710025195735) (lf 1044912088490803208) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277119) (lf 6272640665065582018582) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 3408249) (lf 7969930273233320935450) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 102265050841116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436383241) (lf 864793389747929146) (lf 5436383241) (lf 5436383241)) (node (lf 61030076604459) (lf 7453367386077380771848) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 837764098019508268) (lf 8781541981979301953572) (lf 1187979)) (node (lf 1417261) (lf 8633913988392851816488) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 8634112166567665778764) (lf 1712209) (lf 1712209)) (node (lf 16712130775) (lf 7010483400919983849484) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782145171) (lf 1080966174479351866) (lf 7305793463174249873470) (lf 118209782145171)) (node (lf 4228309015) (lf 102266124582956) (lf 4228309015) (lf 4228309015)) (node (lf 9076798002144061571222) (lf 8855491124144743727206) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277083) (lf 7969687075554907602964) (lf 3277083) (lf 3277083))) (node (node (lf 4228128799) (lf 1138788) (lf 1071984269159415896) (lf 4228128799)) (node (lf 105015911309471) (lf 112162266251316) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457315872) (lf 7010438362724686807048) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490121) (lf 8191210135125922136086) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7231862348606289805445) (lf 774704907143184412) (lf 1044926383752790048) (lf 7231862348606289805445)) (node (lf 1368103) (lf 117658213859356) (lf 1368103) (lf 1368103)) (node (lf 129206375243971) (lf 8855446063959214129210) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503521126143398363182) (lf 8781559980984648679432) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5436088337) (lf 864790088797028363) (lf 7969849215037097885734) (lf 5436088337)) (node (lf 4228243495) (lf 112161460944936) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670284) (lf 8855446079352376918102) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1007675) (lf 7231871351402665394188) (lf 1007675) (lf 1007675))) (node (node (lf 118757994446984) (lf 12885426187) (lf 7969930293024530235454) (lf 118757994446984)) (node (lf 8120623157) (lf 1008900881242652716) (lf 8120623157) (lf 8120623157)) (node (lf 15101272279) (lf 855766400827375638) (lf 15101272279) (lf 15101272279)) (node (lf 3260709) (lf 7969759133148945661972) (lf 3260709) (lf 3260709))) (node (node (lf 14966579351) (lf 6715371533333206204444) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 1116991671688265780) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 7969687068957837836296) (lf 7181492323) (lf 7181492323)) (node (lf 3539285) (lf 1044946174291296278) (lf 3539285) (lf 3539285)))) (node (node (node (lf 221195) (lf 10470088732) (lf 7674755349754201849888) (lf 221195)) (node (lf 1035927981061849222) (lf 131951865233436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1495239061920055308) (lf 112163071557696) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 24696987728) (lf 6272559594774731063308) (lf 24696987728) (lf 24696987728))) (node (node (lf 10403094675) (lf 12080021515) (lf 7969903258232626429990) (lf 10403094675)) (node (lf 131954281644176) (lf 1116985074618499112) (lf 131954281644176) (lf 131954281644176)) (node (lf 14698569875) (lf 8855446081551400173658) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 7969849200743446724620) (lf 3383707) (lf 3383707))) (node (node (lf 120409073868947) (lf 1008923973604081750) (lf 1044946177378304068) (lf 120409073868947)) (node (lf 33539064422427) (lf 7527091336166825705524) (lf 33539064422427) (lf 33539064422427)) (node (lf 120410684874907) (lf 127556503167044) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457325) (lf 7010456384819777716246) (lf 3457325) (lf 3457325))) (node (node (lf 15100813471) (lf 774704904525938716) (lf 15100813471) (lf 15100813471)) (node (lf 827461) (lf 105565330604086) (lf 827461) (lf 827461)) (node (lf 13208400238163494748198) (lf 7305649318299359805448) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408225) (lf 8781370839695903424538) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p37896 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f29a0c18f14a54c160329304a67f03ac011801d266d4cf607984ab01a14cee0799339895a034295fd2bf01294cde14e807aa66b0a74999c6870c691ca640f8728a663171c2a04719817a1f0c38c532fa5de07d2955d2ab01794cb616c92808f671ecc3e1c84b0f854cae04480d088db022c23652ad817a4ab40975329869a0f22993c0e5264911c60458470a64b01b406853238d06188a990c2bf04ad4c7e157800f02dd4c760628300a6370cec1e45319806e025298bc08b01a11bce030803b042e1bcc157531580c204ba38bc7170179097612e8268a6271d9c41d879d076d20c642888310d3d4c463438300a61f0184142803b00e94c361c083b4a56f06e4061865f076e19d4949c3cb06011dae03092b70ff21dac133800f00064a4a95bc0610e121cd495b52aba55609b23cfc81f0f3d4c2e16a868705f91bae05e86eb03e94c261e59307857e0be2982c0f9038602041c0834502de4bd4981c7310e794c063fc8778a5ff071403f92fe8f6f1e8c3db52ff876a05bc3d087f90e814afe95f80bca5fb1c6405e47258e4a046297dd2d303d94be606182f8a5ef1c1438752f581f204b2153c381054d4bce27985930add4bc603080db037a07b409692ef8e621d42976c81f0eed49ce034804d24e54bae3bc87f90e254ba607282d505f14b9e04280e505aa4b1a37bc6f70fa51bce3bc80150ff21bca972c545029a14ea971c14507a91bf637e87dc8fdb21443f648418e621dd23ebc84310811c7e38f80bc8f4b21443eb47938f4a1e4a970c1d907914a9e07192a6a5bf0e1c37fc6ff0f251c96392884b0e054b7625780d0a5b70cac11e52d9897616ba96bc0e1140149f606180c724f94a6e1548773817a4a6c3b9477190921dc296ac83b0ecd4b4e3a8870590761c12968c063017a4ab409952cf90b61e4a966c0cf07911c36425870ca3c71a7c37191e3105d4a262f988078d3e4a2440352cb8ad2342a964d2130be5214e42986e2a58f015405152bd8102019410c92bd05521d94962c84b0ee54aae9558766a587019495e52c18376063c05e8093257f1c5c424870a9403021402580a28e43280450a823914d11bde05e86f70e411c6e38d80bca57b086413452bb87b6146c20e52b9806e035493f52a980c64aa295bc075000204b295ac04f23ed4ace07c92a8a563022c25480d0a55f4ab405e52a9a55202f2398c83b0e614ab639892ab90761c6a954c71d243a04b2953c085035e49f2396c8490e591b9e03186e6a4ff01d405e927f0e014a9640f873ea51f0f2c0f64763a51e1d8a951c1c302594a864248762a53f212c39d529d8e9e07b23d8c8490f614a6e4258718a5331d340f7529789264a560f686ef817a1bae93f874c830b021c0c246e781f202f438b87190e361b9c37586ef0e9a1cec39881ef02e2164c09747338e66207c3b45293825a01d4948c72d251f2124380528d83da04643a7928b90961c92944c85b105d0ae604482b8a50f018c09652858656011411e46f58dea1daa40cc85110314a0e06f81ec84bb1dac05e86f50e3d095612a801d04b906260438188a50308641334189820a062293fc8490e2d49f602980a2a4f7030c1e4527980da086c13b527780d249ca93ac06d043609e2414c6790df71bec414527381d601ea8f6c05123d949c607582fca4df021c0c4526d8d8e04ec18c8354a45f156c266922ea4d7089411386ac8dfb1bf4423526980f2057a933c13b06ad499635886cea4c705a40ce52618d9e497e37c883ea4bb048c92b47e18fc21bfe37f884d909a1b8a92dc84f0b79496635b84170a39495e1878334a4ab07841e252538d821b52928c5bf109f1ffc37cc6f9109e1b8a927d21100651e9637f87a4900316fc2768801249b1f64285524b824649261888334a48f16f43eb88510ffd491635f85610da920ce419869ea4871d1c3ecc8430fb14906314923f8d7a1b4a91ec7d50fd7216c3f5523b81de0be291cc69f0fde210c41952378a3a48d63ea923390b61f823c1c8430f0548c617b80d0a45f1b3c2de84e99082210c40044df89be0314274522d8a9648ae2768508843f087c10e8396a4530e5c913c089043a0ada2a1c3e70a85489604584b107ce11c2911c4b703be14dc2d5479990921e62910c4371ca5487e03784290d86109a3dac7b5243b207c399521b8852181430686aca4330c4419952178192033401952158bee484e371880b1086214a908c21f04421ab2907c06f0962109a906c6bf0b51482e25d80d0a413040c28052078d7a1b5a902c49509a5480e01783e307ca04a419886ac8b931724900c4ad09cd47fe31d91fd8c6a47ee35e86d4a3f301a4075829700f547de034829b00f547d608e82490065150e04584b108d114f62a186a30a7947ce25684e7018616ba8f8c4ab0b5b01bc1ef84288b5316b406785a8a3df12ac27351ed80d203b403d51eb80d212ac21451e98956109a8f3c6dd089e47962b686e30fd6478e42d884ca3c3088c15a51df907e20264288808a3bb1b748edc2c723b31b8c3bf882b10a9475e35586a304e60d5a8eac6ab0d46075c0ec8354a3a71b742278570a3a318648e551cf821a060a51dd1cf07360e9c51d51cf949a0e8462251cd8dbe0c241d8839b070945be8b791530bf643828e5c22304fd472636e859309e615b28e3c5530ab632028e2c4c9099a32ca8e1c4170889) (ReplayFast.packedGroup 6 0x1ebe1ee87aea24301fc032803500a6015402b80751eba427c890870301ee0854195875b0dd20fe412053d986564f5e04881190e4e1c3a9eac5e30c454f4e1a092a30e6609b29e8c14b1f654f3e3ba834124414f360a58f82a797051c9ad53c99f8e4dd47e853c78e024a843b8932d055e0cec1bd83c8a73b4e7499653c58f1e1da29e1c731274f0d04951537185864dc2975c03701aa4baa20dc21900ca01d4380872d25421c5c37288332586124c1eb851308364e9a9e0c47b01254efe2dd81eea77b12ac27053bb81ce06d424680a4a6e70afc9b953b987964eb438053b787be149c21353b587be101a9d9d21104ad4bbe2db851703de4bbc097469f8f2e1a7a9d8c5970b2a04bc9818170a6ff0cec9bf47298e5200529d7ced5256a3c729d6c21925421dc49d5c267055e4ea619d837b07814e9e2fc842f1e211cfe0b7873f055d4e969108774a747052c9cd53a1828a3a1a9cfd38b1fb54e763b4878f06dd4e6e9c58e9ea73300fc0c98090a72f00fc0485395828a4e2c6e25393a7163e3a9c8d2130be94e3e0168107066a096a9c6cf3327170d049c4d32d0e664a8a9c3c14b1e651fa63f4882ea70b1cb495153838122000c154538181f206ec387870b0e221cc439c8753250e05bc0f6833b06f64dfe1e583c0a6fb1fac2ca856ca6f706ec0c6803925f54de624580a6a6ef10e4879937587be102a9b9d30105514afe10b803b257d4dc6020821725d7024497582a8a6df0afc9b6d2d726d716340535369857e062c96b5367a5460d7408c533d9f4e0d6c9515337a5224c6619d83c6a62b162410843e587ca0f8c356530d8676074c034814b1f4e018c0e192a3243a02f4960c49301a14a4603a929125454afe15487750e0a01d295ec0452577085c19582a9047a1d743ba52b783260d62955c0f109c14a063e88836a4434b54996521b857e094a1acc0f710910d461a886a506b10ed63bb879f0769480e25392b68dcf071c373477985b61de28fac01f2619216e03e92be84bb019412e485980ca4aaa42bc0d725812156037921a90a3016c90146f381021bca425c12523e9212616d9280854f02041534843893e4aea096c1bd025920ee0379336907301bc99e4833837a4c52415c07d2631208e16c92bc9043110c910407580c201d2322c6db0c89190e36d86428c831b6c320456d8dba15b20b7c07f02dd099e0328266812b01f404a409980fa0262156c08105590aa604082a882e301fc0b8409180fa024222ac08308a91076033841c82e701fc0b9426b80ca09aa137c06504dd09a6032826884db0194136413380c604ca097c063025d04c6031813088a7020c22944578106115a049c07d0125025e03e8096903f132c23e42af81020aba22cc08308b10e1636f83848ae31b742b8456f8dba15ba1c4c6df07110e1e36f838685570204155417580fe05d240ec3a5058d202e42188328fcb210c3f247bb90861eea402c84310151d1642887448ddb20ec376478d90761e323aec83b0eb91c9e41d87268e2f212438b46e590921b923e0c84910391eb642487c08f2f1eb43cb47878f5a1e1a3c0c7ad0f011d2e3d6874a9007201440147f3900a1fca3f4c8050fd11f7640287dc8fa320143e847bf900a1efa1eec82b07b9206e415881a902f20ac40b47cf90561f3a3dec82b0f792036415880c8de3216c378481390b6204a3d1c7a310451fee3d187fa8fa71e8c3e947f98ff220823c8c7f90f211d863fc87608fef207c3fb478f903e1e3a3a9c81f0ea51ba642586e88eb7212c3ad46e390b21b8a41bc8570dc520d642a86e28d3f20e434f482f906e1a7a3d7c8350d3d1bc6417869e87bb1ebc1ee40158de20052376c6ed00291ba637480148dcb1b9400a52fb81b6018497d53658702071416d83b4a65b019499652a381f2018c951536183764d82979c6dd25e547de02e91f6a3d301bc8f451ef81da47ba2e4c0f10b9111a604584688157021405540a7810a029a8e8c06d23a109de036827688d7022c235446f811611ba13fc06d04fd09ee036827a84f301b413c427d80da09f215ec08905790ad604482b4856f022415b51e18112478215dc089057510a60378428828701ac0a140a5810a0292051c085014502a604280a8a39f021c8e74183810e060a0c0c0870301061e0438186885701bc215442d80de10b2213c06f084d483e1f3920ea56b03b495a51cb80da472a97dd2fb00e94d8e6d781931b2d4d8603f80f7031a05ba9afc5e900651dfe415877ea6bb051c0db535ba6b6063c0c68e86a6b73b140c98f4c8ef302041c082af0ef21fe43899281000202423b3c33d0ecd4a0604081c507024a040b753598e7607b298fc5b922011cee04087530e9e207c42587770e764c7a9abc1c525ea4d5697781eca6a705447ac4a01810203843a8877503da0aa40c582bf14014bd60e28065068a4bd2986c03104b54b1e0408085055e0aac10b82bf258e424a976c5d109cd10be037842ea5030abc39fd2ed0e7d1e863fc87a08ecf0b7c03281c5261a1d9c940535183861e761a0876a8ecf1d9c41d879ca69f0cf419f8fa68f971e8c3e5473990921ce2096c0f502594d3604381db26754d2e017801b081501ee034807aa3f3013c8fc534983a20342206c03108194d1e0a38540a68b086c12b5343827215023b9c68701d60a441ea83008e3b1dcc15540bd8e3a)) (q (ReplayFast.packedGroup 6 0xdc869900f21ba0b6c1c0879926e208fc15690930e160a040488093057e1e6c7ac929321fa1bcc079905926a60f2c17c46f38176385486990dd05b6059c77180d50f324dc48498037201e08fc15682810e16024c04882bf0f363d6494990fd08e60714030807f01de280424982f9017a1e7c3794a0181de2802949c059087e4ddc874479b847e1c8c07b92b70232084c19183fb04a601748744799a01e43740e290d307020b6c05d8e1502ce3b8c06a803700c201fc0c7905901de1e6403a82810512424c3cd82f9057e0aac962930125fa1c4c249882b08e6130487e8a018b9e13823cdd00f1dc6064c7ac80590502063c82c90d321ba0e0416d86f30f364b1415782ab04264c823ccc18f20b203bc0c98f5921ba0e0416d87010ee21e6415782ab042e0afc84986f310674fe417c46f387964d940a2934e82cf02ec70a80e502ce0a2484992e700aa28021fac68709cd059e07280850176385480790d307ea416406d8167055a4374379803b0072424c7ac81b525cd1bce06d81bb00c201fc97d807507961c0438387050e5a1ce43a981ef0de63e9c07c8833254605bc0b8859306760dec88081e107811bce03581dd01a2124c38d82dd220a4fcc905931f21f90ab611f870100ea00040018848847f0e0416d87390ee24cdc00782ae82cf036c072806100fe062c0c692e71eb2424c02982170076028c0528075057e1c0438187710eb60ab411f81670dca123c1fc90e887eb039404280bb1c2a434c80792c70de643741e981d30e7a424c01d83f50162037487e883921e64a4c0d78f5925760afc17c82ff0d0e0a7a949c2110ba24a4a39ec1b325cd0fd603a870325160fd40d78f5901ee4f9a379ce150de606bc7ac80f70072212499b8213042e1cf4849872700aa0b5408c832304a64fe614c9102a66f0e040e2816ea58f039404280bb1c2a434c807818b25ce424c37990dd07a6074c10883f501ba43f441c85d121e64a4e21d90fe87eb074c01d821700c201d41fa8f59028a4cdc7d343f58e061d6c380807f01ee0cac37283f504791bce70a92e7212600ec07282db07024b1c3ba870500ea037487e86f31eb21d7602993ba8de74b1c3ba875d0076085c07b832b25761bcc1fac241057e0fd4051805721d11d061e283c7062e0e5a05dd0d301d602ec9fc8ee3201e1d0482c81bb031e4a4c9ff529da53e4a72a05c70f0e221c9c3a9811906ce07b2949c0d70502010416193710122440c16e8711220a1d4c341929303d94d9e16d8381079a4d4a3a0cee30502434c0a88f5901ee00fc0c9874121ba0f4c0e9814b1f4e070c9b3873d281305bca01c37b07894d9e07b87270e624d9a90dc68721f91d060c9803f01ee0b6c1c081c5256e05bc10982170e7a1d0484987272602013c08c82ab0646486a9fcc0bb05024dbe075804b00f54c361dd80d0a5ff19443548221066a096205dd00f21a64c3482c80bb1dc64bfc9ff533d805221740918258a5ff035c0c781bb042e0104161937101224fe438787111eb21cc43ae8753028e08f499e81ec8177403c869930d20b24bfc86e804b017602c406f90fd27764f64849804b01d63d6499dc04526de4aea2dbc1e1267502ee9ec9093010a06ec0758069017616dc16e910527f23d640a381551f4e43fc07c92ef28054fe610b80f7008a0cac9f487230e561ce43b09361054608f29ecc04b01d64d669738a0185aa4daa2dbc0bb010a06ec0758069042e16dc7ac814702aa3e9c87f80f926b24bbc24993d88b6f085c0dd80eb01ee01149f492bb0e4e0afc50083cb05f20a7488140bb810a06ec075806900fe062c0c692d725ce3d6415f9093028e055410b8fa721fe03e49fc80bb05ba44142db9403a2024fee0f0920a8b6f03e40dd85170b6e04bc3978737258a1fec15681690b354fe603182a90eea4b1439892fd025e124c28b93d9a7f603429bfc6710cde4da62f18650a6b306ec03f806301f21b9c38b80bd0e7e44043a6921d06f607840f6937f25454bfe16d8381079a4bfc771818f01ae4d4a97fc3cd07020b6c075935926d23d640a38fa7269e03e497f536980960e0407b936126d2212439e90930426000c393829727f14d661e6838105b6062c0c692c71eb21ddc0a3879f269e4d929a9c1bb26b14c36869900f26a60f4c9868ee3029605447d38f5927b202c49ff93eb807e4faa9ecc19301f203aca0182dd220a4f648498297280f0c043419102a80b199406853d9807e0b0c9ec5403a6e24ffe8fc9092a61b0f4c07581511eb24c3405893ff2126500614b92e8a7ff011495d93fd857e06cc96b530d82ae43fc03481d3010a034498682dd220a12bc25c90fd086e43ca986d00f02963e9c07c81c300c601a40e9808501a2124c03f80bd261a1c7c95283c126020dec9fe92c6a6a7434c80790dd07024ffc771935321260a5c0a58351269e0e545535353842e4adc9a953ffa01e43740e290d30702052c0a88fa7269e3d6407c928726d21cbc849929f25ce4ff60c5816ea6d3085c16d80f7008a21249b492baa7f7078488053f982320b541918252a7ef03f40a146618bf64b0c3b687a30cc14fd602e8406a7e7077403592dca7e307bc04993ef8e1a1d3a9f6c04f00f54fae16192baa7d301149f3c32b02314f961f2840aa7c700dc0c792faa7c3110c0a49130a7bf1bfc1c253dd897619c29edc3df084d) (q (ReplayFast.packedGroup 6 0xafc0f082a9258a4bf49c58fdd093243fe246939e8ef306ec0e18f8e8e77052c39d475585b2086404080650e361c7c96a930127551cee0e983d305b21cec0c585bb1d3e06bc39e8f331f2e03dc14193e9275a1c8a2ddc1d307a60b6410c81c301f21cfc1bd83c106764e242dd92a28e77074c1e982d902a21cec74f8f3325ce4b5c7cb82bf05064af239dc2d9043201940e1823f27364e9c2ddc2810e5e0be496283b7857e0aa211fc0690102021496b80d101f70afc249929a802b02ec16c82190102019400a80eb01ca03bc0798ddb1c6237bc6cb82ab1cae0e040c7873b0e7e0abc11f81ef00024b1438592fd0986024a00ac0bb05b203ec8128ddb0ef23fe40df87551d6200547c185bb076d1d7e34186708b77065c1eec1471e790b163c7875e802b1d5475887791ff206fc6b182d90432020403283450b763cf401f8197025a03d43978735243a005438692c50dea02f49c1809304de0b141fb84f10bc210641ee88348b770d143aa8eb10ef23fe40df82d9010201940268d532006055481b83cd20764ad441d9035206616ec24b86eaa1fb4cb43b4921d0ea61e3c09881f50aa20dda6a9c2d904320b0c154877525aa3d6499647558ef23fe40df82d902e6062c1dbc3cd067a07b43aa87a1076d1de66a981b30ef1354e0b987799d624f341a281c9076b0ed42cac1511e790ed616c82190102019401f80f5250e1cbc39a921d0dd21bd405e83d704de124c20c85f9085240ca0b9c2d904324b9c96b9003057e0a0c154833d274903ee05d82d90432020403283b50b2a0aac37990fd1aa638c46f7838110921de439d82af01f60b140f78777258a4a9497e884d26fa05ca87ec2d926e243f48fc90a2a1fb086495b930521f91bce04682d90432063c9ad8def20ce0e0415787750e624bd40a38f8e8b2b086488085951c624adc98286f28b2b0b649b885952146013c87f51058d060bf22cac219256e4c142ca5101811a0b6410c819321e638c49b18381055e1dd439892f5028a3712879d0f302a23d82879c2d904320e0415787750e624bd42cac14b02a23cca260d34f26590ed605d82d90432020403283b509820aac8798e311b2e37bc1c09305010a1cec1578dc503de1ddc962806b254a4bf40b984930b2a396c0ef80d0a1e743cc77d93671d8943ce05d9101009643cc03d51018432212498280f721fb43f40a393671e9943f69b38f8e89830ed405d8219098238c4424930501ee1bce6e281451b5d13061da80bb09823bec98286f289830ed405d82d9043213040d7879b1ada1dd415482bf21fa021403482d9010201940e1938b0e360a0424982f903fa034287fd0dd21fb052c7dd50f3853a457286ed38b1eb30a0403d4d6d8e62052c204479b8432212498280f7270d0ed605d82d904320204032879b05560ed47188d97070202141578775258a1cc497e92f50926371403580d103be396c24c84a71cae397c342937e876b0b6410c83b503160b6410c92d7057e0aa43ba87311ada419c0c68f611dc7051c2044d6d83164b5c15f804b00f6086416c82a90eea4b541408833867a4cb23cdc18b01760b6410c808100ca13047188d970702071404282af0eea4b1439892fd25ea124c6e2879980d64d22260c0bb05b208642608efb07020abc3ba873125ea1bce0a58e9e89830b6410c92e725ae0afc15487750e624b540a5840925ea4d3c7cb8283265910269d38fba876b3bec9ad8381055e1dd439892f5028e3a7a155c1c50376419a151c18b25ae028c6f78053031a36ba0b3c381038a0cf41da82ae8177403c86980bb1c2a059c77186f30f360aac82c84c108120b7488282a3018a03cc87e843f0872440c87490f307be182421442a385ba44140dd80d5006e35b441987010e061c1c39c870d0ea602440f782bf058a0a8c17f816f02e6213434280fb0fd643f42dc856c8813403c86980bb1c2a059c77186f30556416426081bb0f3603549b8909321ba030c07990fd01aa00dc949843f08723d6487490f301ee01741ef879908121c2c2398092a1bb434c80780bb1c2a059c77186f30f3603541559059037600dc030807f21ba1c0438187070e2e1c343a98493012607bc23985b50986138487e50dd898206ec3cd80d5006e018403f807510660a0488282f9057e4bac048800f0e161c4439c87170ea605c425384a503de159c88090f30b6a078491193811f4d13060dd879b01aa00dc030807f07964bec0f682810e9e1d4c144870d253e440c849809101260afc26080bd05ba0a8c88293610d063d6417e929301e643f2260c4730926130487e80f30d0e138a155d00f21a602ec70a81671dc61bcc3cd80d5006e03bc1e990dd055602dc16e910510661c0438187390e1a0244151816f01f243fa155d0d30176059c77182ab0de543fe0a28fa6a1bb0f4c077900f1c2a1e6c06a80371eb203dc15580b705ba441486e883380ea0a04a0342aba01e38541e980ef0f36035401b9371212620cc15547998e725022155c79b01aa074c1e980ef006e01d414082f9057e0244387870b0e621dc4155837b07820cec9518fa70f32053487f50dd8e021c0c39c870d02de0a8c04848338e061c3404882bf10651e6e06a8037031e064c82c8f5901de0f4c0e98153028a43fc7d387990e021cb498c92a28f3301d414084430602486c88146f3817638540b38ee301aa) (ReplayFast.packedGroup 6 0x1c0c95087710dca4a2c99692c3055e0aa42f086b907060dfc0b284f10de21df49f482cc817302ec00a823f05b20864040806501720ab415786df07020e0c77d803700ea1c04381870725421c5c3868753265a4b0c24986b9076e3d840a29067031e024c0f784730b6a130c8ac84e50d0e45721dbc739076d0ab616c808100ca1dd4962870525aa4bf403a92c3092600f401b84150bf23c1c2d68f10817302ec00a823f05b20ab407d83dd20ce106405c8f60883303dc9bd8039031a01d4380870325424a2c996835b02310f76042806b05b2020403281d1254e3d8401c80750e024b0438b42ad85b20864040806507020ab4157818b0eea4b14973870525aa4bf498780752586124c01e84150bf242b42d690b6876f03dc0c986e502e2024c2f0841909ea0fdc3d743b5840a4b9a11fc2d904320ed47dd8381055a0abc0c587750e0a4c3c03a8f97006e08fa1dac2d926a108fe9738e9e81f70afc16a92bf214502e602981b50145005605d801501f6376c39783b51f0608fc05c81dd05b208641db9319265902e605c81dd01d601a416c83d31ff2070481c83dd028e1d7c068920b096e40f481985fb10464b0c15f876d0f460bf21eec29d207508fe07581dd00d20b6411f8755092603440428eb107ba400c14b814b028e1d7a11fc1dd01d601a416c821900ca0f4c7fc873b028e3cf43af92230316065c11f8eb08ebf3cf47fc80851d6206dc0cb885c8e770f4c7fc80eb03ba01a416c82190102019414b90030e760344911849303164bf411f92c51d620b0c154473b810a3ac41eed3eb07b90ed61da872f850647e480143b585b208641da81b9037a3fe41e9872f076f1d7c3b243b581d601a416c8219010201941db873b076a3fe41a0932d0eca1da437a92c5243a1d4c38f82a9026207bc15f859705f240e414b81e12006488c16180851d610ed639d80eb00d2074c3aa849301a20214758834107691cee1e583d31ff207b41a092210ea10ede07582d90432062c39d8eb110ae354c0e98ff9032e3cf402683b69aa7215c0c5873b1d6203ac03482d904321d5424980d100320ede1a0932d1aa61d9480192c5052e0eda42bc18b0e763ac41e583d31ff2065c1a08f3d21fa055481b473b85b2086496b82bf279e0aa2397c341265903ee16c82190102019407d80c3018a03ac07280ef01e6365c6f78e57031e06ec3978e5d0e764bf43afd2c528060aba39dc49b092e397c72586090ebd1cbe07580f31cae03bc6f780c505b2020403283cb05ee07b43a687171cba126c24b8e5f1c96182433846e7a6364cb207dc2d90432020403286e70e5e371403581dd10ae37bc0dd80fb05020a0c7008e5d1fba365c0c7873b03da0f2c17c8301057e1a0c34382a91cbe395c8fbd2c509364bf239dc0810e9e1d34962873b0e2d3f7604292e925ce03441e5818b252d03ee37388571bde06ec16c872f1b8a077403580fb1b2e063c9b892231c02006495e82991cb903ee0dd82d90432020403280852446034407d82a290af1b9c1e9872f1b8a07743a047a38f4619d432e450785b2062c0a2814d1b5e4d8c72c92e71c020a0c02292bb057e028c28380571c7d1cbe16c8219010201940e193a727161cbc90e82811cba4b1405e873b85520afc17e86830d0e397c24d8e56876f0edc17c46e785b21cec046921b0dce215c9b88fdd028e47dc0dd91f9209947de16c937123f20a0416c808100ca41347a880f7007e4314a058091057e0bf417c86830d0e0f2c86390c103da126c3774fdda1ba41340dd8fdca1bb0a5c0278147036e4bfc4f64fdd83ba01a48269223028e06dc42e829d2189215e04693ca8dcf486c16c808100ca1de486e9371251e07843738f8f1f2e3f747ef91f7256a3f1c7ed804308f6126442b46e7a3f203e416c8081209a430c9d386e727621cb494c528fa4360b6486e9371258e0a04034928f2527006403d528f8ef20b6410c808100ca0344249871725fa1d3496282a9057e4a4c17c928f1f1d4b1e8fc929ea57b217499e81b6a53f4e2c7cb50dd811a063c9ad8f8f009a437290dc14b07a60b6410c921b0502054417c82bf05521dd498087310e264e6494dd3a71e65486e0e983d305b24eb43858fd126e216ec7cb829702a20be479982bf272d3f460c9815127191cee39d8fd12536486c39d929b1d8a06ec0ee80692796488c0a381b710ba0a7478e529b83ba01a416c82190102019404280d109264a7c140929b037608fc38f80bd03164c043a981ed26120aa294fc06903ba0214068849305b24a7c0dd81c72102482c25b908520f217ec41192c3057e1db43d1865d0cea0bf414e9082a53f01a40ee808501a2124c02582d904320204032823f0e3e4c0415482bf26d53f467e8939b24370a0c8fc8ed49fa31de47e8921b253e4f647f0529fa536021403482d901024a4c0f0929f0dce03e49d881ef27861d4294fc28327b2430a94dd3d9252b0a0c826529385b2020403280d109264f0c38d521b85b208640c582a325ce0afc15487750e624e9c7f0c2831f2d3f46042877900d20b6410c808100ca486c9c58f8f24463f4438d871f017a4b549808753265a0abc0f6833b06f60f2c1e14fd183c23f7406784a7094612647f08fd1273e1a148f7858909c5488e16c808100ca0344249875507964a5290dc04b0ef20b6410c808100ca062c15180a5047e)))) (q (q (ReplayFast.packedGroup 6 0xac0648675053e18ac3418687085244dc897912705c2126c2fd865c847f05d47ae81b5047d0c960dd807f00ca1c0438387050e5a1d4c9d381ef1f6601ac0ee82ab09261c6c170913727e6482c89785b92265094e0ba8f5d050e406c0c5823f1dde00dc0c7807520c61c0439681450ebd08fe0ba8f5d050e406c072912125ce028c84f82bf042a00ec98787010e061cb43ad93a7047a3ecc19180fd025105d614383af203603dc01c80750e021c0c39c870d251608fc156811906520c941298eef01220b1c3be92cf0fd60e140b78175038e13bc2b64253a0360a1c01c80750e064a2c11f82ad213e1c0439693a71f66077439e906326f60f2c3a0423f850e00e403a87030eb6062c0c98eef01ca448497380a3213e0afc10a92da81f7023400a901b0176445c16f81c5050e0cf49a880fb1f66427c89a8299047e0b7c143833d01f6427c0e280f7007201d438087030e724a8438682670426094c777819306f9094e143803900ea1c0c94580f722420b54973825303160c8c08c423f9eba08fc777803700ea1c04381873925421c34133800f082a0df6048816f02e20df48ee4415831e0514831423f85be0a1c19e80fb213e0b5497392a70316418c1e692fb03da000c3a892d504cd03ee10a930f0ec6099a046c0150176388c07d823f1c4603ac034901b09e23bbc20a872705f21d5416b804f0f4605440a38155267a418c3bc8fb3226203e49d392ef0e5a44cc3a685b701191e8e027901b1dde1d5415f8f5d25fe00fc4f68091036e1c3c0a587310ebf4e9c7d947558326063c7ae815120c51c9e80d8eef07960f4c83181bb031e07b43a887270e624e9c7d9814721ba3d74156909e8e7712e421444f189e24dbc711472f861e0cca278ce23082b0a7489a40fb802a388c05d80fb047f0a0c1da40fb802a445c711901b01760cf411f8eef01f6427c14b841509e21b9e0278297029605441a892ff1565105600a80bb2036445c07d909f052e3bbc19e83cb082a418c0c7935721ba3eca07dc33d05be08541338769243a4bd47d980fb079a052c83144f1a0c6063c1e6935713c64d747d94415840a052c0a883511eba064c4ef423f9c46445c075901b047e1054a00909e882b021419e81c505be01a403f8065042a03ec13383cd0ed21bd4831921d0e3e4bd424993491f650ed68fc909e855b03dc9f4423fa22e406c1e580fb213e0ed41ea40fb867a0b7c10a82670ed248743c792f506de3ecc19581471eb902369df912e802b02ec00a808d01f608fc758828705590f760799310855b00dc6b183af05b2086403a870125421dc499682af05520e7c18492de847f0a1c07d823f055a1c049878075200600e497381b51e790ab60dc80e5010a0b6495093ad265a4b0c1e983411ff23e0c0e082ab207212ec25b903d0bf640ca11fc0e5010a08fc380874d261e400c39e92e71ff2062c0f683cb25d20a6481d423f85b2020403292a10e2e4cb4249834105563e0a07dc28701f606ec0dc82d9043208fc1568ec5006e4f1c03a42ad87ba08fe07d81c3038e06e416c8085047e0ab41e993ad0e0201d401a803d02ca01ac37385b709e21052373c73d218513c6072808508724f24155873d218612dc85b44158e7a4302156c0e5010a071c0dd8779210201ac15585b7096e41fc21c9078847f06e416c8219278e4c3a07dc28701f505ae24d8f1e81f703ec20a816b018603cc11f82ad006e00e478b8e870886052478c43b789321c5a156c21905b20ab4157837b00ea1c0495086e6847f0b649cd83b7006e4f8c9dc807482d7086416c82ad05520afc157837b02d61c04950932d067608fc0ee83c8847f0b6415f939b076e08fc9f1929f07960be414c84c3a7163f7a0b5c07502d600d401e80371e0e3c7414c841b84ae1066018840a882b03ec1eec2d907a6074c9d6870100ea00dc01c93a1273508fe16c808100760b0c74f8ec501f2106a0b5d30f00ea00dc76a40fb81f60a1c04280e505b20194040816b0e021c5c24982ab04321dc415482bf055e0dec383875325421cb4996833b076e08fc20c929a847f039402980a3031607b41e5823f07810ede9a88f8e855701ac0ee80d0847f06d493e416b850e4c3c0728075006a4d6404282d904320204032929f209a01ac0ee80d12446124c0c5871f26e6028a07dc2d907a6074c0b58701275a0a1407d416b83a60f4c0728085261e03ec3aa849301a201ac0b2c73d253d03ee07282d904320204032828125d20be418090c5057e1a1c34182a9218247dc863408d802a023405d80fb204a0a1c758803700ea1c04950883281f7409407d8287037e3fe40b28701261e01d4801803925ce06bc79e416585b208649508771265a0ecc15740fba04a03ec7fc828701ca0b6410c83cd067a4cb43b287690dea4b143a98709055207b403a82bf031600d405140fba04a0b6410c8287067a4cb43b286f5258a1c241548075057e00e49538f3c811b005405d808d01ca03bc07980fb20ce4564143938b0832110c7dd8f610292456a07dc2ab05b208641c082af050e0ab2046c01501760a1c04640b99d3e4adc799408d802a02ec16c82190102019405c81c5011a3bec01b80750e021c0c3b8870d055e0aa40b2816b0586024c37290a308e60f5c1fb93f5228102360e28d7305560b6410c808100ca023407d92a71ec203dc01c80750e02) (q (ReplayFast.packedGroup 6 0x40b481b86870916174426f4165a04a08640b28f83067a4cb43b292c505520afc0d980a3029a015c81b8441205905961a280f5265a1ccc9434099802a023406a80dd01b602c406980bb01323b140b28f1682e71fdc2ce4167850e4cb20b2c1651df60f4c0b3828107ba3c720b3c1651df64e6c1e9814d1e323c74220843b0d0e3c1c78882ff23e20afc2fc882282cb0a1c2044099802a023406e80db01a602ec04c8053050e05949dd907e82cb014c0d7814521fe029204cc015011a02ec04c8287010a037406d8219015a02c4069806502ca3d3483f80f700724e4c0ee93f31072421483c85fb2586208c3b282bf0dd20f64839805726f105961e981d30e8103ee1f284068133005404680dd01b602ec10c80ad015e02c4032809920ce3d3483f838101ee00e4157873f0eea062c96a86ed25ce0f5c82682852586104c2fc80b320f1026604680bb050e005404680dd0162034c05d809901f600e4204816700aa428c95d82bf036605920b3c0b101a606cc97380a3047e428a0b2c48d015103ee10c82531ec102ce2558428813308641299158811b005405780bb011a376c04c902501f63ac406c80d7206a3fe41e98165016616520b2c28107ba40ea059c0b306824f3207dc04b01f605447fc80df277640d207dc04b01f64f648018f3d008a02c406992bb057e0c9204cc09902ca3ac406b81511ff1059604c81b502e502660578f3d01323ac406c80d7206a3fe419e80b30506400c95a903a81674cb43b4921d02963e0c07a928681333cf404c8ff923f2400c19e83cd06560a0c9ce4099836605ca046c0150176023404c80b302ca365c06c80d71cae37bc1e981e7013202cc0b28d9701ae4e546f7416582ca05440b3416582a2051c0b240b38132034c059837d02ea0a0c72b8e0101be1cf46f7437d80a64e2c6e281451bde037c9dd8e568167014c07d8147016503ee0698f588167034c05980532726037c9dd939e816706bc07d4099843202bc05880b3013236bc9b18d9701ee035c39f8def06f60d661e982a383a60f120f3c28107ba397204cc219015a02bc058806501324d6c20a80f70e7e1b7c1c1837f02ce059486e81e701ae3b5402282ad0e461ce495086e502e24cb496184f50d7217848f141e79d8a4fac826416782ce079c06b8283275d079e141904d256a420a0b3c16701ae037c78b41679d8a036483f4165a736035c9c9409982960f4c10c80ad0162034c032816505020be415f82a90eea4c043988713253603dc0b380d9032600fc2dd86ed01323f6c1fb91ed1f8d059e9d38e9e82cb02c4069939b1fa216ec79993eb23f23e5a059c0b30162034c04281651b5e059c6f780df1cae05d49c58dc503ba4fcc41c8e5f0cc2392a0bac281050638049858e5c82cf0f4c0e9873d1c020a0c9d6938b0e46371428382ac82cb034c0258f5901a602c40b280850432059c0ee817501be0a8c9f98839064a0afc15488230eea1ddc96a92a5265a0cec1ac83c106f64d840f3435980960b9403d432580964db2151c04b0162034c7ba93d9267643020f3cf770bf63dba0bac04b1e9a4f6499d904c82cf012c069807b053a130a0b2c3d301f6062c2dd81650502052c9748fe082cb03ec0c585bb07a6074c9d68723029605941568f3281f7074c1e9804b0422162405240b9853a01ea046c0150176023405c80fb02ea13c40b38d9701ae37ba0bac0fb0172023405d8219002a02c40ba8e311bde0e0415787270eed05d602980d302ce3d649c581471f75059e10c80b107024c1415787770f3e051c7c7934f079a4d9207dc08d017600540588151028a05d205cc08d022202ec10c8015016202e437980fb1d8a3bec0f3816681f702ec00a80b1011a062c97380fb1c020a0c19240fb843202c4069811101720a8c15f82a90eea1cc4771821905521dd496a811101721bcc0c5814701f6130205cc18b220243cc6cb817506fa0c92046c0bb0432005405680b101a602341ac80b90cba1d547b0906701ee037c8ac91f921460a0c025821900ca011495d93e9057e1c8c05392a10dca122c96183d7228217e48f583d922991d5610c838110920abc07b87771e9a1c9e3cf83cd067a4d9232ec41501ee2124278cefb01ae419a20acf4d01ae3a1a05cc0bb04320054058808d06b210540a580b88813086412940b9881202e406c8fbb22b24e2c141915d256a428a20ac2190f3635b43ba93fd05510d6671883591b5d02e610c93050171102677d93051d3d02360c5808d08124d6c9738415031a4a5220ac2831ea11026046818b220203ec1be814b1b2d0df6973814b0506380207dc21902ea03ec10c92e725ae0afc15487750e62102497a8fe081f73bec07d8e9e82eb08647188dc501f70e0497a8841055d02360c5832501f6440404692e7274503ee10c825302e90236192818b220202340a580fa864b0864718825387020cf49d282ae81f74a7c07d939b008a4b5c11fc2bf257505d67b0818d20cd03ee7188dc5068a4e22046d0f31b5d005605d80151ae2406c04680fb050e05d47ae8253047e3bbc01b80750e021c0c396870d274e02447d98325045e051483181bb27c60f3c8ed4325802a02ec04680fb02ea3d7480d8287047e3bbc01b80750e021cb49d38fb304a61c0c3868091057e01c40a2906303764f8c1e5832501e64f8489743258e021f0419282ff05f2) (ReplayFast.packedGroup 6 0x1c9403a4f97a3f20ce24a6c797070d24de1b1896091eb244c1b1894c9047409c835818f1dfd0dfe4998f97104624dc41180c71f2e24cc36f8085010e0f04102858d0b1606dc08881230b0e0dfc46b8917122613bc1ce855720050dfe36f808b01120c2435a835f11c623b447484ef0aae142c3ea87dd0de20dfc2ea865111e90dfe36f808b0112021c2279131206e0dfc41b4937926e252610283d4926f022c044808711c2048c19a858b0d5216342c3865120520d8c49b8949129a3f844ab5029811602240438917121e244c49185571fc3113c898915b070240da4a8c557122d24de2ab895091c32384485836911ad23861b1835f11c1208e01380c71f2e050c4998823040a051439c892b12b60ec41cd83090dbe022c044835b06c223e44598339066a092c35488d10ca23dbc4e44823804e031c7cb81430dbe022c0428089010e06dc091858d0b161ce44bc89ab125623e4184839d06b60d744ad88b310460ebc17282f311a2273c26586f91ede20944e4867b0caa193a499c027018e050c49b88651f2e24cc39c8942926724dc43289330246236c1af89049fa31bf42854933926e21947cb8905010a021c0db820512663f4419a835b11b53f4635286d506c6250a7cbc085010e05240a681b6926f241401380c70286022c0438f97248a250c35a8fd10a8e1494295855f0b0224dc2778fe11276032405f8085010e24fc27384cd0d9e20fc42387a51006142c2e08197031a3aca7e8c0c707923f42812c557203713bc801d24d10a53fe639e85089fc30d9417988909fbf1b3c41f8fdd90121be434985f29fa32414063802702863e5c92289430d6a3f441af88db07aa0b941078145117e24ec19c83ad0532155c6c292609fa324140638027028649144a1836511213ce679c81971d593eee0c6818f1d013b260c98ec89f2f009c06381431f2e49144a14f9792660d8c4824f8f844609e27c1c28d26893dde10d828d04f13dd634686990a393dbe15293de845308a411586ac8f67086c147827887b712741ed841d0f6611622e3c5c70b613d8607984e49d6303e47584f5da0ca063c8114f5988d616142384f518106127c38b4f4da01e11e48054f3d850a085411e4f33824a0ce2791c0e505a2029a78fc0ef03a6034278ec0ef03aa034277dc4b9085925b6167821d05691eb61ff92148e1717642fa445787f60ffc4b6416b82d63c8c2508f1682db15a4229416b892a05aa009c61904fd001e250863f05ba036423b80930e161dc43d6845508ae001c009841302da0aba048d2f701213b8e07a80f91ced3b56085926e9d8b373c31f8dc49d63018c9564e3180ba00ca6f7c5e50d8a1ab26d7c2db04320d14989826e9ae703143374d71818a35b613c8d63803a01ea6a9c1d7020a050a42ec52710af12dc216440f8962103a424c1bd255e04c2420c38f0569105614882fc833f0eb4047847f082a067a419c0e5014d208e0d883d490030ee418b83908f832e7c1d48b3e8f5f0eac51f47a38ac61b623cfc04d00f51e6e2a488008efb0cfc7d547798bae17ca3bbc4ed0a92142a3bac6e10bae4a223afc12306691d7635283348eab03fc0c0440f87ce10a2202c405003e103a3a4c4cd0e8320d439fc6fb0cfd039e07380a68e7b1f7441b47398d7e1b52395c311072d1c9e3d288090e4717c434c85088e271e9428446f386220cda376c13b0dcf1b1c2a246e5861e1972165d1d905951a7e41a881b0c89198618783368cbb1b1c09d83548bc30ac41cb420b84160f522e8c7ff0b7916ee92687ee8b2b1d2c371450784961cba27ac117033d13c6158864c89870c441c844c189de15c2245c38f25c110563e787488827020c2508716881307b49f7809087ef162423641cd839a070c1fb41cd839a3dfc0e59028839b07240e281cd1f090fde0e381c51f7d0ed6396870a870b178c3254383870637bc06a8ec48707036c06b8d9686fb1a14257866c864b075c0828180855b15ec8e74253867e4a1a0f7c09127de07ba11fc10b0622060205cc0eb00a202e20f3c1430a5605820d7c0ff039e068c0c0417584aa095c189833482df016c205416589720fc205dc5eb26bd02b6056849909464642056d1ab092e464a046c6130c2e1ab2022c3eb07d21ab200ac0bb002a034c05880af011a011471180db01ba0354831912f1dde1d7480d81651eba0a1405683d303a605bc2e7818b042102b614282151eba445c04c8fb306560cf413387690f1e0dd42ac814d226102661a292f50e66099a022c08d002a02b405780b101760264831804501be44bc06b8eef00964eea022d063203635c40328f5d23f203dc0c6909f042a0114156832b0e461cac39c92a10dca1d849b0817109ea0a0c10a826704d2178411e8309073e0cf41a1869f070902660a880bb002a023404c8eef01b244bc0d7901b015e02c47ae819302ea0f4c0e983b502df03dc10a82ad0e461ce4950816f2752099a0d7c283213e4ad489a4175811a406c00a80b101764f4488b834525ea1cd437a8267042a1b9c84f409982a202ec046817520363d749ec909f008a0cac04c818b055a1c8c39693a727a1026610a814b25ae3ecc15f8099274d05d614181658e7a427a04cc23d0ec21cd2046c015015e02c406980bb011a036c06e80d501323fe481a8eb102ca1d7479e4165850e02140b281d3107240cc21a843b2076))) (q (ReplayFast.packedGroup 6 0x22c04486a10ca1232e2c1899a85930b244ec432185920c844ec48c99f260d0484748c7846a17da462ce9b06823b7a190c321248a262a438c5d723c5217e42f8ea108ea3a6a42fc47708f23f22190c85f0641219e0dd93e290bf031c1e48948871300a413f885f247d0c86289893106fe03240638029010e0c842d583890d7a09fc4388867133605a444148c19f7e0d0487048679f0a0d0480a438986fe24c419083890da6217c36a85470a26032406385ab10ce21c64d885931335219e35d830906fe031c042886710e20d0419f83c921c121c627686df017e022c04480870a3e3e147da87e3054a0b0c41888e91f36175432982992209219e75183411dd1217e01482770c5a09fa1c4c5130192031c2d58309010e231c42f88c5074205a427785930ade3e1419f894d0fe90c8628988e30daa151c49886bb06121b7c042802b003202242c284070642231c438896b07f6023c2768f611dda0a944d243218b0a144c47186d50a8e24c436f832110be23041d084ed106e1f7446485088643161428988e30daa151c35d83090dbe0e7c1c483210d561cf44654389873e1b7c045808909da20dc8f187dd0baa1ddc328838886430e7c36f86d50a8e009c01484ed23c620dc2ea87dd0d5a1ddc28483210222219a471c0c9018e022c04386a30b621602433c837100620d43bf808b010e0cd419c86ab045e16042c885bd08f60b321c4c6df073e161441b880310ce25cc08b82a511c63bcc1c448cb89da15243bb850902220cd4465811707f6219a465c3fb11c521e62b186d48abb157439c42c9859224c2436c20f02b515ae10783d485930c241bf88d31e72232c045808911da160c2c4856b054a0b244368867089e3d8c7d942c986120a941cf86df0dc60e243c082c9122515ae4698f3906fe232c47685890b060c2435a839f0dbe15ac045808910da21e4277899e8ad70c241cf86df010a021c2b5897311d2023c74986e3067e25322b5c6b5011602140448029010e19442ea85e304fe00544b3808f10a6478c48088050ad6263c4c6c4010be1259e8f184ef12cd240674983411d5123b618486b5073e1b7c045808910e223b42c2898d09de05a448089a5133f19442ea91e292030c241cf890091db21c4184839f0dbe0dfc042808912d6023c1af88ed133e26941528e991ec70cfc47a499f81160224328899f0d5210041998917845e4852465c58b1196245a7b0c08b011219444cf85d5080220be4178f5f8fba14227a3c6f9107e156c36748cb810a021c10281b70b0e0444091835f11950b2604782c89e73234c2ab8f390fba3d1c34786b50a120ffc48e4f478aae0e7c36f92609e8320fc3674f39873e1b7c41b48c988022322779c08b010e04440c683350b7e1aac2c885809d6f031c107899187920f524b0c169070d24ce7a1818f1cf5244e433816912cd2406152838891d3240443c48cb873e1b7c476902511d122f6277850a90b748d42854829854a113c88b8fb3068a434a37fc7870fbd0ece01b807486ff0dfc01380c702860ecc2b089d88767031c013814306fe0eca1c4c6df0dfe0e22228c82910690ece39c89d886ff0dfc49988cb11060ecc42d88bd075e11449718912917b220c1d088bc92a320d449bc80d0be122f61d786df0192022c044937f08a2193c97189cb1e8e1b8c3cb8389054a234a42dc3b312660dfc465888307420ebc42d92e31e8e0bcc48988bd06ca22e2489c0c7004e050c045808702d2254245ec6df0116022445e888f106a1b8c406879707120a944e586510bc6247449088e1846a1de242dc93308a2232a1d9c8cb12660ecc176845192c224c21d9c08912660dfc465888307421b7c064808b26fe193c48989371336272c1d98991106e1fcc26043b3810a022416b82bf07420ebc36f80bf0116021c81e8451089e20d437d83b31e824b8c47043b38112021c81082db010a3adc0cb803f1ffe052c6f2806101aa216c33c83b3124d264636f863f0dc61e5c1c48309126124de044808b01924dfc32780c7004e050c042808709ee160c2c28581126e3d8429590371d6a4074822903f0c7e11dc4b94913818e009c0a1893306fe232c44183af0116021c0b4891325c625464cd89371de613dc2958580926f160c2ab89b09227022404282d7017e2386180824b11c1232e1bf88cb1105243e9bf864e91eb1b7c1cf8f6e919723d449980c70792232a33dc8350df619ea480c1691321232e97188cb07421b7c01380c702863ce40f2820f1e8e20dc37188030f2e0e1c0b4890f06be2402487c08b010e245c48984f70b0216444a885be91970e8436f808b01120f540a2833506723d1c354822f0ca2232c1258835101a24dc2f985d9121d24de48e83651141232e11783a10dbe00640148257053220d4371880d0efe1e5c1c3893711962324756c5d90be524de1d082cd03263d8a487c92306ca229a485c24b05ad23d649980c7078224dc1bf886311c20e8436f80bf106e1b8c3cb890b1e720cd410883030b060e1c0b488f492171fcc3ee8933018e0f0449b837f10c6242c0428087022205140a48fbb0b06162447a890f02d213bc2608f5f1d593eee4a8891703d641aa79cc085010e3afe75f8f389ebf11e42874f4786060c24183833511ad3bce042808907023bcc0c98f5e9d7f3eec7a381931d7d25861d889609e733ce47fa472581aa) (q (ReplayFast.packedGroup 6 0x254c12c88dd12aa0ffc20b90aa9153146444f85610b560fd4037806d00d2009400b83671146245448884cd124a18a448f89190816105c1ff8f611c79228e28c85610b561b442a383f500da01ac4c7835711d623941818317099a13b446c88f70dbe18a447788f30bae1fa244fc5ab0a1a14641fa806f00da009400b889d06c2253c266856112b2252c31489550816254c20b8263131522762d585190a8e0fd444e85611152227c44b88a312eb0ffc27689cf24b125c603580690fba200c3bb85bf129b04440f281588b5716ac1fa450d87ea14342d5c6d3129a3a8a286cef302220fd428c8f390a1a009400b840b019a032c03780690ac225c431489b5098e0ffc4ba85850b56391421c917692e314642b08ef302223ce4286854712e226cc7b1898092e33bcc28c856102223ce42868025002e102c1fa84c70a32151c1ff85110fb61f54406923312e2269e2eb85f0930713b492c4971930625c428c854707fe0fd406680cb00d217c47ba84390b0a16ac722450d8a32151c4ce89a70ac20ffc314897b134213b492c92350a193ce61fa85191de604442a384cd133a15841ff897b09da14343ed87d5101a48cc2f88f7508723ce2779cef307ea009400b840b1b553e164d389c1130e3d8e2769259246a1dda779c3cb07ea3bcc7b183f500de01b47b7c439087e3adc8734f6380720374365806f00d6009400b828700ea1c1c3c783770682102c21c843f1f893d8614390e69de714642b08ef31e7303340658069004a005c2d8840b1c893bce1fa80cd019601bc03484310b6239426d5c06f1b5610e421f8f649b5701bc0348dad086236aa454c62d0c5222a2774c4cd12493ade012801708153a8e0378069234a3a6621c8e6e9cd31afc36945198a320fd403780691d4639a421c919e91531334454451987ea3a8c36a806b00de14f43608e990886146274cc911086e3a624c7c6c11385237646e823712a5253606680cb0d7e16c228cc06f00d601a47348dcb0a3239421fac98f00de01b403580691d4614f41fa8e691b96386c72883410a32494c48843f5931e1b544c78ea300d601bc29e80cd01821af436086d907ea3ba431784e71d6e253448f4ee9912e222c45184171d310fd606680c100da0a1c1fa91089d47033406587390b6104ce13787330265267e06680c10b0a13824c7c5611d46267c06680cb00da16c475b898f0d0e44224c7c99f1d46032c06685b11d6e18bc343806f00d2398c8cd8287131d3ade2fc80cd018201bc03684e70ce244248cd85fb23753a8e4cf86d1019a032c060806f00d2009400b85610b623a8c75b84e71cc6466c205843523053ade0128017004618bc31488a3123e26cc20589c307fe0964479823721653a8e06680c100da01ac0128017129a139c31489b308160ffc87783411f992536036806b1299267e2b085471d2648fc751899f123d3a8e06580cd0ac216c474c86d30d7a271420b89889d3301bc036806b1fae0d0487c4e938d821b4a4e9c2cf05f1273e91a8508938f0bb412b49c380da01ac18783569363105c87d499f922a25cc488498f882e225a4c5c3ff21cd261646285d08fd31adc3f4925892e713b492c85bd0ffb48cc3fe496780de01b40348025002e43d470b8435081643aa4a6d10906823f9249fc01d04ed192632386490c3924f610a893b85c209a249ad217085124c630887b2924f19a42f1861c8af715ec9374923a4d609da0d2c06303961c7a071c0e3034a028a490c4f907de1ab248ec2d904dd1e563ca87f30add244e40d87f0920b01b413c802901a1240641f88090be123b636386ac91d30ffc46bc5d90be1234e0e9932a918b155445cc3ff0e4d141634c85050be922ce412867e91430eb445048ab8fa2203a450c08f112320d43e7847e903f4a0440f488f8342490c2874865811602249b4463391720b243198921123a219404280890ef208bc16b48658592223c31989211156218e404866d904a19e2319c9c704c60b24319889110c60b2417680c90cda2194319888f005209dc1bf80c70056022435f842f0792228436888c5139622cc32b90d6918b3e8487290db21be195c28c89849167021c1c0877d13163df428c900c9143022404390d5202e0e04871486385da218a448c2ed11c6218a447c2ed13a5218e31a86d28c670b24176863305920bb4448802904ee0b24176837f0116021404488b310c6223c462865111420b5c32785d5045e195433c88cb0be5231645280c9114e19b432b8fef0682444a431c86306ca2482431c865118a0d94431891c9197201441348ab8116022432a86570c9e248a431c8cb07420e7443188ab11ad232e36f828324261de2462c02904ee21940638089010e2312459c02904ee21940638089010e270c49588b304c6231686a901707020f2487148ab82460e22448c9cf124e0d9445548658592241443288db05ca0d74448486585922414432811105ca224449e836512863adc922893b126a1ddc3ed880d110608bc1ff85f69107021404482d690cb0b240148339045e092c13b82c905da24fc49e838910ca24141bf80c9017e021401580191d6e24ec20584e7099a0ffc7b38d7b118a066c90a4389810a021c10281b686431aac19942c9928e24c419082c911a6162c4418389018e232c0b485630daa238c1e488e9054a272a474c089010e401c19e901891c7) (ReplayFast.packedGroup 6 0x4dc62ec86db12a14db631486d2a6d303cc17c5367875a2c8a9b2c3ad074e2c5a9b1c8050be14d7e18b83b907254d7636290728597023c165535b8bb2263234ec80f10221e1c3ee869d065d4d661ad8c228d3b1a7428753579a96328c1b48be8a6ab1f7428853538d6632229a8c36515294d3e402898ca6930d7c619533d875629c299dd33b0aaa337299dc5491a491cf639e8510a65313b48015321880248aa98fc3171bdd4c6e1f384b108d54c66551836117154c56277931389da3342988c317077e0e42985c6db2613176496453058d7a189a980c6c30c4d4bd635986b518314bbe402870aa1f3033c1e344e98b7e13a43674a17a1f2285a975c1390a794b861ce8c44a5bf07641e245d18fda174296dcb9507362e92963c36906d62b3a961c01f04b14b06016926ea57f0da464550dd86d2437295ec36716014aee0a2853ca56f13e401952af8a2214241958504a55b0da464d5121a2422e9a945d28b174943fe0fc80d08f5f0e743d74b99a1fe2e62953c50f253f1f74407529b8d8a0d4a50aca15074e2ea294cc36b16154a5e1aa929583ae04140c1528f81e2139a945c36317054a261d58a80a50312d43375263924211c2926c595034148f62eb8950a46b13344275223875629da910c8250ced486e1df8354a4170b3c14f51f78d7a1872526c3ab074629328f8c36706b62ada8f1c1fd07a947762aa854b1781476627d86aca37713bc260923d0a11464627d813f0dcd456e1ff8727107d456602e840aa29b20144744c97992e0d9c57e51418aae144281bd03702bd44de01182bca26b0bac06851338d9e1acc5e55131822e1dda897c3ff245944b621386269d63152408b81eb1d621dda894c1172005445e88b8c9a943328641d38baca24f28741d38bb0a2430d8c5c2511786d234f2884c11714f928d61ce83ab14693086691835f184121260318848a20307ac42750ff873a0eac51c50fd87560e8c52850f987560e8c52550f3822e29e2856d0ad171e0e8450550ef899a19fa50bca17074e2eaa872c1eb033943761af8bfaa1af088c15e50d383d63292863c1cf042143161ff85f48d3f1b6c2ec869ea1870e741d583a31461430635a8b8ca16f2e5c1d08a12a15b0e9c1cd8a08a1470d8c5c64b9997320e8450b41ef81ae07ba0f3c1df03cd427e07e938e90b71acc42d479d850e1e726d7c1c91b5d026616f8098a03b12fc80e49258742498a48fc91f12493cf601d8f3ca11f03649e045c783aa171a129c1c904a50a9e16d82a69087019c4214fe180ba3f822bec1db0af9262e01f898aa10b0774994441581d61052096c063025920ee075883a90570354415457b83b615ea4a3c6df128d0ab60ed82aca10744a489184351c49420625b93b6a0f303940545073862e0d4a833c62d247d418e016801b04b1413610d827aa08b0d04819503f8d52188a81ec6ab06ad40ee1888392a0730a3493c5037a7ee0582819c2150506099a816c4bb03c216ba48ec219123940a602c812890b713b442d4ffd94be0e8462a485b9ffa153442d502588021c2a7fec54d09da1482764c3ab075a2c824e7c9cf1d923ff2810c6b70d66351a80ec43913692456075830090430e5c16792288c4b189473288211cd5189648a8624a0330ff4661501588023302048c0370121218e43185f68af704342bd47338e6604c27bac0f9031e035c7ba4fff842a0b7c1334fe185320b3c7ebc21d04ad3efe0ed87548813179c01940b7816e02c40c782c3008210227ddc39707913ed6304873a9f67088c15b409181aa024403a4f9b821a15fc9374f8581b601d27bac1bd079a4d54129457d896615f42d74f638bd2117c32549dd93ba3d8c4fa823713fd3d8e1198235142527764ed89e9047227727b0d26b04f1015e02b80a29e73007c213497b8aae15344bd493b8bf624ea779c0c1002e4dac051495380d6254c21a84391f913ba62188e629d6b13bc2844eb18f4a1ffc2e04ea389d615126f6c7a52459213e42785c09b4f065c6d2c0d708111ed63da841c939f065c0c68eb4825f072c28d812e93830ffc2a59174936b45e421f919c9367032c060858d2629268601280170b0a101a4cec2e105b244b24c5c19701ae024a475c025002e23aa4b8cdeb1be210c46f6495980de01a44aace531c8e10c4732495380d601a46e0894f8862371a37bc021002e04a2269c6f709a51bf637e86ce92971aac3528544927307ac2e04925a2f211048d0491f886a10ec8c44915887610e48db48f78bf624f2479c21904b923be16c92c291d7162420348e59ca610cc72348dd837a07d246cce5708f23662454d071087241d2312d19d08864682310c6250d421882451c1bd1fe5227e0e18eb0913b032c010858d030516ae09481588a3314646d38d87031e369228cc5191b1a064c6e84519832e06346c5450d847217da1fac5ab0a32151c1fa850d0c5a18bc44e889f0ac2228c266897b133a25d44d048a3804a005c205806f00da01ac4da89c1130e0ffc20b8fc50682439a44fcee91229227628c85610b56143431686d10a8e01b4035835711460c0c18b889d12f626744d0893909da175c36f87e8913b14642b083f50b561434317862d0a8e13344da89c1130e25c47c283ff0bae203c19585f48a1b14642d5850d07ea01bc01280170046227c2b0889d1152253c483894b099a263c4ac86290816))))) (q (q (q (ReplayFast.packedGroup 6 0x4bcca0985570316176494e9373179a23ec47f8b8d218213bc35a883f107a4df437887a507f2100c08c52f398660d7c5f4529da7522c8a91ccaa506be2ada8a6cbab0ae2161ca099239152a45349ab50a3a1460d7c1b48bfea473497491c925199460d8c61952398aae504ca269239074a0d8c59852398bb22ffc35a9219045e4f7a54ad42515292eae2b88d3d0ae22dec92585710e522fbc9848d4a968b2fbc654835b187126160a9946890371b1c933481988024d5481247f189f237ba3f2d35917ad190e94f8eb488a31faca2042c188a219e4412880910323ab416086428e171b3c8ef8eac8d3f08e49cd456f8fca15ba322d29f0e1515c63228d1b0c8a349492286450b0e15c49cc924b0db617646808b6717b21fc41d488528ae3161c322924b130a163434f83170db634046718cb509e6213422787eb0ae11a7e322924b1036324a2b8c571276e1a7a4c2cb4527d5206e612835b17b11fc66128ce30fe22f62405d4451a5119169228bab0c8a206c2c3837b0316504c1e58ceb1a0e164c42687eb10164bca40dc6451756161c1bd94130796062c42687eb229a342c67c92f30b26202e42987d90df21ffc2a4877724a216f49b081bb01be4a723f8c4f3060a1aec4054645a48a1912370c55513091916322924b16da0ea45f0464597564e64a07924b0b1a1b848f385d90c8a0ea45ad8b55166213cc22783050d7648e48e446458bb22f2c5918bbf089e47243f787f1100a206c32282c120494e6e9cd8b22a81f161c925940ea8db1524990540f96ba0ea45e651e7a81e2fa25d5d2450b0e16345d5946d1a0e32f469c8ceb09e6164c8f3546d975651ac9258ba7974e0e9458f4bab8b0e504c2c6924b175651d441a880d28ee51b45f48b7707fa1432a36c58d249651b42c38bab28ea504c41a880d288651de5df8cc716aa08e47564bab8b1a492c5d5946ca8eb0e8c54a5473851e1b4aa38c059268951be2658740a8db161c9258b5d179a4dcc68546438bb2190aa35c3a307522d1aa34c1450a81516e3c08810930b13344c25221899a231491054038b264bcc3f2c7e50a3d4ec6018850091af143c94f88d688fb113c23e4baba8b62eac1ff94032761516ea2d9443168215541ff83a92155519e2aa93caa8731004a1c546588023ad4a31d29f0bed518608885470a1545f629f8541096e16ba785c3fb230245f423b8f0aa8bf132423e545d86b62b22a2dd4431741516606285b0a89b20dc3ee92610d1e5132a2bc0cf09c1512ea2585bc8ffb1ff42df5455a8961702a29c4f90d5951463ec944da89a142aa27c7eb0add51360888334a48f0fec2638555248e3ad2a25c803105951261fd8ff8a88f0f1c1c954458cae3482394c6db1a950c3635986fd24590c2e1fd922c8233142c186830b0e520462a21c4ef089e15541fd84c70a1211f43e787daa88313bc2b7440d803a1032a1fc68f1ff1504e36d9412a7f30fec65a5351a7f22ebc1d28b2096fb2df41b1935096fb2a4c1b68b7ca87b155461150c1a1821b3a566c5590aaa2f5a55acab506b60d74566543b86d20dac1af8aa8a87313b47fc4ce18aaa33822e8c4cd0ba10c7618e839099c315646705437884e1882a1ac06b00d20572670c54b19c150ce35a86b1185d174697985930ba150c6337861ca85f2f342c98bcaa6334c645d74a9597620e945914a83952a0e94541542d81ca0bf29d1d3a3176150ae6a9815897fb0e4c1ca808906390c7e043808907290c7618e831f00652ad655a836717f950a635986b518192d161d18b44a84f0d7c496542587460ea45a852b380c64aca839d35f1002058c7d992f320e61b1c3628ceca8470ee48395421895e139aa0fc3b9129150769ac835f06d22fe2a0dc6230c3e506625c8426a82f0d7c60e5381877220043639380a82b18b436954138dba342aa08c561240f18b4903540f87522ddaa06c239075248529d8c55521571b749d848cb919619fa7c9d0ab0a363e4aa05c3b907a950260a983d4a80f14743f2c7e50fdd466e35a8c328347068c0c15183a306466c21a8e62a8070e8c1d48b4a968b0ea45a24a8b847208dc5455401984a0d6c64953ff8f061a6c19753fd875228129fcc3a307522d3a9fac6c50bce1ab29acd35919214fce02980e501454fbe1b68a98a6230c5c98880ff072d4fae58e83a517494fa615b8396a147428c5d853e78d6234ca9f1c3ab075227fa9f0c35f06d62ac29efc55b0be64f668ef86cea69f4d3c42953d1862e1b0435653cf862e0e629e6c4ed27970ffc9be4f5f9ebe203a9b2c58b26c9335627784ed19a94d960c1839694174d944fa83a514154f261d183ab075227ea9e3c1ad05ad4f0e1d48836a7830d7c61653bf88023fe29ddc55507fe14229dcc3e122b14ede0b182a1072d4ec62778ff8a75f0d7c59553ad88021c9a9aec3b904e64d7254eca9d06ca2e12984c3a904724c229d5d37316cd4ea61af8b30a74b10049bed37d0fb614229b9c3a926e54e8e1b68aa4a743155c60f539f8db64532988c317072e4c440c15355a6aa203a9cdc23715214e6618b880107721b047d98352a72f0c1435c86f0a72b098c84d5393862e4e3e36283568aff15fc356538d8d8e04ec29f53878d824dda9c1c2f501a14db6362936ca7033ecc839514da29a214a9bec80d11ad4dee02a80aaa6f31a9436953778c5e1b4a9b9c2392615) (ReplayFast.packedGroup 6 0x41401951af893e126425391aea1df47c4877835d06ce2ffa877cbb106c22e32196c32d0a1d3cc60e78180931749ac13d41678682059a1dac0ed00d2078499c422b85720ad4115864a825b262c1da812c9e57191c337490785d2096a300c2630c011f7e3d287b8833b26240ce94ef08ae23f4036806b06d20d7c79587df120d3cae35985470dfa539a6d1c5e309e106764c494eb033a008400b93810b0e04a243fd0ef13a106764ea806b00d2056422b89ad00da0fd447e819d12ba0d6c49687df86ae0c5c9be419d83ca01bc0358069040a21fc1d581170eee1f7c3a5819d03423cac6d1851b1b593cae037806d00d6035401b92911e623cac20b8287138a419c45a529180de01b428d8f57050e0d0494854ef80d601a40ae806b00d2008400b81290362057a22bd4ef13aa115c4ae86c111fa0d6c49654ef88ae25741b488fca9db1b1c4c454e580da01ac1a85427860e0e741c34457a84e115c365856529c9539e4d6806b00d21ddc088811702b2081443f54e580d601a4010801702ba53940af50db81ba170228ec4ed0a3926d619f90da88af2754a1383f529ce1b4422b938092b325644da901d086a461222bc06f134216144cf895908ae40748c254e78d82032c03580690042005ca7390369f8701bc036806b1f863e842fd8fb8a9d70fd44ea4fad867e0cf47d654278d7e509c4ea54e9822e1442a13c8fd0d8e509aa73c15d29cb081409454e38d8e270aa70c6b50e15537e036806b29bb1aa435083568de30c0c3784fd19fa21b3aa49c6c5138526a61a0851b21cd25ee289897b0a9226a2893d25704b143f687e9126a1cb0e9c87253c98b22524a505d3c91415536e3608878a4070b8c90152ff859e4bfa7ffc33d1ffd227e03f889ea9b3016c07d54d784960ccaa6ac05b080d534e0a183150669534636f83a10df1533e1259218a99b19cc34454cb859e2002a64c64d23c2189aa63c91f1cd5531609f8541291214faa34d43b28d1507609a835681c30384053528ba83a4a2aa15d42b036d530e25484e0a9831b14311543d8ab250f2a5fc66305795216a428ca8a97b074c0db54bb8182033427054b989f20fc2a29c31710354086363945296fb40845be54b7857a0b5a643c54b190d52d610d881a9bdf0c3c6f742a5854a0b1aa59c39b162952c636f86db18e1316e36e86df18b552be331864ca3b31b0c8ec54a3a3c2528aa56c08701120e5aa55c12100bd4b0696082b4a933022ca4c54a983c20e4aa53c4ad0b61529605f82f8a94718849b0920ea86f4d84a1b54578186515aa50d06f22c616e48b6549f818a0be2847c043211d527610e82baa9370764937549987c200caa4bc39f073a2c8aa48d4911a5552561fd8ccca927127c05654919a963334a218d10a91f50cc93042a98c7e0aa2a46c3ed08d1244e0618912a91709e440d5489896e10a2a3ad47516f5521e28d889ea90b31dc1d88c38a907151c29e8ce091db0c3c476548186da0d8c55b547f873e0e94624547d8d8a50ec356547ba89e1d7aa3cc3df289d4fbe55b8ac507622b3a563d3ef17460dac563547781860f12a3acd4b054a31da74cd1a51d3246e2a34c6c723b1516e15a8650823f047c019544f86260c54019543b863250ea9bec06d26f951362aa8b648a63077c0af45258a621494356544596ce2d742c98b5aa8770c6c019542f895a1382a12cdcd0a36394aa11d13922d20e0482153ef86d24fbaa0fc4c70b81503e2768ccea70326b44cb859313114b1e9c092c716220d9c6545403959a0da49d553a98ab24ea29fac155036d4fae09d8350a76f048c19c53af8d560d4a9d5c5590aaa32429d4c5551a554e8ea1986cea73713248e14cdf8a96337a9ccc1410dcd332e2638cca8203040408186aca1ff07542d84203840643fa9c0d3a317dd47c655291f1159d4c662639318a6fb01ac06583c506a12df63588cf2956b2df455a531987f615548c04ab5956a4c625bed43b16f94dcea1388fca57f4afc5e653618d86187a9acd227098537067e48dc108723f129a9c6cf06d24d4a9abc58b02314d2606183c6a6132dc411c8be4a5e708e411b8a8ea55b18ec30e529d8d4a1b528f3c3df0855334e27784ed19a5437686e8ca6a2431b1430f50dd86d22fb2860c403066519163228eb49843513c4264baba8b60b32489c0c50b65231e1fe88c68583195c16045719226474a08cc1190ae22eac18b8311184115c62b8941f02322eac3af8c21a7822f822b8c5711756046492e8bd3a55a2f82418c6b319d515c608c8bab19360d8c616456fa1ba448208cc57102320c4418b856f106230845e94831975615bc08c831710624dcc9d748318ade04641888bd88adf04642b78831218215bc2b88d4aa1830c5c9a44831823215bc1888be88adf15bc5d585570b0e2eac08c831706220c0c2ec86db179a2e3427786b5106220fc860514d85e2029a2b7c11917560c5c18893732539046608c856f1a4941ce36186ad08131794204456f8ade04649d5483da7ea00ca3f5c553178115be08c875f17b1100e123824f006504665d5914d0aae1d7c2c3941302320ee42018d0b23ce1be4426883f0fd64994839440382324d7c0b188011f660ee42ab840316ba13bc9c0835128462d6c09586af2805100e08c935f02c620047d983b90aae4dcc5e684ef27020d44a11942f179604ac357856e8233)) (q (ReplayFast.packedGroup 6 0x3a040998e79037a0a0414192931d1e39f405c80eb1f3601ec7419599067600741ec82790bf2567c74483b51d1a146c133c7b50261026604c95a11d1100263b492d5243a1c6c004928681330cfc0998e79037a47ac73e821505060b7c13380990ed239dc90e81310a26146ca5fce8d03b61714a5351eb82660ebc3b98e8e84df52fc8f541339d1e09bc07481331cfa0a54ad594bf803e01ea099c29d02663a04074815700a201ec7458e830296007c73a8fb503923a4421e8e892b5e47a2137d4bf1d0904ce099826ea5a3149c2e3426f853a01a4074807b00323c7a099c4ab2b663a22005c1c900c60d14005871b25a24b54007826e801700240058132ab6f085c16c828504d156d621c8e888af7182c7474347871e15ec03781e1096e4cac06980eb1b0e0d1c3ce8e7c868f478417394fb1f1e1b141a386150d5956ce05c81571d0656c621e8e8aab5f144c17095af1d1e4ad48228e7aab5f1da490e83410261565e14080ed27da565aad6c04f2b2d56ae3088d71085156a62fc86710d063a3aad3c06901d60342ad2c0f32b463a2216dc08105b61c6aad1c43f1d0538c61f28e30ab433a3cacfc43101723a0aacec14f1d150f6e28d83da9ac703ac6b1559989465664746559b88663a0aa5fc0b91d06055c2198e8a9f370a4449fc93f00f5196ea7d834d0cb63e6c73a465b8e6a1fe4a7d8f8f0bf2088c06183bf03c20c0486b8e8d0cea52fc31e8e91094e196a7cdc33b1f360be415883c503b2566a7cdc33b077a0f4c1dc8e791f3606f47719286ab374a8c73b48f3810223ca001c71704ba1c040018f84ab33127424b8e871d12022c1da5597850639eaacac5fb07b2129420e5331a6621512721d5951c8610e48c05595886210d47304c598db6316288bd11717c1564e0c780410b7207ba5c7d583073e0e945c75591993e31b41d88c2eab1f30b464d83b118d5563629685230d59562e5a88b3107622cfaac4c5d70bfd561e5278117175d05060a095858d8e14faac1c3a307520e745994c598dba1b7c62c479f8f3e056aac0c4a301020b74a434d31a02a34c2abfc01f085155f609d8564aaf7014c094557980b604a2abbc21501310146028807aaaeb0f84205557382fa40ea880c3a7220149ae331926aaae3426c1448e1c9f5b3eb4460556f872e07641c84b2b83fe174a2ddcb83165608e460f456d89de16ec2b6556d82160602ab5cc5518320ec46445569831e07ba7bac4390862391a4b1d04122c63f9c8438f751e41255e2b185610b51106600e8418924b258c263898107fa461246dc36d12ad22fe0f58924917722fc46d839f1175241e48388829e7f13b42a6850a92170214044890a939f273c79f556785da52b408c86a92ab522fe1ce83a9117d241e00c8029120e0962ab2c08b0112021c2c086a70ca1555e3959556aac71a94354861caabf023c23f53cf8192022c044858b05e60b94164890f02313fc60638089010e3fc41e383949fe30224043955f279d3cd636086d6926724cc79a4f439d723fc40c98f42aac3064c75d503f8d4a40fa3aec75d0da5557e063955d07894a4e05f9292aabb0c5ca564ec59d8a36f2aadc08b0112194270fce0d0c7e387aaacc31f2a85555e17282c88e570224043872aaaab13dc2c0555384964eda89bc2d7226e4caaaa8c2d72a9f0394052554da432492402c952caa97189c907864aa5a74b4c0fb554985a24b5aaa3c5b9038207d297bd2f7105555163138630aa870bb41645541841e15928efd1df0ef154fe0a68354aa7b189c31b4b1d95362f3c11a8b1c95172a2c5af823315e154ee0cb89dcaa7305ec9af553785622002403c8070be154d62a08ce0aa67155468c5531840a0582863d0c70725547ea8f8688a6c318ec9b0552f8bc61932a96c2b10566095aa95d20f260954a63138923068e1ab2a93d27904ee089419942a5873e0a92a92c7271e8142e6701843b2171548e1898332aa43132433f5469a8d200caa8fc4bb1e39547614488cb0bed52a60ed94a8aa3713dca46406780c2018c0338dc2aa33070c0dd8db6a17f546485f849b2171546624b84a5219907ce2dc81f2aa2f1b1c09d854081c3160c2c581828097012c07053d991d215649ec5237a45613b491b5515827605722bfc57f072d544e25d866ea95f178ca5753d58cc60e129d7c197031a3aa2136c2df04d9407e35193ae9fef020403f901e9e9f12ac2164f498c5e1b62757ceaf032606347604eaf9d5e065c7fb4f379e6e39f27a2c66f27aa19c279fce8b1e7e063c7a74f3b9e76063c7a44f379e6e063c7a255119d0610cc742550f805e050aa86caff154608e4547550b846608d45ef4b1396262e141198b2c962708dc11a8b12aa1308a415a52d3a5a601d2a83c1bf1efd541607984e2aa0708e4a7555018186033c27141098212050aa7fc309070d3aae040807f1d554cbe0de932f250d53f60208092936b0d044da4ba586c20d745d254fb844609da217c4b107ce10baa7cc255268a53de187805906694c7698e867097432e845fb836916fd2e861b1835f174153d609d815ea9e753bca1d881aa6f34de419954f1a89e00cc08e8334a9df17942118622a96b0c3ca45d4b5291553ae7ef868d0d164b229e2c6ab0d4a14fa1b8c33d1ffe4f141b854e78d4a0cca99cc3ff0ab24a469ec85f6a4d7178c30f51f180ba52625fec06b17fa) (q (ReplayFast.packedGroup 6 0x18e2fc8e8f0526018c9998e8880c717e47478293001a241411382250551002e076826e80133a3c14e81331cf2002c7448051017a39d40de806301d60264748849b23f201ec73d801f016a3a14ad58e7d06820b840049032816b002c134409980163a2405a857a801702f4099815b017a39d40058e8d0b363a1428d829d01321a1c31c92b51cf615843da8aea817b567429b8e89017a166e25580992afe20ea29bc0b91d0614dc2bd852f2b6115ee05c95a91d0514de29b814f017a3a2a29bc14f1d1614dc74480991e9d14de05c843d1d0508967478293044a080a299c6090c6113160788681095e4bb2252ce8f09031a0425780f3076b138c2c484e6868f0f4c91d434583823d42171c1cb0f390b6e2519486855312ac74442a78c2a186c3564269ab3e3a22113c2671d0908961348225044e56347458031003a10a406284431b0e0a5403d4269806210aa0dfc49b05c61c6a0b9c06500a20a1c19e932d25aa0b6c0df81c91cf239d40a684431d1502d625c800d2b4e006405a4099826639e4079829d00163a340e0800d00d24a4c96e8e91094e01ec00f80b91d064ad473d86870bf2026473e821505c20a9c74284ab23de109cad685b50a2609a40b98768854f002c7469597086624ec745876d029e1edc73a851b2b290266006806901e60a7494992dd1d22002c74684a700f6007c95a8e7b0d0e183c7cd95ab0c760cec3b98e850daa026473a426d853a0a443104229879601441e98e7903821bbcaa3422385ba0aa2005c4ad01da002c74585c509ce1a1c747400b9d1e002c05ece850172566a005c00b003e02d641d8e8e801752240058e7d0c223a3a005c4b7084e14dc73a85330a2652242fc81331cf201a400680b51d1202f40288e8f0c0a182442a8e9105c2227c00582231cee3a04ad68087071a51f41e44223a91217e425b84270a2614dc73a81bd04463a0402888f3113e39fc1a38e76817b02d4744849b0179088e1a2873304d902d625b84270a6e02d405ece911f6a3a3a05ac1331cf239d40de95ae801b06e40068e7d04523a2402882231b0e04cc73c80b51d1a077c0f081db1cea3a0473b8ee305be0d1403f92a9098a120205ac2291d12088c6c381331cf216e424c8051001a39f403281b9016a39d40ee81d71d0239dc16f807f017a1d4c1da40b584523a2424c82231b0e04cc73c8051054e3a140068e7d019e12940ec8e8105be0d1405a85f9085a103c2898e8701062122252c00d1cfa088c6c391f91cf6085473b82291d1204cc73c85b909320a9c74281b9019e0d049d382830e6a1cdc37a87fb04d617e4216840f0a263a1c2b4859a844708a47448051054e3a140068e7d019e110c21f8e8b1d063a3c2d693db210217e430485130a5e3a347488e7504460b84005889f1d02076473b4481879a4cba1dac3cd03e902d60068e7d04523a2402880b503720b7c1538e85068a002c42c85130502120205ac2291d1201441538e85001a39f4067808300fe02d47438e7707ce075c0ec8e751d02002c289842680a3037406f80508733087416782b6854f08a47448267887256846c342299d1e033c061868709ce1624a80422389463a14253849f1d223a1c1f38fb48427036c3ce41d58d0a139a09ec229057904ae06780c309cd014673c81331b0d00361da812b001a361c09b8050801b04f409581d11cf2036c03081df1d1a075c73b81dd1d0200340dc80c300ea1c04382877103aa09dca7d82131cfe0b6c15384a709320afc17e8e910d0a3a220eac137025504f609580cb018e00ec01e8e7b1d06086c13c82770d8a0d2c09e8e30825704ac747805103aa3a4473a82671ac6080e308827883ab15ec061801d00f604ae73a81d5025639d20eace7903a63a040ea8e8d039e39dc101827904ee15ec2fc833b1d224a8c3d08734840739e40e98e81039e39dc00680cf0196031c6ab8225044639fc1cc8381040607f44f08ab9074e4932240c0cf01863ce403d4051818624fa006c0c30502120473a800d094a09f40a78e8b1d1e01443089510894b120409b8e7489030a042528481001912961408277003a030c03d800c890312041408e8f0c16184474882679d0a129406180511d060cec2188e8904ce47ac74044818502030c6b6400d9b0e3a3c00687b32b3100367478d8700c206e406185f90c1618443078e911d0a12940068e7503ba075c0e88e811cee39e4171807f01b610d497e871f1d064b143fc865f0cea120413b94fb042639fc15382bf05f9120606580c704ea0a241a5813d1c6239ea006ce8f0c163a443088e85094a181c3078d870902003474681d52b6512066c3827704365662006ce850a363a442fc81b9019e030c19d81310e6e1edc21c8843083a3a247438073086a0f5c006801125523a0c17182dd09023a0473f846b077a196ca94457b8af609e2ad9c12b1cf14cfe16782fc825707940958158a40707740a147a18f421fe49014773869a04cc99f87731d114cfe05c8e83267e1844ad4c4311d094cfe148933f04f156661448e7a8f3303bc3cc554781ba551aa5fc4391d090f662d695a2876b0a4c74740998f6a026474081331cf206f41da8e7d07b21da490e8131250e144c28d94bf1dc50f6610a893b04d63a4425795a8876b0a44133c0ed026639e40de929323da01ec1da8e83003a3a341ec82790a3617e413347b58132) (ReplayFast.packedGroup 6 0x3f024fcc39d13f1499e98c8cbca49f1a7c11acaa5046a08dc591524d823606da29fc4f70a7d48ee2a58cfca43715345e551ef83ba07441ea92f8a3d703dc0c993d6831306240db51cd836e161ca4d51738b0a042a0c4c5870311439607984e68b2b16548724737874a08d439b514188024d544c6512d8d4a1aa430f457189e605a42b851278a9648b43ef8444a203175c4c647e98a9e13cc2c987e8a1a7132c33f40e981d24fb284fc4cd2201420625a84689b5b11042198dac8283168c0a0507f805e007c094503d97fe0d94567479582d213bc3ca94fea06b01749ba4245848a09340194b95972a29421d9c0d50765025606b8094972b0ec451748918df21ffc1fd84c70aaa1cf42e0819711212e4e69390d314f91bfe37f832e929b0fec263844b283e4504038894c827b1a9409e4a3587560e845c94107820e480a09ec6ab0279284651a8a11146a0e845ca410b8216061a819c39d0df140b635d8c38a00f1ac4ac441d581e6075232fc5b50cbd4006168942c8c371b0c30d4f9b81d63e6a7ffc4b725a12e3e15f8b8e844b03cc1124fe18b16559a7dac085264d3d4636194ee9e5712d47954eab85063ffa5bec6cb16f9075e03e8eaa8313075c0c44f398d7a44b2160c6db05811a7e191869e9e2f160c9b244f5875613d2771c01b213d3aa632584b901a13a4602c924e9c871a8c81e45378a6e390c21d84370866390229bc5371d22110421e8e4c9d2345cc2218e3c8a6f14dc8ba4e8f8d421aa43d94e8d8bae15347414e8b8802155ca924e8990a64984402868d13193a1e2eb946d253e2632742c6bb082e175c13185fe9d0739ec9154901a4c21b3c3498900845b09d411646018d76105c3004e819cf644ba610c169184139fe2eb934e9cfb13b4a244e7ba53e17c273cc3ad10a517f62eb85fc9cef098c87d45378a6e46625a2d0a3168910766a38d4d0cae352a132c07d00c24ae20eac4af03a9004606a803700ea1c0439687b100fa01840e584a3025e146c93f80110262099420e425384a64c0c99b4e758e1253c2727c5e30bce0af26c3c6710c951fce159822c8fdb07641e34641a53a0cca2b8c44f0ae219022dfc16929fd06663f987ed106e1ffc0cc85be9adb0ee418b865c9ac7495c39781252689355e2aa83ff255d34061ff873c9757037c9544ad781761942518c4ed0d663f424fdc5870b1640b24cdc1bd25f5265e4cb89fb073627e24cbc3a5073e28c249fc06f28f124f672084771c7d247642f8fc6920b0ffc1fd8ad6808700dc02080431bf923ce0228426914b016c9f2489f8c5a3a4a238c58508e2124242cc4a30a36107242acea9200e0b0c800416d893e05b2421c0bf018e084241ec8530d2617c241dd1b7231210fc735410382064ada3fdc20d24d116862d085d3095614f23fcc30f1bde20f23f2c0ff03051ede83f9035031e3c5a3dac05301491ece022842a8f43513c35647938d8609cc93393eb0276514c355853f0a8251dc25b81e101a11dce94587e48ee30ec48e6879307a11db6ab88287050638223b0c0310569073e2f581ce8e8700b400d82568e6f2eac2f9473585620b5a399d2490daa04442a385108e3f37d42dc8e6e8e3704dc18b921a8e1353dc39746f5861e049419b46ef8d1e1a2c801465f8d661ac435a86af132e340466b8c1d1a12266c32f8bcd0276157c1b58aef04e6475c9c6854110360d442d08423287601dc78f815e8cbf1abc4cb86b319ae1ad460e86b11a12266c32dc13b0abe16c413982750e5e196c27c84230a81196e30a860e8c371794211861c8c2b0164027815c8c1f00cc08e91268b630c3c40d45ad861e1cbc92b835300b23e0a2cdc59319f515ee35186ab06a914de721843f1c9d12962f1863088c3149c25b826e88a703cc90042cb875a0b2a1eccd5307250ede2a6932085c74dac0db42a98d4a1d7a137c1e10b61099e1588650839f118432841a3839e4b0492480ff034505c635486a106a5001624c80d908ee15a40b88743254a1f2c3888453000a024a114c1d92979089634282fe8447037c1db406389221614912400d8cd619c425a86508013018c006800901de05620b9c5b90b39018e00680f31d12018c0048d8708863a2c29794be80c7099c00680c50012361c9ed95a480a34a840b3400d9d1e099c1378e89001a39f43088224801b00246c3828704ce01bc031800d00a239ec1718e7f11de1d94962817304464c5c743422380a239ec1718e7f00c623bc3b292c502e60aa4133806f1d1e003422680d1114a181430486531d2218fc453417384320b6404082a904de3a2413380091b0e018424984b7096212e40b98e8d1d0e3a44740822304524c1a171c26f1d123a3c0048d871fc2568a028c26f1d12099c03780630012361c0068050855309bc744826700de018c74780091b0e00341408299052639ec73e805180a21c0495095b7127a39fc74884b9265501460048d8700a24c3a137c2671d1e1a1c25583b484d34b5448e42679d0a099c74480091b0e10d4741822789121012099d4f92071018e0048d8700c639f40998e850bf63a4425295b482673a3c2fc81331d121a1c2558f4f09ce157431841338012361c0318e7d0bf2014409984b709723a3474882e1087e3a0c1ef842b08863a2c29782e31ce904ce0048d870bf20f6205ec683060102d63b08708813301bc068802b0851)))) (q (q (ReplayFast.packedGroup 6 0xec4066806f00d2009417990e502de3dd2065c3b10aca032c2b5491989da24361d086df2005032e2a388fd10e64ccc06583c9243208bc99c89bc90e7495c39794e32926044443948fd91fa3adc037895891170f041d888b505e6222c4e848fd92320f0448683b100da01ac47e92ed113a0f4c17989ad0aca0d4444349198b961634a5d490d82a623f603580690042005c2d548eb80de01ac03489531b8224347e9488b8ab601bc035922f1fa21644751488780d201ac0ac81e502ba151c445835f110e0cd40fb859109d2228635a892c913b0ec40358069041e056237bc06f00d236ac7b88f67086a36c21e0c28111d60f043438918878301bc03688fd07820a1c7b743c1914226b437b88fd098e25dc2aa858d10fa161444e83b111d60bb4779806d00d20f0470c8dd51b22064c0c78da902a637a21e0c8a1135a1bdc47e84c712ee15542c2806b00d20a0c4c98e051b7215941a083c11251264e1d888eb05da0a0400b802304ad23f61d888eb05da0a040368069002e008c47e8e170506095c70148fd850201b400b802305120a1c12b909491d722844d686f705020334060806d09ce273426688eb050e18ec88548eb8dee273445089ad099a0a0406080cd09ce01a431d8e6491431bdc45089cd0b1621f406680cb018201bc03480210b0603844758589076a264c4bb85370dba13241fd85cd0e8241d40c8902e91431bdc2c5887d0762030400b858311d616244c98977014a228417688ce91430fec36e8069075a023c45090ab0886364a37bc8fd0dee25ee2af88608def0ec447e820f00d601a41b281590dee25ec48894ed138525ee47e83b1041e01a4035815902221564518494b8c6e3dd237bc58b0ded23f647e851312f6159435989ad286a044437e877691fb0ec4035806911fa15941b2894b02bd23f61b2892d06d601b42d888fc8783033406585af07813f0e1d880cb033a1cbc90c89909d030a241439098938b386c4d9c2831c0d252e48883d329c907de037806b129507c61d08794815f07dc05781f092bb13b428f4945886a41ea3d4c3b100d601a410287a892330ec40368069002e008c4e3876c921b10fc6e1490387fe175c74048ed8ac621861d8806b00d2083c0af44698ace11a23d4c12302b10f06037806d00d6390c37343b192ba4d3c3d4854711da0ec41b18919121a0f044818311243249243af822f022221841d386ef252124364ae83b106c623b41ff8918878325741cd86df11da0ec41b187a90a8e2464744890d0782044439e43c180d601a44d98158876325744a288ed0f52151c9a780cb004a005c4948981078225041d88fc326d610d4205806d00d650947db4981a4324924117811113720ffca31851091db25149a787a926fa27549248111243201ac03694931c86537c476854710e72714932883f10121e9443948779e7e225a439c22f0ef23cfc4c047a9a69e25144ae93e300d601a40af925d13aa524c035806d1c86537c47688730ab201ac0368e4329be23b44c481e500d601b41a883af061e0e9c27694510f520f42439c06f004a005c43b88690ab2105c205887307fe45d29f1c94512ba27541b1892ca69f25144ae88fd06d227524a2d3e312ba4d3c49689450c5e507a7e1c06f00da01ac4da4945925a032c1e3934f12ba03340368025002e26f41b0835b116a23f43168671138a0a6490c89450762102c7e183ff284b0d0486c541f86c222d24dac9b51f714dae036806b00d2383c1a08dbea69f032c1e386d30d7a1afc4e2934f26d624b29a7c06f269e455420b8910a7c7032c036806b06a2390ca6f93d107894f6e922819ca7af48d44d652ed819a0304976536b80da01ac9b2c33f067a3eba9a7c06d00d63f067e090e29f4b26d47dc833d1f494cde2a6922a94274f8c58f83ad14254cce35986b512214cbe338864ca65b0ad4326500980ba05d27bfd00906823dfa993d1f906b2056298bc41d22e14c3e86a82871c514c1e35486a50d56248c31153038c76188a97ec28f2a894b76a848650a03b0ff49484f75a5ba40747ba8e52a5bb39948c284352339457611794eaa23b0eac96e4ff58bae3fd27a1d17122ba18fc88e4ea79cba46b421c9194963b157c5954a8b95162c72499c9331e86065c0c68ea68a03160c28051ab8936129c25091aaa4df06dc08c926ea34346248d08431236d4b76a7481170dfd321e2ac8c86a56701fc95951d5810e475456587e49ddf031c39583c48103020403e80831ddd4b46810946885b701fc16d51eb8d8a3f6e18783549d3f022c48e8e7495971ab427fc4ff09fa00ca516ca2d18562ac41b68bfa945b28b457f8361193128b61b283631595278e4f18a2d14420d945274a2d86c20db451649e393be27c41b189e29bdf00fc8f5491d87da37ba42fc85f123a3a7c23d8fdaa58b15342ab8ae0a583125c24d8495232d4ae607c932ea56f0a247c252a581de0f4c17f4ff5901a1ef440b85f5088e0a142ff44f184ce12d42784f8787fa517a7bec3a1073a286a7bdc6df18ed228ea128e6e8387228c0dd81c31f0d228e4518f7c9b6b54646e881bd1b6907267bd81c3037a07247fa4f7b9ef606ec0e28f889ef7541c7bd529d84960ce2949c1d9071a55b265bc3ff196d4a2e25783b4972b2e5451f52698bae08dc2fa5125a31e449431f917e9f23103c32741cb8382072c7c84fc18682) (q (ReplayFast.packedGroup 6 0x4e0e1889219244e0e4255cc36506c62ae29c0c2b726e54df60fe815ea6e70eec2614c458d3217d258ac3ad07422c525a6c02f11a52d1e1d68b4696772d341cd83a516752d365a6839f188926e64dc943ca6d71a5428446ff87561bfa9acc3bb26b14d3e1d683a914110c1e183911c93b70e841cf89daa69b0e6c1d28b3499770fec65d5339873a0ea459a53338776222a995c667084a1882986c3d503fa222a976c0c505fd448627d9120a5a30eb439e52b18db63522121c0b504854a5e06182fca4631b6c58551f186d62f8a8f2cd73284115c65778b0b15be2c1c57589f3158a177c2b844dd89ba136415551d593e60e9c5674ac995920e8c54d517f826e0efc1a85135877a3bca894c36b17cd448636394c481d30574074815a89b7136c26b80d0a18303140678210a1330e941d389fe98832d1c1cf8c3e96932d241cf8c40a0f70eac8944eb789fe1602599c3691789265e4cb8eb707420eb45994f598b023d6419990738062007c12b4dab8dbe36aa7e8c57b1ec108ae115864e9f87056c0af812100f53dc627b85a727313dbe5388b6d011e32f27b5c0c3018a16ba7a3c0c328b13cbe5808f1f86d62f8278ec14d06ad3bce09b835086971aac1a585449d6f0e9c4cb4ea98036027c8e64ea38b961a2274fc2a300b20562748c2ab02bd3a3607f81869d170c5c1dc929726bd39d6362827306361bd43fc431b86365072718c6db1a7136ae36d8c649b5304d401946ff89da045c37f850a8deb093c37a4ad7861e495c565c84b066528c692483110666091c12789d58206047449e49d1959a0d7ca1e49cd875a3d1a4e3c4f91279270e2338266937b233418e459f8b3e14fa4dcc363275526b620283f0935319a406849278cd2249c258838493432624914499f85e203424c9c2e701a1236605d86528043008446c847508f6365a0fcc16102ba07e40a1498fab4e0a7a4c4c1830fca1d0c3794737811e1cda00bc01723a9261e00b8aca89ff005c27f4981802e4b424bdc0171d3d25de00b8e90848b005c1224967802e3aa24acc0171ce9254e00b951e929b005c9c14941802e2b5a32dc0170cb5183e00b860e8207005c0814409802e102249ec01720e51e4e00b8792925b005ca7947a1802e1e823fcc0170ff124a600b9404924b005c9584911802e38c247ec01723e10c7600b831c91db005c89a48eb802e51ea469c01729e1233e00b9498919b005c98648c3802e513a45ac0172875100e00b8402915f005c46948a1802e3c7244ec0172655226e00b8f1e912f005c9fd45b7802e16da44ac0172699222e00b92309097005c42540d1802e0342019c0170065221e7b28f6b0a363cba43fd31b0b0121f62008e8c90f70b7438b4661880219842284877861e23ca3cdc4011d161986346868f1ebe17c2228d3ad1e81066611781110cc106562f194c88323164c0ca88bd0f361f540c88450832b06540cc944090e7494ca30925690d30ebc2b5486184e616c23d4c02d2761115e1cf923c87eb46348bf856920610f0635680bb802e02ea1d8c11d03ef005c860419d823a033208fc98d253e4c82066c017048e100c2f48aca8197084481b40c182f24932037c6dd23c901b61c78184804b005c093811e804709d48904021927a364a00bc01711da008200bc02107ea164400b8023066607dc7e180210046005c32081530671008e9ed8020802f00844769245033a008447683f5135a49144c78025122201b400b9381133e16144d08924802f00841d88017004618bc4e3406d935a0334060898709ce13344b383411d6e23aa035c43521d5009601088ed248a00841fa898f270224b44cf806f00da009400b840b137a23ac1ff89a880d300ec4cd402193aa21844d680210782032c44b85510d661b3c41f87a500d2044443b406990c2008403580690aca0572065c0cb05320ec417288610042275422b87a90339115e4d6855708ae20fc3d287d710d2044419c819c90d3155c37b8777118639e4434486193aa0084430854708ae2274088883f0f4a14441ff89bc88af1b3c3598988804325ec4ea80cb135a155c01087a908ae1b3c4238803108a1ef441f87a5076201ac4a6887d099a21cc17982e5053221ec4668339075a044437b86f890e726b401089d50aae0f0422b86cf107e1e944238803108a1ef4035894d29c622544438111117a21ca43ec9d50196155c1e084570d9e211c401883f0f4a01ac03485c10b7a07942c8815903ee044419988bd0532254a439c5851135115ea7188a0804327541d8806b00d2008400b8457025205641e9806b00da0d449b9445788ae26b44ea83b100d601a41028159022221cc347888a90e727542ab83c10762142c3ed86fb116a0bcc43f46f78d161a547e840cb81960ec41e088af05ca01b4034829f002e008c4dc825b0dee151c1d883c1115e0b9446787a910fa0eb403580691302250436f887302b20444680487387620f0445782e5119e21f41d682f3139a079410793d68def0ec41e080cb115e01a417980cd00de21848728624819701bc0348025002e032c43089ad0ab6102ca6340cb876223f42a383c1019a01bc0348025002e21cc065855f135a1bdc088888705e6102c8728f748def032c2af89ad0a8e23f443983b10782033401280171252221c179840b21ca1bda494c0cb0abe0f0449488b492a7226c2c288949253) (ReplayFast.packedGroup 6 0x1ddc4628ce494f7137c7a7848307e128b642e83f0944f27b41d08abe9443345462e86df117d27de63883a114f522fe41a880d07fe1f5e2f886991ff11dce9aa89a68b3f13242cf475587aa4a5c1e446f1997233945b484c907f6449a366c5d72281167e1fd8417224d155e363855f0276167a281cd452a42330a23dc6b10d66320a23ac6b30aa24982177c47508f63c62152c2a524a1029617780a5296d0a963aa8c2d273e428c3aa82a50b1a27dc5108bfe854b0a943aa850314424f645fb868f0d9a4e92281c58b13ed0a9685187550db60a943b986f910a620fc40288e916590a9685187550db61f5c1528bf9183e0db42ec9371144e2abc42685030d9a1bc4a6b42a58eaa0a9485187d70d96155c5138bfb145a2cb494e9553299e20fc0888a2917e61d1445f85851835289e36d930b24c208bc34783390222400a3ebca2117f2155c3eb4a218d960e9c1cd836d1442287ca6789e29443048caa98aa68faf2c9c5fd47738ee627da2b7cc0324c10a962b786db0eaa0a9451388530fae2884596c7550d9628b49d08a4b24ca309a510c56f0eaa1b6c1528a270d964c2c1178339022250f4377c6ef24c1287e50f8b4093ef27dc5104a279e7e0e9c5138a230f3628a2152c56f0eaa1b6c0918f3f174220d43bf836d276e4924117930b17e62ac494e82a516592e863aa8f3f0ade048c1cd87732aa60db4553d249154d1dce08c8b248adf1b2c3b98ba10f3615ba79fcbf717f61e6c5fc4dab907e1f5c404883c8eab0d8c3aa4ca3817e0c023aac755194534b62f88cd18d32143a3aac36319a2326a11fc23f0ea9334635a93d8988702fc17f4c3d872e55bc3f24c2191860cca529ca5314d52ff62668cae96d3105c6964a1f874e0e6c50f49f7874e0e944fb4b4b8b1227f21d8c31107610d2e352834a8f37155c3cd4b398d6640b20b9c49902e504ce176813283e7037c0f94b1d873e4d3a011c5e7004501b60ec806c9493168c58e438b80764ada1a4c38b0279041e1a48106800701940014a398dbe308232dc6c30cb5183e3078258925b1b1c4964a2580c249fa3b8c0db25a5094e07c825284470e6c3b841c78382088a0b9c1c102e500160e3800482670a6409941f3838207ca1b8c28306e10c7e18f8bfc863b1564a2641f9863e0c7200bc017149607e418782730a0e1cbc92b925d10364d741178111140627fc756880f0fba3cfc7fe41f98ab2292c0fc8a25276e0a649db8a092aae2a2481c8f50944b07e46428a39002d07e65258a092aae2a2401786cb144a048c9db858b0aca0a5c0fc4a25802e289451cca3914062c9c4ff4a3985ca292a512d4cf24324924512822f02221b3c41f87a514921c2c51c4a4994923cfc1d68b56947322e45a54a258d661ad459483ad1449280e50183ad073e28e2501cb390742280a5a5cb69075a29aa525c559002e292c5a58997148249749db8c41164a08bca704b4b9496005c188875f16a1292e00b9553299e292c5238b27a7b21a3c9e54a2194420eb45934b4197e20e845104a45948a0e8461e4a4194822d2c1cf8c4294830e941cd8b3893fb27f452083ad168127f61d283a713f92d469c18a51075a2d4261dc3fb06163ad46684a33946630ec1d08a40949736ac62183a1149536ae1d3839b147128ce1d3839b1465294e2288a52802f005ca6785071b5546368c691a5086a39ba8a6d1551c7210d48a44e758d861aa48a688c29c631aa435286ab07e24a043134c51880a38c41ff8d7e950f0ed45954017950e1b14187827306a60ebc40d80170e5e4d74117855918a1005e18786c504e60d4c1ab81dd002e48641e240178d8a09cc18783531dde495c123830f0d8a09cc1a9835703ba0c6c37a925d1cea102400b93e9078945362118626827f0c3c362827306ae04fc3f88402950f453497a8a87277d4f5e2ac9260950f48641178559150d4efe97a855925c352c4930514d990a36aea58855924c21a3c35a919b279630b2628d4eb1b56498434886b318a22d5c47a8ce4990b1cac51846f386224f94452824f0de530fe89c939d22192a2646193be950f53ac718926088b7116ca1840c1840a03024edc9db13c20eb45434a8395060ea41d18a88975b2f1c1d18c84974f51ac5d34b358b1a45324ffc9ff146e0eb459a49ff873e0e844ff4a47948e28dc1d38c3e97372e6c9708bac97370e6c1d18b9a948f0e6c1d08a46a29b08148a6942aa77f234c01681f6a76307841e4483385aa20ca1d8c3b124914ebe107856b162b40dc0ee815e9413093c79949f5962a27d41cf8a08a69b045c79f47eb8aae1faa861c20f02c1292679f8a58942b28541d583a3149142b60b080fd02bd3fce257866e9d6f22f479f8cd69693430c856417d82fa3ada565c3111596492259bcb49074a0e6c59b4f3793da2a340478ad895733cdc9d795611fe52a9e55c8aa683f70f540fd888aa1331b7c36d8abe98834d346204c038d1e1ad43588c03277e309a5a3d099168e291a4d0d219062226829ccc1e107a91f0694981d90eab1d5419a4127a92e1f02012c127049e091c012533981be134a5cbd1ef07aa07842a2412786660ce409388c2971f40e43104b1fa6722e5c1cf8b1e804b230c0128334964b2e3c1d2839b16492e3e5f8839f164d2c5eac18b8f29662c5a9c1c3a7270540f6a40903ca7070e9450347ed862248649c187ed2451))) (q (ReplayFast.packedGroup 6 0x37fc70184311bf901463ce83e10cb213441bc803700761e2474b8ecf00a23b323cec25309a200dc301c03b10a917063018e1684bf097c19c864124321cbca04867d0b8102de76b8dd51c1a364405b8de88c8b191438b828706f213443c480370f623a5c76988591db11c5e8488439212919f6966866e8b83097c19c864102a60ccc355816d0e5e1a94a0483490292049466e86a9243254a49ba85c10ea919661448287213a423431f90928c8b00ec14480b08b830ccc35286a90d5654a490784110e5e248c94986410a8e48641e58323057e4b348728f39005623b49d881b90b0217042cd8afd1d0226cc70f45c18b823b0c2668c028b831704322803b05120de43c5878f0eb61c1c79e8f8520c1191685a843f219917068d586591806133433f8827105a1eec40184450b8200f406d8645051222dc51246459f321e7484a425f8e2e1af436a822f02da337412f91e307aa5024077814d24920cd492b823f0d561aa418a8313207213144398609220a09440f286bd0daa151c33786550d5612d425d92170b0238c41f986450cfa133460d46458b3619147d68a6d185119f633e9455183521ce97386bd0c4e483c81a8fff092216042c7425f87a636c4092811d0e2e05b412f80bf018a0bac204934504ae00c46b98f388c0738442188e1284bf1c5c35e86d507a636c40a4833102da4cfc17e824904a2097c301860b06ae1ab433780c9019e261c8e78fba84bf05b417e825104924cfc1e583d31b62047438b86bd0daa0524198811125ce08bc1918de506760d5c1de83730c0e24c43c5870d04be0afc66e86bd0daa151c9f2897b0d5a13ac73890e5264a12444db8873099213344b549b799ca26da738c0c9130e16a42c784bd08e612fc76f876f1ce220ac439859b1e363c9c31f8ef49ce30a2c7384edf8f4a142a738c87315f9379617e8251049249e435e8de511e64c1420480c70e560f226f2c0c9242e10240228bfa9b630cd408381588e2f05b431a42db9b42373c6f28e671caa39c406c82da8327064c0d2833f9e12094e143806b80d610fc21c90e680d701ac87a41cd9dca10fc76f41a5807200dc0044193839a019c0eb8ed71b2a064c12980d906e61e243c88717034a126c72a4253867e0cf41a084311f71064e8418dc71bba38cc6d8819304a536566c98d990862365276bcd911c2e036476b4e599c4e39b431f8e589daf36ec6ea8e1305b6386a70fce1f1c293ae68338f4f19ba282476b84df21ca1b5406484a90d461a84544848907e1388671082c31bf905b666e816c9d2b036c0fa40b186f21e243c792a10e0e3e1403a83b301623ae474a90451d7540b61a08de89e7f3884724863f1c7d3c666ec8dc0867f370419f8e2c9e130de43c7870700ea0ecc06e8f13086a3c226ecc43f086a3f4a268c3790f1e1c1c7c283b309a125566da83790f121cb46f68de111ef035c0fa44638e0e1e3c1bc405b80b6017419c416d82da419c14083cb0646282417883790f161e243c6878f0e1a1cb495087510e0e118c74986d90da60b94aab866b0d461a9435080a315120ccc19a8155244e23dc0958f4f124a0fc247bc7b70de6483c4aa47b787663c8421f8f0c88c7118c14d84978c82055419c44638f6e0bc4504906705020f2c17280a31dae376414c829306661cbc90c83390d561aa4189813d2aae054c0a4940911a64a4c2c78a2d241e118c33780d1037223dc6f08ded092e035c0fa81ed098e063c6ee4a2d945a160276bc12b05321cbc90c8339079250226ecc47314120bc417280a305021244045920f151200c4335829905260ccc90c8339056e45cc0a98149092e23de1d984d11f0a0e2c42ac03d1da1125e6f08ded0086035c04a8093031e21546f28dd911ee374a0d2c431092e37040d28e449bc336246c893a71b1505b683391e7080a0a041e5832314120bc417283790146102c3c587890f1a1e3c01883e10f861cb43a887071bc205b42a387b69d87399c72b863f1c493786172906705021b64369866b0d4a0cd40aa82b709121bcc1d98a5b9a0a10e479046f39cba38a431f8e7282db0a74202858509121edc504840b07c20f5c018840505ca0bc4051906723ce0a0436883e50de60c3c8b9816c8f6f0a64320416d85320ce40a9814904fe05b41d984d107163b5c21c8ed289a33b1c21c8ec282db101423983cb1b6a37b40b68a5b0b3616a46f0818f1b3905b626881f503da13345fb87b702da3772268c4d101ae36626f6cdb71bd24e9c6e84bf7899a2fda472c91f11c934fe07982fc9a6b470489d863f236934568d48d0f887246f2682d1a9232a18fc895459b8b3634a267ac6a907e1204e40987d499cb0ffc9aa88e894df544c7f985d283e329bc6348c2b03e2341266ed4db0ac619048fc93ae98e333f469e84ed28cd21ce33f88250f4a21ca60dc67910c620946f68cd88c8b191468b4c0399c64f3468d459b8b36343a5fdc6272a5240e41904bf7a89619fa322d3cb0c8a503a536ccd328cd296e53693cd14b52bf657e93cd15cd2fce394900297431cbc8fc94f496d3151c92292530c8247e49d7933a900f419c2b1924502220a64199872f06062d049588c3119ea34fc69a86bb0bae0ffc276880696832a9c66e8d1d12063452596c4cd19ba345455fc3ff28c644ba262c12b256a050c0ac84c5251e12ac4918626954f133433f88250f4a) (q (ReplayFast.packedGroup 6 0xce4092872f243203ac03d828102aa051c36583cb06460a4417282b906e221646704e0d86823faa2e2c16d0b8a0ccc39783131bae383400b8e9784fe0a7a706c16d0d961714397921906720ccc1898dd71c1a39c61078153035e051467090431fd639ac867828907a609dc8b495772219383619c812506660c4c39786cb079609dc706876d1c161014aa789050ad641dc7868e472526219c8184e0d86660c4c39786cb04ee1624705cce10aca39ac84490cf221a2c541c591690e024a847554dd788c605b26b9c36f273a1e246de93851bad02de05b8df898e331c42e94c3f8676489c1a6910d050e30fa638c5831225237612988dd06dd300e7768f070c7e3c3a46ecf190f1a1d443c4872d11ba4a8c454843f1ff517160b686cb07960c8c23185c503fa08341078ce10aca247c1408017049e091c12580a314b61c1c3c7836f0676555c544802f02863fac4dbc34104fe443248fc20f041a0bf42b28251123e102c202848907be18922e2c16d08c60c8c4db85c502be1564735908905020f2c973828d1e4a0e644338c3f20860cec6a945c5936e092c123824f02da1b2c2b2856b25ce36c4913833118a61b2c2b2856b1b62047417880170502118c2e286c9104e24c257ec6f314db449421a8d048b8b1b2c2b2856b1b62052423183cb06460cec1de866b0b8a3dd41b7920f0f1e1bcc38387b68b8b0dbc3c787070f1a1d442da85c5124a34d40e58a6c936f05b44db815f02c242b4198805915fa15ac9d7834f27ca300c12b80310a024842601d3af08c609243dd8559298d2bf64db816100b242b40af816d08c61b2c1e5832319c239ac57e8fd7268a44e48868287273a0cec19e920322d12bf6856816102be05b423186cb19c2016419882cf2272247c20593e52aea0f7c8d98afd0c7e18941be91be95fb1b14543d20325c526de0b684630d9615942b58db10662016408e89b704ae0bf49a2803101e62bf4205842b1ee926de3658565049216242e5839908c626dc7bb84050cd63dd49078a86936f10144db90391eea483c4138617150f0904537c905224926de20286c50f763dd2231c6cb0c62005c31d416d88c60ce490c872f02da05540758c7110b315ac1e492cd03c22a1a1b8cfeb221a0d0461f416d88c61cbc0b68339024a0444199831310b20dc40fe820d041e054c67089b7053e555c99288d304fe10846b99562936f433c735828918050dc61e584630e5e05b490c8339024a0ccc189885906460dc4140829f06f20bc41728fb30f1a1e3c13f80a30ea21c1c4db82810d521a941e585b50ad60f24966867d286206e49078a6d9c161bca1b8c72f06720444199831307960c8c53693af162a33848b48277219e0dc48864a6d8a8e09dc3b68c0288c721640b683cb08c60a041278247049631c4178856b041e028c8fc828d1b62489c198811d14da4ebc0af940b069e29bc1928e0d083a422c7948e7310ce4122706ce0d0bca306a536c3cb041e15ac6d885b506460a041bc878d0ea221640b6814914da1074335908b1fde39cc06d88dc94db083c2b58db1023a0bc405188591c1a21645364e0da42e109c337862094db16d414083cb0646179460d8a6d18a716242024a6d8d4600ac1bc878f0e0e1e343a88a6d18a63fcc90788390de606e4705c3b31d2a3b2a638c16d18e234aa6f2c28d01a210843108d7383aa1892629c5e50c424a041f84c1b904e188a52dce6b07663c92231c85902da118c0fe820d041e33842b283d3267e130c11f942318a64f34634446382da21641e5832323f2296c60d8f770732118c9d7833b083a19ac89e91131ce60a1c9ce446387324b9c42c8f7707960c8c2c485cb080a3dd49078efb08c5306e1e5816d10b247e467085651cd60c8c7bb89b7221a0cec1438399187d300e6728afe94b721640b692e712d640e44db856b275e36c41cc833100b2047457e8589080a296a57ec25705fa00c411080c51ae650da52dc3cb064609242e58a5b14db3dd4907861708c7118c3794a5b904e3dd24b5d2570e120c3c362811d07324f94400891f0ad625ac0af8a6f210a008c3dd862092d70c3c38486c527ca495c08e814906ae09d43dd89318b963dd248fcce10aca4624735843f236e247c255c4ab21c921664b5872f02da486431888592aae2824544833902220ccc178829305ca180c0fe820f01a233842108e3107e624c2301c2e514120bc40518293053a18c414083cb06460de43c787070f1a1d4439783330d521a9490c89b70b6a15ac3e081070cfa255431380b107664dd430149b78aca26ce58a83d492d70a6442c49318db633944ff873c90ef49cc19c485982da18ea416c60d104f011490b88f28f770c3c43b8045242d125e0af91ef206d09063dd86f282db0f2c0b6825f04821b4c3528333066a0164749923f209a19ac36c8cdd02a650249738497104e20b4aba83990de520b67ba920f085a031499f86f2904f01643358323105a489c4134855850e43ec21c910a905b0c8c167882788c6479c20583e114b61eec01b84d088c73dd490787bb08c61eda3ddc287261e444c31f91028f630a1c889449789be04ac1e488210b0a1f9212fd1f9092d09060b6825f0c69014602882c507c2387c3d8821505060de43c587890eb61cb412080411bc11ec67008e0b0c7e37ea162cd950b82010c32c82150506090416283788cb3) (ReplayFast.packedGroup 6 0x5c1e583230d963374314816d0e5e0ccc90c83390c821aac35283150626550c08881250a8e054ca048149131600cc176834925260bdc34186870146064c02881d707960b141f984050b0a02dc28887d5246615dc14182871ba637ec6dc8e031bce42fc6da80f905b20d045d5457795ca2bd45818aed09da164c92c40b787964ec458580b705121c5a162c06b0f3a3654162865907fe0a0c7108a8c80a3064c08886cb00a1064e966842c80a333940284175a01a402c21a8dd482db05b400b862907960c8c17686830d0e4b9c7bb8743244e15dc924833524ae05d441695430d4a402400f8035261a0f5436a842b029a3cc4365806b100e064c4ab84b30b0a20ac19f8021180915de00b82ed19ba05b45b4862900b2095c20d803108560bb402c8257006200a43a186870a6e1b442bc89770aee48222bcc2ed00b2095c0188029066204443a192e7092225dc2c784eb0af2142c91487dd2962280c41b48738bf632da42cc8591c2e10dc70948598876110c87a416d802e05b436a86a5066a01641768257083600c4314842b0b811df642c8e188b831a1c29b425f84be0d0419e8fbc84bf1df486f416d802e18a40b685c102ea007c215805520124924a4e86d10c0e550c81c874307960c8c3418687105a4c341ea814d1e62097a415c341067a3edc6df82871209097e365806b100e064c4ab84b30b0a097a403c2d905c20b7c88f45c1802e1b44314816d0c0e40e43658059066250240a4825708363f5c01882210d061a1c97385c126b248a44d087c58af21ab22e0c3cb08560c8c966847108d601ac12fc5c11e7e0ffc12f45c1867e00dc01e8c0284bf3b140108187868230020b6c2ed002d038e77d83f0802f005c0b683cb0646097c07186050ad647e4075872f0666486419c813d1f36041c026815500f60a0414e837081c7005c12f816d07960c8c99d8565030e118c14080e30666486419c8313028e0b9415d829106e1118e8fc8876830f005c14e801710ee038e8fc801788c6061c0b680e319ba15ac10782e51b62044430285c10e5e0ccc90c829f0626280c13f80170f8917060b680e319ba18140c3856b041e36c408e811105ca489c2e0880706624d6478b480782da1814501882a8b83502ca588a0302221bbc45f8d3681c7118c0c3816d26761704071872f0666486419c829f0626044413f801714f233dc48c8c6e81c705b499d85c10aca061c231824b1b0a180c403824b048e282414083cb06460c449ac9229249240dc9fb80e31fd6296c383878f06f20dbc00b89b6900f4cec50187151a95180e14083cb06460cec1b7878f0e0e4b9c52d45c188c605b4439406b80d61702231c18710f6201c66e820f08c6180a403c18710f60ce490c816d100e190499d84631a6e29e467b8c6f07fe13b436f83a11ff1201e0b688070ac921ee14c8186905752c438a87c599ee13b45f94715a3364982262cc3f1cd50f8ea69815c86e73c2c6634187830e0dcc1f1872f06660ce490c93af062618ec73882771c150f8e1f1818706e605b431d891f02c204442628589080a3b3c302c5591a951316335863b267646fc20e8b7d0d9e20fc3d28ecf07e614421f1c18706e618ec48f815f02c20f8c58a92e287c718ec48f896a86e747f436c4187830e0ce490c83e3030e0ccc18986a524321cbc2a3816d0da60dcc13b876d16122acc84c86b5144d0f8e31d816d0ac604442a38d49154e27dc510438394f22dd439492d0830f0e0c202818706e716242b2418795960e0c02d822f02da0f2c191937508c618d431d840508161af42f2856308e600c401783d707c60f8412b82bf0c0a16140c388f3061e0cc481c84c5091e4c1415e8015105a544c1ea866f029a124c22a87c50f961e3438a83731f5a166c6858569165a3acc415887a91e71af49f2438382da0e0c5a086cb0aca15ac1078db10662294c17e80c501e63dd421688f30d8a30cc1b28b0a94a72d0436585650ad6083c6d8811d00b20cc41cc83830a8e09242c485cb0b062fd462c816d1eea209c3578c4b144f498452983a1144d2fd61dd8f16944f289c1b28bf498971abc1dc8c5124c21b3c52983a1107e31949d68c4a968308bc0b68b4119ee2afc69b4b4187062b2e0b6856310e748fc36986a5066a04445a08d488707118c1c1863b0c6a1af4439924906224d6491480591342095c2bc921090e718ec31a86bd0c0e1d5433ec20d05f9181e92b830f29f205241ab43838c6a18ec1c186058d7a0944924872b06220474a048acb08121ab41dd84fd239e20821c1c63b0c6a0e0c81c85630d7a094412486070c0a182433e83350d560c54262887290f7398c9658ddc90e70cd418a86ab0ac620b41ea8f3110e520b690193268cfb0cc408e882c8c0f1af430383350d520c54313866f1c62485a303c11d28120f2433e8bfb018e10221c1c5630d7a094412482bf064605b41e5833b24ae0c3c1b9814902a650243c5878906ae532c3e087c30e1a181c305861121ae4b9c6a49257023a0444187816d0d7a25ec1c184910b1e2a9c4d289868707019c0eb84df21ca11cc249921707ae11541c18ed31b6a388c43d8e5e9da720ac78384351e213b3e8c48e6b298e10fc7a791b69d9b18fc8df4ec3887e47a48db4dd7907e1e942884daf9c4e38646e48daf1c692166876843521ed171609583c882db05b42e28dd723f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcfc0108d9512e215c41ed84d3120915c67228ee91ca1134e03381c127920f6c2688261068215dc2dc8dc689a30ffc60043db9b8238f41ed8e3e867f01ac19f86eb006e00f41a08e9a898b03bc17e43f789a20fdc262891e89a313441fb800712da058402c90ad0ae2125c9a28257006217ac269800d0a0115c64b6805904920bac2b885798a0219c400685e9242d15c602c85010662005c334808d076a1892268c3f7098a1594011811d00b225b40038589080a134420285650b96140477d8f748a031934327808b01751346011805912da178c268934504ae00c43aa84d38d8a506a268c3312a5e005c2e5808d1ee9131600386d90da648fc74986a50d420cd40a983d5259a25b499743f787ee001c4b6863b01de07f4262815323f9131692b833520721aa426291050ca654ac31a44c584a24bfc3268635011619a447643f7a3fe18ec4b680070da2008c31a83310bc61ab400b86070ea9005e2f1886510960fb432840159c0a432421c90ba800f005c0288007002e070c00a81250e5e0ccc35283130da60fdc179849586660c4c0e1872f24321a943698e7087ef0f2c17682f307aa125c17b827725261594051876d0b1210141f1c90506fb41dc8188f0d10ce391a00ac017000e070c179801483870cd435286d3004607f410785650399008e6d883d4802b001c00b8059002a07f41078153028a1b6467082ed00463e0c0e1841b1d9d070e1a895591116199c31088390d11008e1e980158662047402c8007002e0f2c17683d5244e0bdc00a86d902be125c8f78023038633841f1837d0ce612ec2e943e38db21a247a78605124a341421d86f283870c8c2624023869e0d34011868507ee1892011c6210046209a00ac01725ce0bb4913801519ba04740a484950386075c198922907c63bec32a800728e2172c02c8f752aea16242e1858306e615c224ac017002a001c75143e3802e001c00a83311d460fdc1f1437386e64f24056849523710fdea0c861700890f8e00b82ed002a001c02c85cb00e500560a480150ac90dce42a82b885b71a1412081678906530a00ac017000e48fc7bb8e930d964b9c17b83d505da489c02c83cb064600540ec816700e63bec34442b99c3a38a46fa8d9f1b9a228c16c80d706822122097c85509a20de400080370f121cb474c8ea5025e3c520b3c7e50ace021c06884930d0a22547a784d7124a019c05b94d507ae059c70e86f31b9a228c1a08c1282cf05d414383790f121e3c950870707663a940b38ef682eb0204775911120be440c86a911301aa070431f845905ba1c6205bc0b71c3a391c7298e7307f621ca05bc0b7050e24148929179231e17ec58140b7a1e210d487d4015802e001c91f8f771d261b2c97383d505da489c198805924523eec0c9801500e7106c7ba401587aa4b3433993b107960c8ca2b85850906122403980b70de600548c692cb1bc502de1438a6d161501ce0ba80730de6386c9658e1480e701cc1bc878f0e0e0ecc7754073a61e01cc8c68faf2226560487d4007802e001c028d1f9067201341799276800f005c17980b72432005c397954306720494199831311a60c5435486a500a21a0c13b8a87000e057c0fe888b2a7a108431b4007816e0ce419983150e5e005c543812505ee0bb4051921905720c4c13b86870d06550c46981110d521aac028867507960c8c2b281532812160c2c481c3259a0fdc20283f10822001a0e6d25707c505ae1a08d72816f014405b925724920cd418a882d0ad60f542b281fd07c504ce02c93b2816f005c17680590836047491381330d0e1a0c02880b706e62a1c0b581c307a6130c79841c387aa057c2bc856482d7014400b86830d0e04cc1768059083602dc907837325ce104408892270cea0f2c1918007041e0f4c0a98ce10c6e17e46d781c310ed001e040849102be15942da85c30b06001c03281c31b6a0d24010816b1b1a37dc6f891ab01b2134a0b5c3491b6a0194040816b068237146e38dcb093e4ce20b5c0810e2e288c0b591ab235e063c82341c389220a1c375834110be2b7442d8ad0800f12440e18007039a387c6f48d911baa00849a041cd8922073431480d51d2a1d443ab87050fa60ecc16d8365031e29e452a8a6107f6113c8744373a5ce483c2488331023a016400b82ed244e19d41e58323067644d4400823f105605240a283d5069e01143dd92110a02338443d86eb1cb20dca43dce1910ef43b421f910690570cec907808107960d5c1a886c507a610b40af84930aca16d400386eb0e2f01946da83490e2e15dc6db8dd11be2036495947179b6a36346c58d891b32037c95946eb850e4e741b7878f0e0e0ecc776843f1de1001e0038de91b2236ec6ea80d72571001e0e181cd000e18a682a843f20b5001e06a80371d2a1d443ab87310fa60b6c951818f1f3e3ea47d880071f4d0b6e80790111e9a481205bc01705da016420d8331023a04cc97386870d06014419185370aca50240a48579016e0b6a2bcc1d901c10b6e03585b500ce0f4c1769227079648a40eb954302da36d46ca834912e215dc249888b03c2160c2bc82da82db01ac0b683411e3102de02c801700a202dc31b457987ee46aa2bbc0d70dd50d2616c82e11c550b166da87890f1a1cb43a888f71bd905b6035828711ba4e7406a80db1d7902de34382ed0d8a106c303853680a3) (ReplayFast.packedGroup 6 0x1e768af843f22891e46110958c8f1315a472e4757a10e10e483e472d8c4a4ed432c471991ca531a1bcc71706f210d421f914e8e2f450c7168439227d199e2f184a28c471b0c2f1958d0c45128e8ec89c70065126625184991c99040631b81008cb320ec322c645088210f473246459c8e110c8c2463f8c7e131c2668ada8c7f2bdc314c4c915a9008e3618f5108121e82002c0051f2e008a002c1230009188639792190791186609195308c2f16342024023800a081409180228c071a24a2b88388b87280c38589fe8aff0c449f493810fc90656331819489fb4624a638ec31cd50a1649982851571125e4f794d115810de671784311c650b169078496838f37046ec81c684a71cac16441c7929e370a036c0bf05f9001e1298658800b001c002806d038e0ccc90c8339062a0c4c02682f3058a0de415a857886f301b400281c706660de49078481853a0a4481f4379858a071c19986a9000e1a9490c86ab25b90b16172800483eb166c2668d2b2852075e367883f0f4a3ada0e3d1f900d9064e045845f151105b627380c9095e3d8c544408d9c2610cc708406d800a0bcc0028a0900da1cbcaab833311860c4c18a86a92432001c17882e5056a0d3c0b6829f26f209fc04693af092a14dc90786190ca502362b28589011a54047ba920f0c320e120b6c007000a282403683330d520c54189921905ca0ad41a7872f2aae230c0c9863102da4ebc24a8537241e1824329416d800e0014504806d06660c54189921905ca064c17880a30d521a9435583390e5e054c0a485650ad64a4c0b6419380da064c320416d85ca0ad40eb85890b6a0a4c14083cb06460d3c1e481b92a02078496e920f00ce01ac0b68d9512e215c46b980d703ea0d043a68dbd1b8e0b640e3419380da0ce40a48153000a0a4c1728a0905e2028c90c833306260ad4397955711860c5435486ab0502001c1918eb920ce33741ea929303260b141a783f108ca19c21a7c8cf0ca10b1636583cb1ec6194c202846504de01ac3ce83791b2a25c42b88d73058a16e41a08dc680db0014179806c811b17a413f80d113521084232861d1ec61a8c4d6406d89020014504800700da02341a7820f03fa338430195571512125417886251bca479c767434f800a0234856815f05e2092c1238a09000e0f5458a81dd28160ad41a7858909a6174c2c185010af219a42d944d389c612bc49280c911b10d3e002808d02c20cc40af83d5162a0d3c4528247141242b43dd806d09023384a63408d800a01b414682f10902091c50480070aca55042c4856b0046101408e83310292134caab8a89017602342e58f75241e3bec325408d8176306c35184fd1eea483c04684210ca623344b644fd89c6540441c84af0c41134e14682f10496091c504940b226a0d5c721938f056a1a84aad8a8901a211941f884979df6194a036c00719ba001450484811d26555c54484950db21b4c3528335029250240a983d70d42419c365828d25ce0bc41258247050218f41e58323092e1014aba91e708e63d8c2c286511b0e225c0368493025e0de43c587890f1a1f0c396875108aa37b44aa8e5b0b72395a24bc63d1eea483c2168efb06f2194c249878b0f121e343c788410f861cb43a887070f6e37b40108de11b6a035c22a81ed031e376a24ac4df03aa3d8a240c299000908363c887c88387070c70b844121d5070e221843d1c2100162318004812f471466493191a4d001600280070796025c0e18125041a1cbc24a833324324de4176849707aa1aac35286a90626550c3e0856505ee09dc96e88d30b12028c3b683e107c508360028097038604740928007090208340fe82ed002e24a401482568903001404b81c3023a049400382ed07aa005c33286850cc610b427e848109a513f6044933312d9134e32885eb04ad1206aba8f7487ef39bc143911082cf1a240b3864a812f001c002809709010736233858e816b0ad4280409787ee02d40fe9541012e07321fbc3f709030ccc90c86a906260bb4341932c87ef02d410681fd07ee054c36a86a111c624a4326954d12d90fde92b83352492550c354892912da193205ac023012f0bb43418059023a005e7eb8500800b005c39783cb06660ce490c8313024a001404b8e7104ee1db470585890ad61014aa789050f820df204bc63b000b005c19986a50da618d400b83330d4a1b4c3548007000a483c304864a800b17e400b83390c8250240a9833306261cbc13b92190f82337435286d30d96049418a86a90d56001c31384810cd209bc1e48755018e06e415f803307ae0cfc32885812002163c239833306261cbc19c82770292054c1e583230009025605a8f3c800b191400283790f161e24386872d1bda378404a80d70082025c0c78dd2800b00144e243db8506386a002c3db050638046dc8dd31bce363c0028e0287b737e46f48d911baa564c70b433f9e56117caa84017802e0cfc1fb924902a61b6448f400581f2063c002433f867e0fdc0039249062255342619373072e200458a87e50b06159219fc3f70e56001c9248059023a02ec00b923f2a9a0ab6006864c82131014080c4df1ee9005e1fb8311000e18f41e583230c7618d436585f90bc61af4924954d0daa1ab402c8101114a4dcc1cb880102120ab40c192790b0a33740a980170ace15fc27e80ab09be194ca0c808100d6)) (q (ReplayFast.packedGroup 6 0x180c16d841d055e46a216dd3a90c0d0a9e08885470292067c20e83832226084c739412f92da4b9c81c86a1023a18c4117805906463dd43129575069e151c0a481530a5219ac008819f258204bc15c4221815203ec05b821b06660cd402c8631000a091c08188a508b2114c7ba421b8622001418a86a50d56282454484a904961d843188331045e16148b983130d520a041e582f12072086c095845303aa05b41e4853b18b2151c0cf841d222644f4824876722e1086e178863104962824140800507963dd4aba834f18b218c43128547207208bc335816b264e180c0cf841d1a29067ea1985c324c105ae09c852b097a034207dc019005602fc06495570e56550c1da863b08163dd205bc0050d8602a405b858505e603ec19a833300b240e40b5802d04424c8c16d40fb800a1b0c35586a901f626140fe8349067240e496c862681f74c1c35483d50d062fea05bc0050d8603ec05b819f066a01640b5822104364c0a0cfc19f01f7001405480fb048e093c0b58335053240e481f416b8662275207dc005190a1b0c191833906661aac35483150626049422c91730b0a47cc17293f3056a03ec7ba9563069e544a07dc28107960a4c07d834f02d503ee149951305b502de0cf833281530014922800501521cbc07d8525296a001405b84df01521c2407d830f0b620a9c29186110e59149618780050d8e0114384872f0a0e091c29289352912009c27d8ee30c46561207dc00501521b1c1878709016e137c07d8f75016e18ec05480050d8e0c3c38480b709be149431880fb1ee914964308004820314941448287212902a60549245000902a605b84df000a0404aab82f10152184c2548247049e0a6430f872d0c4756341f588d28c3f001419888c3083e1cb4068852f03fa0562254c6310951184e05b84df08d602a405b86308c0f375c9d1445988b215120b5c537029205aa301ce291c3a378c3b38e3889530ccc14f831304fd02a60809557000a02a421184a9048e093c46944a9aaae0ce40edc333024a230a054c10105ca0bc405480b709be076c235c4051ee9076e0028c850d860b9417895570502137c1e5832305320a4c19c8333080a1aac35485372a12189c0928a89029238c42a2816b03b626a2080c0b708d612a408092490c660cd402d83390c72137c002813304a21964461852f083e05640fe88ec895311ac05b84a900b20cc4080811d0266001412489350056011420f88ed0a5a14e49be4101880a0402254c63904ee12a2235c0b7000a1b0c235833924920cd481c86a90c76187c98384b90b5a05740b0837f0f3116b625c80050a5e056407781fd01a2219433745198a320a1c55c453da38a33242638d268a4b380c1418e1688d702dc26f863b080a12a413b903900b20cc408e8525000a10947a880b709be1cb4ac686230812184c23580890482272a292c63b1ee909de199876d062609da099c7b7026500468858e651e423f9c8ce8011237112a626f8405120a18fc8c24459829214ea0cfc63b260d04ce8398428816f0014922800505e60bb405b86c70b5a0f4c363872f0c0e53d205bc2ed05e6001412980b7033e033c09983d508b2109425884b9096e107c13e84a90672492419a896d047e1aa402d86512aaa52c431b86450a4a09045018715292114965378b0a8953054ca6a86370cb111660cf813307aa00141a485a50b1d0d2610c83350d561a949724219828a054c29e4133833e0014176825305e604cc21284b90c6e180a099c00505da094c0cf80cf07924924310805906220d2408e81330b4a08643f280bb104104ce17b800505da094c0cf80cf07924924310834905e6549c1e98493016e41e419184bd0d0624a4913858f09ee04cc35784590292189222cc08106e60f2c91882b9025e2a4457d89cd13e50d2600282ed04a6067c06783c92492188402c82f32a4e02dc25a811d2aea252c16dc6c30812189a0cfc2ed04a60bdc17980d123de067c132c339261a4924993419f85da094c986826505ee0bb412980d1000a23340f081d905b6546c1f3819f243e5422132c2f705da094c06880b7000a4c340f081d904ca0b6eaaa858e84cb001417982ed04a60bdc068951b02ea1a9419980590d4223340f081d92aea09947ac846c82d701ac0e383410dd605aa132c96d0c9a1a0c7ba4219819e12ec2d287e50c96208202dc05b127d067e98d94af081d05d68f78b971142151205bc2f7000a515c9de84e1285e12a405b83d30b1e555411f924928124aea05bc2f709c2124c254868703aa50bc9de9457097e0014176907905e60f541e495270c420dec188924926560164088811d0b1e005c2b384f72aaa489c09981630d420b6c29280b707e653541eb821900ce05d4143819f042734d40e5834904ca3b2c1098ea486930b8416c913c833f27b4546819f15b108662c7856728ae0f541e4837b04310b6e2c7856705ee138424984a90d0e0754a1793bd05da41e4179871929aa0f5c10c806105b60a1c0ba42db80c205d416d8349087641f48d28f15038209921a4c7bb1e6e3c9216dc99d05c20abe21d91be84330bdc270849309521a1c0ea82ed20f20bcc3e482db1c5238741a48219055e1dec3e584591cb91f266cf86f31e6d070e0e1887a8f874ef4a17853c8f7746cc76691388f6f031417e40f781ee4a323d0c5d30b460382142c2850a31) (q (ReplayFast.packedGroup 6 0x1419c804d248a49dc129806324320a0419980110672013446183130d4a1aac0a892d7000a0f2c19180eb1f360ad47a88155028e4f142a083711f7e480402d841f081e569c24881e112c6156404b4063853a0046031925d0021018e008858b00c60bb4002924500c60044002820502461864aa981590b1a18ec297810881f71a9435585450b0e16ba031c0110ebe03ec03182f320e6094c00883110662230c02a812f259a2522097c88b045207ea031c0110ebe03ec097821306624024189825700aa40e43548315062205ac0998005248a018c002417387f632ba0b5c0111eea18ec31a9305220a08248e683d4825f0cc41888011049e08140ac81890b1a20ca07dd3b7002102de1fd8cb8816733945b18d1d08ae3172058cc2919ca30c2008c011041e02c400880050abe53d2058c011041e02cc002801101620bb412983d505e6157c0b0815f0662016409c84dd025d02ce002801101620bb41ea82f3066618848f785a30abe4f12058c0050022157405880b3049618ec1288589059e160c0b583d501f6492405b855f0e5903ee19880fa82d7173c2e6872c81f700441ea80050abe057c09c92951f7502ce00880050166157c86140b381620044002833100b203ec05983d305fa030c079812f9fae1d0c2af87a11f7503ee0088c530162094c05983d305320044178824700b200142af88d302be0aac20f8718816f54041e440b1802202dc2c480b106724864002855d05d61ed405987c107a60f2c31d840504ee0f8a05bc0b1243202cc1e98754816715ac00840b18022001405883d30abe057c09c862081630ce4199801105e2555c35286ab000a15741ea814504024cc40688425095100460029245002102a60b48f7e80bb00ac20580728023017417680110e5e017412480a90a0e0014363830f0e124f9403980b1296901ce042807281630c3c3f8860e80bb001400887090e5e0174008800501031cbc14685b080e7022c05f80c9076a124202ed3450b61004602e801101520bcc176825300e6103c0408339066a4b9c02d80b309210206039805d05da0bcc054801127e6020402c80b1016741cc05940b1881e106c248408180ba0bb49f982f300e609f4008840f04a602a42c283cb064648641998e8d18b61aac35286a900b6542496e84910c6e136c0ea827723de07f44ed8b0b02be0df43798547007a523c058407380ba0bb412982f300220014212888b23de099402e82f305da094c0088005084a222c8f780a927e601cc02c833104ae07f43c8815e80e7001421184250d860bb412982f324320ccc35586a900b6248ca8494af08e21a1c0ea943680bb004405480050956020402e8339066a40e497386a9062a016c24883e7081e100c031c63b26c216b432c405d81520044255808100ba103c03192e700b201ca040c019010a022c039d3750921018e0318639081e001490c833304ee1aa4189805b024a234c20f90e50922191480086510ce2020458593a3224a1bcc41f8845087e1cfc24b4063881e0b949f984a9049e4dd4248812b1071017600880a9000a1b0c212842321ca01740ed92e700b20cc403982490cce4f940314073866201643a18409127a563429a84c502bd017600880050d86017419988a5048e093c14c86230cb101760028011084628244614011815203ec05b801105e6001402e9249066a1aac352807309ae4b341ea83490c6e254a039c2ed02ea222a02ec0110152161407d80b705e60bb417b805d00b208bc31b874320e63f5c20d807309ae136c0ea8483261a26f48f781e1002e316ca418afd033e352a039c63700e50176002921906720ccc35586a5130a11641ea8b970435004607d80b7025e18e40e5801100ba094410c4011839603ec05b812f01520044924833522e6161492483350626095c00286ab0d4a230c354904d045e18e497382eb059e05ac095845303aa125449283490a760fc42a383f302e6090428c8d4b14d60886a19929082e731640408b0b28661c2c93089e907422af20b5c005066a1aac352831506261aa47ba9575069e18942a3800d02e605ac20e854502b250cc2c881e509d2202c6924011839603ec05b812f0c7202a411080110816212c10ccf7504271edc8724081961a2be457f841d2441004683980050d421a8c31c8111209a0f2c97382eb059e0ab400680110256439422989250926161410c83f10fca0fcc04082411a961564303408196163414379843b0f7605241098eeb202e219c82f4011a0e60b3c97380051eea55d4040862502e605240a9852923560dcc15c8b0b002210e4682422183960cc407d80b7025e04740548005114a08844bb884b09ee4b9c3db90e50922498c33880168443229427c892108b24b9c2298490839703ec05b812f0152001419c83330d561a944c5812508b2072c461421ba59a16ba0e5c5910c721db422993dd1ec605cc20e8b0f161650cc917880a82e746a46878e72825f03ec05b80a904420014350821b06660cd402c8a89048e040ca6b828120724b9c09781cb092a064c0b941cb8b0a15fa0b9c3d70c6211cc289863d1ec6361c9ee84930432189474c814903963a9c00884550f8e1fdc2ce81730eae1c7a097d2e720720bc400286a10c62091c117805902220a041e5896d0b0a316c7468ff7025e04ac872845303aa05b449285c5092608641f883f3054e) (ReplayFast.packedGroup 6 0xdcc7a7914c86e7563c20283c306e50e0e085819f0a8e08fc0398005132e52c49bb8853100a1a9419a8111045e0b2a1b9c3791df60e0a165c3732189067e08585610a8e01cc11f937b000a265c1e182cb033e19ac1c98d3b1a661bc432b8f6f1e050e4e4cb8308870f52c442987d9187632f2184d4b1117d0b2ea5888bf2b1d08fe085840500e652c4002899707860ce419981250d4a02ac9bb84df047e481c0e682cb1a76346c266855522bd0b2e26f82a70aaa52c441b87d110a6201469483ff070e3be44d3914326e211dc65f42a787fe451211fc10b06661a949bb84df000a0ce420280732962265c1e1856102aa067c12b823f039a163c1bc86a90d56483c516842a839b563cac892130595067e833810a80e7042c0cf81cd048e093c039819326ee1a84a2d41cd86720ccc09286ab0d4a1aa41c9419f82160a9c7a49207039a0c24123824f11a60224013819f2ab5106e4298805242a1de480c43879f0e0ffc4d38cb0854f0a9c0858405000a15840e68309048e093c46980c911c6109c9bb84df0786114a153c10b000a265cac782a7240e5644165880f101a1f7441a86df0d2a4eec631430986720ccc08e81250d520c4caad8032854f042c2b082a6839b17a401881cd28b50a9e002958f20ce05ceac882cb101e1f74897956a82d73314a1c8cf6825f31a46158d3706120e1a085c12f045e00144cb810b02d63dec6a588531a7a2014756416b821604bc127824702d6064ca2d85e913b2234a0b5c10b1ef60014097824f048e08bc4cb817308ad042e097824f048e0014152810b0326516c35486a10bd20cd445288d30112021432781d50921042e0858005054a09dca19812f049e091c117899707864dec0b583310836115c35386a10bd2234c153837f2a6a498222bc24f048e516caad81cd1511114e8fc8378883700141e1812f26f6265c117810b054a09dc0b583310a8e523a198c6df1ab228fc627808f167d05aea19958f27523f7a085c005025e08bc4cb810b02d6352c9858d3c82d700140859485025e0f0c039840509be114c0028997025e08bc123824f02163dec039817309be10140b5856482e717542f492c91376234a0b5c005290a0f0c22b812f000a521412783c30d561a94198826523f205aa085c005025e08bc4cb83c3054a106c039810b02e64ea46ba417389be10144dc914522be22fc65d84cd02e501ce12782470326516c35486a10bd20cd4452807311a5042e2b28547000a265c097822f054a106c1e1840509be042c25285e31aee15ba085c0050786042c22bc3352b1a05541bc410b825e4dec2a38005054a093c4cb83c30d561a94198826518b6042c45f816b02ae3afc538416b849e091c00283790a5e150c0ac884321822a2415a816b084619c220dd58f275253aa097c12f06660c4c35486a506061aac19c8125022200144cb841b08ae52147bd84711a960e1c9d48d0088e30014a428125023a0f0ca2d839304ca150c4678d3d07fe44fc8a2843b19c24d1c7164457800a265c152827704ca50cc62d89b924c1106e09783330d521a943558339024a044420d8f7b000a265c22b8853100a352c4748d3c88af0014a4283c30726101426f84539a7a025c1ff9142883700144cb82a504ca26e41f14265a5ba022c2338a88825f151c19983130d521a9418186ab067204940888005132e1594097841b290a3dec13283931a9634041c3cc6911ea2daa132c00506720ccc35586a50d520c4c2b2812f08363deca42815506060494088899707861014371879704ca114c1c3816308be11641bc8457285e02fc469445f8a4e21fa1c3c38718c228f42ca8c4688af11642b983f088a70ccc189800507860ce435586a50d5205542b2812f08365214202949104cb0494a2d82772ab6103c544845904ca119c7b5441b82aa151c092811d022200144cb83c3054a516c13b83932ab6103c4678a8908b2119c7b5841504c9090e83490a51dfa4464719838b00820b0c121412f8672044409283330d561a94354815508360014a428997078604bc1c98d4b273e34f2097c5650672054c0aa854706660c4c0928111000a101426f83790a4e04bc2118c4311a504be26f8631294204ba20dc005054a0e4c26f8005054a15942a38997078610141f1841506f2149cab28a8908460f9c20f8d86882b563c37b88be87c7316c377439383264b721c1c2990d1104260848b7a86e71a4c34c900286e30eb41d28a4e869f1bdc37743498862452216dc66114650b2e2eb82b987fe17c2157d501056a134a156c79d1c690a9e39d840f045509de31594af0bc64f5433194a284cb17a41f8837908ca138212bc0c305fd094e0c19446843738d421a91508433335480142138ada33fa104c6dd0dbe315a0e5ccfd1a5615240e541a386220e441c98d530346057a100cdd70d9d04266888ccd02122a020fdcc3514fa34343ca8c7283b7316c39e41cb9a96333440c8d3c833f17a428092170ce105d622f865082d717a432941338cae34ca097ccb31a321b3468f41098dba0b2a02dc6df18d501466958d110b2633f2008c64907e10016008846300b6004400280510abe083c17291f9082a0a745d083390666051caab93c50b42168c4c7405b8022016c8fc872e80b7014402d801123f24eda028c0510021018e0a88f9680b7004402d82e508c5016e00891f90022)))) (q (q (ReplayFast.packedGroup 6 0x12f489b413d94f60de2024d58f07fe0122085c0a9141201cc008890b15124a74a6b824b004602942c28e8d18b60014352937702221aa435583c30c5a481c11f813d0a8e054c0aa814912ae0b5c14f81e31f6a1084ab183f10caa47941f9810b078605b671c916308724552085d58f0a221f6c37d867914763402054ca0900e600444858a89253a535c1258023014a161417380050d4a4ddc35486ab032605d40b68f630caa419c0858d8723960fcc9ba80cf218212ec22c93f701521b5c05c815e81533a34088854702aa01241e181ef0b3602a433c88b9104902a66168a7118d602a468341ef9c6e454c21c91608093563c3b99590802301cc12580230c820014039824b253a0444a6b86a500464ddc052801120ce012426f840506260f0c0aa83790ac210b406287b5296d07267168ef91eba02420b2ce3b229610fc8b240a58ac61902008ca0900e6092caa8929d29ae1aac35286a90046242c544801126ee101426f80a50dae042c32583e7025f0a7429b410b8d521aac32381650ce10296a6b86a90d5615842c7846701c6192a024cb952b1e56441ff89a7101e20143ee85110a1e155434a8853074e2912008c62d240e50440aa8405053e004490791d10c95008e011858900e60ba4039929d022200141e18405014a01241529495021618c420e866b231d042ea6b83130496282419185f921420afc140954f057a3be488a8041042e08f43ac875b25421c0c47783b321b23e6c7164049800a01cc125929d0222029420280230b6a535c18983c31412242c54485831d1a0124746812f0222029420286a90d560f0c173810b070a0f9c232848109c60de2085d54f05ce55447468c5b0222029420285b5057e0f0c32a833f0cd226a41f884e3037207fc524853323a20a7c0aa8b2b0216164464381f107fe07ec1e7906480930afc31882e71d2e42a481591490f6a05440a380491e0241bc0e49568825f1aa435286ab025e0e141f386270526558a097d54f05ce554408880a5080a16d415f83c3067e26a41f881b903fe14cc8e8829f02aa1564085d1451dfe429c411906b009207ba011c07305d201cca6b8023000a28244858a8906261614125929d02220f0c052810b054a076c097848f296d04be18986a90d56092c09781f50c624c5a0fac90b0c360a4c73a41db8aca33842d4805122cd04be33582bd05ae121c9bf842107e1042e0028073253a04445048023014a535c4858a890b0a0b9c35486a50d560f0c0c981751ec605b40859375025e4f74318845922da458c67081f4825f0fcc32a81110d4a1aac4d481db025d07ee37c866d03f504be62d812f148e1cf20edc54726863382097c1db147619e4393882482170b4424840a5ab1e521416583ff0a221f6c3ee880d108e1b3c34685f0804701cc12594d706264a7400283c31412008c15280a5290a101426f94952286025c8e2815317264192011c07305d22824039890b1512535c35480050b1e119c328864b12164a7408883150d560f0c20283f10a6612e48e88d872416008c0aa814719c2097c50f83c322d21054a42407380e6042c097819f8ac63d22097c0730b1201cc0978005033e160c4cb8c5b04ca34f20cfc00500e604bc50480ab0b06265c62d8853100a067c20283c3055e0ffc4d38ef919822dc40478a74855f316c132c559291d067e62d81cc825f00140858277025e18ac202819e825f0a94a42812e833f0014152948507860a9a0b5c85325de05aa085c0730b1201cc504810b0b0600141e180ab2b1e0cc44cb86e30f2e30b45388c6b0b7e341a085c005132e042c0cf94b104ca190411787ac84cb52c41528853100a352c9ad8ccc833f067c0858073000a265c1328641045e160c62d841a84cb10140cf810b000a265c1e1863104ca08bc1c982cb054f0ffc8a44265800a067c318840502162824055899707860ce41998111023a1aa418982651d2e316c74682a700f205440a381cd055e452421e8962833f042c0028997033e481c152872910a61f6440283ff122e0ce40888d2c821701cc00285470abe158c1c1819f021618c450486a90bd23a3c19a8a89023a055404480bf018e134c2354383932e0a9439483ff26e205aa0cfc073033e160c1c142658d561a9413243938f5a0ffc6be4383845e00144cb8c5b0f59067e002819f240e178c4cb8a0906720ccc08886ab0d4a099462d88530fb20a9c2ac83ff0a1e13bc68842cb8ab25212153c405132e0f0c1f19485054d067e2f1810b800a01cc2b18547132e042c11787ad0d163dec1ff9290821700142a3899714120ce419981110d561a9413283ff03b501ce0028997021601cca58819f070618bc7a493771cd2151c352833506661614088822f0596214c3ec9003117a4c4a165c9972962214c40282ca8707042c03983931a760014ac78383240e19ac1e18d1b0aaa04cc8b54393800a042c0398383240e0e4c4cb94b110a61f64402833902220ffc6964383821601cc1c18d3b000a419ca5889971a36133433d8133826634e21c9c22f132e52c442988050ef223a46a1438380e600144cb94b106e7151c45f423f8bca489422d419f821601cca588005132e101411f822f033e3d2490384df06e6499c68d437390a6201496487790bb229cc68e8891197d067e002810b0706563c0cf93770d4a0cd40aa86bd0c5e158411f84050786) (q (ReplayFast.packedGroup 6 0x12e48339245085905f60088049000a0f0c0be82a50cd6521421181878b0e076a0bec0112aa601240ba83eb07d21d7c35292dc82eb022c1f3802480e720d439e8ff9101a1412024c0490b1a0042024c011009201cc09ec2a926ed04ce90b867280e701cc0088a090ebe1aac3548313062a10141f888eb242e0224328866e81c703143384049800a00443af86a92aa601cc189804928b60a94a4283c3000a1d7c35495530626516c15293b701c6185ca4a914881c7185c071404980224edc02480fb89be185c01140e79ef6033690a8d3c8093151c00893b72aa61d7c03986170d521aac1f88049004a556c3354049800a0122054d2ed0ce101ce008807302461d7403980110ebe1a949bb84b50c5a19c2039c011276e048c045802507c212d4039802309c24aac03c816080e715942a3800500224edc117875f0d4a048caa9808b004a0f841f6801f096a0f0c03980a9019a04241bc80e728ae4aac0c480fa8213012c0ab814f036e15f42a240e38d020a6c1bc40cdab1e52141ff8220815312d413b858708d901ce2a386710093137c11783c300e60a6c1bc958f290a0ffc948868b009101ce8fc846a809308bc1e1860b05360de4035958f067a2c943d640238a6e0a6c055401180221cac1d88049299e001407180050022533c05480490e560ec401183df062249240178073044a1242058c5592a6501ce93e80cc8047008c2c48048804702a402480110e560ec40189219299e0c44504800500e60424a54817d016247e40114109805e0c4406640e39ec61fb2058c011249205542a38073015201240889219045e1cac1d88031299e0c445048005019e52a40be87ed1ec617a432882a101621a8c1f883f30aca1af43688d870d0a14443ed877f16a23a6416394448163004439583b1299e01240548311249249f41f284910aca4ddc0954073800a004439583b1009200bc1888073019a52a497540738152004439583b1000a2824a67804900e61a84a5c83f30d7e1abc01783110a8e14a405880cd8b0a094a058c00500221cac1d880310152492408894cf141205f41008b5121563442054c0490022533c504800503261fb2039c72b249200c408183110d5a17a43f6404980920044a678a090e560ec40178311000a01cc1f3804501c6033436c8133015202c436440a9a43208bc39586c30b061fb44a082a10db202a42ac810881531b6420280a9030d04ce008804900e6038c06686d906221cac1d88045243200bc504800502661b2421091f92a0a1cb2099c58304a6540452440cd809201cc00883110e560ec402283e7299e001409e80b1005e095c066410b8dee4982071c01106221cac1d88045005e4864002829b0c1a04f4071855d1e9e042a071c13d0d92038c5248132827b157c2b186c880e7004490c91f900e504e61d38a0481532d2c1fd918880e7004439594cf00e60124054813d09b228044a6815f0b0604e4011413d80221cac1d8802f06220014085c10b0267160c12940a981520124008924902aa172c23540a9809201cc0cf8011080a4864117872b076200bc9248311000a18ac14d828f0152038c29b410ba9522caa071c5830b9e094c0af81dd02720f62054c4050222151c0a485cb015101ce008840500924924099872b076200bc188800500e602aca8080cd81c2511a055d1a10216461421b917880e70554498404980221cac1d894cf000a012403993770c5e1a8c35086bf0d7a101417a87ed0b1e059c23380e280e700140088049299e2824055924902224864117872b07620c44039813d081e011435786c90a5a14e420f8175019a4ea42028f0b13fa068c3498d7d27f233349ef8cbc83471be439e883f292a499465b41879b0a46242b7949482eb057c17a889b218d04f60998011080a492409e8155019a4ea48d040cd802249240a3807902aa0124039872b076200bc90c94cf0622282400294570f86094c36480cd0fd904f609980110e560ec40248405000a533c17a87ed0e3217a42028565297211942708f748267004414c9218815301ac0e380a9068214443ed87dd101a211c9d185f7185501ce90c872b0762533c002862b00e62e3c1f380b1a7aa1fb2039c6630fd9012600894cf141202ac39583b1006249241888005009209fc03980b102660fac20780450d7e10b406280cf12ce1fb2099c4df080a11ac0aa86d70d7e137c8d085550a96042c6558cdf09924612085c43d08664672058c005299e486439583b106220a6c05880450d7e1b4421680cb818a033c06540b189be101429b84052492044490c822f0a8e1b440a480b10e661f6c40685f7168e1cf47b78d5a8163137c20280a980d6071c1ff83fb030d01ce26f80110e560ec40188311009209fca678a0901564924039840501521cb40a393a9080a46848db9189221a103c1778e0d09a102a60aa85650c463dd2039c63100930044924872b07620c44024862d0d7a481c20284df008a05547ba404980221cac5189219080a137c2b28ce1053247e441d40238346074c58a401180e6092c011864100e6535c352802326ee02a40858a090022242c544929d049602942c28e8d05ce044400283c3050215840a981550292255c0f18547009219ac18986a90d560f0c09e893f1e9e059415e827f016204cc1ff911521b23edc9c590228163166c46080b0827b04f41f08489091e) (ReplayFast.packedGroup 6 0x492408580110d82486439583b1270e536c02294d924a6071e26f815502920d5c1478f748217039c1889249187a0a8490c94d7022208bc07f8005033e525409c810b042e20d45b5877f103903360cf81390199039e00880e70d82073411e81c681cf03fc00885071ef600144cb81c7045e039a11fc4ff1dde407a11ed473044b1b0418783570292494a073c83501ce203469887791a7908866a88d7b087235e210dcce90eee346210bc837106a1f744068cd10be9082667885491a3d00267578f3b001107c636f86db18dd05ce6528c9902e632720f1cb7526e22daa0ccc3a7073628f209ec5d702c9042e09e8c9881ff03fc283801081ff00140cc80ff0c56292c00886c504e649aa07fc011061e078c0f892192492091c92e81870b0a004492e81e3002207c408586c724924864187922901fe1cac127824700660114081822f000a16c4a8b828f0a8e31445a892610f5a4f9a085c1e300220c3c0f89219048e4924085935702eb16140c3410b8022497400881f103c60c3c90c824702ea4924088822f000a042c0fdd22901fe0382085cb7d0d9633840fd8b4702150806147872e83ff105c80341f180220204008925d03e107ee367883f0f4a2024385877919da4c8465f41f18ab200140f18b7d132e4b820f1c01103c6043e18780050dca04ec0f88eef005e047427d810f07624b7a0f1c1c70022093c0cc81cd023a07ec0f1872b076245fc0ff8665129907fe05d917f0c9611944a641e3800a071c123824f056a004492e8997039a04745be81e318b62df49eb41e38d96160c0f18ce1128e49820fdc28d038d07d61df957283e31bd418780050dca16c47778271017626020f7c9130b66225c77941e38066119c4a041998ab206620edc40118f5073692b801083931b7c34a8165189d071e39780108333004492e8199000a49240888b51069d0666008830f000a06640d8c27325364e3c0ee83c4833306c462d8005132e004437192610f2e06643488b7d0d62197c3728c6d14ee0ebc4b041b1800a265c00881c716fa1b3c41f86f90dbe31ac2c28451189d06660028997002200141878199107e4994367868d0d161a3c42988050fb2142c0888337045e17cc64a8d131a5e427c534419990121e9437c8693041217cc0cc81b0838f001437285b109ee47841e2925525be033c7b8938d0b0a19c47c8845e83631a5428541a398920e8452840b5994229e405a85951a45067e36e8d1082730dc409c8b4e830f4fa40ba87e482730dc409c417d92e222a421f894482eb0adcab7417399420b045a7416588024a9c4c6413d993a39fc63e4109872255bc1e340fb9d1e0b1205bc2db148d02d665083a714f102ce77d8f4f0d1101260598049043502ce89f8e2d0876451204bc531206d004e00981c8809311042198e2e804b3e241a090528027445485082c31df10046009858b0021004e008924b0022001402480250112006401380130a020a94485858d0b0e022c01484070166025c833817d016d025e0088049004a00142c3858d1216022400c80270026140415280b3019202fc27084070c5a05f42148096816727244ca8979288626aa024c0110092004c05980b50c2e001415283c3027a52141538d3c816b0ba405a40b3806200440249553000a004c05a82bb016618bc30b82a5078634f41ff9475222902d600f802f006202d2059c0050c5e18aca4295912b1e0b2c8ad9264812f00141e180fa809300442c6809700920f7c0598011000a05d4018801302120594aa980b787860aec8a48f4307fe02da0b2c0052aa605f2084c04907d600440ba80130c95025e02483eb07be00440ba8013000a0f0c21184df0c960a948338ce10aca025a059c0112aa60044009804902ea0f7c0848173016600141e180130c6205f4a5884df0c8208bc14d81650f5a346c2aa82ac82cb061c0b240b38022004c024817507be042400281730c6200c415d84df07861044140854710ba161c0be80b305360594922818706120e1a0c3cb3b1482195c59b40b3878652c41918339022206c40da80b3188234ec68d8835099a1ef41218071089102cea5883ff2286451c05985b920c905f6a58817c82e70fac325410987d60f7c00283c3084618b426f8ce10aca192c1528097a90a025c8af40498022185c02480110ebe1aac67a404980260fbc024810900220f8400281732aa6137c1e1819f0b0e061a0b9c0112aa6012426f801307de042400883e1000a0f0c2c3818701f705cc1bc404980220f841f780fb0026001415294850786137c024841d22ae4594218914a81f7004c2f480fb0c9504ce15486d681f704cc00985e901f6042400883e108ce554c26f80050786061c0cfd1550692458a0c3cc5b02fb562ca3f81cc826704cc0b9c01105364eda099c3e101f6137c00985e9021200141e1924506f205ccac741098c5a47da07dc3e107da004c00880fb09be18c423580ab0aca05543af95530d4a042207dc5e9009303ec024861c81f7012497e93b680931a9436183330aca03ea009c0110b1a00440248175000a0f0c0be80250052022400c802706fe004c2c3890b030e0a940999067139226544bc88d1128620a44954187811212e49bf93d5085105f6008804902ea12e401883eb02fa067c0c393770d7a19ca0c3c005054a521425c83c3030e108c339419faaa6516a0bec04902fa))) (q (ReplayFast.packedGroup 6 0x59600883930a9a2e8c521816519050f7e3978306879f10042874307839240f40e486cb039700445a241c983961cbc0e48f1f060e2c040e4c30707be072c39781c9079e0dac5df43cf952e0eac4f241c987c2072c39781c907c60dac1f283e907720c5c5f6865d17961acc2a883cf0d9d0fa60e583df07c61cbc1b583e907430e845cf43e983961cbc1f1836b14390f961b5872f17b10f8e0e583df060e0f8c1d589f287c71cbc55243e183961cbc1ef82ed069d0f7e0e481cb0e5e0f7c1b5824a87bf0c1c56f83df0ab60e4a1efc1c9060e2bea1eccbb506d62b5211ac23529d5072e18381cb070d0f5e54c8b1b11c22f121e7c8450df6434a1a7c34f07560ea4503434fa6ce2872183c30703921b2c0588307079e4cf41e7830714e2045c1a743cf860e00445f043078ab20c1a0b2c5d71cfe045c0b24307860e0edc1d5866114ad0edea75832b069d0e4e1fe8dab0d9e1a2c744433fa9d608e417a430780220724125cbd90f362efa121d133143a2e7ca68883e842f1a7ca7541c98392085c3978243060e0dac107940b06621b2c31d8405120a35fc2ac824a860f2f8410dc265041e502c183821b0d66486c1d6430784ca083ca05833e84870724121836b1602085c0e4824306d60bb4107940b120a27cc562869f0ab20c1a121c2170e5e2f8410b872f039209941768aa517962c8c5df83b7253e231a0e4c2e5042e083ca05872f049e072416d8cbc8393085c121839305ca083ca05872f049e15640e4868d0d161acc964823916b50e4e17282170486083ca05872f049e0e4c19fd21b067e44ca0e4d26129d61a4c19581c885df0ffc177439385b62eda121c20f0e5e1b1c2af824329ea0134148831b02510866107855f048653d41c180770251085e0028217072608641b583ab06be277a10cc217077e08642ac8660877f4f8454e4393842e0e4c1b5835f05b62aaa1c9c21705b6086610c8a96842f00441728393142615641d886610d6a085c51143b18ab20eb645c8f4087270e4c1af83ad05b630021d6c2e507260d7c6058a2f1662100408b82390d3a14321c9c01105b62efa186c30d216d059634a8164867f20fc6d58401067d0e1e1c3923887230a0c482438786d60d945c643858bd61fca1c1c02f22410de600894b4845b179c11641918dba0642001c28700050dc636e87e886930e8451c430986122eea19fca0d29a22e42198c3ab073a2782189c79b1a490c361d5839d146d0c263cd8bd485eb2d9c3cd8b5485df156418642db8ab20fec0f7409b8136017a165c04b036d027e04f94aa858b3154627939b18e90b068e383690fd50af613887f283df07bc41f86cf0d1650fa0f7c7a503dd0aee5268a18856f1acc3588b3308f50abe3659402855b471c1b692c485531b2c96342a7a7d649b413c423f8ab608fa152c20504a50a3e5f6839d18e909de359836b15d508969af871b044a060a132c20f0276090c2af927302bd094e0b0957d02b1093e4fa8b1d075627e2125c83724c21f743478508845b0c641164247894600cc35584230a89090e107855f0276056a11fc55319c508f6400935f1f1e4a541a84225862e1f149af421b946a283a10cc36516fd085e1d683ab1631083626684c91969080697b83b283f755ac20b959083ef3ad456941f582c205740e8814283df4dac37c41cd8a9a2baa0e5c005002240f20e3c361195106c65838adf10fa2baa0cec3570292495a0ccc4ff0ff1064e2dc8740830f178caa5417f802255320bac31100220e5cab7898880ab0154419417398be31343cd8c66827f279c1d08aba8217004413d904d2a4503360668c1681ff33dc2a48d22819b152461140a3a58a2be42a48ae88047105c73b40178e86005a008c00501fe008c051872b0622004428386c504e64e3c92b872f01fa0444123824f027e07dc3fc8409028a49744bd8149008a08fc0c393d5240e189c0cf81390caa19a40f788350df603346708218819b174c25f86771a99028e011800500220c3c0d840818332293c1d08c468047008c00881cd1d2608041128023810200443978023051a514a011c0230b1a0044040850700461cbc1239257062205d401185850146008c040872b07623d8c33283d700221cbc12781930b12338431e833b08e603fc14083230b5201442b2842d2362467c24e8455041a0dd2051c08106221d7c07f80810022141c397822f24ae044418880050272028c394922902c603340858172819b162401140a38102004407f85070e5e093c117872b004600141d881930bd23d8c6c380e3095e028c2c2849107e60332087c2b11879042e41b88530fba201410d810f0b2a1de468f40818216004404080050022141c4cb80ff1ef6008c0e681110b1233842c28218821f29743bb8a648047008c085d25d0021039e2648bfc804703fc00280e70e560c4490c924929ae091c1278111021613fc00880230d8e260408785ed008a545c2a38561292a04e4394873c821f004408780238022039c9248111243208bc07f819d03ea008c9c381ca804707d407392190622535c0ce922924921cac085817f08060044088822f01fe072c36094d9008a071c26f802283eb039c90c831129ae0674924810b002207d40fd419d8022039c90c824f0e56042c9248311042e1b040ce4217842e03fc67e8d3d199a351c7438d2a842f160c085c0e70622) (q (ReplayFast.packedGroup 6 0x6440278059054906461f4819104b102860b2824d00ba027c05081ff11060844112865d27d6478c47684252ac612ec1a5422585d635b4441813b0d8a0ef41ac88ed084a249c112815926de01ec00e94b6844b04ec83f815502de089437691911c8655ec86b82d6844b12b47ba4211910604ec175821103fa0f4c476857b084a545a108c13b0f3e53d20ffc24d00ba0594050813b045e418c1f4902901d2151c17582cf23f220040ac81ff03fa26a4a9741ffa9d62c9c5cc419184ea24b2050c165049a017404f82bf0d96115c0b981c908e6220c2b28d85219e0bac0ff819101423c941088e6b00f601347bc832b226620fc37c819b14390846144820081431b1405082d1116a08b46d4835483231b1401785e5044a06420ffc3b9032105ce1268457013e1b2c22a856522b247e427e4165849a017417681ff0276059410282eb054e3f0c1dc85470b1a091c367883f108a1bec10881730611084633f84cd09920f620b2c21103fe093402e81c911060a9c1dc83bd05d60d64476858508be05942a3824b06d62f9c358824324c1092e58386b124ca498441f83e1154905960b28d7129e908460ff813b0d8e093402e86cb045e418c22a83e90582151c1088f7723f2390c4bb82a483ff092c3658ce1013e159417390cf049a017417681c916fa1b3c41f88450f4a205c157829f056e0dac14181ff178d0b9e365856519c2093404f845522b247e476742c187d211c2125c24d0b1a092c0d8c36b03610ade4f78aa1269a2b9a157cb7d08ae1b3c42286fb00ba19e4157865703a654dc0c8c58503210abe5be84570d9e20fc3d2912913d62b8c9a68a9e84231124108429fa3e22c12126c2e500b90916363838322fa13e40194211a9d6488c5f341658276206c72193c52a2e522420f809882531f749dd405d80ba0aa2063c4110a41017617481650d8a09cc18d809f00ba3d449f594530252031c1e24129848a11b202ec21100ba1634173405d82ca1b14139831b0bf2027c15f86cb06760b0424a8565025201741264129a21a0a0414f90cf00ee0854094826b1ef21d943ad9284849b09cc362809f049a091420494c1008a0c5c23d4165855e162c15781650aae0ffc15b86b10ab2499441f880907250ade2188a150ab222fa0b2c2af0b160adc0b28ac70aa61b3c41f87a507fe4cda0b2c2af0b1205921c9c9a7142a2402157c3930b1a0abc12383ac88db206c243829e87270e4c1578585086243f445f4393839208bc157824707250e861938be284ef0fa4441409f813e09dc09d855f08da1cbc1bc86e523f2196c0af820f1ddd09de236872f045e495c088809f0b060e8413b8865091d09de13b83a1013e11b42c1872f045e495c0888ad708b2123e2ac8eb70fb61bf440686b31d5a33e222cc91d27a9080e93a8356813f11b418783330492495c02c809f091e1b1c1bc865d0b62080c0028eef15ae040c22c931f24a9123e2369257023a49741878333045e016413b848f01121cac17681a30d064c2c28089ca891f11b492b811d061e0ccc12480590222027c1d086c5081200144c381d783ae12063598c8906da2baa0ebc2ad03ad11c609d84550c2a22d4a45446d813e09dc17682a887431b2c04f863684ef027c365863a84870e8450e419198b6115c12181911421090e121827724c106467fe87af143a06445e643e98052006412c41d3a5322fa205bc0b729d5027e17482e50d9618c404f81d3028309cc2af813b27d6514c8eb81410789027e172809e85df1fec1778540813f0ba40e9813b00220abc04f86cb0c6209cc9c9858d1692161421888be85df1094068409f85d2027a123c6b107d1027e0e9813b080a0bbc36386cb0c6209cc9c7939327d60c6ca6e831905320a7404f83c524aa031c12342ef853207220e9c2ef0b1a074a177c2e503a6162c173c01105820bba0e9c2e503a608462c482108547061c334899284a74d4c8994211802212520e9c47104e61b1418d80110ab20a0415f86cb0aca125423981d305ce0a74151821104a60444abd846d0902339450b44818902497c89942a3a2fe04dc1a882a302bd074e238862b0022125402e86cb0aca09cc36281870cd2264c8bf813703a60d4483f848e80bb006402e44958ab20bbe33082ee83a704dc0ad81d306a1123e1e282a3026e09cc9c7815f090f01dc45a4481a4be4d4a23dc01116924572238c6cb05d218c21c9c6cf107e20241c9446d9aba08046aa446ba4c253ac19586f687c30c9c1f04465865614421f0c7a5101217cc7ee86990652142a1c9c779142a53aa0b2c01121fa0f841c9836902c9117ea09953718b510c636e92be870f035c9f8433f800a0c1e18382e5070d0c1e183858b08620cfa22dc85327fe4b2219fc45b05eb0bd412583a9067d116e2c6830688af4b141b587ea88ab00c4961445385d623320b9c17308a31b7c81943138626331a1f4c3e919850c1e18381ca8893477c93241cb8d96072c81e4307800a15641c3830707c510c636589d0884308e48ed44158bae4e5a201c2b102110fc68978bca8347068c1d3839b147d0fae64983a714cd0fa63cd8d2087cb00bc0c143dfa49205fc1888c3c860f0b941a742dba15a40a2138c27110350726183872f039243f41ef82da87c70ffc0f742ef87c60da41778c7887c70bbc5d942db83920b6c1f0cc7f06d22efa1c9d21b0725) (ReplayFast.packedGroup 6 0x32420f8d309041201ce03986930d2a074e7af85f48177004402781d31a5607342aa80ba83a7013c69581cd106a20343eb85470f2633820e6c6930d2a39ec9dd41298aaa06c44d386950252203a0d8c73d065601ca03ccca507462faa009c3ff002601e404dc09b113e49140b9c173120603ec6714173802203ec64683a317a103ee26688c51165026e44f8011248a2eb42a5922b0fb6203455f89a7074101e6009889f248a137c202807901f6026c90a40fb841a35ea04dc01110a61f6441a880d247a17c434c87230a1e0cac04d407989be101403c8d7b199634a203cc83510a620343ec89a7245a33ba009c4df080a004402794950a7a01e413980fb0026514c5cd817127560e8c56641718e4e22ca07dc56519c24602009c04f292a101426f853d1af601e4009921480f318c48c24013809e525420284df0a7a35ec00982bf05020cec2fc827300f243ac2a3821504d61d943ad92850e7902ee41a8853101a1f644d392af17c902a66bf92148027013c00980790152004454a801103620a4c79a40a980f202a405b813b0d8e4fac40d94531c8653749e29477056a545c44b840f0ca61b540e940a987fe004454a80a91e6a33846c281648153494c318409b8aaa2f4203cc4df080a1e4c903805fa92a338429e91808027004c139804f0022017c2b093510361017e2b28e930aca1b04139854700220a541ff8a9500f20c5c3d9805e80f32a548f0805f01f607c202fc4df080a088445f4013809e01e402f856500263a4a02fc4df080a0a0419d813b016e4fac40d856128a60ad494994950a7a3f24875902f2712448a009c0790022282c2a384050aca1b44316801302aa4b5c0ab814f06a2390ca6e835727a24a4c1ff800901521c844d3923d101e1b7c3df82c480271594368831b0c5a004403c8a0b20f2095c14c8013062e0d5c78e814907fe101402f87b309be08842029215039a48f41c280bb07821c844c391cf0011004e12b90790636151c1e2818106a20d4c0a4814d06320ad41ff80111416101414080090152004c5288721079a359491e407980f2026c12b81731d261592054c5f71012209440787bf242a1b7c16285028137095c14c81730aca1b4431680a901361a9c3558e43203e3c740a482ff078a031407281190b0e52340db82bd1082194a04dc0a904ae1014008809b162e0f141a9817106320ad42c3864d18b60ffc0e6409b86360c5c08c835707820bfc0a4809a83e352c40e6c7ad26e207320f7d135133d078e7be8c7683a719ac26f8631083a14f48de41cd97d208e45bb40a1a6e202840f141b189be18c40d8853d1b05072641a880d0ef2116c5f241b182ca405441a880d02ca1de40d883fd16a505960b2923d16e106c611c85ef131a2ef20b2d40d247a2f92050c1f10141044e139938e814350345f4404f814200140b280a1022609940d88113009e074a0d8d21b06d60732089c0a10362059410781130a8e16240e4829703dd07de8eb82ee83df0b6c861411382ca013c05081b10502083ca0583cb0676044a0b2c559009e05940e9c1b1069e074a0b2c55902c9076e05b813b0d8e54540ad807703fa09148eb917c83af1b1c09d853f0ff616942d380d082cb0a040d880a10796013c19d81651ada044e12794eb076e23fc47d8b2306de28745cf81ef047608c43c586df07f21ba408986ee82cb06c4050804f02ca4d741a78b7d0d9e20fc3d2846b07e105960278164836315640d880a1040a013c0e9940b024d074e10b82348363162c2ac80a1009e0bd40d88d6d024e161462d88be8363028402782f302ca54e49af81630361059609394eb03a605941958b5b0dee4ca20e9cbd917962e7c36f8474836308fc0d881d302ca2d6c5b3944516f21acc91741d397b22f2c2e88bec83632d745e681658752540a050c0a1009e05940d1c5b1032b00446b14165809e15640b2419190121e949574173a7d6514c1e24165952a0f8a05bc31904e1028605b80a1076102de2ac915b04a501e603c82fe813f4f54907819480bb18ac935404f809e001402e8589009e027c02e8eef0dca0284397822f0022160c2ac80b6813f01742c4809e81430044240409f809e001402792570e5e09240b2811d045e016408880a1091e066404f40b7a03a1b3c63f883f06da1e9448281f68143013c92b872f0492059408e925d045e016404f819907be156405b409f80222df42ac86cf107e20242fb890508920db40ed405d809e0014027925d0e5e08bc008805d0e563bbc0d1930b013e236c453409f90ca556c7bb817080bb013c3979257049204440088165013e01740504165823a01641878379020624f2050c04f00221cbc117925d06264c2c1f591d50f360db463f405d809e495c08e872f00b202ec56b830f20420444008805d013f16140eb405d809e004492b811d0e5e016405d8ad7061e4084156925d045e163c2338267034653aa027c04f00ba16240b2405d81421b1402e804f05ca027c10783d5077a502c11783e911da249c2c4858b04360dac198930b03a505962c581c88143017402782e50b12162c13281b10435013e050858d013e0174176816502e6137c0508405049a013c4a48d6d11061b141de88ed084a249c0c882d726de3dd20c8ce4f21ae53020b9c24d013e02842c686cb0aca115c20283ff2311013e0508165049a017404f86cb02e6))))) (q (q (q (ReplayFast.packedGroup 6 0x35b440080fb054206420edcec927f9064697991db16f503ee34b8d2b19fa2a042a486fe81374bcc0eb8f7b08b64c2c96485d50136442487988350df61dfc16382a10cf202fe32a864c8137045c502406b87560e744f89539158500a636086d50052026c00286c124ae05247778fda8053026c00983e90052220ca5240298026026c1f480c9017e00ac00c80291d26491403d84270816064407d924104f21a1c003c06b000d03ee04d94db1d26004c31a924510ca03ec4bf81db13490646444889907fe44bc3ed880d0a1a09dc442409ba9b6026a093c6c124821b540a4819081371b0436a812701361cbc56b803124ae049408e86c10026151c2b0814903220664397822f044107be0c881490c6a1b5a0c8c30f0405026e09386c10026026c92086d5248a151c0c882ed03de0ffc1088bc117a2067689784170d6e0672108c3ff06ce32346409269253e44ba0f7caf312062b820c8c1ef0322026c36086d50a8e4914920821117960ffc89787db17ce105c35b8ff484234914920836719120ffc1b3912f0fb620349348c9e83df026c17681268323026c92092450d821b542a3801306762a941ff81910f721f8c40a8aeb160e13b420b86b70a3a175c8e184470a4217f42ff8599099e0b843b5409ba48a049c009809b047607bc108821b042208b411b8bc123ba0ffc89781db11721f6c3ec8be9104a203433c883d0caa368c96d421195922b841ff821083df090c0f781298aaa04a2121c0130aaa2a9456783ff074607360e681c884771b0400992530a8e085c07d823b17b2338c11fc237157d08ee55d8a9b0dbe08fa07dc6c124a6085c2a380fb04762fb4147823703ed08fe1ce88be8477494c2a3812881f7004c07d8b0e846307347fc421b991e0d9c5ea41ef97da0d9c65341c99ff21a644a8412987fe231426687b92a3a112a093c1270d8204a436a419d9fea1f6a094c30f0d8206540ce4127824e07bc11a924524821b0436a8547002608ec118812906ce086c1d281f6825307241ff8abf1746320c1d4812884772a0c0fb423580260bea116c22d046308c41b38abf178108c655f8c80845b2afc570421b957e2c6a0e4cabf1685049e929854703920814a05821b024d08861ff8abf0bee190c66b4127800a049c0fb421b800a07be009924e8393004c0e481ef2816494c2a38005049e07de1ff807283df001492741c98026494c0a681c907a6061e92081868393004c33e41b1822e299a0c3c6c11fa20d42035c28300d505a67408e0682cb412c1438de681773e4c85940a1880a277400483911571026e74980130c69021602783a916f5017e0b4942680270044009805f2aba22ec172805f0022004caae88bb120e013c5a4858b010a0ffc04d408592b60e8c47c405f80be536c0098079809e276202fc079248a004c05f80c900f24e1c273804f00be022c042802b0032102c24880a10362240c4bf40a19346406405d40798026013c02f955d12861b7c0e4405f913e2762009c011009e004ca6d805f00f20b94107940b03ad01e602780110026536c03c805f809e004c02f80a1041e502c17294db009e3dec0088164814302840a0c273226a1b1409d855f03ed02862c486c504e6536c107940b05ca0044a4a81ef014219a40c3405f84360ba400994db00be004402785890281086e02f801329b60044027821b0aae067c0b2421ba9b6013c1ff822d17dd0506a4a822080bf017c10d86c504e61c6c009814129b6004402782a30e52214c3ec8231225e2f22118c72907fe07f210dc0130282536c027821b07fe08b691d81f116f5086ea6d801117dd017e027801300be536c008821a844b152c0ff421b87fe3dec10d42218c6210146bf821ba47a2f940fed21510a60cac40287d91a59076e276854b2795017e02780130282536c7bd923b117d004e009805f03b6494c36081fd042f0c5c1dc953f281507f61728011024d076e0fe804f042e076c17695371ada18c4335841d0aca33848df41db8022076a10bc1fd0022013c0eb8d6d19c2085c1d48bc912062f9210bcb7102e62d620fec011009e4d7483381db83ae0bb400881db073a2f5c07d8bea83b731cc07d8c6083af075c590839f1739075e1d4839d167907261ff923d117e155468f416587fe05920b9c3ff02e5017e02780130022017c9228d6d1ef607f445f8547159a075c0ed8111039208e4172831c83fb004c02f804f248a35b47bd813b0d8e09cc8eb913506e60bba02fc01305ca004402f81fd03630ffc05d405f8026013c008935d20ce33847bd88530fb244bc1ff8bc91ef606c202ec4df080a159402f4013809e004402e8013270e0ba49a841f1847201ca02ec04f00264e1c6958013270e013c02e801107fe085a02ec04f002601749c38d47027609cc315892d1ea24e4c9f580771d3e11b202ec3ff00260ba402e41738bae3a0a02ec013270e0044027817300ba34ac00881f10022085e0948bee80bb1b14139805c82e7338439481b117dd01e65f783a31951004e1ff8079248a085c03c80130436227c0b9421b8022163415d421780f249140098079113e02ec10b923d0dba240c2c28cce842f336c108c54b245a22fc106c7db0d2624da0ffc4ed0d6e20ba0fec1fd1206338a0fecbd119b62d8411c8abe8177073442987d9106a20342f88699277501e6008804f017601e407d8bd70746) (ReplayFast.packedGroup 6 0x20c4930409b800e536c042408199d634ec65e859f1a65001e04d80131e5e026c003801305e62f4a003c007002634ea003c00701020dac0098be0800f001c0098d190102001c00984cd050219d431d825517be2daca8583a91ad21d02040c0810026346a040c0131602020404d809f80262f4a04dc007010b004c69e408180262f840408007099a004c042935d04e62c7c02d80b70276206c9f582b529ba0c0c1d78b6d18d623d433d80bf1a7102160098d6d016234f46998c6b24ca114441f4081800e004c675808526ba2c7c02d8080810b33ac2a786750c622db42b283a91b0a020623a8d3c802f325c5ee40078026001c00b805199364af45f040478dba164c3f08982802f491400b40458962259a00bc013000e346c9c38013002e34ec00984cd17c2326c6758eb10b0e29c200bc013270e34ec00984cd002e2e9c3a040178dba341a003c013000e494c3608217163e419c92092450bf2151c19d805b008a062c00b8cd91a2e2a2c5788b5f09da1be43718ff90f02080a022d2530d82085c009800700b6490458f92450a8e005c5e78a630436336200bc7491a75001e003825505323a4a003d2531d261b040098051270e001c9228217040a2524343858712ae005c18d804526de05548e64045808e2c02003c6c100a24e1c9298e930026491410b809b080a02141ea83bd0d0e222c83c800702aa053c6b8835725260112003c01316021b04538808106360604142907f0856001a04dc05100261b049298217270e3a4c04283d5077a1a1c4458a710b0a004c5808957030a026c96b81551ae224cc1418ab88137004c5808047010309e41a6801d005a16aa023c0810202011c2dc8d1a810b01449c39253029a0d1c9c381868103059414182891bd1014692985470d82004c10b8b1f00b6014469d8d1b17ee01e60c98d3a80a3346c91a8d3a809f132468b404782d23a041ed4017802e09e2022c0a1126629c2014ca71022e2f8200bc7a91ec1004e009802900f1004e023804500261cbc32d83788027011c92e8045061e00a40278017013e495c56b811d024a1cbc0188199033e001400984590b1202d411780810109004e0098029008e011400b809f24ba013c92b811d024a2b5c01881990e5e0c3c028809b016901462c4800524ba2b5c040925d24ae1cbc11786c510a2014204fc0170d8a0114023830f0026001407d90730e8606544ac938f06a6087409b8f1707890216a4a939102d6176430240518c7652540544017808e0114014804f014603ec00b9257022202142c18cd50b12525446b8050810b495c56b822f24ba0c3c2c4809b1ef6020420d401781f6028c02380450052004c08a8125002e021417d40179fae1d0c83985830b1225048408016810b527c9b48637299901466a0813d1989011602380a300a2495c3978251049201140818ad702761b941bc8423263e49543734045808e0144397824904a2495c08880450052028c187804f010a497456b811d08b20664394809f016b0e6461e409f99aa020442987d919c2142a042c04700a21cbc1179257022200a4051830f009e497456b80850136352c9858ca9074e2a0204dc5e9021d02161178f7b0102026a028c0470346004c07d9073045e00a4051804f008e497409c804526160144042924912b2044410e821f295e058c05a40858d8a00a4027809f1a950146014804724ba013c00980a301f641cc117813900a249244ac8111043a2dec588817501361a4c3948ca915021cdc0e78ccc80a33dec09c80fe808b011c022830f0346495c56b811d024a1cbc27c893d06f10116023925d0052011c1878013009e064492b872f04a209240f186c5023a2b5c0cc840900a20f7c61e897b12220114169858f09223fcc956405199aa01440428a8083c7011c0c8872f04a208bc92b80290146004c027811d1a9a4c741678501083a0ffc431410f9386043a0c8c0a3046902d639480b4822b495c02340ffa592175c6a340fb8e5e011a051c005008d026e96488530d32175c3ec82090a15011e014804f17de004c01492c7008e162c023820f0052013ca058f7b002609940f187ad046e0cac56189f115d213b42a5890c80d724a43444047802600a49638029009e2fbc02380290026013c035820505da502c08a92f303ae1eb2035c0470052004c02782ed03b64bcc0358d6d100203ec150842116f501ae0ed92f31ef64c2c22d92c9242a175c03590f3292a4f54a57845d23c20bdc89a889c80d7045c53a40478052013c5f7806b008e0814a058047009e00a404d839d18ed026e02780130052045404d8237242a1634a4a409b95860e740fe84010b1a2b72023c04700d700a400992c6808f013c01480470322004c1088d6d077254dc04d806b046e4a24964930b0d3229e407f907a80d727c403580a315d2086e08b9328842300a402780470322078c42987d9106a20341088d5714c90846014804f03c6004c5888237022e116a0c8cf7b2a6e1ca204dc23d0d8a3a2a042cc7706923442023c0470052013c5f7404780260bec014809b010a013c01481150796004c979833b008e064208acf7b2a72067a023cfdd0316116c41a92c9242a011c3bf85db0bba175c08a8d4d040720943b782c70cfe0b34847843f0e1e09a4145411586ee22b4458878b022a1ba20c8c029009e2dea04dc04f0052076c00992f30136)) (q (ReplayFast.packedGroup 6 0xd848838e1920263eac06e806100fe0714951910d0e6202f40df910e81b3071403f836105be0a1c7368dc91cc2126c07c80d92551045682e82871be5044e86f82871c69043e08689e3290a208a02cc10d0986486492480592a5a0e62086d349078643bc08192188213071c61c410393a60082080c73900f6006c02680fba406056a073c0e72a4e2ad2073d1fb04f9037e27b8976815f001c19f4099800e0c1c1df405b800e0c1a020c35d0057001c61c40178272005a010c3110211003e01b803f1b650006007829d040a001c9e782f305e2039c09280010c2e05f2007c2f305e208140738001022a0494007907d210e1d5c21b8df500424222007c20513f60f52000c2f300020a74148800f005612ec9ee89fb1e8a1b0c10585870b5100ae17982f101ce000414e800f00560004010c2f305e2039c03b829d001e0b94081826d0042033c020858d00b5019e9b28fc080b70554102804b0b1615d41ea805b00ce00b40178179021a08ac2f686ad0a5216a2033d1cd24de0e3c3274041840a00ac0aa82e28057185c055402185e60bc410280e700ee0a74007810100560e242c6840702aa02aa007c291053a0bc410282e5096e25240f089fb013100061028949000212dc092802b0b164f3c23094f5084d00064a481e105e60bc407382e5000e000408786170a6d00064a481e1000e4f3c4cf849305e2225c179820501ce040c0c582810796056405781bd001e266c000803b006e4bc41a080210082019c07d903921f5019e14c8293212101060da8f12804310e401090390532442a010c4390502044c1499094801f0f2c102810305e60bc40738949000e4f3c44b81e1133e124c0ac80af0242046c0af8281001e399c7268e570106008470180411c2e0a4c7ba84191d2e485c833861b0b161592020c1bd042a0b842fd825d27a6035c0938ddc80430a64732400f8796081408182f305e2039c4a48007279e225c0f0899f0926056405781bd00ce062c14080df25061d443a6873125aa0084020800f026e0a341498e08801f0d040989287082e003c13541379bf20a6470e40419caa392c6ff841305c240e470940218796062c102810305e60bc40738949000e4f3c44b81e1133e124c0ac80af037a4a0c3a7870d0ea21cc406f815f0a8e044403382e5036a0104010813a8083000402092871b3e0d0409b413b8b22062c179858b0b0e04ec04984c9098e11dc109413b9b16367c9d3813785263642010c18b25061d3406f81a90042365c6cf8da10526104c1708d9080434a0c3a7870d01be024c6d2847308ee0084161840d1082388a057c18b050204dc6e78dc51b8e370c04180df1b9a0a641498db91b760854170893b0bf609743b287691b6a1c343a981a9015e362426394fc826f062c14080db027610e409b803b07164bec3b887030376131c3868f81012606a474e413b85023fa47e98fe705320a4c7cc8fa9071608543b1893a8273110c21d914e826f10e47ca82991fb1044e97d803b219503ee94187510e0a0e2c85e40e7895a039c10590e481cf16dc2c580e6813302644cf912d010e4f3c07d8112824f06a46cc4125840a12dc080410f8a56043a08ac007279d043e0a193f700362cd2081c205011612cc080d399133d03fe2b385a881f716340a382ca81cf03242c684e4817f543405f950b25e62c8205fcaff2a162daa05bc1db1d92286a05ac56310f21b6435e863481631b0410b9252802b005485c8443086e37fa054cbbd06ba3022051d0d9050e38b2050c21d04b600447eb409b8bb2474c9b187ee80f3182477d405b871a3b52023c0c30601005e71784371c65004e2578670800f001c00989be800f001c0088017008e01e49b6805a80f3001c008801700b6011c0038079023a049404d8ad70062066420480170e5e004ca6d925d02221b1405093d12622214448e84eb05a61b542a38c9b0b1e124425f850b0f4a1ffc53889391a35028636286d5002205248f594770601026e0038011002e0bea042c1490da9014658080511a7901e692b8006808f001c02380170022016e0098b01010a01461b68c9a808f001c023801124ae049c3974047800e1b04008925703de1cba00bc005000f004c023800729b601e2003c007008e026a003c047002601440038017008e004c03c86c50026494c2a382170b1a33ac02d8be118d632f41ce8e7c800f011c0098051008e001c00980791d260bb431a409f899a25ca040d1830ae210e421f9176802f011c00980510102011c00b809b8026491403ccf2f1a79005e02380131e5e0214009804700f2028400b40798d82004c9298547042e0c3402d809b0b0a20dc3ee80790146336203cc0a900f2027c92d40a9909e027e0738d3a81371b0492982170a8e004c02d931517c241ec5384047808e001c172809e808f004c02392451a79011e0098047270e445c023808185da001a023c0070026026c04080470026137c670805d0aca02a435986cf107e1e941858cbc8153101466c93191959028e1858cae8103011c44f80130101011e00380470026026e17294db222d011e2c680130136445c009809b113e028c68b8ce71a5e0aec2aa80470b0a340a051c0130143346c5388ceb17c2326c2668eb081370b94003c01301362f4c003809b00263cba003c0070142162c0a082188143004c04d80070ab2083ca058b1f00b6) (q (ReplayFast.packedGroup 6 0x30740ad835d1799056e0b28aef000a056a0b2cd0702ca34448338d0902ca3444922890319ad05960088bcd000e505a0adc361191505361f383ef0c4d022604488af1d210406182911c81f7045c55140a9800e02a205cc1850306006c05c407d800e040407d807d06d20db446a80111119040603e836301f703ec002800700fa0cfc48d835f11e103ee03e800701f6242446f83650022224a07dc07d000e0d7c48440838b26472427986b7082e153ca03407d810603ec47f8011116e01f41b0895e81f7020c03e835b12bd020e003892e80fb01f44eb807f8ac6005203ec101135e275c0028999002a49142a3807f010601f40a687f50e96056c0b291bb09ea03ec2c6886a82cb13cc0a687f50e961fbc3ec807f00fa13d49dd830b10ea16344b7415b829a1fbc3ec88e709e64eec478414d80fe020c260410180fe01f44eb800502022f64922897d0b0e1614437896909ea490c1854101800a04042c388808203161447f80150a8e01fc03e811709ea1d1c3ec85110eee03ee92283fb12c9039e1888402815f02bc098408b8112022c064890e817307e41f28394812f2ce467e4079a0aa3aec23c9058802b001400a8be10e722f2c4818100802b1ce404b807919f6152c08080b9060a005407d809701cd03ee2eb83ff1afa089205cc09700f2494c61b40978db2025c3178b01012e494c1ae8c2c812f025c36c81010e72494c17680b901f6238440787dd06ba44bc60c40fb86ba2cc205cc0b90c5e0c142eb8aeb15f63a1c1b88adf0b0a2bba00ac3230db21ce4929814d002a039e03c8d3a802b01e492980fb186e0bb400a40b98c5e2ada00ad2530e721b6407d862f017247ec8f3832304aa039c343801481f70c8c36c873924a603ec0a6c62f0172056c0b240fb860a04042eb83f300f203ec36a86af0e7205d42fa88110f0e0cbc1d5814d0ee905d603c835d161e08e41728b78829b29fc2c38cd2802f0cf400b40798e72494c0a689b3029a01e419182050e72494c0b2d34b2af207d20a6c6d9017201e2071c34104fe43da03cc1010e72494c03c8c19120630b203cc079020203ec8fd873924a6038c67585d70aaa0ffc9aa85f081c719d4266854f082e038c8cc842b085a05e401780cf220e050c1a08fe281c7105c2a785b51e9e04ac26f9175294e467c2c983ff0b0a341a03cd25302020d7403c873901c605942c5817515d627cc2a5814c82cb01340ba927681c7338c4818d1a80f319d408080fb0daa1a848fd86d90e72494c03c817d0cae038c42b840f02c9038e0be80e30302023419e85fb0092480c07e8f651b5a3dca0c0c2930c69038e071808d052609f2071c3410bf63f546e184411f8902363be808d088210ec8734079a3f61b6439c807901c64a2c29b417d82fa06048d1918b086a39b20c0c18122f610ec72441818866110472a417d88563d3c2168179005e033c0e1814306823f3c7f6843d1fd105960b2864b1a4905e6215803104fd05d614e86d8820305e40ba91fb0e7204040be83a919e634cc69082390a9e07da080d1fb160e05d492991fb06ba30ba04bc6d90c5e1ce4929820f02ca025c2c183d5122604020bfcc2f06ba2c1a0bcc17501f647ec39c8cf31a6613b42c48cc302f208dc11c8b0702fb0b945b94175800a05d20bcc40128c60f3a0bad1fb17cd059610791fb0db21ce492985d3266a26ca0a6c20f10da430c6a9814c81f747ec07d86d50d4a044419a816517cd03ee0b2811123f603ec0b5c11714ed05960888165022e05ac39c80fb14bd05ae36a86a502220cd407d8903005105a62768be11d0a204c9dd41658daa1a9408883350e722f2c4818be082b71ce49298205129226cc0758100829b4dbc4e740fb8daa1a9439c9253129208140ad80fb1aa6077400d924d0b1a3c8c7dd4141970a045c51440fba4a603ec1ea413d87fe2ac209dc96d02fe0e62013c143005a009c00d8b4c8273001c5a24137800e43ba04cc099055104c600381ca80b7016c5f5412780fa15da001c0db0005049671c828721c5047608e8007155e517454d411d800e2e945fc8367170504569f692188227131c23f88ab2201043e11b9464821b043424f84a7232d04368c984a1234d03e60039202815302a456e40e796262a4c5428239156103669278b0116da08cc5f040959352368a02dcbdd00b6437202cc123021a039c02c80d927de437c04a8e3502a2051c835825f1f7a2aa44ef81eb155e03e42c18e8c81f3409c411938b2a92446a04ac05901b24fbc088810d01ce02540f28145035e097c7de90271552287c4ef92a307a248743d387070e8a0ecc0d0409580e20434073805901b24fbc86f832320d6025407c86cb13c6057c192882281f3036402c93ef021a0c8c07390df20d6025477f83b30e0e1e3c07c825f06e903e69f7810d1dfe0c94411810f01221ce415f92f927ed025697393f3214e0afc04a838a81b3043407380d9023a044c08a814501f1044e073810d023a044c06c8059024607945ca81251c320a2484b92e702be3b9c192818f20250496141833d050e2fc4702896d1c4e0e046ef832502bd047606c810d01ce051c07cc25f17fd03669398059021a039c08983cd023a04540a28123079a045479880d901f20f7488640f9850e0f7473540d9879a045407780f905060a1c7028ddf1cd64b9c05e80d91b3503e61e6811501de) (ReplayFast.packedGroup 6 0xd845d84013a4060562007c00f002e0a0431d8017002600ac1b08ca70026005c14080b500560d84649801300560d840948c9a8027004c0208005002e2fb40208005007f00542b18bd9008204a45f040218042308412488d2804309447994013801e005c140863a801f005c0158013067a008401f800f23f20492007c017002600ac010803f0682098c14383650502001c17d92970f6e01b495282fd2b4e034c07280f31b9a367c00780fd02924fdc00a8d470d863d4400280df0105003e00982871bea00ac1b080411b66003c0cb804d1bc606ec07b404d80260a1c7328df500560d046e6826100ca0d840038d53020a079c0b083f70e3e14bc0e08499024d00fe14092710ed90086015801306820cf4141801706ca010414082bf00421db48548f9d0296051c48a8339029e005401f936f05ad00fe7a9905120023b6c06b81971bde286c8028023871e0622010c2cf00560d84020802117620084140800700a200840158013067a005c140891502490086002802b00260d04143802123f23732010c02103ba001c01186d31cd20f243528d53072d008e01083d305aa00ac0208013050e0d948fc8d9f1bea008c2c380828047286c0c781971bc636cc0829028804300ac009833d00ce04940a583d48027005c015836500820a04003803f00e255c46b7801300ce008c82f80ef03a2051499f8f5b00420afc16a8eeb01aa37bc80b8d53020a069c79880e11cd202e4261858517b2016c50d80a9033651ba010c03f00e20a04ab88255000a0082011c01303ca0f540104013804200fc0389571002e00ac1b080410502001c1e9905f009a1b4c0468089221603cc17e82bf00260b5477580370045004e03e803f002e01c4010804d247e001c14095710da6010404680892216004c3d880f3267e435416e82fd057e16d435f86a507a6417c06d80611322529c492837b295a233488882410926070438e40898b6a1afc35283d320be02242dc80c5259a444499f83970aea4832046c7a3000a2f62044c5b50b7209bc888404d804200140ba4023837207646d2818f202d008600b8281000e011c1e3803f00e255c4140801705f60b3c015836506c20104003812500462ebc0109484804700fc038802b00ce0a0400b804705f6328cab883610082008c5d8403f80560d84020803f176200fc70e802b0502001c0268089007e38740158365000e051c6a992491cd20f0ca4290e2811300fc70e802b06ca001c80b80890296051c82f92491eb60f0c0c690e3290a2e540a78132811300fc70e802b0502001c026c06707864d2408a403f800a3874015836100820a049b78eeb009a00540a7815702aa3ebc82f8f5b037a03d406b8197007e4a32026ce1d01d60a0470e936f1dd600ac020808306ca4fb403d80af009a417c2c38f5b032e286a011c00704920944734950f11a5005e0528005002e00ac1b281c6802f490408486bf002e02cc01583610502001c13e802280a30f0c9a48102802f043c08486bf014a49040158281000e1b4400b8051011210b48f38f4f02f243e40e183ff067a028a044c281014a005c02881090da2162420285c0802f042436880a5000e0a0435286bf066a0164920802b06c2042c199801727da051c06293491e8e10b47d68fa50a2a15546404017814a042435280072482042c36882810d7e0cd402c875f00560224046842d002d023600380ca8113001c1e1934921f202240104017811a10142448016811b023419e8048802f005c42c410f80560d8464d410980560d8464d924100560d8464f86d50ac200ac1b08c8900563a14409912e814b00ac02083611762029401580410502042431b8015248a158c5ec8be702d22f2a084d24102e90296015804106ca02949208bee814b0a04003827d014902be3b6802b07a6052c03340a5805601041b2836105020294176808304aa02bc05f93951a8d02be14082ed04aa1db417b807b009a4dbc00a858702ae2f9c140826304aa426c7758f5b2a76417a052cbaf175239a41318ba3016626c2011cc9f00463222031d2190276130a020c36b008101463d180a5256a158c2ae864100c631c49f6402b80560a040038051000a04c4084855d10f2158c60c86a50a96016419a40518502001c5c68099008100ae003802b184a15540878c37248230bc616924507fe067460c402b850200ac057828100a102be002809880a30144057802a821f001c6128007021d0106020835d000e4914616823f1831043e0948c2c8107020c00a810f06ca05f2087c281010600540b2408382b6001c2a38175248a158c0418c25000e06040878c0f02523052087c5930306043c61484cd248e16f460087ff0f4a16340a088bc821f08dc2c986e107fe44bc08787db180e16344068a2b0bea1a6c37f418397121b845c24181800e49040c0859303062e1c4ba8b848307001c9208181047e30b20c0cc0f18222e0411b83ff0bae13bc0e9408382ea158c922854702b60a041ae81812482020c5e183ff09de14243ed880d05da0f5a041d24106ba2f6435d859309e60d740c18bdb04c6105c0419259089a1f9c40b86010bfe19542ea85df0c962fa20c1c6bb06ba0ffc91b841717cd06060ba924506ba158c5ec818102b62fb42c986e117c106065e38129178505d6140809902ea05f61ae8bee82eb0a040b2c0990055056e0b28aef000e)))) (q (q (ReplayFast.packedGroup 6 0xfe0f280890022003c002803f00ba0564088812300be2b8409f932880bf004456781eb13e501060078ab6804b00440078ab7012e0104007800500a2022412f8341004a055c7078153218200fc19c83350b8e1aac18a8fad00be01cc0ad93b9241e436421a89b4812f0104008800f00a2022404b8025002202240078097000a430487f8fad0a2e15545704097955a152455740418022048c9db80410a8e03a2020c011001e2adc028800f0246010407a818b0646097c1a0802502ae383c0d981a50e4a3b72020c0411ea902560ec81af132102360089526810b0014042408980a2005c2ae805d000a21e435e8563000e00fc1e1800f002216242028905228a38b421d8443227e3d3c8a14085807e0f0a00fc017248a03fc0078073003e0ce40088005000e00fc1e1832129ce005c49180851f5901ce0088aeb0022018e2c98afa80bf0c94798815880bb00442314051807e00140038011013101167ec84391fcd01061a0801e807f0c441998005000e0144031401f801e001c0088ab6802f0504022801f007e005c06f403f8082032c0a0803f10d200fc1ce86df109a4b3c02f810c807f035404f839d0dbe00fa020c01f064601740208073024a1eb404f40738b16010404f8239024a0c8c02e803f01f901be91587df2385007e0a0800f05ca040a00bc04100de162404f8007002e007c06480d3060a0d6c19180b701ee045411c8072803f007c0378017021a0384044800f05e602fa044c6dd013e0c8c05b8239011a1a6c044408d813e08e407d8323016e01ca037c007002e034c182806f013e038419180b7030a0c8c0c0807388020cbc34e87850fba0232037c017014a041419180b70dba4ea480d401f81e6001c059807300de007c00b407380de1b7408680b301aa1a5436e80cb2752133428587db0f9e029407083fb2abd01be0828016803f01bc00b8323016e007c429406f860a034a00bc017015d019e82091b90ad246b202ec131008202da02dc16502590106020813a806700b401885eb006501062c6805d0b16027c04d806704720ea4020805b000e046404b812d09de036c037810b019a01ca037c6dd07520c14037844d27aa21c4099405d8b16010402e4067a49602ba022c005015d01062c5804105e60252020c05b0b1604640038041008a16340948066808b1b0c2f1858d295e4f54331812d29f6053423480452601010692580070266163404e80410306034a04ec27d0c2e049c31b90f0806700cc15985010ca212d42344067800a18ec26f806704aa432a04dc05b0165025606a858d00b6025404d83a90165026e09686dd106a1bec07990d301c1025600880ae80df0ea4037408b9fe2162c7f0808b0231016e2c58147025a163407080c501e6035404f86dd00b602e4227924b015e0ffc277881f08fa1f3440287d9065a409202dc09502120ac42f083950622016c09c40958b1a04240878177027a026c15885e3012a13c432882eb013a11a41f68735263e264c0738454813704f40b1858d013e02e407083ff013504260a3809f0b1a038409985d701aa03cc869882510120ae2064c1130211031607984cb01a9011606780c5019201120c2c2390165060e1ae810281f701fc2c580fb002206060578105822e032a07dc58b000a01fc00780fb020905f673787891bc505ee843907d087237d20bacdb708723e320b4c35b17cd036e06a859301b5026e277809a82cb159c237415b8b02056a09ec17b02b504b62c3815a821b160c0ad405b90ca016a02cc01100b101460088050812b219404a40ed801e4e2a047c00f021900d60039400803f1e0c1978239013d002e34380ed00161b4c36c86a502aa4fb419b81368033556c494400b801e023c00a800701da01ec00e924104f6002c01a80190ac64dbc9f68561029e055c0aa83cb003e47b40b2847309ae222c15a81b9160e003c57584171fb204b41a08ee11eae434482b90910586369a096c13d20e23d940968f0482cb055ca2b8990811f005436986a1000e03b403d801d248209ec00280190ac64fb40a78157003e47b41ea8685119a059c26b9357001e2414583808f01b30364464401f85da03b403d8019003e008409b4161aad607ec4e0958e82270d6c085408f93be2a145588aaf15560ff40478112828f0bb40a0c017027104ee9258138813f027c69e4017813e005a020c09f0081033604f80cc81f7027c07d4097813e025a099c09f1a8d04c604f81d680bb027c02e40b7813e02da094c09f0a79049e04f9494824b027c7bd4115813e561a087c09f13b1043604f83768217027c6044109813e31f2082c09f13e1040e04f8b1081fb027c5b240f7813e2d3a079c09f1a99038604f8ccc81bf027c63b40db813e33f206ac09f1a55034e04f8c388197027c54040bf813e2a3a05cc09f1a9502ce04f8b7a815f2fbc04fc007013d02b65f08011160102a6056849d0219005e0088016814b16140ad40a3a95a0b2204fc131013e0cfc9e0409f800a0cfc5f04099801e4fba046c401188a0f3a044c4012721020e0078b0e80e71004039407d840e01b683f816e80cf026405f4065a41e259c2f18e8e80b7114c2f184f0809b164c04f40419716098c551403f8aaa22fa001c07d000500ae03e8a24802f2c44007c017001e0a040039526802f010400b8bed009a00ac0208365007e2fba026c0410056) (q (ReplayFast.packedGroup 6 0xf2c9a5957902b20bc41498d532406015c00640398072005c01280150a8e53a43ed87bd101a00dc922801f088a00f400b87a50ffe00542a3851b0b7900e6012803700220b9401184cd16f208e469d4013802e009400a854729d21f5491980370046491400f8001000600e401d8013099a056483f842b02ea16e44ae8cfa8077005c01280150a8e53a43ed87bd101a1f7400882e5248a007c000800308961114038803b02b233cc83f89a702de2d5c6b093c28073005c01280150a8e53a43ed87bd101a00441729245003e052401c8445007600f667989a719d500ee00f8025082e2dcc11c8d328073005c01280150a8e53a43ea9233022e00dc0119245003e133467d803b09da031a01bc0170056491400f80150a8e00da011c2f30021004e00b801502aa4914008801300460bcc01c403b8076105c6a2403ba46e16e47a5403980220b9401c803b07e634ec00b80070002009400a854716f230dc53f8239020100ee01c8d3b07fe3db201cc0170056007c00a8547099a00de6908d1b02e6338a011c29d0021004e0088013099a0bcc00c4011802e49140078aeb0046003c0008011002e1f5491987db102e13b401986bb0676003c00f8025002a151c0bf84170a420d04ac48b008047005c00780228067003c0038ab68023005c01280150a8e004200fc01720ce4904041801f004e005c0079067004701fc57d401f802e419c0078b0080330004012811714fd004e07d800103620092008d22b22620ffc4f4400d92663afc55c8eab067a1da43c7808e801708e45b78415165d00161ff877280030814005858d0056137c00b80130b1a015401591f90016001c007924500022c3c002942b002e0054001814904aa001c81c800f03160afc16781ab002202447598ee51d4203b47784001802e004c8fc858d00aa0064922800f000e002c00a906705ca0a640008b350da6046c0a486a10316000c09681ab0046028400f800d0c9a47d402d40238796103447e93b502f605f401180451e2a00dc4cd402388723c8401b80488027005c019801307aa491401182d1035a06d40ac81dd020e0e5c07c81351321008e00b801507aa004c01980230292002c2c6858b05ca062c007840509be0f2c01e4023836e056401193c68067005c00982eb05ca0f5400a815500f600e4754838f278d004e00b858d07aa002c00a8013009603ac0aa82fd0b1606dc1149067053a04b404380d11d2601dc966848b0182046401985788027001c00b800b07aa1634009807f248a00ec69f82fd080a062c1e5927b0182480c007803d961e24140028040807700fc005858d0056137c1ea8013080a005c00092450056419c140818b004a00541e58007166a052401d8047008600f40248d671d8e413c048832704721d0469d4049a5f6266c0e08fe48087001c7318d991c06371c6f881c10086035c0f68da50ea20b0c3c68e25011e472c1a08e16808f001c0158003079610fc023908f1b1a363c6cf8d9d1b120a4c2dc8d91068216ea023c70f0e221e343a9808f008e37d46db82932059011e0f99283037a372a01dc0250796010401d8d931bfa39146f58043038216e46d283870472013a01dc047007600dc768404781ba10e400380750e061c1c38687530f1e023c0238f8b20e23b041a0842f02f201e404940479336551c7e640419c8241d47e48069215d00fe2c683d50026006600b801b07aa49140908159239a02c4901401381ca029c00d8053000e005c9228012801716340058017248a0bcc0078aea80170bb400b8003001618bc12a8513080a01fc4a482f70d0e00640458119077604b403280ff001e241401f8063010100fe00b8025002a05540a78887065602ea00cc007003100e69b793f48033005c00589490c5e490413e83c903ba003c0018255080a241406c8ab68017005c74982ed0da61a9435080a300fe252417b8019259a0aac00b807f1d26252410282ed0da61a8417b801905e6490413e800304aa002c3b68905080a0f2c0ac8121014e02541be401982320eec00c81668017005c10282f712923a4c17982ed0da61a94051801526de05540058229132201ac9ab4025804a000c5f0402b80fe005a012c02505e6000c0078aa4804b005c001807f17b20094013c017099a00542a383ff02e100960018bec8043491400b401f82fa0fd421f80668023389470b8dc701da3772002c4cd0c51000e0038017248a021401580251aa6003c028808900ba000c01380cf03a210b40248149000a515c2c6848d003d00160158027019e10b4001805d00a21c5c015805d00a2009c067842d00220094001804902920ce40e880051aa6003c48292e90b1a007e02880111d7e27ca001c02500064d2c0a140038056479c008800500ba02340128d5320760dfc00780510112030c0dc81df03a21014113816d017a0be401080a5090a3d8c039801f01520e648708e3722de41b440380028057005c00280112482011c013c027004b023402880251abe00ac01f802b03ca017a015c0410022014400280251f4201649248f2d1f12003c5678ab7158a2bac1a1854909da3ef40ab8dbf007200ac3fe851e80570e6c2cc859707a2088c3d582d91006436c0154059808200940288f890022003c002815300b215245754041801e00440448afa804b0094008805103ca01041a08d6b007e017e2a3805d02bd) (ReplayFast.packedGroup 5 0xec001842b005e41fc0fa401d8832010c00e853700f614dc14e80aa808703ac00380c3007203bc81b400180020582020c00121f100fe00090c0802f3d2400b403da40e005a01dd253002d00e639c8016806f158c00b40358ac2005a019c6d9002d00ae0008c88804f00045d840258002325200fc00117fd00660008ca6801f000464d4005800a0064007800306b62a9400b9067000a00641ad800f015a000c00f800500320d6c5f68be707fe232c4d3401f802e0004002801906b6003c00180210c5e1b641748547015a2f2c54a83ff09da360c7fc4019800e000c5c6802b0a96006427680270cea001400780070006009400f4019802e419c015854b000e30bc00c8c2c8057001c60c8017004e00141d1855d0ac200442aa8d810e81009e0078007004e00ac0108aac8057005c00380270056008431782e9181e2ca41ff8d83281900ae00b8007004e491460a4027800e00cc61b82e90a9600141d18007185a2cc41ff81f0804b2ac454983ff074608c2011c007184e0d6c5ed401987fe01ba002c001002e0034002856100323222006c01700021af40019415026d001600b91fb000200346c08003193e2ec464d83ff000a0ca40e4400d802e000c011855d0aaa0032011c0010a96322200fc0170002000c05a811c803300042a38c9b07fe48ac3ed87bd238600560008c9e8027000400181368023000c006c001006a2f62005cbb909922f8a004c55d002d000600b8015248a00ac2a38001001a004400483fb07fe002c68d40118056338c0138cea801348ac00487da801b00ac00f8d21004e34ca004c7bd101a269c8e184cd1a35000600b80150012054c0ab81e50046491400380110502007c00080250a8e006453f8c371a8a34ec67d83ab060a1ae41ff85d7023e13b488e882f111e08e41008d4e8013008c00483ff1a76005c00483ff07f600dc922800b802e007c00a854719d632f4699804d0149002600b803700464914000800914fe00042668a5f002e007c00080150a8e01bc53b4009802e002400882e5000e009400a854729d244743ec8697060a39e45984009802e00dc00882e50046491400f8001004a00542a3800300121c8423287db101a1ef40058417088a133453f400b934e2962004c017004a00542a394e90fb61ef43ea8117006e00441728023000e007c01c80130d161a3c35786d3001213340058d3a8013005c117803700464914008802b002a151c225807100c200340048f8b1f9207a41c5812b09be1c04a53829303aa120c7e68fa31f9e3f1c17083448013005c0119245000e00ac00a81491aa63d9c004848d09bd003600b801105ca491400380010006))) (q (ReplayFast.packedGroup 4 0x5c00180090016174c0198857025d0026001801718a6001c0054001800e000400b80030012002e00884cd17da30dc1ad80188013002c000803f002e00142c684de8003314c103803300020ffc1fd829d001600f401d853709aa32f2000c2070042000c01e80330012010c2a5800b0082033c8a2801d0296050c01d802d003600bc18f80008043000c03e8151007a081c01d85cf0a6d007614e815c8017008400b80450016000c00b803d000e011c012842d003a00a47ea80e30006005c01e8033000e002c0028047004a10b40118207053a00c2014c4170085008e61b84cd181a05cc60f400b808e00f400b800319e6008c1ff800b251e001491587db0fb2203400a8029074620f2014cbd9099a2f8a005c03d19e6000c00b8033000e008c1ff8047004a10b41038029000a00c40a8829b0b1210140058f69065642c2018c00302ba01b429b4029840e000c00b803d09da008c1ff8047097e172438987b9089601c40ae907f02de3f2c8c3851b08890096216814b028a07440a1934b0a6e4a3c10380251ed2010c8ba841702d62f9a012c03107fe00a420b802380460092014c0291ee500c61ff8030808f001c001854b008600242aa80108087010c015404581e20ed2018c02b181e0d6c5e1401d806210a400e404398320d6c5e5403b8072) (q (ReplayFast.packedGroup 2 0x2f2a006c3ff0399002e004800d000605a461740098002002401a802a8013003400085470006007c00a8027001e0c142eb84ed07fe142410681fe800b00dc000c013000e00e400480050002005c005950100660a7481b400b80160a74019400b8012001400080170b1204ac81b40098072001c25f8001007a) (ReplayFast.packedGroup 1 0x1c004800307460014000800b001a00d4675400d8022151c006400b801600042a3800f02e630b2007c00906b6000e00580010a8e000c5f0803502e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37896 : (runProg 6 (evenMask 217) (s37896,get4 s37896 0) p37896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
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
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h42 h46 h52 h54 h63 h64 h76 h87 h88 h94 h100 h110 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u106 := (R u42 Z2136 42)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have good : Claims4 f s37896 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,Z7307,(R u1 Z5 1)⟩,⟨Z794,Z4932,Z794,Z794⟩,⟨(R u42 Z1729 42),(R Z5458 u114 114),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R Z2638 u52 52),Z6800,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4119 u63 63) u127 127),Z7476,(R u7 (R u1 Z206 1) 7)⟩,⟨Z970,(R (R Z5056 u63 63) u127 127),Z970,Z970⟩,⟨Z1951,Z5618,Z1951,Z1951⟩,⟨Z2910,Z6892,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4312 u63 63) u127 127),Z7620,(R u65 Z421 65)⟩,⟨(R u88 (R Z1233 u87 87) 88),(R (R (R Z5182 u63 63) u114 114) u127 127),(R u88 (R Z1233 u87 87) 88),(R u88 (R Z1233 u87 87) 88)⟩,⟨(R Z2131 u106 106),(R (R Z5822 u63 63) u127 127),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3351,(R Z7007 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z646,(R Z4598 u114 114),Z7808,Z646⟩,⟨Z1461,Z5318,Z1461,Z1461⟩,⟨(R Z2347 u125 125),Z6675,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3534,Z7181,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3824,Z7342,(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z4953,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1803,Z5490,Z1803,Z1803⟩,⟨Z2662,Z6821,Z2662,Z2662⟩⟩,⟨⟨Z292,(R Z4168 u114 114),Z7531,Z292⟩,⟨Z1023,Z5085,Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z5648,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z6912,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4352,Z7661,(R u76 Z477 76)⟩,⟨Z1282,Z5206,Z1282,Z1282⟩,⟨Z2213,(R (R Z5846 u63 63) u127 127),Z2213,Z2213⟩,⟨Z3390,(R Z7029 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R Z678 u46 46),Z4654,(R Z7828 u52 52),(R Z678 u46 46)⟩,⟨(R u62 Z1510 62),Z5341,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2432,Z6730,Z2432,Z2432⟩,⟨Z3611,Z7218,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R Z7390 u52 52),(R u1 Z41 1)⟩,⟨Z888,Z4980,Z888,Z888⟩,⟨(R u36 Z1833 36),Z5516,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2740 u54 54),Z6858,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u71 Z319 71),Z4212,Z7552,(R u71 Z319 71)⟩,⟨Z1081,Z5112,Z1081,Z1081⟩,⟨(R u36 Z2031 36),Z5745,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u121 Z3048 121),Z6938,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z538,Z4414,Z7770,Z538⟩,⟨(R u28 Z1349 28),Z5236,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2239,Z5864,Z2239,Z2239⟩,⟨Z3447,Z7067,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z714 7),Z4698,(R Z7852 u52 52),(R u7 Z714 7)⟩,⟨(R Z1600 u87 87),Z5383,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6756,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3661,(R Z7263 u52 52),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4062,Z7422,(R u7 (R u1 Z89 1) 7)⟩,⟨Z922,Z5034,Z922,Z922⟩,⟨Z1905,Z5570,Z1905,Z1905⟩,⟨(R Z2851 u63 63),Z6874,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4264,Z7602,(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),Z5158,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2078 u100 100),Z5800,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 Z3183 62),Z6964,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z4468 u63 63) u127 127),Z7788,(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 Z1399 28),Z5293,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u76 Z2278 76),Z6203,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3495,Z7139,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z751 71),Z4907,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R (R (R Z5407 u63 63) u114 114) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2521 57),Z6776,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3716,Z7282,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,Z7323,(R u1 Z12 1)⟩,⟨Z798,Z4938,Z798,Z798⟩,⟨(R (R Z1761 u100 100) u114 114),Z5462,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2645,(R Z6804 u52 52),Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4128,(R Z7484 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z984 28),Z5060,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u110 Z1961 110),(R (R Z5624 u63 63) u127 127),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6896,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4319,Z7624,(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z5188,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R Z5831 u63 63) u127 127),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨Z3357,Z7011,Z3357,Z3357⟩⟩,⟨⟨Z651,(R (R Z4618 u63 63) u127 127),(R Z7813 u52 52),Z651⟩,⟨Z1472,Z5324,Z1472,Z1472⟩,⟨(R u126 (R u110 Z2388 110) 126),Z6714,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3581,Z7193,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,Z7367,(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z4960 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1814 u100 100),(R Z5496 u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2697,(R Z6827 u52 52),Z2697,Z2697⟩⟩,⟨⟨Z297,Z4178,(R Z7537 u52 52),Z297⟩,⟨Z1046,Z5089,Z1046,Z1046⟩,⟨(R u71 Z2007 71),(R (R Z5652 u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z6919,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z491 u106 106),Z4362,Z7668,(R Z491 u106 106)⟩,⟨(R u28 Z1300 28),Z5213,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2221,(R (R Z5851 u63 63) u127 127),Z2221,Z2221⟩,⟨Z3417,(R Z7036 u52 52),Z3417,Z3417⟩⟩,⟨⟨Z683,Z4666,(R Z7832 u52 52),Z683⟩,⟨(R u62 Z1518 62),Z5347,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2448 u127 127),Z6735,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3616,Z7222,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z7397 u52 52),(R u1 Z45 1)⟩,⟨Z895,Z4986,Z895,Z895⟩,⟨(R (R u36 Z1843 36) u52 52),(R (R Z5520 u63 63) u127 127),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨Z2764,Z6862,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z326 71),(R Z4232 u114 114),Z7557,(R u71 Z326 71)⟩,⟨(R (R Z1100 u24 24) u54 54),Z5120,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u36 Z2042 36),Z5750,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z3069 u127 127),Z6942,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z576 76),Z4428,(R Z7774 u52 52),(R u76 Z576 76)⟩,⟨Z1379,Z5242,Z1379,Z1379⟩,⟨(R u42 Z2243 42),(R (R Z5870 u63 63) u127 127),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3455,Z7074,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z722 7),Z4716,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1605 u87 87) u127 127),Z5388,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2489,Z6760,Z2489,Z2489⟩,⟨Z3668,Z7267,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4086,Z7456,(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,(R Z5042 u114 114),Z940,Z940⟩,⟨Z1919,(R Z5575 u114 114),Z1919,Z1919⟩,⟨Z2863,Z6878,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z365 71),Z4284,Z7606,(R u71 Z365 71)⟩,⟨(R u88 Z1221 88),Z5163,(R u88 Z1221 88),(R u88 Z1221 88)⟩,⟨(R Z2082 u100 100),(R Z5805 u114 114),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3319,Z6968,Z3319,Z3319⟩⟩,⟨⟨Z609,Z4527,(R Z7792 u52 52),Z609⟩,⟨(R u28 Z1407 28),(R Z5299 u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2310,(R Z6395 u52 52),Z2310,Z2310⟩,⟨Z3503,Z7148,Z3503,Z3503⟩⟩,⟨⟨Z773,(R Z4915 u114 114),Z773,Z773⟩,⟨(R u65 Z1700 65),(R (R Z5414 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z6780,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3722,Z7286,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,Z7327,(R u1 Z16 1)⟩,⟨Z808,Z4945,Z808,Z808⟩,⟨Z1765,Z5476,Z1765,Z1765⟩,⟨Z2649,Z6810,Z2649,Z2649⟩⟩,⟨⟨Z268,Z4136,Z7494,Z268⟩,⟨(R u88 Z1002 88),(R (R Z5072 u63 63) u127 127),(R u88 Z1002 88),(R u88 Z1002 88)⟩,⟨(R Z1973 u118 118),Z5636,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2941 57),Z6900,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z440,Z4334,(R Z7630 u52 52),Z440⟩,⟨(R u121 Z1268 121),(R (R Z5192 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R Z5837 u63 63) u127 127),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨Z3376,Z7016,Z3376,Z3376⟩⟩,⟨⟨Z655,Z4636,Z7818,Z655⟩,⟨(R (R Z1495 u94 94) u125 125),Z5329,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2401,Z6718,Z2401,Z2401⟩,⟨Z3586,(R Z7200 u52 52),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R Z7375 u52 52),(R u65 Z33 65)⟩,⟨Z871,Z4966,Z871,Z871⟩,⟨(R u36 Z1819 36),Z5503,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6850,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z305 7),Z4183,Z7542,(R u7 Z305 7)⟩,⟨Z1058,(R Z5096 u114 114),Z1058,Z1058⟩,⟨(R u71 Z2016 71),Z5733,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z6926,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4368 u63 63) u127 127),Z7674,(R Z518 u12 12)⟩,⟨Z1322,(R (R Z5221 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2225,(R Z5855 u114 114),Z2225,Z2225⟩,⟨Z3425,Z7046,Z3425,Z3425⟩⟩,⟨⟨(R u110 Z691 110),(R (R Z4672 u63 63) u127 127),Z7837,(R u110 Z691 110)⟩,⟨Z1554,(R (R Z5351 u63 63) u127 127),Z1554,Z1554⟩,⟨(R Z2452 u127 127),Z6743,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3642,Z7226,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R Z7409 u52 52),(R u65 Z65 65)⟩,⟨Z907,(R (R Z4990 u63 63) u127 127),Z907,Z907⟩,⟨Z1885,(R Z5553 u114 114),Z1885,Z1885⟩,⟨(R (R Z2770 u118 118) u125 125),Z6866,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4248,Z7571,(R (R u71 Z333 71) u87 87)⟩,⟨(R u88 Z1105 88),Z5139,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u36 Z2049 36),(R Z5790 u114 114),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3105,Z6951,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z583 76),Z4444,Z7778,(R u76 Z583 76)⟩,⟨(R Z1388 u92 92),(R (R Z5246 u63 63) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2248,Z5999,Z2248,Z2248⟩,⟨Z3471,Z7089,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4726 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1630 u24 24) u64 64),Z5398,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨Z2498,Z6764,Z2498,Z2498⟩,⟨Z3677,Z7272,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z141,Z4096,Z7461,Z141⟩,⟨Z945,(R (R (R Z5046 u63 63) u114 114) u127 127),Z945,Z945⟩,⟨Z1923,(R (R Z5583 u63 63) u127 127),Z1923,Z1923⟩,⟨(R (R Z2876 u87 87) u127 127),Z6882,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4291 u114 114),(R Z7610 u52 52),(R u71 Z369 71)⟩,⟨(R u88 Z1225 88),(R Z5172 u114 114),(R u88 Z1225 88),(R u88 Z1225 88)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5809,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z3323,Z6977,Z3323,Z3323⟩⟩,⟨⟨Z621,Z4534,(R Z7796 u52 52),Z621⟩,⟨(R u28 Z1416 28),Z5305,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R Z2320 u46 46),Z6471,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3517,Z7153,Z3517,Z3517⟩⟩,⟨⟨(R Z781 u12 12),Z4919,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1706,Z5418,Z1706,Z1706⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6788,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3738,Z7293,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,Z7334,(R u65 Z20 65)⟩,⟨(R u1 Z823 1),Z4949,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1777,(R (R Z5480 u63 63) u127 127),Z1777,Z1777⟩,⟨Z2658,Z6814,Z2658,Z2658⟩⟩,⟨⟨Z272,Z4156,Z7498,Z272⟩,⟨(R u88 Z1009 88),Z5079,(R u88 Z1009 88),(R u88 Z1009 88)⟩,⟨(R u7 Z1986 7),(R Z5641 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),Z6905,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4346 u114 114),Z7655,(R Z461 u12 12)⟩,⟨(R u121 Z1276 121),Z5197,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R Z5841 u114 114),Z2198,Z2198⟩,⟨Z3384,Z7023,Z3384,Z3384⟩⟩,⟨⟨Z664,(R (R Z4647 u63 63) u127 127),Z7823,Z664⟩,⟨(R Z1499 u125 125),Z5336,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2408,Z6726,Z2408,Z2408⟩,⟨Z3606,Z7210,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3841,Z7385,(R u1 Z37 1)⟩,⟨Z882,Z4975,Z882,Z882⟩,⟨(R u36 Z1825 36),(R (R Z5508 u63 63) u127 127),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2717 u100 100),(R Z6854 u52 52),(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4188 u63 63) u127 127),Z7547,(R u7 Z315 7)⟩,⟨(R Z1073 u87 87),Z5102,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u71 Z2022 71),(R Z5739 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),Z6932,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z526 76),Z4394,(R Z7683 u52 52),(R u76 Z526 76)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5231,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2235,(R (R (R Z5859 u63 63) u114 114) u127 127),Z2235,Z2235⟩,⟨Z3441,Z7059,Z3441,Z3441⟩⟩,⟨⟨Z705,(R Z4686 u114 114),(R Z7846 u52 52),Z705⟩,⟨Z1580,Z5368,Z1580,Z1580⟩,⟨Z2463,Z6750,Z2463,Z2463⟩,⟨Z3653,Z7258,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,Z7417,(R u65 Z69 65)⟩,⟨(R Z914 u114 114),(R Z5023 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1897,Z5562,Z1897,Z1897⟩,⟨Z2829,Z6870,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z338 7),Z4258,Z7597,(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z5144,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2064,(R Z5796 u114 114),Z2064,Z2064⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6956,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4458,Z7782,(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1392 u92 92),Z5283,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u42 (R u36 Z2256 36) 42),Z6067,(R u42 (R u36 Z2256 36) 42),(R u42 (R u36 Z2256 36) 42)⟩,⟨Z3488,Z7101,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4732 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),(R (R Z5402 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z6772,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3710,(R Z7276 u52 52),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4108,Z7468,(R u76 Z184 76)⟩,⟨(R Z966 u87 87),Z5052,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1931,Z5599,Z1931,Z1931⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),Z6886,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4308,Z7615,(R u1 Z398 1)⟩,⟨(R u88 (R Z1229 u87 87) 88),Z5176,(R u88 (R Z1229 u87 87) 88),(R u88 (R Z1229 u87 87) 88)⟩,⟨(R u121 Z2123 121),(R (R Z5813 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3331,Z7001,Z3331,Z3331⟩⟩,⟨⟨Z631,Z4548,(R Z7801 u52 52),Z631⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R Z5311 u63 63) u127 127),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u110 Z2328 110),Z6603,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3524,(R Z7168 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z785 76),Z4923,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u42 Z1720 42),Z5436,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2613,Z6793,Z2613,Z2613⟩,⟨Z3756,Z7301,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,Z7314,(R u1 Z6 1)⟩,⟨(R u76 Z795 76),Z4933,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u42 Z1732 42),Z5459,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2640,Z6801,Z2640,Z2640⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4120 u63 63) u127 127),(R Z7477 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z972 28),Z5057,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u110 Z1952 110),Z5620,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u88 Z2911 88),Z6893,(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨(R u65 Z422 65),Z4314,(R Z7621 u52 52),(R u65 Z422 65)⟩,⟨Z1235,Z5183,Z1235,Z1235⟩,⟨(R u42 Z2138 42),(R Z5825 u114 114),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3352,Z7008,Z3352,Z3352⟩⟩,⟨⟨Z647,Z4602,Z7809,Z647⟩,⟨Z1464,Z5320,Z1464,Z1464⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z6683 u52 52),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3566,Z7182,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3825,Z7362,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z4955,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,Z5492,Z1805,Z1805⟩,⟨Z2663,Z6823,Z2663,Z2663⟩⟩,⟨⟨Z294,Z4170,Z7533,Z294⟩,⟨Z1025,Z5086,Z1025,Z1025⟩,⟨(R u7 Z1995 7),(R (R Z5649 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z6914,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z478 76),Z4356,Z7662,(R u76 Z478 76)⟩,⟨Z1288,(R (R Z5207 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2217,Z5848,Z2217,Z2217⟩,⟨Z3412,Z7030,Z3412,Z3412⟩⟩,⟨⟨Z679,Z4656,Z7829,Z679⟩,⟨(R u62 Z1513 62),Z5343,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2434,Z6731,Z2434,Z2434⟩,⟨Z3613,Z7219,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R Z7393 u52 52),(R u1 Z42 1)⟩,⟨Z890,Z4982,Z890,Z890⟩,⟨(R u36 Z1836 36),Z5517,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2741 u54 54),Z6859,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z320 71),Z4218,Z7554,(R u71 Z320 71)⟩,⟨Z1082,Z5113,Z1082,Z1082⟩,⟨Z2032,(R (R Z5746 u63 63) u127 127),Z2032,Z2032⟩,⟨(R u121 Z3058 121),Z6939,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z545,Z4416,Z7771,Z545⟩,⟨(R u28 Z1350 28),Z5238,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2240,(R (R Z5865 u63 63) u127 127),Z2240,Z2240⟩,⟨Z3449,Z7068,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z716 7),Z4704,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5384 u114 114),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u110 Z2481 110),Z6757,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3663,Z7264,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4064,Z7428,(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,(R Z5036 u114 114),Z926,Z926⟩,⟨Z1908,(R (R Z5571 u63 63) u127 127),Z1908,Z1908⟩,⟨Z2852,Z6875,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z362 71),Z4272,(R Z7603 u52 52),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),Z5160,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u100 100),(R (R Z5801 u63 63) u127 127),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),Z6965,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨Z599,Z4518,(R Z7789 u52 52),Z599⟩,⟨(R u28 Z1401 28),Z5294,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u76 Z2287 76),Z6271,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3498,(R Z7143 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z754,Z4908,Z754,Z754⟩,⟨(R u65 Z1694 65),Z5409,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),(R Z6777 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3718,Z7283,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,Z7324,(R u1 Z13 1)⟩,⟨Z800,Z4939,Z800,Z800⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R Z5463 u63 63) u127 127),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨Z2646,Z6805,Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4130,(R Z7488 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z993 u24 24) u52 52),Z5066,(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨Z1963,(R (R Z5631 u63 63) u127 127),Z1963,Z1963⟩,⟨(R u57 Z2938 57),Z6897,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4320,(R Z7625 u52 52),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),(R (R Z5189 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R Z5834 u63 63) u127 127),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨Z3372,Z7012,Z3372,Z3372⟩⟩,⟨⟨Z652,(R (R Z4620 u63 63) u127 127),Z7814,Z652⟩,⟨Z1484,Z5325,Z1484,Z1484⟩,⟨(R u126 (R u110 Z2390 110) 126),Z6715,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3582,Z7194,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R Z7368 u52 52),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z4963,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1815 u100 100),(R Z5497 u114 114),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2699,Z6828,Z2699,Z2699⟩⟩,⟨⟨Z298,Z4180,Z7539,Z298⟩,⟨Z1047,Z5091,Z1047,Z1047⟩,⟨(R u71 Z2010 71),Z5718,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),Z6920,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,Z4364,(R Z7671 u52 52),Z493⟩,⟨(R u28 Z1302 28),Z5215,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2222,(R (R Z5852 u63 63) u127 127),Z2222,Z2222⟩,⟨Z3418,Z7040,Z3418,Z3418⟩⟩,⟨⟨(R u110 Z685 110),Z4668,Z7834,(R u110 Z685 110)⟩,⟨(R u62 Z1519 62),Z5348,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2449,Z6740,Z2449,Z2449⟩,⟨Z3618,Z7223,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,Z7398,(R u65 Z62 65)⟩,⟨Z901,Z4987,Z901,Z901⟩,⟨(R (R u36 Z1844 36) u52 52),Z5538,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6863,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4240,(R Z7559 u52 52),(R u71 Z327 71)⟩,⟨(R Z1101 u54 54),(R Z5121 u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2044,(R (R Z5751 u63 63) u127 127),Z2044,Z2044⟩,⟨Z3071,(R Z6944 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z577 76),Z4434,Z7775,(R u76 Z577 76)⟩,⟨Z1381,Z5243,Z1381,Z1381⟩,⟨(R u42 (R u36 Z2244 36) 42),(R (R Z5871 u63 63) u127 127),(R u42 (R u36 Z2244 36) 42),(R u42 (R u36 Z2244 36) 42)⟩,⟨Z3458,Z7075,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4720 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,(R (R Z5389 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u110 Z2491 110),Z6761,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3670,Z7268,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4087,Z7457,(R u71 (R u65 Z125 65) 71)⟩,⟨Z941,(R Z5043 u114 114),Z941,Z941⟩,⟨Z1920,(R (R (R Z5576 u63 63) u114 114) u127 127),Z1920,Z1920⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z6879 u52 52),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4286,Z7607,(R u88 (R u71 Z366 71) 88)⟩,⟨(R u88 Z1222 88),(R (R Z5164 u63 63) u127 127),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2083,(R (R (R Z5806 u63 63) u114 114) u127 127),Z2083,Z2083⟩,⟨Z3320,(R Z6969 u52 52),Z3320,Z3320⟩⟩,⟨⟨Z611,Z4528,Z7793,Z611⟩,⟨(R u28 Z1409 28),(R Z5301 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2313,Z6415,Z2313,Z2313⟩,⟨Z3505,Z7149,Z3505,Z3505⟩⟩,⟨⟨Z774,Z4916,Z774,Z774⟩,⟨(R u65 Z1701 65),Z5415,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),Z6785,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3733,(R Z7288 u52 52),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,Z7328,(R u1 Z17 1)⟩,⟨Z811,(R Z4946 u114 114),Z811,Z811⟩,⟨(R u36 Z1768 36),Z5477,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2651,Z6811,Z2651,Z2651⟩⟩,⟨⟨Z269,Z4139,Z7495,Z269⟩,⟨(R u88 Z1003 88),Z5073,(R u88 Z1003 88),(R u88 Z1003 88)⟩,⟨Z1977,(R (R Z5637 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u57 Z2942 57),Z6901,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u42 Z447 42),Z4340,(R Z7632 u52 52),(R u42 Z447 42)⟩,⟨(R u121 Z1270 121),Z5193,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R Z5838 u114 114),Z2189,Z2189⟩,⟨Z3378,Z7017,Z3378,Z3378⟩⟩,⟨⟨Z657,Z4642,Z7820,Z657⟩,⟨(R (R Z1496 u94 94) u125 125),Z5331,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2402,Z6723,Z2402,Z2402⟩,⟨Z3589,Z7207,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,Z7377,(R u65 Z34 65)⟩,⟨Z875,Z4968,Z875,Z875⟩,⟨(R u36 Z1820 36),(R (R Z5505 u63 63) u127 127),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2714 u114 114),Z6851,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u7 Z306 7),Z4184,Z7543,(R u7 Z306 7)⟩,⟨Z1067,Z5098,Z1067,Z1067⟩,⟨(R u71 Z2018 71),Z5736,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),Z6927,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z519,Z4372,Z7675,Z519⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5222,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2226,(R (R (R Z5856 u63 63) u114 114) u127 127),Z2226,Z2226⟩,⟨Z3427,Z7047,Z3427,Z3427⟩⟩,⟨⟨(R u110 Z693 110),(R Z4674 u114 114),(R Z7838 u52 52),(R u110 Z693 110)⟩,⟨Z1565,Z5364,Z1565,Z1565⟩,⟨(R Z2453 u127 127),(R Z6746 u52 52),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3644,Z7232,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,Z7414,(R u65 Z66 65)⟩,⟨Z911,Z5008,Z911,Z911⟩,⟨Z1893,Z5557,Z1893,Z1893⟩,⟨(R Z2771 u125 125),(R Z6867 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z334,(R (R Z4252 u63 63) u127 127),Z7572,Z334⟩,⟨Z1108,Z5140,Z1108,Z1108⟩,⟨Z2054,Z5793,Z2054,Z2054⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6952,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4446 u114 114),Z7779,(R u76 Z585 76)⟩,⟨(R Z1389 u92 92),Z5266,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u36 Z2250 36),Z6007,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3472,(R Z7093 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4728 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u88 Z1640 88),Z5399,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R Z2505 u128 128),Z6765,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3696,Z7273,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4098 u114 114),Z7462,(R u36 Z160 36)⟩,⟨Z952,Z5047,Z952,Z952⟩,⟨Z1924,Z5584,Z1924,Z1924⟩,⟨(R (R Z2877 u87 87) u127 127),(R Z6883 u52 52),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z4294,Z7612,(R u88 (R u71 Z370 71) 88)⟩,⟨(R u88 Z1226 88),Z5173,(R u88 Z1226 88),(R u88 Z1226 88)⟩,⟨(R u57 Z2095 57),(R (R Z5810 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,Z6978,Z3325,Z3325⟩⟩,⟨⟨Z623,Z4540,Z7798,Z623⟩,⟨(R u28 (R Z1417 u12 12) 28),(R (R Z5306 u63 63) u127 127),(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R u110 Z2323 110),Z6579,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3519,Z7154,Z3519,Z3519⟩⟩,⟨⟨Z782,(R (R Z4920 u63 63) u127 127),Z782,Z782⟩,⟨Z1712,(R Z5425 u114 114),Z1712,Z1712⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6789,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3739,Z7294,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,Z7337,(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z4950,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,(R Z5482 u114 114),Z1782,Z1782⟩,⟨Z2659,Z6815,Z2659,Z2659⟩⟩,⟨⟨Z284,Z4158,(R Z7499 u52 52),Z284⟩,⟨Z1012,Z5081,Z1012,Z1012⟩,⟨(R u7 Z1987 7),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),Z6909,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4347 u114 114),Z7656,(R u76 Z467 76)⟩,⟨(R u121 Z1277 121),Z5199,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,(R (R (R Z5842 u63 63) u114 114) u127 127),Z2207,Z2207⟩,⟨Z3385,Z7024,Z3385,Z3385⟩⟩,⟨⟨Z669,(R (R Z4648 u63 63) u127 127),Z7824,Z669⟩,⟨(R u62 Z1504 62),Z5337,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2423,Z6727,Z2423,Z2423⟩,⟨Z3608,Z7212,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R Z7386 u52 52),(R u1 Z38 1)⟩,⟨Z883,Z4976,Z883,Z883⟩,⟨(R u36 Z1827 36),Z5510,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6855,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z316 7),Z4192,Z7548,(R u7 Z316 7)⟩,⟨Z1074,Z5108,Z1074,Z1074⟩,⟨(R u71 Z2023 71),(R Z5740 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3034 57),Z6933,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4396,(R Z7685 u52 52),(R u76 Z529 76)⟩,⟨Z1341,Z5232,Z1341,Z1341⟩,⟨Z2236,(R (R (R Z5861 u63 63) u114 114) u127 127),Z2236,Z2236⟩,⟨Z3443,Z7060,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z707 7),(R Z4688 u114 114),Z7847,(R u7 Z707 7)⟩,⟨Z1582,Z5370,Z1582,Z1582⟩,⟨Z2472,Z6751,Z2472,Z2472⟩,⟨Z3654,Z7259,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,Z7418,(R u65 Z70 65)⟩,⟨(R Z915 u114 114),Z5026,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1898,(R (R Z5565 u63 63) u127 127),Z1898,Z1898⟩,⟨(R Z2846 u63 63),Z6871,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4260,Z7598,(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),Z5145,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2072,Z5797,Z2072,Z2072⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6957 u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4464,Z7783,(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1395 28),(R (R Z5284 u63 63) u127 127),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u36 Z2259 36),Z6071,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3489,(R Z7105 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z746 71),Z4904,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R Z5403 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2515 57),Z6773,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3712,Z7278,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4110,Z7469,(R Z190 u100 100)⟩,⟨Z967,(R (R Z5053 u63 63) u127 127),Z967,Z967⟩,⟨Z1937,Z5603,Z1937,Z1937⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z6887,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4309 u63 63) u127 127),(R Z7616 u52 52),(R u1 Z405 1)⟩,⟨(R u88 (R Z1230 u87 87) 88),(R (R Z5177 u63 63) u127 127),(R u88 (R Z1230 u87 87) 88),(R u88 (R Z1230 u87 87) 88)⟩,⟨(R u121 Z2125 121),(R (R Z5815 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3335,Z7003,Z3335,Z3335⟩⟩,⟨⟨Z635,Z4594,Z7802,Z635⟩,⟨Z1447,(R (R Z5312 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2334,Z6611,Z2334,Z2334⟩,⟨Z3525,Z7173,Z3525,Z3525⟩⟩,⟨⟨Z787,Z4924,Z787,Z787⟩,⟨(R u42 (R u36 Z1723 36) 42),(R Z5437 u114 114),(R u42 (R u36 Z1723 36) 42),(R u42 (R u36 Z1723 36) 42)⟩,⟨Z2632,Z6794,Z2632,Z2632⟩,⟨Z3757,Z7302,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R Z7318 u52 52),(R u1 Z7 1)⟩,⟨(R u76 Z796 76),Z4935,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),Z5460,(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨Z2642,Z6802,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4124,Z7478,(R u71 (R u65 Z221 65) 71)⟩,⟨Z973,Z5058,Z973,Z973⟩,⟨(R u110 Z1955 110),Z5622,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u88 Z2914 88),Z6894,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨(R u65 Z424 65),Z4316,Z7622,(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),Z5184,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2145 42),(R Z5826 u114 114),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3353,Z7009,Z3353,Z3353⟩⟩,⟨⟨Z649,Z4608,(R Z7810 u52 52),Z649⟩,⟨Z1469,(R Z5321 u114 114),Z1469,Z1469⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z6695 u52 52),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3569,Z7185,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3827,Z7364,(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z4957,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,(R (R Z5493 u63 63) u127 127),Z1808,Z1808⟩,⟨Z2664,Z6824,Z2664,Z2664⟩⟩,⟨⟨Z295,Z4172,Z7534,Z295⟩,⟨Z1032,(R (R Z5087 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1996 7),Z5650,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R Z6915 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z480 76),Z4358,(R Z7665 u52 52),(R u76 Z480 76)⟩,⟨(R u28 Z1291 28),Z5208,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2219,(R (R Z5849 u63 63) u127 127),Z2219,Z2219⟩,⟨Z3413,(R Z7032 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z680,Z4660,(R Z7830 u52 52),Z680⟩,⟨(R u62 Z1515 62),Z5345,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2438,Z6732,Z2438,Z2438⟩,⟨Z3614,Z7220,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,Z7394,(R u1 Z43 1)⟩,⟨Z891,Z4984,Z891,Z891⟩,⟨(R (R u36 Z1839 36) u52 52),Z5518,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R Z2744 u54 54),Z6860,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z322 71),Z4224,(R Z7555 u52 52),(R u71 Z322 71)⟩,⟨Z1084,(R (R Z5114 u63 63) u127 127),Z1084,Z1084⟩,⟨(R u36 Z2035 36),Z5748,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z3059 121),Z6940,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4418 u63 63) u127 127),Z7772,(R u76 Z573 76)⟩,⟨Z1358,Z5240,Z1358,Z1358⟩,⟨Z2241,(R (R Z5867 u63 63) u127 127),Z2241,Z2241⟩,⟨Z3452,Z7069,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4706 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5385,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2485,Z6758,Z2485,Z2485⟩,⟨Z3665,Z7265,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4068,Z7453,(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z5040,Z935,Z935⟩,⟨Z1909,(R Z5573 u114 114),Z1909,Z1909⟩,⟨Z2854,(R Z6876 u52 52),Z2854,Z2854⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4278,Z7604,(R u88 (R u71 Z363 71) 88)⟩,⟨(R u88 Z1219 88),Z5161,(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨Z2080,(R Z5803 u114 114),Z2080,Z2080⟩,⟨Z3317,Z6966,Z3317,Z3317⟩⟩,⟨⟨Z602,Z4519,Z7790,Z602⟩,⟨(R u28 Z1403 28),Z5296,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6319,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3500,Z7145,Z3500,Z3500⟩⟩,⟨⟨Z758,Z4910,Z758,Z758⟩,⟨(R u65 Z1695 65),Z5410,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z6778,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3719,Z7284,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,Z7325,(R u1 Z14 1)⟩,⟨(R u76 Z801 76),Z4941,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5474,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2647,Z6806,Z2647,Z2647⟩⟩,⟨⟨Z247,Z4131,Z7489,Z247⟩,⟨(R u88 Z997 88),Z5069,(R u88 Z997 88),(R u88 Z997 88)⟩,⟨(R u110 Z1965 110),Z5633,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2939 57),Z6898,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4326,(R Z7628 u52 52),(R u65 Z431 65)⟩,⟨(R u57 Z1251 57),Z5190,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R u42 Z2160 42) u58 58),Z5835,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3373,(R Z7014 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z653,Z4624,(R Z7815 u52 52),Z653⟩,⟨Z1485,(R (R Z5326 u63 63) u127 127),Z1485,Z1485⟩,⟨(R u126 (R u110 Z2394 110) 126),Z6716,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3583,Z7195,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3831,Z7371,(R u65 Z31 65)⟩,⟨Z859,Z4964,Z859,Z859⟩,⟨(R Z1816 u100 100),(R (R (R Z5498 u63 63) u114 114) u127 127),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2701,Z6848,Z2701,Z2701⟩⟩,⟨⟨(R u7 Z302 7),Z4181,Z7540,(R u7 Z302 7)⟩,⟨Z1048,Z5093,Z1048,Z1048⟩,⟨(R u71 Z2012 71),(R Z5719 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6923,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4366 u63 63) u127 127),Z7672,(R Z514 u12 12)⟩,⟨Z1305,(R Z5216 u114 114),Z1305,Z1305⟩,⟨Z2223,(R Z5853 u114 114),Z2223,Z2223⟩,⟨Z3422,Z7044,Z3422,Z3422⟩⟩,⟨⟨(R u110 Z687 110),(R (R Z4670 u63 63) u127 127),(R Z7835 u52 52),(R u110 Z687 110)⟩,⟨(R u62 Z1520 62),Z5349,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2450 u127 127),Z6741,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3620,Z7224,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,Z7405,(R u65 Z63 65)⟩,⟨Z902,Z4988,Z902,Z902⟩,⟨Z1871,Z5539,Z1871,Z1871⟩,⟨(R (R Z2767 u118 118) u125 125),Z6864,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4242,Z7560,(R u71 Z329 71)⟩,⟨(R (R Z1102 u24 24) u54 54),Z5125,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u36 Z2047 36),(R (R Z5752 u63 63) u127 127),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u28 Z3081 28),Z6946,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u76 Z579 76),Z4440,Z7776,(R u76 Z579 76)⟩,⟨Z1384,Z5244,Z1384,Z1384⟩,⟨(R u42 Z2245 42),(R (R Z5872 u63 63) u127 127),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3469,Z7076,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z725 7),Z4722,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u28 Z1612 28),(R (R Z5396 u63 63) u127 127),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u110 Z2493 110),(R Z6762 u52 52),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3674,Z7269,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4092,Z7458,(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,(R Z5044 u114 114),Z942,Z942⟩,⟨Z1921,(R (R Z5580 u63 63) u127 127),Z1921,Z1921⟩,⟨(R Z2874 u87 87),Z6880,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u71 Z367 71),Z4288,Z7608,(R u71 Z367 71)⟩,⟨(R u88 Z1223 88),Z5168,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5807,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3321,Z6974,Z3321,Z3321⟩⟩,⟨⟨Z615,(R Z4530 u114 114),(R Z7794 u52 52),Z615⟩,⟨(R u28 Z1412 28),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2316 u46 46),Z6427,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3506,(R Z7150 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R Z779 u12 12),Z4917,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),(R (R Z5416 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2556 u114 114),Z6786,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3735,Z7289,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,Z7329,(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z4947,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1771 36),Z5478,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2655,Z6812,Z2655,Z2655⟩⟩,⟨⟨Z270,Z4146,Z7496,Z270⟩,⟨Z1006,Z5075,Z1006,Z1006⟩,⟨(R u7 Z1981 7),(R Z5638 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2943 57),Z6902,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u42 Z450 42),Z4342,Z7652,(R u42 Z450 42)⟩,⟨(R u121 Z1271 121),Z5194,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,(R Z5839 u114 114),Z2194,Z2194⟩,⟨Z3380,(R Z7020 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z658,Z4644,(R Z7821 u52 52),Z658⟩,⟨(R (R Z1497 u94 94) u125 125),Z5333,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2403,Z6724,Z2403,Z2403⟩,⟨Z3595,Z7208,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3839,Z7383,Z35⟩,⟨Z877,Z4972,Z877,Z877⟩,⟨(R u36 Z1822 36),Z5506,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6852,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4186 u63 63) u127 127),Z7545,(R u7 Z309 7)⟩,⟨(R Z1070 u87 87),Z5100,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u71 Z2019 71),(R (R Z5737 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z6928,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4388,(R Z7676 u52 52),(R u76 Z522 76)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5229 u114 114),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2230,(R Z5857 u114 114),Z2230,Z2230⟩,⟨Z3428,Z7054,Z3428,Z3428⟩⟩,⟨⟨(R u110 Z696 110),(R Z4682 u114 114),(R Z7840 u52 52),(R u110 Z696 110)⟩,⟨Z1574,Z5366,Z1574,Z1574⟩,⟨Z2454,Z6748,Z2454,Z2454⟩,⟨Z3647,Z7235,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,Z7415,(R u65 Z67 65)⟩,⟨(R Z912 u114 114),Z5010,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1894,(R (R Z5558 u63 63) u127 127),Z1894,Z1894⟩,⟨Z2825,Z6868,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),Z4255,(R Z7576 u52 52),(R u7 Z335 7)⟩,⟨(R u88 Z1114 88),Z5141,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2058,Z5794,Z2058,Z2058⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6953,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z587 76),Z4450,(R Z7780 u52 52),(R u76 Z587 76)⟩,⟨(R Z1390 u92 92),(R (R Z5267 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u42 (R u36 Z2253 36) 42),Z6015,(R u42 (R u36 Z2253 36) 42),(R u42 (R u36 Z2253 36) 42)⟩,⟨Z3473,Z7098,Z3473,Z3473⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4730 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5400,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2507,Z6766,Z2507,Z2507⟩,⟨Z3707,Z7274,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4099 u114 114),Z7463,(R Z162 u12 12)⟩,⟨Z958,Z5049,Z958,Z958⟩,⟨Z1925,(R (R Z5585 u63 63) u127 127),Z1925,Z1925⟩,⟨Z2878,Z6884,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z389 1),Z4300,Z7613,(R u1 Z389 1)⟩,⟨(R u88 Z1227 88),Z5174,(R u88 Z1227 88),(R u88 Z1227 88)⟩,⟨(R u57 Z2100 57),Z5811,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3326,Z6979,Z3326,Z3326⟩⟩,⟨⟨Z624,Z4542,Z7799,Z624⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5308,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R u110 Z2325 110),Z6587,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3521,Z7158,Z3521,Z3521⟩⟩,⟨⟨(R Z783 u12 12),Z4921,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1715 36),Z5427,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6791 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3741,Z7298,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,Z7339,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R Z4951 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,(R (R Z5487 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2660,(R Z6816 u52 52),Z2660,Z2660⟩⟩,⟨⟨Z287,Z4162,Z7500,Z287⟩,⟨(R u88 Z1015 88),(R Z5082 u114 114),(R u88 Z1015 88),(R u88 Z1015 88)⟩,⟨(R u7 Z1990 7),Z5645,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),Z6910,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4348 u114 114),(R Z7658 u52 52),(R u76 Z469 76)⟩,⟨(R u121 Z1279 121),Z5201,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,Z5843,Z2210,Z2210⟩,⟨Z3386,(R Z7025 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R Z675 u46 46),(R Z4650 u114 114),(R Z7825 u52 52),(R Z675 u46 46)⟩,⟨(R u62 Z1507 62),Z5338,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2426 u63 63),Z6728,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3609,(R Z7213 u52 52),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,Z7387,(R u1 Z39 1)⟩,⟨Z885,Z4977,Z885,Z885⟩,⟨(R u36 Z1829 36),Z5514,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2719,Z6856,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z317 7),Z4196,(R Z7550 u52 52),(R u7 Z317 7)⟩,⟨(R Z1075 u87 87),(R Z5109 u114 114),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2024,(R (R (R Z5742 u63 63) u114 114) u127 127),Z2024,Z2024⟩,⟨(R u121 Z3046 121),Z6934,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z531,(R Z4400 u114 114),(R Z7687 u52 52),Z531⟩,⟨(R u28 Z1346 28),Z5233,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2237,(R (R (R Z5862 u63 63) u114 114) u127 127),Z2237,Z2237⟩,⟨Z3445,Z7062,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4690 u63 63) u114 114) u127 127),(R Z7848 u52 52),(R u7 Z710 7)⟩,⟨Z1585,Z5371,Z1585,Z1585⟩,⟨(R (R Z2475 u46 46) u64 64),Z6752,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3656,Z7261,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4052,Z7419,(R u65 Z71 65)⟩,⟨(R Z916 u114 114),Z5027,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1900,Z5568,Z1900,Z1900⟩,⟨Z2848,(R Z6872 u52 52),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z341 7),Z4262,Z7599,(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),Z5146,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2076,Z5798,Z2076,Z2076⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6962,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z4466 u63 63) u127 127),(R Z7785 u52 52),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1396 28),(R (R Z5291 u63 63) u127 127),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2274,Z6087,Z2274,Z2274⟩,⟨Z3491,Z7112,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z748 71),Z4905,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1680,(R Z5405 u114 114),Z1680,Z1680⟩,⟨(R u57 Z2516 57),Z6774,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3713,Z7280,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4114,(R Z7472 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z968 u87 87),Z5054,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5606,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2903 u24 24) u52 52) u64 64),Z6888,(R (R (R Z2903 u24 24) u52 52) u64 64),(R (R (R Z2903 u24 24) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4310 u63 63) u127 127),Z7618,(R u65 Z415 65)⟩,⟨(R u88 (R Z1231 u87 87) 88),(R Z5180 u114 114),(R u88 (R Z1231 u87 87) 88),(R u88 (R Z1231 u87 87) 88)⟩,⟨(R u121 Z2126 121),(R (R Z5816 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3337,Z7004,Z3337,Z3337⟩⟩,⟨⟨Z641,Z4595,Z7804,Z641⟩,⟨Z1450,Z5314,Z1450,Z1450⟩,⟨Z2336,Z6615,Z2336,Z2336⟩,⟨Z3527,Z7175,Z3527,Z3527⟩⟩,⟨⟨(R u76 Z790 76),Z4926,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u36 Z1724 36),Z5441,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2634 u52 52),Z6798,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3758,Z7303,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3775,Z7320,(R u1 Z11 1)⟩,⟨(R u76 Z797 76),(R (R Z4936 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5461,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2643,Z6803,Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4126,(R Z7481 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z978 28),Z5059,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u110 Z1959 110),Z5623,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u88 Z2923 88),Z6895,(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨(R u65 Z427 65),Z4318,Z7623,(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z5186 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2151 42),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3355,Z7010,Z3355,Z3355⟩⟩,⟨⟨Z650,Z4610,Z7812,Z650⟩,⟨Z1470,Z5322,Z1470,Z1470⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6713,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3570,Z7189,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3828,Z7366,(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z4959,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1813 u100 100),(R Z5494 u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,Z6825,Z2665,Z2665⟩⟩,⟨⟨Z296,Z4176,Z7535,Z296⟩,⟨Z1044,Z5088,Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R (R Z5651 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z6918,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z483,Z4360,Z7667,Z483⟩,⟨(R u28 Z1299 28),Z5209,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2220,Z5850,Z2220,Z2220⟩,⟨Z3415,Z7035,Z3415,Z3415⟩⟩,⟨⟨(R u110 Z682 110),Z4662,Z7831,(R u110 Z682 110)⟩,⟨(R u62 Z1516 62),(R Z5346 u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2440,Z6733,Z2440,Z2440⟩,⟨Z3615,Z7221,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,Z7396,(R u1 Z44 1)⟩,⟨Z892,(R Z4985 u114 114),Z892,Z892⟩,⟨(R (R u36 Z1842 36) u52 52),Z5519,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2761,(R Z6861 u52 52),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z324 71),Z4228,Z7556,(R u71 Z324 71)⟩,⟨(R (R Z1098 u24 24) u54 54),Z5118,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u36 Z2041 36),(R (R Z5749 u63 63) u127 127),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z3060 121),Z6941,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4420 u63 63) u127 127),Z7773,(R u76 Z574 76)⟩,⟨Z1378,(R Z5241 u114 114),Z1378,Z1378⟩,⟨Z2242,(R (R Z5868 u63 63) u127 127),Z2242,Z2242⟩,⟨Z3454,Z7073,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4708 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5387,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2487,Z6759,Z2487,Z2487⟩,⟨Z3666,Z7266,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4080,Z7455,(R u7 (R u1 Z101 1) 7)⟩,⟨Z938,(R (R Z5041 u63 63) u127 127),Z938,Z938⟩,⟨Z1914,(R Z5574 u114 114),Z1914,Z1914⟩,⟨Z2857,Z6877,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z364 71),Z4279,Z7605,(R u71 Z364 71)⟩,⟨(R u88 Z1220 88),Z5162,(R u88 Z1220 88),(R u88 Z1220 88)⟩,⟨(R Z2081 u100 100),(R Z5804 u114 114),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3318,Z6967,Z3318,Z3318⟩⟩,⟨⟨Z605,Z4524,Z7791,Z605⟩,⟨(R u28 Z1405 28),(R (R Z5297 u63 63) u127 127),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2295,Z6331,Z2295,Z2295⟩,⟨Z3501,Z7147,Z3501,Z3501⟩⟩,⟨⟨Z772,Z4914,Z772,Z772⟩,⟨(R u65 Z1698 65),(R (R Z5411 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z6779,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3721,(R Z7285 u52 52),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,Z7326,(R u1 Z15 1)⟩,⟨(R u76 Z803 76),Z4943,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),(R Z5475 u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,⟨Z2648,Z6809,Z2648,Z2648⟩⟩,⟨⟨Z267,Z4132,Z7493,Z267⟩,⟨Z1000,Z5071,Z1000,Z1000⟩,⟨(R u110 Z1968 110),Z5635,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2940 57),(R Z6899 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z436,Z4328,Z7629,Z436⟩,⟨(R u121 Z1265 121),(R (R Z5191 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R Z5836 u63 63) u127 127),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨Z3375,Z7015,Z3375,Z3375⟩⟩,⟨⟨Z654,(R Z4628 u114 114),(R Z7817 u52 52),Z654⟩,⟨Z1487,Z5327,Z1487,Z1487⟩,⟨(R u110 (R Z2396 u106 106) 110),Z6717,(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,⟨Z3585,Z7196,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,Z7372,(R u65 Z32 65)⟩,⟨Z864,(R (R Z4965 u63 63) u127 127),Z864,Z864⟩,⟨Z1817,(R (R Z5502 u63 63) u127 127),Z1817,Z1817⟩,⟨Z2710,Z6849,Z2710,Z2710⟩⟩,⟨⟨(R u7 Z304 7),Z4182,Z7541,(R u7 Z304 7)⟩,⟨Z1049,Z5095,Z1049,Z1049⟩,⟨(R u71 Z2013 71),(R Z5732 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3018,Z6924,Z3018,Z3018⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4367 u63 63) u127 127),Z7673,(R Z515 u12 12)⟩,⟨(R Z1313 u58 58),Z5219,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2224,(R Z5854 u114 114),Z2224,Z2224⟩,⟨Z3424,Z7045,Z3424,Z3424⟩⟩,⟨⟨Z689,(R (R Z4671 u63 63) u127 127),Z7836,Z689⟩,⟨Z1553,Z5350,Z1553,Z1553⟩,⟨(R Z2451 u127 127),Z6742,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3627,(R Z7225 u52 52),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,Z7406,(R u65 Z64 65)⟩,⟨Z904,Z4989,Z904,Z904⟩,⟨Z1879,(R (R Z5541 u63 63) u127 127),Z1879,Z1879⟩,⟨(R (R Z2769 u118 118) u125 125),Z6865,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4246,(R Z7562 u52 52),(R u71 Z331 71)⟩,⟨(R u88 Z1103 88),(R (R Z5126 u63 63) u127 127),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u36 Z2048 36),Z5789,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6947,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4442,Z7777,(R u76 Z581 76)⟩,⟨Z1386,Z5245,Z1386,Z1386⟩,⟨(R u36 Z2247 36),Z5959,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3470,Z7078,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z733 71),Z4724,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u28 Z1618 28),(R Z5397 u114 114),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u110 Z2495 110),Z6763,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3675,Z7271,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4095,(R Z7459 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,(R Z5045 u114 114),Z943,Z943⟩,⟨Z1922,Z5582,Z1922,Z1922⟩,⟨(R (R Z2875 u87 87) u127 127),(R Z6881 u52 52),(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4290 u114 114),Z7609,(R u88 (R u71 Z368 71) 88)⟩,⟨(R u88 Z1224 88),(R (R Z5171 u63 63) u127 127),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5808,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z3322,Z6976,Z3322,Z3322⟩⟩,⟨⟨Z620,(R Z4531 u114 114),Z7795,Z620⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5304,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R Z2318 u46 46),(R Z6443 u52 52),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3509,Z7152,Z3509,Z3509⟩⟩,⟨⟨(R Z780 u12 12),Z4918,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1704 65),(R (R Z5417 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2570,Z6787,Z2570,Z2570⟩,⟨Z3737,(R Z7292 u52 52),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R Z7330 u52 52),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z4948,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1773 36),Z5479,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2656,Z6813,Z2656,Z2656⟩⟩,⟨⟨Z271,Z4154,Z7497,Z271⟩,⟨(R u88 Z1008 88),Z5077,(R u88 Z1008 88),(R u88 Z1008 88)⟩,⟨(R u7 Z1984 7),(R Z5640 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2944 57),Z6903,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u42 Z459 42),Z4344,Z7654,(R u42 Z459 42)⟩,⟨(R u121 Z1274 121),Z5195,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2196,(R Z5840 u114 114),Z2196,Z2196⟩,⟨Z3382,Z7022,Z3382,Z3382⟩⟩,⟨⟨Z663,(R (R Z4646 u63 63) u127 127),Z7822,Z663⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5334 u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2406,Z6725,Z2406,Z2406⟩,⟨Z3596,Z7209,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3840,Z7384,(R u1 Z36 1)⟩,⟨Z879,(R Z4973 u114 114),Z879,Z879⟩,⟨(R u36 Z1823 36),(R (R Z5507 u63 63) u127 127),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6853,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4187 u63 63) u127 127),Z7546,(R u7 Z314 7)⟩,⟨(R Z1072 u87 87),(R (R Z5101 u63 63) u127 127),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u71 Z2021 71),(R Z5738 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3032 57),Z6931,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4392,Z7677,(R u76 Z525 76)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5230,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2233,(R Z5858 u114 114),Z2233,Z2233⟩,⟨Z3430,Z7055,Z3430,Z3430⟩⟩,⟨⟨(R Z699 u94 94),(R Z4684 u114 114),(R Z7844 u52 52),(R Z699 u94 94)⟩,⟨(R Z1578 u63 63),(R Z5367 u114 114),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2461,Z6749,Z2461,Z2461⟩,⟨Z3651,Z7257,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,Z7416,(R u65 Z68 65)⟩,⟨(R Z913 u114 114),(R (R Z5011 u63 63) u127 127),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1895,(R Z5560 u114 114),Z1895,Z1895⟩,⟨Z2826,Z6869,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z336 7),Z4256,Z7577,(R u7 Z336 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5142 u114 114),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2059,(R (R Z5795 u63 63) u127 127),Z2059,Z2059⟩,⟨(R (R Z3121 u92 92) u122 122),Z6954,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u76 Z590 76),Z4456,Z7781,(R u76 Z590 76)⟩,⟨(R Z1391 u92 92),(R Z5279 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u42 Z2254 42),Z6031,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3475,Z7100,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4731 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,Z5401,Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6767,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3708,Z7275,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4102,(R Z7466 u52 52),(R u76 Z181 76)⟩,⟨(R Z964 u87 87),(R (R Z5050 u63 63) u127 127),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1928,(R (R Z5586 u63 63) u127 127),Z1928,Z1928⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6885,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4302,Z7614,(R u1 Z392 1)⟩,⟨(R u88 Z1228 88),Z5175,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u121 Z2121 121),Z5812,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3328,(R Z6980 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z628,Z4546,Z7800,Z628⟩,⟨(R u28 (R Z1419 u12 12) 28),(R (R Z5309 u63 63) u127 127),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u110 Z2326 110),(R Z6595 u52 52),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3522,Z7162,Z3522,Z3522⟩⟩,⟨⟨(R Z784 u12 12),Z4922,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u42 Z1717 42),Z5432,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6792,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3754,Z7299,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7341 u52 52),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z4952,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,(R Z5488 u114 114),Z1802,Z1802⟩,⟨Z2661,Z6817,Z2661,Z2661⟩⟩,⟨⟨Z290,(R Z4166 u114 114),Z7506,Z290⟩,⟨(R Z1020 u92 92),Z5083,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1992 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6911,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z472,Z4350,Z7659,Z472⟩,⟨(R u121 Z1280 121),(R Z5202 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,Z5845,Z2212,Z2212⟩,⟨Z3388,Z7026,Z3388,Z3388⟩⟩,⟨⟨(R Z677 u46 46),(R Z4652 u114 114),Z7827,(R Z677 u46 46)⟩,⟨(R u62 Z1509 62),(R (R Z5339 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2428,(R Z6729 u52 52),Z2428,Z2428⟩,⟨Z3610,Z7215,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,Z7388,(R u1 Z40 1)⟩,⟨Z887,(R (R Z4978 u63 63) u127 127),Z887,Z887⟩,⟨(R u36 Z1831 36),(R Z5515 u114 114),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2735,Z6857,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),Z4200,Z7551,(R u71 Z318 71)⟩,⟨Z1076,Z5111,Z1076,Z1076⟩,⟨Z2030,Z5743,Z2030,Z2030⟩,⟨(R u121 Z3047 121),Z6937,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z535,Z4412,Z7769,Z535⟩,⟨(R u28 Z1347 28),(R (R Z5234 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2238,Z5863,Z2238,Z2238⟩,⟨Z3446,Z7064,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4692 u63 63) u114 114) u127 127),(R Z7851 u52 52),(R u7 Z713 7)⟩,⟨Z1591,(R (R Z5372 u63 63) u127 127),Z1591,Z1591⟩,⟨(R (R Z2477 u46 46) u64 64),Z6755,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3658,Z7262,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z87,Z4056,(R Z7421 u52 52),Z87⟩,⟨Z917,(R (R Z5028 u63 63) u127 127),Z917,Z917⟩,⟨Z1903,Z5569,Z1903,Z1903⟩,⟨(R Z2850 u63 63),Z6873,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z343 7),Z4263,Z7601,(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),(R (R Z5147 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u100 100),Z5799,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6963,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z4467 u63 63) u127 127),Z7787,(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1398 28),(R Z5292 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u76 Z2275 76),Z6199,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3493,Z7114,Z3493,Z3493⟩⟩,⟨⟨(R u71 Z749 71),Z4906,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),(R Z5406 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z6775,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3715,(R Z7281 u52 52),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4118 u63 63) u127 127),Z7474,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z969 u87 87),(R (R Z5055 u63 63) u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5607 u63 63) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),Z6889,(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4311 u63 63) u127 127),Z7619,(R u65 Z418 65)⟩,⟨(R u88 (R Z1232 u87 87) 88),(R Z5181 u114 114),(R u88 (R Z1232 u87 87) 88),(R u88 (R Z1232 u87 87) 88)⟩,⟨(R u121 Z2128 121),Z5820,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,Z7005,Z3341,Z3341⟩⟩,⟨⟨Z644,Z4596,(R Z7806 u52 52),Z644⟩,⟨Z1455,Z5316,Z1455,Z1455⟩,⟨Z2339,(R Z6623 u52 52),Z2339,Z2339⟩,⟨Z3531,Z7179,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z791 76),(R Z4931 u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u42 (R u36 Z1726 36) 42),(R (R Z5442 u63 63) u127 127),(R u42 (R u36 Z1726 36) 42),(R u42 (R u36 Z1726 36) 42)⟩,⟨(R Z2637 u52 52),Z6799,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3759,Z7306,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37896 ok37896)
