import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s23996 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 954863182198407222) (lf 548869) (lf 548869)) (node (lf 1351104630041640972) (lf 138000520839200) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1531272257522401300) (lf 999900278654697494) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3219847)) (node (node (lf 647215) (lf 8456454202) (lf 647215) (lf 647215)) (node (lf 34638441930791) (lf 1130522266879852612) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101264080) (lf 7969885243834116915238) (lf 15101264080) (lf 15101264080)) (lf 117657073008712)) (node (node (lf 5972959255) (lf 954875277229064268) (lf 5972959255) (lf 5972959255)) (node (lf 13356277955) (lf 747687700647411720) (lf 13356277955) (lf 13356277955)) (lf 2056429) (lf 918820092602056732)) (node (node (lf 2886000675) (lf 138001997414408) (lf 2886000675) (lf 2886000675)) (node (lf 113263322349706) (lf 7453232280287582666764) (lf 113263322349706) (lf 113263322349706)) (lf 3359031) (lf 98963160514612))) (node (node (node (lf 1335443) (lf 954863185017077814) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 1130514568150859812) (lf 7449468971) (lf 7449468971)) (node (lf 999917878962176198) (lf 909817289648668704) (lf 999917878962176198) (lf 999917878962176198)) (lf 918828887084204043)) (node (node (lf 7600842271574581133446) (lf 105561572573248) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737953558581) (lf 666609712007053320) (lf 35737953558581) (lf 35737953558581)) (node (lf 1630363545429098538) (lf 7969849224932702535736) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 117656804606038)) (node (node (lf 1269787) (lf 1008922871475208276) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 936839987327189000) (lf 117111747289221) (lf 117111747289221)) (lf 3293443) (lf 810742495758942252)) (node (node (lf 99517413499013) (lf 1130514566540247052) (lf 99517413499013) (lf 99517413499013)) (node (lf 1695823) (lf 6493992585651732906004) (lf 1695823) (lf 1695823)) (lf 3408201) (lf 98962892193844))) (node (node (node (lf 1105927) (lf 954868679756480570) (lf 1105927) (lf 1105927)) (node (lf 4362477613) (lf 1130504672948715562) (lf 4362477613) (lf 4362477613)) (node (lf 15101272279) (lf 936857579513495584) (lf 15101272279) (lf 15101272279)) (lf 864791193073483830)) (node (node (lf 1812127763) (lf 105559827890240) (lf 1812127763) (lf 1812127763)) (node (lf 1414164371814629418) (lf 747678904554258440) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1958097) (lf 8191327250706466537534) (lf 1958097) (lf 1958097)) (lf 6845923339)) (node (node (lf 15944730714125) (lf 117654858547286) (lf 15944730714125) (lf 15944730714125)) (node (lf 963883583311200390) (lf 936849882931986440) (lf 963883583311200390) (lf 963883583311200390)) (lf 3326231) (lf 7822284272944942678060)) (node (node (lf 819750800901554310) (lf 1130534358286712852) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 7969849205141493235732) (lf 14966972619) (lf 14966972619)) (lf 3359063) (lf 98962758123572))) (node (node (node (lf 1663115) (lf 1008918473160097850) (lf 1663115) (lf 1663115)) (node (lf 819754100241744018) (lf 1130525564072607792) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123160269340878) (lf 7969849213937586257956) (lf 123160269340878) (lf 123160269340878)) (lf 9329000506)) (node (node (lf 810733704834072708) (lf 116555078336584) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 864796144030826654) (lf 108856348950536) (lf 864796144030826654) (lf 864796144030826654)) (lf 1728691) (lf 7084369465202851627036)) (node (node (lf 6375596059) (lf 7114375268) (lf 6375596059) (lf 6375596059)) (node (lf 50033081294923) (lf 999907975236206600) (lf 50033081294923) (lf 50033081294923)) (lf 3457321) (lf 94565114265644)) (node (node (lf 58827831894059) (lf 137999044313114) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709085556881) (lf 747687700647411734) (lf 123709085556881) (lf 123709085556881)) (lf 3457383) (lf 963870381587251254)))) (node (node (node (node (lf 548899) (lf 100062403821622) (lf 548899) (lf 548899)) (node (lf 97318390243469) (lf 138001997414432) (lf 97318390243469) (lf 97318390243469)) (node (lf 118761551708308) (lf 936856480001851414) (lf 118761551708308) (lf 118761551708308)) (lf 9060286475)) (node (node (lf 1302673) (lf 123153758814266) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 1130517868967493702) (lf 34638307581975) (lf 34638307581975)) (node (lf 195719848542276) (lf 7453277332776530870314) (lf 195719848542276) (lf 195719848542276)) (lf 123154631229512)) (node (node (lf 2214764553) (lf 963882477154910284) (lf 2214764553) (lf 2214764553)) (node (lf 13624729795) (lf 882795691481792520) (lf 13624729795) (lf 13624729795)) (lf 8523604031) (lf 954848889755303964)) (node (node (lf 11476967587) (lf 138003608223752) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 7305703363693911605260) (lf 42336231399437) (lf 42336231399437)) (lf 3391803) (lf 7896071253637961613364))) (node (node (node (lf 872488965) (lf 1008906378532306998) (lf 872488965) (lf 872488965)) (node (lf 11879702699) (lf 1130496976098770982) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568553951430) (lf 909818389160312864) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 94565113888779)) (node (node (lf 2214731785) (lf 7896161332227578953792) (lf 2214731785) (lf 2214731785)) (node (lf 4362543159) (lf 738667307118723080) (lf 4362543159) (lf 4362543159)) (node (lf 15906480301) (lf 8191237175415384080440) (lf 15906480301) (lf 15906480301)) (lf 117656804704342)) (node (node (lf 50031738724379) (lf 116556689080404) (lf 50031738724379) (lf 50031738724379)) (node (lf 116561454579844) (lf 828755793682972680) (lf 116561454579844) (lf 116561454579844)) (lf 3178765) (lf 8264952087519248678956)) (node (node (lf 98967120789636) (lf 137998641578004) (lf 98967120789636) (lf 98967120789636)) (node (lf 7449747535) (lf 7969732111551181389844) (lf 7449747535) (lf 7449747535)) (lf 3260747) (lf 918833287144243252))) (node (node (node (lf 581639) (lf 105559827677242) (lf 581639) (lf 581639)) (node (lf 12953460911) (lf 1130514568553513002) (lf 12953460911) (lf 12953460911)) (node (lf 50033349713947) (lf 6494001601647080685604) (lf 50033349713947) (lf 50033349713947)) (lf 954863185621057590)) (node (node (lf 14161240211) (lf 1008911876493148224) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956091) (lf 882786895388639240) (lf 69823350956091) (lf 69823350956091)) (node (lf 1941681) (lf 7969930297422576746566) (lf 1941681) (lf 1941681)) (lf 8456552459)) (node (node (lf 86322065875085) (lf 123152148201562) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933703852103) (lf 882809985133166600) (lf 48933703852103) (lf 48933703852103)) (lf 3162395) (lf 864785694911365164)) (node (node (lf 3825606695) (lf 137999849668630) (lf 3825606695) (lf 3825606695)) (node (lf 16040845519) (lf 7969885233938512265236) (lf 16040845519) (lf 16040845519)) (lf 3473755) (lf 1008905279289163828))) (node (node (node (lf 81000833945388945089052676) (lf 116554273030202) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11363446580124630417428) (lf 1130514569493037112) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1008928926440472734) (lf 6789194543922755797030) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 954868683179196480)) (node (node (lf 954862087519248516) (lf 117654455763016) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362592305) (lf 84664543035400) (lf 4362592305) (lf 4362592305)) (lf 8523800663) (lf 819740902544556060)) (node (node (lf 12819095707) (lf 137998104625160) (lf 12819095707) (lf 12819095707)) (node (lf 58829979639883) (lf 7453151215494289850380) (lf 58829979639883) (lf 58829979639883)) (lf 3309867) (lf 94566456573996)) (node (node (lf 90068884532267569981440010) (lf 1130500273828397082) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 792724797103849494) (lf 5839167571) (lf 5839167571)) (lf 3457387) (lf 100062403706934)))) (node (node (node (node (lf 1204357) (lf 918834385582129206) (lf 1204357) (lf 1204357)) (node (lf 1062946280693858444) (lf 138003608223776) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 972886377069330454) (lf 1761367) (lf 1761367)) (lf 864776899690758172)) (node (node (lf 1433739) (lf 8456585274) (lf 1433739) (lf 1433739)) (node (lf 101717107957927) (lf 1130517869235929162) (lf 101717107957927) (lf 101717107957927)) (node (lf 195719848296484) (lf 8191264189316566958122) (lf 195719848296484) (lf 195719848296484)) (lf 7114129419)) (node (node (lf 5972860937) (lf 112158642487372) (lf 5972860937) (lf 5972860937)) (node (lf 46734412161093) (lf 972867685371379720) (lf 46734412161093) (lf 46734412161093)) (lf 1040449) (lf 1008892084881145884)) (node (node (lf 12013854883) (lf 137998104789004) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 747678904554274836) (lf 114912724082829) (lf 114912724082829)) (lf 3350935) (lf 864790091347263540))) (node (node (node (lf 2483200005) (lf 1008906378800791606) (lf 2483200005) (lf 2483200005)) (node (lf 11745452199) (lf 1130511269750145062) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348809) (lf 855785088431357984) (lf 53332287348809) (lf 53332287348809)) (lf 954862086377865268)) (node (node (lf 5436088337) (lf 954868680964603968) (lf 5436088337) (lf 5436088337)) (node (lf 532537) (lf 891789696731021320) (lf 532537) (lf 532537)) (node (lf 69826438324303) (lf 7969930289725995352120) (lf 69826438324303) (lf 69826438324303)) (lf 9329000538)) (node (node (lf 85232590957989897477251082) (lf 117654455795798) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 56630687883331) (lf 882802288551657480) (lf 56630687883331) (lf 56630687883331)) (lf 3162383) (lf 819749696892747820)) (node (node (lf 6912532515) (lf 1130496974890811412) (lf 6912532515) (lf 6912532515)) (node (lf 6375989319) (lf 8191102047635353419796) (lf 6375989319) (lf 6375989319)) (lf 3178833) (lf 954862083760619572))) (node (node (node (lf 598025) (lf 116553870278714) (lf 598025) (lf 598025)) (node (lf 864788446912544912) (lf 1130534359763107882) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1826911) (lf 7453250307880231714852) (lf 1826911) (lf 1826911)) (lf 100064618643510)) (node (node (lf 5704687637) (lf 105560230625344) (lf 5704687637) (lf 5704687637)) (node (lf 96114251527134608588390430) (lf 84664140349448) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 811091) (lf 774704902646890524)) (node (node (lf 10537304204) (lf 8456536154) (lf 10537304204) (lf 10537304204)) (node (lf 44535120437257) (lf 891820483057057800) (lf 44535120437257) (lf 44535120437257)) (lf 3375389) (lf 1008900880974020652)) (node (node (lf 3288637449) (lf 138001460477974) (lf 3288637449) (lf 3288637449)) (node (lf 53331750395977) (lf 91262015504406) (lf 53331750395977) (lf 53331750395977)) (lf 3375461) (lf 98963160858676))) (node (node (node (lf 95118293082253) (lf 117653784674362) (lf 95118293082253) (lf 95118293082253)) (node (lf 99517816152213) (lf 1130512370872401982) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338129) (lf 7010591501604692099110) (lf 6510338129) (lf 6510338129)) (lf 105562176782400)) (node (node (lf 5838921751) (lf 7114276936) (lf 5838921751) (lf 5838921751)) (node (lf 106115624272048) (lf 96760244731912) (lf 106115624272048) (lf 106115624272048)) (lf 7986667575) (lf 85770363158556)) (node (node (lf 4362346525) (lf 16844587016) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233317385855918090) (lf 792710503452557324) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3506477) (lf 7896026217641687826484)) (node (node (lf 95668988559498) (lf 1130512368456482842) (lf 95668988559498) (lf 95668988559498)) (node (lf 5839151171) (lf 972868784883023894) (lf 5839151171) (lf 5839151171)) (lf 3342703) (lf 7822284278442500816950)))) (node (node (node (node (lf 1335431) (lf 954863182601158710) (lf 1335431) (lf 1335431)) (node (lf 4228259887) (lf 1130500274499485732) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151174) (lf 999917870841004054) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 85770362912779)) (node (node (lf 1695879) (lf 1008911876090298432) (lf 1695879) (lf 1695879)) (node (lf 1107986675685277862) (lf 1130525566220091472) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 13208400238163494748198) (lf 7674737344151785357360) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 112157300195339)) (node (node (lf 5973155873) (lf 963886875335639124) (lf 5973155873) (lf 5973155873)) (node (lf 55531042086981) (lf 828753594659684360) (lf 55531042086981) (lf 55531042086981)) (lf 3219847) (lf 1008892085283848220)) (node (node (lf 6778363941) (lf 1130500272888872972) (lf 6778363941) (lf 6778363941)) (node (lf 1062963875027697860) (lf 972858889278242836) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3211591) (lf 954862082686779444))) (node (node (node (lf 13221601413) (lf 100064014663734) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 1130522264866586662) (lf 16040452263) (lf 16040452263)) (node (lf 5973385289) (lf 891820483057057824) (lf 5973385289) (lf 5973385289)) (lf 98965375451188)) (node (node (lf 14027202705) (lf 963875880085143616) (lf 14027202705) (lf 14027202705)) (node (lf 12953526453) (lf 81365337014280) (lf 12953526453) (lf 12953526453)) (node (lf 13503584176538449985582) (lf 7305793463174249873470) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 123152013983755)) (node (node (lf 86871821664394) (lf 1008923971121053782) (lf 86871821664394) (lf 86871821664394)) (node (lf 98531217821735768159698950) (lf 972874282441244680) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3293455) (lf 94562832302124)) (node (node (lf 819750800901554310) (lf 1130512368053829652) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027448519) (lf 7305739396888977145876) (lf 14027448519) (lf 14027448519)) (lf 3424597) (lf 963869282344288308))) (node (node (node (lf 614411) (lf 6711476282) (lf 614411) (lf 614411)) (node (lf 3691405331) (lf 1130512369932877872) (lf 3691405331) (lf 3691405331)) (node (lf 69825498701911) (lf 7453277329477995986980) (lf 69825498701911) (lf 69825498701911)) (lf 9328869434)) (node (node (lf 99516339626117) (lf 105561572851776) (lf 99516339626117) (lf 99516339626117)) (node (lf 864796144030826654) (lf 96760244649992) (lf 864796144030826654) (lf 864796144030826654)) (lf 2023635) (lf 774704904525938716)) (node (node (lf 4228128799) (lf 123152148234336) (lf 4228128799) (lf 4228128799)) (node (lf 12101460469257547055112) (lf 999906875724562440) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 3227943) (lf 8265096202707324796972)) (node (node (lf 1333096278577676296) (lf 138002668584982) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 12396644407632502292496) (lf 108856349032470) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3506533) (lf 98964503085108))) (node (node (node (lf 7527046280383705464964) (lf 123151745499194) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 828761849185206420) (lf 1130525565012131902) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709958062288) (lf 8191183122324250886182) (lf 123709958062288) (lf 123709958062288)) (lf 105562176995392)) (node (node (lf 3825393685) (lf 8456536136) (lf 3825393685) (lf 3825393685)) (node (lf 1597507) (lf 108856349032456) (lf 1597507) (lf 1597507)) (lf 2023641) (lf 864776898818342940)) (node (node (lf 87046201075363972919820304) (lf 138000520839176) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 927853687049044106) (lf 6272631652368769122316) (lf 927853687049044106) (lf 927853687049044106)) (lf 3391797) (lf 819754095073476660)) (node (node (lf 24741897609229) (lf 1130534358689366042) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 882806686598234134) (lf 1744981) (lf 1744981)) (lf 3506547) (lf 864791190724673590))))) (node (node (node (node (node (lf 548871) (lf 963870381587365942) (lf 548871) (lf 548871)) (node (lf 97318390292645) (lf 138001057775648) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530389) (lf 891817184522125334) (lf 119311307530389) (lf 119311307530389)) (lf 3416479)) (node (node (lf 81605370723245044590002182) (lf 123152013983802) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638441930775) (lf 1130525565414785092) (lf 34638441930775) (lf 34638441930775)) (node (lf 6913040483) (lf 7969930279830390702118) (lf 6913040483) (lf 6913040483)) (lf 9060433992)) (node (node (lf 3825393673) (lf 954875278034370636) (lf 3825393673) (lf 3825393673)) (node (lf 13624713411) (lf 765702099425329160) (lf 13624713411) (lf 13624713411)) (lf 2048236) (lf 7896161312436369653788)) (node (node (lf 3422871587) (lf 138002265882632) (lf 3422871587) (lf 3422871587)) (node (lf 1679437) (lf 7453250294686092181516) (lf 1679437) (lf 1679437)) (lf 3408183) (lf 864790089333997620))) (node (node (node (lf 1597587) (lf 963870381855916086) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 1130517866685792292) (lf 4228243495) (lf 4228243495)) (node (lf 1108007568621101266) (lf 972867685371379744) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1008900880973791243)) (node (node (lf 1187857) (lf 7822338327135587500096) (lf 1187857) (lf 1187857)) (node (lf 3825655861) (lf 76967290437640) (lf 3825655861) (lf 3825655861)) (node (lf 1630361895557480490) (lf 7305793459875714990136) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1008923973335646294)) (node (node (lf 50029859676187) (lf 1008922871609426004) (lf 50029859676187) (lf 50029859676187)) (node (lf 116561924366530) (lf 972868784883023880) (lf 116561924366530) (lf 116561924366530)) (lf 3318163) (lf 7822230229749414133804)) (node (node (lf 810742502000967812) (lf 1130517865075179532) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436465227) (lf 6789140490831622602772) (lf 5436465227) (lf 5436465227)) (lf 3457353) (lf 98963160629300))) (node (node (node (lf 73735) (lf 963875879145439290) (lf 73735) (lf 73735)) (node (lf 3288702993) (lf 1130507971483648042) (lf 3288702993) (lf 3288702993)) (node (lf 15101272277) (lf 972886377069330464) (lf 15101272277) (lf 15101272277)) (lf 100064618414134)) (node (node (lf 3422773267) (lf 105559962107968) (lf 3422773267) (lf 3422773267)) (node (lf 1414164371814629402) (lf 792714901499052040) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1958065) (lf 7674737355146901635140) (lf 1958065) (lf 1958065)) (lf 7114358795)) (node (node (lf 18143888187405) (lf 117656200724566) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120453701) (lf 972878680487821320) (lf 44535120453701) (lf 44535120453701)) (lf 3408153) (lf 864785692495446060)) (node (node (lf 3288653861) (lf 137999044263958) (lf 3288653861) (lf 3288653861)) (node (lf 16040714443) (lf 7305793440084505690132) (lf 16040714443) (lf 16040714443)) (lf 3408215) (lf 98962892341300))) (node (node (node (lf 1155085) (lf 112157031759930) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 1130534360165761072) (lf 1482805) (lf 1482805)) (node (lf 1008928926440472734) (lf 7969885242734605287460) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 9060728890)) (node (node (lf 954848892909928580) (lf 116556688949320) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015575691422) (lf 114354578178056) (lf 105015575691422) (lf 105015575691422)) (lf 1126035161941164210) (lf 7822239228152575868956)) (node (node (lf 4228112407) (lf 8456552548) (lf 4228112407) (lf 4228112407)) (node (lf 50032947060803) (lf 972891874627551240) (lf 50032947060803) (lf 50032947060803)) (lf 3522857) (lf 94566456442924)) (node (node (lf 90067113590792198824411146) (lf 1130493676758532122) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027432081) (lf 765702099425329174) (lf 14027432081) (lf 14027432081)) (lf 3359083) (lf 100061598400566)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100062672257078) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693907620) (lf 138002265882656) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 972894631594852500) (lf 972885277557686294) (lf 972894631594852500) (lf 972894631594852500)) (lf 819740903416971292)) (node (node (lf 1433745) (lf 8456536122) (lf 1433745) (lf 1433745)) (node (lf 65425170161703) (lf 1130522267014070342) (lf 65425170161703) (lf 65425170161703)) (node (lf 195719848542244) (lf 7969786166841337839658) (lf 195719848542244) (lf 195719848542244)) (lf 9060515912)) (node (node (lf 3825475605) (lf 1008918473160212556) (lf 3825475605) (lf 3825475605)) (node (lf 14161600707) (lf 891802890870751240) (lf 14161600707) (lf 14161600707)) (lf 69826438225983) (lf 963856088204754972)) (node (node (lf 12013838499) (lf 138004682096648) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 7453277316283856453644) (lf 44535388872717) (lf 44535388872717)) (lf 3440955) (lf 864790090541957172))) (node (node (node (lf 2483101701) (lf 100062269751350) (lf 2483101701) (lf 2483101701)) (node (lf 11879702695) (lf 1130500274633703462) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 972868784883023904) (lf 1777753) (lf 1777753)) (lf 94566456066059)) (node (node (lf 3288473609) (lf 954868680159297600) (lf 3288473609) (lf 3288473609)) (node (lf 466999) (lf 765688905285599240) (lf 466999) (lf 466999)) (node (lf 1957999) (lf 7674737348549831868472) (lf 1957999) (lf 1957999)) (lf 117656804900950)) (node (node (lf 50031738740763) (lf 116556689096788) (lf 50031738740763) (lf 50031738740763)) (node (lf 116561924366468) (lf 882798990016725000) (lf 116561924366468) (lf 116561924366468)) (lf 3195149) (lf 810742497772208172)) (node (node (lf 810742502000967812) (lf 1130488178797658132) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5302214727) (lf 8191093040436098662420) (lf 5302214727) (lf 5302214727)) (lf 3342667) (lf 7896161325630509187124))) (node (node (node (lf 1368199) (lf 105559961894970) (lf 1368199) (lf 1368199)) (node (lf 12953460909) (lf 1130517867088445482) (lf 12953460909) (lf 12953460909)) (node (lf 1558297154224275530) (lf 6789149506826970382372) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 963870384875814966)) (node (node (lf 1220629) (lf 1008911876761583680) (lf 1220629) (lf 1220629)) (node (lf 69823350956087) (lf 891794094777597960) (lf 69823350956087) (lf 69823350956087)) (node (lf 15906513073) (lf 8191291226307494019142) (lf 15906513073) (lf 15906513073)) (lf 9060728938)) (node (node (lf 10537353364) (lf 123153758814298) (lf 10537353364) (lf 10537353364)) (node (lf 44535120453641) (lf 891817184522125320) (lf 44535120453641) (lf 44535120453641)) (lf 3195163) (lf 954857684640268332)) (node (node (lf 3288653833) (lf 138000118136854) (lf 3288653833) (lf 3288653833)) (node (lf 8781650092566125297862) (lf 7674755343157132083220) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3277151) (lf 1008905279423381556))) (node (node (node (lf 81000834017446539126980612) (lf 1008922871206674490) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387139475112755220) (lf 1130517868027969592) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122609909481630) (lf 7305703377987562766374) (lf 122609909481630) (lf 122609909481630)) (lf 963875882433953856)) (node (node (lf 5838659603) (lf 117654589980744) (lf 5838659603) (lf 5838659603)) (node (lf 4362592289) (lf 972862187813158920) (lf 4362592289) (lf 4362592289)) (lf 8523800631) (lf 864776894657544220)) (node (node (lf 14966579355) (lf 137998641561608) (lf 14966579355) (lf 14966579355)) (node (lf 58829979607107) (lf 7674512144379207122956) (lf 58829979607107) (lf 58829979607107)) (lf 3326251) (lf 7084369478396991160372)) (node (node (lf 783720904639398026) (lf 1130504671874973722) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107603027) (lf 828753594659684374) (lf 6107603027) (lf 6107603027)) (lf 3539307) (lf 100062672142390)))) (node (node (node (node (lf 1335429) (lf 918834386253217846) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 138004682096672) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 999907975236206614) (lf 52232775720983) (lf 52232775720983)) (lf 85770967253020)) (node (node (lf 1695883) (lf 954868679756546112) (lf 1695883) (lf 1695883)) (node (lf 105015777091751) (lf 1130522267282505802) (lf 105015777091751) (lf 105015777091751)) (node (lf 61029808136231) (lf 7010591507102250238000) (lf 61029808136231) (lf 61029808136231)) (lf 9060728904)) (node (node (lf 5973155861) (lf 112157031956556) (lf 5973155861) (lf 5973155861)) (node (lf 55530505183301) (lf 999889283538255880) (lf 55530505183301) (lf 55530505183301)) (lf 794689) (lf 85768618590236)) (node (node (lf 15235080355) (lf 1130493675819008012) (lf 15235080355) (lf 15235080355)) (node (lf 112713566560397) (lf 828743699054903316) (lf 112713566560397) (lf 112713566560397)) (lf 3547567) (lf 864790091615698996))) (node (node (node (lf 4630814725) (lf 1008906378935009334) (lf 4630814725) (lf 4630814725)) (node (lf 12819226795) (lf 1130512369261789222) (lf 12819226795) (lf 12819226795)) (node (lf 6510288983) (lf 936849882931986464) (lf 6510288983) (lf 6510288983)) (lf 963869285364187188)) (node (node (lf 5436219409) (lf 954868682575216704) (lf 5436219409) (lf 5436219409)) (node (lf 106115288719541) (lf 909804095508938760) (lf 106115288719541) (lf 106115288719541)) (node (lf 69826438324271) (lf 8191291218610912624696) (lf 69826438324271) (lf 69826438324271)) (lf 9060728922)) (node (node (lf 85232590957989897410068490) (lf 117654858448982) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98530627489893313900199942) (lf 891809487940616200) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3211535) (lf 819749697295401004)) (node (node (lf 3691372583) (lf 1130500273425743892) (lf 3691372583) (lf 3691372583)) (node (lf 7449731143) (lf 6789194534027151147028) (lf 7449731143) (lf 7449731143)) (lf 3211601) (lf 954862083894837300))) (node (node (node (lf 106507) (lf 117653516124218) (lf 106507) (lf 106507)) (node (lf 3691421747) (lf 1130504673351368752) (lf 3691421747) (lf 3691421747)) (node (lf 53332690034775) (lf 7969759141945038684196) (lf 53332690034775) (lf 53332690034775)) (lf 100064618659894)) (node (node (lf 46732801187861) (lf 105561572802624) (lf 46732801187861) (lf 46732801187861)) (node (lf 96114251522628260181950494) (lf 2147663880) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 811059) (lf 7527046286976412385308)) (node (node (lf 1302559) (lf 7114375258) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 909834881834975240) (lf 48933166948361) (lf 48933166948361)) (lf 3490077) (lf 94564711465004)) (node (node (lf 3825508361) (lf 138001863180310) (lf 3825508361) (lf 3825508361)) (node (lf 53331750363153) (lf 96760244731926) (lf 53331750363153) (lf 53331750363153)) (lf 3391845) (lf 98964503035956))) (node (node (node (lf 112711552966797) (lf 1008923970718318650) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973625493) (lf 1130514569895690302) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332689952801) (lf 7231952430489609371686) (lf 53332689952801) (lf 53332689952801)) (lf 105559827677195)) (node (node (lf 84023517546408279781031942) (lf 8456454216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953567416) (lf 101158828113928) (lf 12953567416) (lf 12953567416)) (lf 2023639) (lf 864776895194464284)) (node (node (lf 6509830173) (lf 137999715434504) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 972854491231731724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3522861) (lf 819754094268170292)) (node (node (lf 1417261) (lf 1130514567479771162) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 792726996127137814) (lf 14430150867) (lf 14430150867)) (lf 3482023) (lf 7896071254737473241142)))) (node (node (node (node (lf 1597575) (lf 8265096208204882935862) (lf 1597575) (lf 1597575)) (node (lf 7449485359) (lf 1130504672546062372) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 7453232287984164061210) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 810742494416699403)) (node (node (lf 1433759) (lf 105559827742784) (lf 1433759) (lf 1433759)) (node (lf 1107989974287311014) (lf 1130534362313244752) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 61030076604459) (lf 7969930285327948841008) (lf 61030076604459) (lf 61030076604459)) (lf 1008922873824018516)) (node (node (lf 5973155849) (lf 963886876946251860) (lf 5973155849) (lf 5973155849)) (node (lf 97926090784102505085681668) (lf 882796790993436680) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 3227907) (lf 1008892086894460956)) (node (node (lf 6778429477) (lf 1130504670935449612) (lf 6778429477) (lf 6778429477)) (node (lf 1062963875027697804) (lf 828743699054985236) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3227975) (lf 963869282075738164))) (node (node (node (lf 11074183301) (lf 100064014680118) (lf 11074183301) (lf 11074183301)) (node (lf 16040583343) (lf 1130525563401519142) (lf 16040583343) (lf 16040583343)) (node (lf 6510288969) (lf 936856480001851424) (lf 6510288969) (lf 6510288969)) (lf 98963160465419)) (node (node (lf 1204243) (lf 963875880219361344) (lf 1204243) (lf 1204243)) (node (lf 105565532897460) (lf 693635708220506120) (lf 105565532897460) (lf 105565532897460)) (node (lf 13503584176538181550126) (lf 7969876249829001691198) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 123152148201483)) (node (node (lf 1286173) (lf 1008923972731666518) (lf 1286173) (lf 1286173)) (node (lf 113263053914246) (lf 855785088431357960) (lf 113263053914246) (lf 113263053914246)) (lf 3326223) (lf 94565114003500)) (node (node (lf 95668720124038) (lf 1130514567077117972) (lf 95668720124038) (lf 95668720124038)) (node (lf 14966989007) (lf 7674674278363839266836) (lf 14966989007) (lf 14966989007)) (lf 3473749) (lf 963869283015376948))) (node (node (node (lf 1155211) (lf 6845694010) (lf 1155211) (lf 1155211)) (node (lf 12282405043) (lf 1130514568956166192) (lf 12282405043) (lf 12282405043)) (node (lf 69825364451415) (lf 7969786163542802956324) (lf 69825364451415) (lf 69825364451415)) (lf 9060532282)) (node (node (lf 117108525670533) (lf 112157031759944) (lf 117108525670533) (lf 117108525670533)) (node (lf 105565935550638) (lf 101158828032008) (lf 105565935550638) (lf 105565935550638)) (lf 2023603) (lf 810733700873879580)) (node (node (lf 6375612447) (lf 123153758847072) (lf 6375612447) (lf 6375612447)) (node (lf 12101460473106039095304) (lf 1071964470836232200) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 3260711) (lf 954857685714108460)) (node (node (lf 1333096279248764936) (lf 138003205521430) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 12396644407632502259728) (lf 114354578259990) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3539301) (lf 864791188308705334))) (node (node (node (lf 7527046286980976582794) (lf 6711623738) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 99517749035156) (lf 1130534361105285182) (lf 99517749035156) (lf 99517749035156)) (node (lf 15101313240) (lf 7231979452087373643814) (lf 15101313240) (lf 15101313240)) (lf 105561572507659)) (node (node (lf 5972877333) (lf 7114375240) (lf 5972877333) (lf 5972877333)) (node (lf 4765294659) (lf 114354578259976) (lf 4765294659) (lf 4765294659)) (lf 2023609) (lf 954848888547246108)) (node (node (lf 1335331) (lf 138001057775624) (lf 1335331) (lf 1335331)) (node (lf 927853687049044106) (lf 6493992581253686394892) (lf 927853687049044106) (lf 927853687049044106)) (lf 3473717) (lf 819754095341912116)) (node (node (lf 26941055082509) (lf 137999715434528) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522516036) (lf 891813885987192854) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3252619) (lf 864791190858891318))))) (node (node (node (node (node (lf 286739) (lf 100061598515254) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 138001460477984) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307415701) (lf 972881979022753814) (lf 119311307415701) (lf 119311307415701)) (lf 3383707)) (node (node (lf 1187979) (lf 123152148201530) (lf 1187979) (lf 1187979)) (node (lf 31339772698647) (lf 1130534361507938372) (lf 31339772698647) (lf 31339772698647)) (node (lf 7181475939) (lf 8191291208715307974694) (lf 7181475939) (lf 7181475939)) (lf 9328869448)) (node (node (lf 5972877321) (lf 954875279644983372) (lf 5972877321) (lf 5972877321)) (node (lf 14161584323) (lf 792723697592205320) (lf 14161584323) (lf 14161584323)) (lf 8523735135) (lf 954848888949997596)) (node (node (lf 6644097059) (lf 138002668584968) (lf 6644097059) (lf 6644097059)) (node (lf 44535388921925) (lf 7969759128750899150860) (lf 44535388921925) (lf 44535388921925)) (lf 3424567) (lf 7527136372163099492404))) (node (node (node (lf 1597603) (lf 963870382527004726) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 1130525563267301412) (lf 7449468967) (lf 7449468967)) (node (lf 1108004270019068102) (lf 792724797103849504) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 94564711235595)) (node (node (lf 1140957193) (lf 918839883140268096) (lf 1140957193) (lf 1140957193)) (node (lf 3825655861) (lf 693631310173929480) (lf 3825655861) (lf 3825655861)) (node (lf 1941709) (lf 7674728341350577111096) (lf 1941709) (lf 1941709)) (lf 1008923970718318603)) (node (node (lf 32437539397651) (lf 1008922873220038740) (lf 32437539397651) (lf 32437539397651)) (node (lf 954875284410613892) (lf 999890383049900040) (lf 954875284410613892) (lf 954875284410613892)) (lf 3350935) (lf 7896017206044386557996)) (node (node (lf 98967590576290) (lf 1130525561656688652) (lf 98967590576290) (lf 98967590576290)) (node (lf 5436465223) (lf 7453223277486374420500) (lf 5436465223) (lf 5436465223)) (lf 3490121) (lf 98964502806580))) (node (node (node (lf 188423) (lf 105559156588602) (lf 188423) (lf 188423)) (node (lf 11215908654132681342992) (lf 1130511270018580522) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123159866687700) (lf 972891874627551264) (lf 123159866687700) (lf 123159866687700)) (lf 100064886849590)) (node (node (lf 5570256915) (lf 105560230543424) (lf 5570256915) (lf 5570256915)) (node (lf 1564735) (lf 828743699054886920) (lf 1564735) (lf 1564735)) (node (lf 16040730801) (lf 7969885260326791331908) (lf 16040730801) (lf 16040730801)) (lf 7114375179)) (node (node (lf 1279039888305635348) (lf 117656200757334) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 48933166964805) (lf 999900278654697480) (lf 48933166964805) (lf 48933166964805)) (lf 3490073) (lf 864785693166534700)) (node (node (lf 3825524773) (lf 16844587030) (lf 3825524773) (lf 3825524773)) (node (lf 14966972615) (lf 7674728321559367811092) (lf 14966972615) (lf 14966972615)) (lf 3424599) (lf 98963160776756))) (node (node (node (lf 42334217805837) (lf 112157300195386) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387139475112869924) (lf 1130507972423172152) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 123160269340830) (lf 8191246171619522560036) (lf 123160269340830) (lf 123160269340830)) (lf 105562176553024)) (node (node (lf 954862087519248530) (lf 117653784674376) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1581121) (lf 118753161560072) (lf 1581121) (lf 1581121)) (lf 2023543) (lf 819740900128636956)) (node (node (lf 6375596055) (lf 8456585316) (lf 6375596055) (lf 6375596055)) (node (lf 58829040083011) (lf 999913472794427400) (lf 58829040083011) (lf 58829040083011)) (lf 3195179) (lf 1008900881242652716)) (node (node (lf 90068884478223274941366282) (lf 1130494776270176282) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1008921229322190992) (lf 792723697592205334) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3391851) (lf 1008906378532044854)))) (node (node (node (node (lf 1106053) (lf 100064014434358) (lf 1106053) (lf 1106053)) (node (lf 1062946280693907596) (lf 138002668584992) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 117112082825364) (lf 999906875724562454) (lf 117112082825364) (lf 117112082825364)) (lf 85771235573788)) (node (node (lf 1695889) (lf 7114375226) (lf 1695889) (lf 1695889)) (node (lf 93696104730989123407855654) (lf 1130525565549002822) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1603336999258325028) (lf 7969849217236121141290) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 9060532296)) (node (node (lf 5972959253) (lf 112156897656908) (lf 5972959253) (lf 5972959253)) (node (lf 15235342531) (lf 909817289648668680) (lf 15235342531) (lf 15235342531)) (lf 14093884494345342271550) (lf 8265105201110486532124)) (node (node (lf 15235063971) (lf 137998104707084) (lf 15235063971) (lf 15235063971)) (node (lf 1495237412451287052) (lf 7969786150348663422988) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3277119) (lf 8265006135112823734324))) (node (node (node (lf 4630585349) (lf 100062672404534) (lf 4630585349) (lf 4630585349)) (node (lf 12819243183) (lf 1130504672680280102) (lf 12819243183) (lf 12819243183)) (node (lf 48934106603593) (lf 909820588183601184) (lf 48934106603593) (lf 48934106603593)) (lf 819754097288069172)) (node (node (lf 5435957257) (lf 8265096213702441074752) (lf 5435957257) (lf 5435957257)) (node (lf 4362543157) (lf 792710503452475400) (lf 4362543157) (lf 4362543157)) (node (lf 69826438324327) (lf 7969885253729721565240) (lf 69826438324327) (lf 69826438324327)) (lf 9060532314)) (node (node (lf 85231410240267290920763402) (lf 116556689129556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1630279) (lf 909820588183601160) (lf 1630279) (lf 1630279)) (lf 3244301) (lf 810742499382820908)) (node (node (lf 98967590576260) (lf 137998641659924) (lf 98967590576260) (lf 98967590576260)) (node (lf 6375989323) (lf 7453232284685629177876) (lf 6375989323) (lf 6375989323)) (lf 3457357) (lf 954862083089530932))) (node (node (node (lf 1630343) (lf 105560230330426) (lf 1630343) (lf 1630343)) (node (lf 11879686289) (lf 1130522265135022122) (lf 11879686289) (lf 11879686289)) (node (lf 1558297154224275482) (lf 7305658340891777351716) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 100064886997046)) (node (node (lf 3557007381) (lf 1008911878103760960) (lf 3557007381) (lf 3557007381)) (node (lf 69823216705591) (lf 972858889278226440) (lf 69823216705591) (lf 69823216705591)) (node (lf 1712305) (lf 8191327255104513048646) (lf 1712305) (lf 1712305)) (lf 8456585227)) (node (node (lf 10537353356) (lf 6845923418) (lf 10537353356) (lf 10537353356)) (node (lf 48933166964745) (lf 972881979022753800) (lf 48933166964745) (lf 48933166964745)) (lf 3277083) (lf 963864884029227052)) (node (node (lf 3825524745) (lf 138000520839190) (lf 3825524745) (lf 3825524745)) (node (lf 1712209) (lf 972862187813158934) (lf 1712209) (lf 1712209)) (lf 3318163) (lf 1008905279691817012))) (node (node (node (lf 81000834017453136398098442) (lf 116555346772026) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 101716973740197) (lf 1130525564609478712) (lf 101716973740197) (lf 101716973740197)) (node (lf 1843297) (lf 7969786164642314584102) (lf 1843297) (lf 1843297)) (lf 105562445135936)) (node (node (lf 3691241495) (lf 117656200593480) (lf 3691241495) (lf 3691241495)) (node (lf 35737953509409) (lf 90162369658888) (lf 35737953509409) (lf 35737953509409)) (lf 7986798679) (lf 85766739279900)) (node (node (lf 14966841503) (lf 16844505096) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 738667307118805004) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3375405) (lf 819754093060210740)) (node (node (lf 95669055742090) (lf 1130507970409906202) (lf 95669055742090) (lf 95669055742090)) (node (lf 5704933395) (lf 882796790993436694) (lf 5704933395) (lf 5704933395)) (lf 3285391) (lf 100064014319670)))) (node (node (node (node (lf 1597573) (lf 918834387998048310) (lf 1597573) (lf 1597573)) (node (lf 3288719403) (lf 1130494776941264932) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 972891874627551254) (lf 48934106488855) (lf 48934106488855)) (lf 85771235688476)) (node (node (lf 1302663) (lf 963875879145504832) (lf 1302663) (lf 1302663)) (node (lf 855785096552530086) (lf 1130525565817438282) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 13208400242012121219142) (lf 7969822198936891752496) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 8456306699)) (node (node (lf 3825475593) (lf 963886874530332756) (lf 3825475593) (lf 3825475593)) (node (lf 55531042054213) (lf 1071946878649925640) (lf 55531042054213) (lf 55531042054213)) (lf 3187075) (lf 85770363420700)) (node (node (lf 1351717) (lf 1130494775330652172) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 855765297221779476) (lf 130306155323589) (lf 130306155323589)) (lf 3178821) (lf 864790092957876276))) (node (node (node (lf 10000375941) (lf 1008906379203444790) (lf 10000375941) (lf 10000375941)) (node (lf 16040452267) (lf 1130514568285077542) (lf 16040452267) (lf 16040452267)) (node (lf 5973401673) (lf 972878680487821344) (lf 5973401673) (lf 5973401673)) (lf 1008905281637974068)) (node (node (lf 11879456909) (lf 963875879414054976) (lf 11879456909) (lf 11879456909)) (node (lf 12416639157) (lf 936825693675814920) (lf 12416639157) (lf 12416639157)) (node (lf 69826438291535) (lf 8191327247407931654200) (lf 69826438291535) (lf 69826438291535)) (lf 9329164378)) (node (node (lf 86871888846986) (lf 117656200626262) (lf 86871888846986) (lf 86871888846986)) (node (lf 98531217785703672605851654) (lf 909823886718533640) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3244303) (lf 819749698637578284)) (node (node (lf 6912663591) (lf 1130504671472320532) (lf 6912663591) (lf 6912663591)) (node (lf 7449862223) (lf 7010591491709087449108) (lf 7449862223) (lf 7449862223)) (lf 3375445) (lf 954862084163272756))) (node (node (node (lf 221195) (lf 6040387642) (lf 221195) (lf 221195)) (node (lf 3959857203) (lf 1130507971886301232) (lf 3959857203) (lf 3959857203)) (node (lf 53332690034767) (lf 6789194542823244169252) (lf 53332690034767) (lf 53332690034767)) (lf 100064618692662)) (node (node (lf 117108525670547) (lf 105560230641728) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691372719) (lf 90162369576968) (lf 106115691372719) (lf 106115691372719)) (lf 1666396739890462770) (lf 7822194192156302082076)) (node (node (lf 2214846491) (lf 8456552538) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852041) (lf 936856480001851400) (lf 48933703852041) (lf 48933703852041)) (lf 3178785) (lf 94564845682732)) (node (node (lf 3825606665) (lf 138001997414422) (lf 3825606665) (lf 3825606665)) (node (lf 101553310987325458780586000) (lf 101158828113942) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3424613) (lf 98963160875060))) (node (node (node (lf 6346382602072256233604) (lf 117654858416186) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101167217918116) (lf 1130517868430622782) (lf 101167217918116) (lf 101167217918116)) (node (lf 6510288977) (lf 7305739406784581795878) (lf 6510288977) (lf 6510288977)) (lf 105562445217856)) (node (node (lf 2214780949) (lf 123153758814280) (lf 2214780949) (lf 2214780949)) (node (lf 12953567408) (lf 104457765650440) (lf 12953567408) (lf 12953567408)) (lf 2023607) (lf 864776896402423836)) (node (node (lf 4362346513) (lf 137999849668616) (lf 4362346513) (lf 4362346513)) (node (lf 113813212455107) (lf 972854491231813644) (lf 113813212455107) (lf 113813212455107)) (lf 3309873) (lf 8264961099116549947444)) (node (node (lf 26941055131685) (lf 1130517866014703642) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 972874282441244694) (lf 14295916739) (lf 14295916739)) (lf 3359091) (lf 864791190053584950)))) (node (node (node (node (lf 1204363) (lf 954863183272247350) (lf 1204363) (lf 1204363)) (node (lf 3154468903) (lf 1130507971080994852) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215052822) (lf 747687700647411744) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 864785690750451723)) (node (node (lf 1695903) (lf 105559961960512) (lf 1695903) (lf 1695903)) (node (lf 1107989974220161190) (lf 1130534362850115672) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 58830516477995) (lf 7231979461982978293816) (lf 58830516477995) (lf 58830516477995)) (lf 116557293076564)) (node (node (lf 10330573028832359645192) (lf 116554944168020) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 97926681079912863791333380) (lf 891803990382395400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 3252619) (lf 6715425585324827770924)) (node (node (lf 55528894341157) (lf 1130507969470382092) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062962225558880396) (lf 891794094777696276) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3293511) (lf 98962086887476))) (node (node (node (lf 13221666949) (lf 100064014712886) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715651750) (lf 1130534359494672422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709622509781) (lf 972885277557686304) (lf 123709622509781) (lf 123709622509781)) (lf 98965107228724)) (node (node (lf 1543675923) (lf 963875881829974080) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 81366008102920) (lf 34638576050203) (lf 34638576050203)) (node (lf 16040706222) (lf 7969885257028256448574) (lf 16040706222) (lf 16040706222)) (lf 123153758814219)) (node (node (lf 18143888236565) (lf 117654590095446) (lf 18143888236565) (lf 18143888236565)) (node (lf 117661100425350) (lf 882806686598234120) (lf 117661100425350) (lf 117661100425350)) (lf 3211543) (lf 94566456180780)) (node (node (lf 100066766635142) (lf 1130517865612050452) (lf 100066766635142) (lf 100066766635142)) (node (lf 16040730831) (lf 7969822183543728963604) (lf 16040730831) (lf 16040730831)) (lf 3490133) (lf 963869283149594676))) (node (node (node (lf 1269899) (lf 7114129466) (lf 1269899) (lf 1269899)) (node (lf 12148170915) (lf 1130517867491098672) (lf 12148170915) (lf 12148170915)) (node (lf 105785658228184424664121374) (lf 7010591500505180471332) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9328967738)) (node (node (lf 117110136348821) (lf 963886874261880904) (lf 117110136348821) (lf 117110136348821)) (node (lf 105565935550622) (lf 104457765568520) (lf 105565935550622) (lf 105565935550622)) (lf 2056403) (lf 810733701679185948)) (node (node (lf 2080595991) (lf 123152416686176) (lf 2080595991) (lf 2080595991)) (node (lf 12101460473106039078920) (lf 936857579513495560) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 3309863) (lf 963864884968865836)) (node (node (lf 1400875) (lf 138003608223766) (lf 1400875) (lf 1400875)) (node (lf 14027448525) (lf 118753161642006) (lf 14027448525) (lf 14027448525)) (lf 3359079) (lf 100060390441014))) (node (node (node (lf 7527046286980775231620) (lf 6845841466) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101167217803412) (lf 1130512371275055172) (lf 101167217803412) (lf 101167217803412)) (node (lf 15101313232) (lf 7305766428382346068006) (lf 15101313232) (lf 15101313232)) (lf 116557292929096)) (node (node (lf 2214780937) (lf 8456552520) (lf 2214780937) (lf 2214780937)) (node (lf 5033730115) (lf 118753161641992) (lf 5033730115) (lf 5033730115)) (lf 1777849) (lf 963856087936204828)) (node (node (lf 2617548835) (lf 138001460477960) (lf 2617548835) (lf 2617548835)) (node (lf 113263389532298) (lf 7453223273088327909388) (lf 113263389532298) (lf 113263389532298)) (lf 3506485) (lf 819754096684089396)) (node (node (lf 1351106279510458404) (lf 137999849668640) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1531272257522515988) (lf 936849882931986454) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3449251) (lf 864791191127326774))))) (node (node (node (node (node (lf 548883) (lf 100062269603894) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 138001863180320) (lf 95119232770189) (lf 95119232770189)) (node (lf 118761551708356) (lf 891820483057057814) (lf 118761551708356) (lf 118761551708356)) (lf 3408255)) (node (node (lf 1187975) (lf 123152416636986) (lf 1187975) (lf 1187975)) (node (lf 34638307680295) (lf 1130514570432561222) (lf 34638307680295) (lf 34638307680295)) (node (lf 7181492323) (lf 8191327237512327004198) (lf 7181492323) (lf 7181492323)) (lf 123154362794056)) (node (node (lf 5973155863) (lf 963882476483821644) (lf 5973155863) (lf 5973155863)) (node (lf 15235326147) (lf 828752495148040200) (lf 15235326147) (lf 15235326147)) (lf 8523735103) (lf 954848889621086236)) (node (node (lf 11208532131) (lf 138003205521416) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 7231916387398939181068) (lf 44535388921869) (lf 44535388921869)) (lf 3359035) (lf 7822284277342989189172))) (node (node (node (lf 7158066364012550996100) (lf 963870384271835190) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449600047) (lf 1130534359360454692) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568621101254) (lf 828753594659684384) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 94564845453323)) (node (node (lf 2214731789) (lf 918839883811356736) (lf 2214731789) (lf 2214731789)) (node (lf 4362543159) (lf 76967961526280) (lf 4362543159) (lf 4362543159)) (node (lf 1941677) (lf 7969876246530466807864) (lf 1941677) (lf 1941677)) (lf 117656804687958)) (node (node (lf 50029725442067) (lf 116555078467668) (lf 50029725442067) (lf 50029725442067)) (node (lf 112163408068740) (lf 792726996127137800) (lf 112163408068740) (lf 112163408068740)) (lf 3514795) (lf 810742496966901804)) (node (node (lf 94569074278532) (lf 1130534357749841932) (lf 94569074278532) (lf 94569074278532)) (node (lf 6376005711) (lf 7674584206371291693076) (lf 6376005711) (lf 6376005711)) (lf 3195211) (lf 918833286070501428))) (node (node (node (lf 319495) (lf 1008911876090232890) (lf 319495) (lf 319495)) (node (lf 11879702701) (lf 1130512369530224682) (lf 11879702701) (lf 11879702701)) (node (lf 52232909840411) (lf 999917870841004064) (lf 52232909840411) (lf 52232909840411)) (lf 918834388602028086)) (node (node (lf 10403094675) (lf 105561572720704) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244535) (lf 855765297221763080) (lf 35738356244535) (lf 35738356244535)) (node (lf 1941713) (lf 7969930296323065118788) (lf 1941713) (lf 1941713)) (lf 9060728934)) (node (node (lf 1279039888305635340) (lf 123152013983834) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 40136939708425) (lf 1071957873766367240) (lf 40136939708425) (lf 40136939708425)) (lf 3522841) (lf 864785693569187884)) (node (node (lf 2617548809) (lf 137999715434518) (lf 2617548809) (lf 2617548809)) (node (lf 16040714439) (lf 7969876226739257507860) (lf 16040714439) (lf 16040714439)) (lf 3440987) (lf 98964502954036))) (node (node (node (lf 80999653353768227677749252) (lf 112158642372666) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387139475112869908) (lf 1130512370469748792) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 123160269275294) (lf 8191327236412815376420) (lf 123160269275294) (lf 123160269275294)) (lf 105557948629003)) (node (node (lf 954862087049461892) (lf 1008923970718318664) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738356162593) (lf 122052099096584) (lf 35738356162593) (lf 35738356162593)) (lf 8523800679) (lf 819740901202378780)) (node (node (lf 6375858207) (lf 8456585318) (lf 6375858207) (lf 6375858207)) (node (lf 58829979623499) (lf 999917870841004040) (lf 58829979623499) (lf 58829979623499)) (lf 3244331) (lf 94566456524844)) (node (node (lf 90068884532267570048622602) (lf 1130496975293464602) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 972867685371379734) (lf 1728595) (lf 1728595)) (lf 3441003) (lf 100062269489206)))) (node (node (node (node (lf 1138821) (lf 7822338321638029361206) (lf 1138821) (lf 1138821)) (node (lf 1062944631225090188) (lf 138003205521440) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 118761551593620) (lf 936857579513495574) (lf 118761551593620) (lf 118761551593620)) (lf 864776894657298443)) (node (node (lf 1302667) (lf 8456552506) (lf 1302667) (lf 1302667)) (node (lf 93696104730989123407855638) (lf 1130534361642156102) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1603336999258325028) (lf 7674755355251759988778) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 6845693963)) (node (node (lf 3825377289) (lf 112157031874636) (lf 3825377289) (lf 3825377289)) (node (lf 1613893) (lf 936838887815544840) (lf 1613893) (lf 1613893)) (lf 1040481) (lf 963856090620674076)) (node (node (lf 11476983971) (lf 1130488178260787212) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082885) (lf 81366008119316) (lf 114912724082885) (lf 114912724082885)) (lf 3309887) (lf 864790091213045812))) (node (node (node (lf 2483134469) (lf 100064014581814) (lf 2483134469) (lf 2483134469)) (node (lf 16040468655) (lf 1130507971215212582) (lf 16040468655) (lf 16040468655)) (node (lf 5973401685) (lf 972874282441244704) (lf 5973401685) (lf 5973401685)) (lf 98965106786356)) (node (node (lf 3288604689) (lf 954868680830386240) (lf 3288604689) (lf 3288604689)) (node (lf 466997) (lf 882782497342062600) (lf 466997) (lf 466997)) (node (lf 61030076833871) (lf 8191246182614638837816) (lf 61030076833871) (lf 61030076833871)) (lf 6845841419)) (node (node (lf 85232590831888008332066826) (lf 1008923970718351446) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 56630687899719) (lf 828759092217905160) (lf 56630687899719) (lf 56630687899719)) (lf 3293453) (lf 819749695013699628)) (node (node (lf 1368103) (lf 1130494775867523092) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 7674593213570546450452) (lf 7449731147) (lf 7449731147)) (lf 3490125) (lf 8265096207105371308084))) (node (node (node (lf 139273) (lf 105561572507706) (lf 139273) (lf 139273)) (node (lf 12953460881) (lf 1130525563669954602) (lf 12953460881) (lf 12953460881)) (node (lf 1558295504352788506) (lf 7969741127546529169444) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 1008906381149601846)) (node (node (lf 5704491029) (lf 105559962189888) (lf 5704491029) (lf 5704491029)) (node (lf 96111964126363120197550110) (lf 999880487445102600) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 130857723101360) (lf 8191327260602071187536) (lf 130857723101360) (lf 130857723101360)) (lf 7084324429206577840156)) (node (node (lf 86321998758028) (lf 7114358874) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933703852101) (lf 999903577189629960) (lf 48933703852101) (lf 48933703852101)) (lf 3326235) (lf 94564040376364)) (node (node (lf 3825606693) (lf 138001057775638) (lf 3825606693) (lf 3825606693)) (node (lf 53331750412361) (lf 90162369658902) (lf 53331750412361) (lf 53331750412361)) (lf 3514795) (lf 1008905281033994292))) (node (node (node (lf 86321394720901) (lf 116556688949306) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716973740181) (lf 1130511271360757822) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332690018385) (lf 8191147093527231856678) (lf 53332690018385) (lf 53332690018385)) (lf 1008911876090232843)) (node (node (lf 5838725143) (lf 123151745499208) (lf 5838725143) (lf 5838725143)) (node (lf 106115691389105) (lf 91262015504392) (lf 106115691389105) (lf 106115691389105)) (lf 7986798647) (lf 85769020981276)) (node (node (lf 122058542669978) (lf 137999044263944) (lf 122058542669978) (lf 122058542669978)) (node (lf 99740291179273090748661770) (lf 765688905285681164) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3457325) (lf 7822239241346715402292)) (node (node (lf 94569476931722) (lf 1130511268944838682) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107619411) (lf 891803990382395414) (lf 6107619411) (lf 6107619411)) (lf 3309935) (lf 864791188845625398)))) (node (node (node (node (lf 1204359) (lf 7896161326730020814902) (lf 1204359) (lf 1204359)) (node (lf 3288719399) (lf 1130496975964553252) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 999913472794427414) (lf 52232641372183) (lf 52232641372183)) (lf 85771235835932)) (node (node (lf 1433735) (lf 105559156654144) (lf 1433735) (lf 1433735)) (node (lf 1107989974287311026) (lf 1130534361910591562) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 13208400242012121219110) (lf 7969849220534656024624) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 112156897542155)) (node (node (lf 5972959241) (lf 8265105231896812109908) (lf 5972959241) (lf 5972959241)) (node (lf 55530236715013) (lf 792724797103849480) (lf 55530236715013) (lf 55530236715013)) (lf 3195139) (lf 1008892085149630492)) (node (node (lf 3557138469) (lf 1130496974353940492) (lf 3557138469) (lf 3557138469)) (node (lf 114912724033677) (lf 891794094777614356) (lf 114912724033677) (lf 114912724033677)) (lf 3162439) (lf 918833285130944564))) (node (node (node (lf 11074117765) (lf 1008906380545622070) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 1130517866820010022) (lf 12819226791) (lf 12819226791)) (node (lf 6510288981) (lf 999900278654697504) (lf 6510288981) (lf 6510288981)) (lf 98962757812235)) (node (node (lf 14026940557) (lf 8265105220901695832128) (lf 14026940557) (lf 14026940557)) (node (lf 12953526455) (lf 972854491231649800) (lf 12953526455) (lf 12953526455)) (node (lf 13503516619794991923246) (lf 8781650079365475319864) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 123154362826848)) (node (node (lf 85772310036618) (lf 1008923970986836054) (lf 85772310036618) (lf 85772310036618)) (node (lf 98531217821735768226848774) (lf 936845484885409800) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3260687) (lf 864785690750566444)) (node (node (lf 88859811120685952352403462) (lf 1130507970007253012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448523) (lf 7231952420594004721684) (lf 14027448523) (lf 14027448523)) (lf 3391829) (lf 954862085505450036))) (node (node (node (lf 352267) (lf 123151745351738) (lf 352267) (lf 352267)) (node (lf 3959873587) (lf 1130511270421233712) (lf 3959873587) (lf 3959873587)) (node (lf 69825498701915) (lf 7305703376888051138596) (lf 69825498701915) (lf 69825498701915)) (lf 9328721978)) (node (node (lf 117110136283283) (lf 105561572819008) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115691372703) (lf 91262015422472) (lf 106115691372703) (lf 106115691372703)) (lf 2056439) (lf 774704903854850076)) (node (node (lf 2214846487) (lf 8456585306) (lf 2214846487) (lf 2214846487)) (node (lf 12101460473106039095364) (lf 972885277557686280) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 3293473) (lf 94566456295468)) (node (node (lf 1333096279248781348) (lf 138002265882646) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 12396576851988690042896) (lf 104457765650454) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3457381) (lf 98964503052340))) (node (node (node (lf 7526974222789667537028) (lf 117656200593466) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101167217918100) (lf 1130522266477199422) (lf 101167217918100) (lf 101167217918100)) (node (lf 123710025179345) (lf 7969822193439333613606) (lf 123710025179345) (lf 123710025179345)) (lf 105562176798784)) (node (node (lf 1543675913) (lf 6845923400) (lf 1543675913) (lf 1543675913)) (node (lf 12953518256) (lf 107756703186952) (lf 12953518256) (lf 12953518256)) (lf 16577650871) (lf 8265006121918684200988)) (node (node (lf 6510092321) (lf 138000118136840) (lf 6510092321) (lf 6510092321)) (node (lf 113263389532354) (lf 6125057699778824273932) (lf 113263389532354) (lf 113263389532354)) (lf 3375413) (lf 819754094939258932)) (node (node (lf 26941055131661) (lf 1130525562596212762) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 855785088431357974) (lf 14295916691) (lf 14295916691)) (lf 3391859) (lf 8265006136212335362102)))) (node (node (node (node (lf 1335435) (lf 954863183406465078) (lf 1335435) (lf 1335435)) (node (lf 4228243499) (lf 1130512369127571492) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881991) (lf 792723697592205344) (lf 122610110881991) (lf 122610110881991)) (lf 94567060275244)) (node (node (lf 1695919) (lf 105560230395968) (lf 1695919) (lf 1695919)) (node (lf 1515577) (lf 1130534363252768862) (lf 1515577) (lf 1515577)) (node (lf 1630363545429098570) (lf 7305766438277950718008) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 116555078336523)) (node (node (lf 10330573028833030733832) (lf 116556688998484) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 117111747289283) (lf 909818389160312840) (lf 117111747289283) (lf 117111747289283)) (lf 3285391) (lf 7084360466799689891884)) (node (node (lf 99517413499043) (lf 1130512367516958732) (lf 99517413499043) (lf 99517413499043)) (node (lf 1062963875027648652) (lf 972858889278324756) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3342663) (lf 98962757976116))) (node (node (node (lf 13221798021) (lf 105557948629050) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 1130500274902138922) (lf 1450033) (lf 1450033)) (node (lf 14564384981) (lf 999906875724562464) (lf 14564384981) (lf 14564384981)) (lf 100064886734902)) (node (node (lf 1812111379) (lf 1008911876090445888) (lf 1812111379) (lf 1812111379)) (node (lf 32439015923739) (lf 738671705165299720) (lf 32439015923739) (lf 32439015923739)) (node (lf 1958125) (lf 8191246185913173721150) (lf 1958125) (lf 1958125)) (lf 9060532324)) (node (node (lf 18143888236557) (lf 117656200708182) (lf 18143888236557) (lf 18143888236557)) (node (lf 117661570228358) (lf 891813885987192840) (lf 117661570228358) (lf 117661570228358)) (lf 3227927) (lf 864785691287486508)) (node (node (lf 100067236438150) (lf 1130525562193559572) (lf 100067236438150) (lf 100067236438150)) (node (lf 13893198023) (lf 8191183112428646236180) (lf 13893198023) (lf 13893198023)) (lf 3539285) (lf 963869283418030132))) (node (node (node (lf 1400971) (lf 8456306746) (lf 1400971) (lf 1400971)) (node (lf 12148170899) (lf 1130522265537675312) (lf 12148170899) (lf 12148170899)) (node (lf 105785658223678075989245982) (lf 8191183121224739258404) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 9060565050)) (node (node (lf 117110136283269) (lf 1008922871206674504) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565935485086) (lf 107756703105032) (lf 105565935485086) (lf 105565935485086)) (lf 2056371) (lf 819740897981153308)) (node (node (lf 4228112411) (lf 123153758896224) (lf 4228112411) (lf 4228112411)) (node (lf 1663051) (lf 972886377069330440) (lf 1663051) (lf 1663051)) (lf 3408169) (lf 94564845830188)) (node (node (lf 58827831877675) (lf 138004682096662) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101206733) (lf 122052099178518) (lf 15101206733) (lf 15101206733)) (lf 3408231) (lf 954863182198292534))) (node (node (node (lf 385041) (lf 7114276922) (lf 385041) (lf 385041)) (node (lf 1499191) (lf 1130517868833275972) (lf 1499191) (lf 1499191)) (node (lf 123709958062288) (lf 7674737338654227218470) (lf 123709958062288) (lf 123709958062288)) (lf 117656804573256)) (node (node (lf 3825475607) (lf 8456585288) (lf 3825475607) (lf 3825475607)) (node (lf 5033746499) (lf 122052099178504) (lf 5033746499) (lf 5033746499)) (lf 16510550200) (lf 85767947354140)) (node (node (lf 2885984291) (lf 138001863180296) (lf 2885984291) (lf 2885984291)) (node (lf 112163810721930) (lf 7969732107153134878732) (lf 112163810721930) (lf 112163810721930)) (lf 3522869) (lf 1008905279020417076)) (node (node (lf 1351106279510458380) (lf 138000118136864) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1531270608053633044) (lf 972878680487821334) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3187075) (lf 864791192469504054))))))
set_option maxRecDepth 524288 in
private def p23996 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40427e89868ec31d8425e4d8792ee36166bd89fe9af309cc0d14d6f804200440d34d599ab2270c0aa89c49aaf27fc0ab89ca9a5b08fc28c44b5808e14dc2ad8083096a06da695c1e50a47020c28f85648a3b35bc6ab89968a33346c6b481cb0a320ebc1d98d6a8a33346c6b48d79039602bc023821b1b0a25dc02b80830a6614d429c85190a3a148c2b285a70ab217bc6958d8703ee25a402d8d2c9b0f011c68d821b00ae020c29a851d0ab214cc28c85650302079424d8d6b092606dc13f824505ca0b6a696cd7100ae086c28080371a5a260c24d84b70926260402684cf016e0ee403c833b07060be41b74d2d8a02345c2674d2b8302015c023821b03e634ac0f2849b130635ac68b8493016634b40db4d8580be08cc0f68d2b040e35c26c1c0fd1385360607e89d69aff03f44ea4d7d949233745234d7b81fa272a6bccd69039625c26bbc37d07220e0c01480689aeb060424981b69ae7272c4d880f712ed35c60e181cb12e535be0fd81f7142d35b6084896e9ad7260c66e89809ad3000c6b3c9c913fa03f44ba4d65893628d26b1c3af076628d466e8a329a9301140418d4901e533ce1328cf30585358630285869abf0c0c1cf4d5d813a0b8a1c8c06119ba0df44cf83911511356e05780ab12e135660ab815d13c1355e0fa89929aab28d42498a869aa728dc68b89949aa327944f9849319ba27c26a7c48b1a33135468c85d08a0b14144ab4d4d806e01d26a5c155027e020c0348d478a6217fc2944d17876e345a29dc3af07662a1a292c59f0106149429d4d3f8a3a14d40414d3782f607c268bc05b1a2d34a601081f08daf0ebc1d9857594b6337452c42ed99ba2a32001c0031a56345468d86d705da15d24cdc0bb0182347c4f34575948227fc07f89ca85db346c00186d71a5608dc2ba82f705be05a40a6899b05da1b3e6a589ce85db07dc69489c513860bb409f86ce9a5303fc6a6499b9336264407f898c816702cc1d489848ec30e8412245759a36000c2ba86d79a56345411b804b05260b8c0dc808f013a054c0b68169004a05ec0c3814d070234a43b08a0113d2266450c8a3f14c2296c09f844703f21b5a3b0c0451a6e34fc3b081f503ee264a69fc0451a7e288269bc14d132e285c4f389ff1492293c0fd813f088e1b5a694c08f1a2a34dc4e54003846e012c00181871a52351a6a6c10312e1352e50180fd12f5352629f85fb0a69351e2ba8d471a9225c407f897a9a93075407e8a028aeb28044e680ff14a502ce10d80b3048b020c29c82450a4615d26a3c9cf03aa25b26a2cd4313ee05944e14d4382ba05844ee4d418936275a69dc05500ae279a059c0b301562612001c003046e012c69e81b9052634ea69ec9c713f603f44b94d399402273407e89789a6b105c0794d29852606e2001c501046e016c699820b1a36004c01080251a3e34f4044809d02a605b403c807507020e0c09d8d350042347c0bd8501046e34cc1058057044234e402280031a7e27a45308a5b01820ed4223849b06e234a40974d3f83a207d44c187618442015c1d7849b0ec207942b285190a66020c05789e1088e2842001ca1913c627ec5128a21018202bc0014d3d846e0b8c1498d3b1432286c0ea89729a7734ec4bc81d314a534ee0e881cf12f534e628082371a66082c69b82e30526273c4e681cf138d34de0108d1f004a02740b68381139a271c4e189d713ba07d424d84470ec134d64e589ff147e279c5278a49015e086c02a80c100070ed422380029a67063c0f84d3182fe015c1cb8391150a2a5c01982fd001534be177829305b534b6172827f05b534ae280820d0422017c11985148b53084428ac18903e1119628a85b107ad0e4e1c18cdd07260e445478a85153601241d282fb0686153454f83c108ce11ac236841108c915361d2804902c2020c29885350a2a14742d8859b07aa114c199451f8c0214ca001c12f0a96153428c851f0a6616a4041800306d934a62a685ed0b51349e02e81349a27344c09f805b134d349616d82e3045a0bda691c4df09ae012c14c8d0a9a4302241284d1f82d20b7268ec0fd13bd346e4ef8a1301fa262a68cc6050be9345602f8d149a2f0e441be4cd980c233622f2c6030bc9345611981ec835b0f7c54d41a5834a004c0d64d13827604f409f89c1134e344601a80749a1f0ec41d68d0d951e337454b4d0b812a025c1714d098112022c1714d07846e34160c381b89a07012c11b8d01830e06ea67fc2f705bd0b7602e813885b70b7404d82da99fb027416f4cf399e6161a67dc43f09fd064e0c8819309c5051609481448af3180c2bc441989da0cbc20c4cf984b609da67bc4f5056e13fa67ac3f3087e037420445818c0a1602679c6050aed33c61f583fc851f03c414745b987c6133a2a2c5fd0b71149e293854499df014421a8ae499db00ec0d34ceb883216d42e0c6050b8133a6066826699cf093c12480a099cb12fc2814ce3846207aa670c42d19bf0fa41fd4cdd80c20efc1848380831b038401081a88317062c0c684e299b701844c48cd987820e0266bc3c9014133561d183d888cb0ccc1ea85970bfe16c2213c4d7084621d2210c42709b21082230c983088e26221bcc06106060de21c7c465013a11821bcc38f076e0de2669c4dd0a05174e30185d299a30fd41fb80268863063c11881c086af10c41e8832f06ad) (q (ReplayFast.packedGroup 6 0x1da4426451f8016020c28f85168a2b286451f805f0a29341e41a89ac99e733cc4fc42038312080a682c5ff0b620f6a679c2bd14a126ce07b89b294cb06241064a53845228a22cfc5910b3d27ae07e89fc93b705544fe420580b608140f649b59a8e020a4d5ca3f057a29524c3c05f0461080e02f820303dd20d607b88348d971b2c32a492d857a04b2443c0f713691e4e05480a5140227ec28c8990889b0fbc229844c8d9b114c4ad458f82d208b416f413580ba08ac1288089016a04d42abc2dd018e0542213c05d002200ec01b84268a5f08a40f844558086360c02e80ed04fe137c26b879305ca221c04d809d02a605a40b5829d1a66013c49689570d9a14bc08480fd135227444ee89cb018e087c09b82d10276163c2e685390aae020c22a81788a5f010c02e89c5140a28444ff80f7043e26b416880c70b1e04dc2e6813b0a7214bc04183a7075a0ec46bb8a0a925b05a417a816b125a28144b0ca110a1625162618a12925b05a417a816b01fa27444ee850b0986277a443c86d1b051626301858890db0b740638d9b135220d608489c48f27360c07684df09ae1e4c14b829902d208dc16f47938d9613f432a478193d604544f047338b360cd22c5c2b1113d15a605a820904a1146602d80b504123532118c18f046207c2076c58b01da1ccc28c80ed0b1603d439945218ad2002c2e685208ef7277428589de8e6736ec4d441b9845606e232fc57b0ac317cc2b0458b81da36fa213c151026d03b607684270b161da46d882c51b0601746ce80c705ba026c0b5877b0e6603f40288a110f0220f4416850b08ae197c5094781859a23fa399c7691b620b1417a850112d21e04144897509d634cc4b98977041e07e4399478193121da46d882c5107a20b428584571316197e32f88348ef725b402888ff059a202a365c6cb138a045c4b646cb820a04044b8465593b6283c07e89868b171b2c1668654884f109c2c589c28cbf197c17a458b884e21fc44880ed0ed236c4162858b018e0b7417a816b13ba142c22b89df110e197e262847c8b17109c26e858b081221fc448843f088621d41c78d968b17109c4d487eb01da21b42c582810cbe03443c0465f884e273c0768769057236c22c5c86d084e26a432f80ed0ed236c416284df139203443c0827b09d60bd2213c0ed0ed236c416284270b0f0ae417944eb84563412213cda90fd603c443a887f1122137427580c705ba05ac213844110ba221c0288457131113ae2758519935a03f44b544eb8f021fac078887509ba032c068886d087e1022076c4eb01da27444f68dc310fe224426e80c705ba05ac53c845b08ae21d42138441110d03b627585190f021fac15582db0b0e1dec0b482e3046e08b4076858b125a294c0e18a1a81db13ac3f5851905561e0416d858701da1dee4d5814b019a1bba2c3cd9113d616146c489e88a3313ac3f584df0a3209d413b8dad1b8a0a9c4f6858b1099161617782da8a33371c6e484eb0fd60b6c0768d6c89d7251427587fd0b0a161c1778d831b2205a4171823b1b7a366c4b8815701ea146456145878b0a13ac32a84df0b0e1dec13a82771b5a364468389e5039a25ba2c3c585055e273c6db8a028b0b13ac4a28d9f13a213ac2c3877b1a1616122c3c29f13a2095416185870c0a15dc13384fd01f629da275c94504ae13ac0ca8a6505b6258414f8dcb19e61e4a6e5c96113a2342e1398dc294cb13ac6e5858b12c30aac532492d855628b22c5cd0b05ee3494116816913d6270c1428d0513c9068e02e8139026a008400880c7034608240a844eb89d6161626f8dc704f513ae155892d09d6095c6e682c30b0e162c30285fd0aee1614132828d033606d44b04dcd925a13ac12b82c30b1617f42c2828d036a1f526e5cdc71ada03b46e4cdc313a103b6177816905c608ec6de80ed1b3614644bc4dbd9b7a27126b6c9ab1ada27826e3c0cb1b8a27b46dc8da99b5227826e2cd911b6536b626f8dac925b095c155892c9b5b29944f58d9104ed24b64a288d909be0b0c2c386050aee24b453289eb02d236441718277046e08b43ec8a2d14a6070c132492d89ba0ae43ec82670196034449684fd081125166d682e505b627444f684d709ba371422880f10a22251421184410a26257a6e2c05d14f205ac09c80c71b8726dc07a8a049b8314e40414dbf938a26b407b89709b7b36e46ddc10912d936e64e18d91135116de30185b69b6f03fc07a89eb1b2226d26dac25504cd36ce50289d101fa25f26d7c38114e536ae0f88a428ed30b946d78dab11211cee39d876905921d1a6d8cdaf10991cce39d8769059a1cca6d7cdaf058e0b3446c4daf907a0b243fe4dad8a2220f26d5c2cb0fd536a607e896e9b4f09541324da594e60ebc53d4da180ba36826d1c16905c536860f781ed0042026c16e4d9f89be135c14b82f30ff9367602e80c7029204da6cdc0fd01ee26b26ccc9e7093627ca67fc23f19fe000c6cc81c903aa25d26ccc23f19fe000c6c48a2d039625ea230c46112dd33fe11d8d991b1208fc67f4d99847636626c9c0c11a9134d610a82171451266e0228a4f148e266c0b28d349b1336246c98d89047e35a411d82e31b33027425e4d9788b627726cac1d11429364e1498d669b0725bc6c189e09b23031c68f4d8f830e35e26c6c089011e34426c5c0f512d536260e5897112da) (ReplayFast.packedGroup 6 0x36266c483b49b1f345c5394d8981fa042408a898d138e26a44e780371b1d1cde17382bd0e6d35366e58219148534ae1a583da93d70af443c49d393a608941138a2e93a728f41118a7a85db0bb454a47ed899a292a399c05514622654016813f00d1148e2498dbc896b126c43f43b5876a026c04789c9096a272c0f88189038e271a25ac3b5139212d44ef81cb0986273225ac3b51392087425a89dd1b120d944e1852313ae111c282c49b0a09148e1b289c300aa054c04e808f008633741c089d505f20c0c24989d3068e0cd42cd85fb0a6a020c05489c4896b0ed41b284df09ae05b414e89d1138627240e581c7139a271c10189cb057a130c4ef84b5036a1fb425687ea896b0ed44e481cb139a0d944e1816d13a2071c4e3820313960af4446888f076a27240e589cd0986277c1b289c302da27440e389c70406272c02a8223138a02a40a9809d011e010c24d84b113ae020c2668cdd070214d44ec89d505f217ec1a58732876b137c26b80fd13d6148c1da82c5053a12d24b0c3af0766353225ac36513c2071c0e582890446054c04e809b00aa28044b08da303020af43f682cf0b1a17b425a84bd14250ed607e83b51409283e24d8a42876b03f44d68a11076a27aa4a2c24b1a290ed61b289e1018201540a981cd0396071c5018a011b460ed42c2452381fa0d9429189ad128a27824d6c16d1409251606080550a460b944f580fd02a628440e681cb038e26b416d8a031402368c1dac27f12c208744a283b51a92104c27e8a0e935b054c044809b008626b452a8a1d04a2080c2b484c31b5207cc521899d14f6087405283b51a5536ee30185f78bee1352291c2e513d603f41b284df09ae0b14144829d1b761da46df89e11b92015411181530112026c02181cb038e29845128251040615a426181f3099a293c4d28a9f1532060415e80a50752148c0f14dc98512088c6e486ca9ba3060415e8dcf83e6078a6e4c0c100aa37245048dcf141a072c2668a009b9f054c02180ad06960e940418d490a6210442ff838f0b62373623683da9b9301540a9804319ba107c505838f06d20d9c2368477141a02b404185310bfe16c402883d49b7f0b141b2845102dd36b66dd82c7059622026d5c7f5118e0b344224d6d84960bd2687c2bd059d26b604d808f02f606046d54835882211b41c7442794a2080c513436586ca35b44f58d6d02d6261c6d686a51a1e109a352c4d709ba015c029805913fe265c5248d7d19ba345c20b842908fa292c23986a4884f261c6b6842701fa27fa213cd6d02d2054c04780431b7e040c41a80fd140628146e489ad043e00a40638083026e14c409d85ff0a52019c0f981f9084e27ea6dfc0a91ab602946df8a009b97087c10a8a549b9326446ce89ac9b7f048422a80a9015a28344c88d171b7e282a213c187084e35e26d6cd6d02d636b26e3c09d01360ebc25e8a9e9b8b126c54a4d0f876a12bc6874dc3844e29426dfc49b098a284a6cdc0fd141535b61b2812108aa27244c389cb1ada09fc6df89d70936366a6dfc09d013602540478381004a07026dec347066935b60b589dd1b1205a44e883651392261c4e5821f138a02a40a9804300ae020c29b85ed0b1a35b44e682e705a2142c6cdc4af13bd35b61b289c9013602546b68d01138d365e23983da9adb05ac4ee8d8902d227441b289c9130e272c10f89c50152054c0218057010614dc2f6858d0242115404e80890136023c2808195095e277c285849b05a2275c172837d07020944011820f00e604da257c09d013612f21b2c12108aa05ac0b48153013a026c047804309be135c0d7829d1ada12bc4e289d113ba02a41118d891b7a365c6cd8083131a14c429980290bfe18042948517038e271c10189cb03020d9409b813b097a019c4ef81df0a161fb26dec4af039627326dbc0a91ab62802257c4af039603f45004dad81fa284250bc3b51a1d12be090845502d2071c2578a171b52287250bc09b095e071c4b08d6d02d2137c26b81af053a048422a816b142e015c0c08dbd093636dc6d68569144936f607e89449b7720bc16487e29b6f071c4b0812108aa02740b58d6d02d2137c26b81af053a285c0c08057011e140424d8dad152a0df41c084cd1abd36b61118d6d02a6010c1da80830a6a17ec2ac81b7092603f46a6ca0b19ba282250bcda31b6e289426184cd144e36b451144af838e25846b6816909be135c0d7829d05ca35342578da31b76285c1258da09b7705ac6dbc203149e130c2668a51149636b623e850b08e620da6d1c9ff040627ea4b0c0a9015a133450644af844635b4090845502d6054c04e809b008612bc2f6858d05a203f44b04d6d9ada368a6d4c2031486027404d808f0a0215a426184cd14f6126c539837d1abe0e026d1c1691b46072c2ad4da382d627746c4816913a2088c4e280a9024211540a9809d0136023c0218d97010614c42ff85291b36263401488351352031c09b813b00d2019c1c181f306fa36844eb89cb070e126c4ec84c513bd367e17281f304a10d964e2809d011e008c05d80c70702002c4d489d706ca050c0344d9b938a367408489a89b2f015c02989cb040a26326c4c3ad0762275c66e89d49adb05a41448d329a9b05a4699c0fd1409156e52a8289139912be10e818100ae14dc2ad8083036e12bc25e8d0f153d342e1168da29433))) (q (ReplayFast.packedGroup 6 0x26a40b68567095e0ba46e38cdd1bc634cc2a586010a66344c0414d33825e04c406082bd13a10ba625789a902da0204092809d1bc60ba453d8cdd1a271cec6d282bd110221fc25880fd142529ee5478a090a760ea409f839085d3378c257809b013a0ed409289a902da159c04082e906ca261c69d81530112010c04185330c02152c2b285a71a2629ec66e8d81018204cc15e8d329b0327444eb836b1ba929ee53882bd1b1926a61da8987095e37c425783b505d204946c4808106ca261c69d81530086020c6f385370bda172c29986010b4e15942a58d3b02a6027404489a9026204bc0038d81057a29c453d8cdd1baa29ca6c0c5370bda172c29986010b4e290c6be89ff149e29441b6850b07061174236847307ca292a4d4c1530112023c09d89a91a2636045388a0519ba04f409f8a73136e267424d803506e20e0c03b4d81857a3634440887f19ba34c62858dc49a27284c53d8d13057a07cc099800503c526a652189ff149e2944285817308b924b6285873785a609fc0df451b857a1cda0b7c9dd088e275a040c3b5013a026c0b7816d0ace02046e38cdd097a1cec07e851a8e77277c1d789d68acf159c10f8221097a29ea2b3c987148612f46e14081810205bc0b6812506ca0ed44c38d3b02a6027404d8043010614cc300854b0aca159c66e84bd1bc61cec0968005018207a46a089de8e7705bc6f1816d057a1cec502456793aa291c53880c1125902064d484af0102146e4b08a1281030ed44c381251b9e0ba41b28d3b013a0224021813f01020ea41d783911b01020609f8081024e04a46868d13134e0e8c1b4836103e6082454d886503ce289c69885670bf6146a6e7cd7d075e29424d4c16f02da0ed44c384af135226b66e18df2935305bc2578129027604941748365076a261c69d81530112023c02180830a6618042a585650b4e378c6c68cdd1352284c4d68a0b06d6126c1b781e7070601940f9807b132126a6094813b05d20d941da89871a7604f409f80fd1352263428c8de89b1b04ec504813d027e26e44cf85191b1a373c50f4de1930e36126e4cd811415371e0928d7f9afe28226c4c09d013612f450b8a8d1b8e36fa68eca7114f233742238a729a0335f42238a4e824b372468084af076a261c0928def10fe34740b68a4314f637b424d8a729a3b04946f78d1d095e0ba41b283b5130e34ec0a980431bd6020c6f08d89018213346f28854824b04946808d1d095e0d941da89871a76054c0218def1bc2020c6fa8deb865a135c26e84291bd6346a6f0cd0105d20d941da89871a76054c29986010a9604bc06089d1138a34bc6f04df582da37ce521822114f537c668d82211b0937be680816f02da1cec4d6416f85d20ed41b2816f1a5e280c07e83b5013a026c04a808f13ba111c6bd89d69bdb0ed404e809b012a023c6bd4125824a36226f5c2211396293c20b8933096624d26c4cd8905d20ed46f3cd2f140603f46f0c115139d280e50181031389362609d8d011a3a12bc1748365076a261c69d81530086290c53d8a05044204f409f8083136e267429985191b1a180450e81f30a2e15946c44d019a0237223bdcd3b1bc2220409980c10ef5378667982bd1396293c285841708bd372625783b5013a026c04a808f1bb635ee6e483809a030ed44c38d7b1a020d941da89871a7634740a98043095e370c04185330c0215942a582bd1bc204b26f2c34b13b1378e1da89871af735ec4ff4d9f87060df2680c365076a261c69d8d1d02a612bc6e182e90112026c04a8d011bc60af46cf4de393fe04f44d84d019a020d941da89871a7634740a98043095e370c04185330c0215942a58de3057a04cc6f0c00503c607cc6f04de38276378c1b283b5130e34ec68e8153008612bc6e180830a6217fc2d88089011e292c4ff834b027e265c01a8077070605cc1ea4d0787060f52680c3b5130e0d9469d84af1b8634740a98043010614cc3008565025234046f2813b1bce341c09e80fd1351379e1b283b5130e34ec6f480fd132227fc6f389fa9bd3272c4c689c71bcf36346e7c17f1b9d379609f89ff13f605fc0fc81e29a030ed404d80951a01378e26682e89bc30d941da89871a7634740a98043095e370c04185370bda1634174808901360254167c1bf04a209fc17282ce9b3f010c04185370bda163429986010aca06ec0df817b04fe078c6cf82ce9bbf004c0dd4ddd882e275a6edc3b5130e0d946ecc4551b3227e26ebc9a1134e111c6eac49b06e535ee1da89871af5374e28584470e29370e10f8dc29b9300940dd4d1d895e0ecc448cd1d14251bb609f86ec8e6f126c283889086d7087c15e8007001204cc1b581e885d30ba450080fd13990ba62578737076a000c50282e9076a261c0018d4d0e6e0d9469d81530086284c4b080830a6a27844ff82f50bf60af4427884d0b36126c6e442e9876a1cdc00182e9140937264b0809d011e010c2568a0b19ba0e0450482f906060cd41a38a069b7f337454a4dbd8a22255a6d7c4171a9136261da898714860d9469d809d011e010c015817f0016079417c849b1b5d1cde1da89870136025428084af00060bd46a687371a02082a39dc0fd13a114ee29d8a8f07562a5a39bc365076a261c69d8153008603f44e889cb0e6e1cec0fa8d888e7707dc39bc2e70e6e1cec1228749096227e26d4c5310105) (q (ReplayFast.packedGroup 6 0x10c68e8a2f0a4629ba28ec061013e0e0418182f906fa0e0c1098cdd03ba285c0b0805500860b1415e823d0a3a020c05280ad07220ed4285888f0926354a28ec21302c214dc2f6858d0a3a142c169888f1b8a06d42668a368a3b14dc2f6858d0a6a17ec2cd8a17008628f45478a850a3a0d1c22d833283df344c03f81ef015202ac05689990977285450641ef80da34cc0f78d1b0442344c66e8061142e058402a8043010614c429a85ff0bf614a42ac84bb1af237f43318d1706f20edc1be838107060be452b84930e6627f26fec5011be30f342674d79946634060e58a58897734cc50b805502c201b40f78d1b0442010c04185350bf615642cd85310bfe16c46898cdd00fe28546808dfb0976223c6bc8a2d941211f46f844bb80aa05841108043010604a425d8a2c9bf7337403f81251bef29c416f82ef14cf282408a8a669a03198c54444bb8a6217fc2aa807f097605e60bc8473141128b603f8a2f05be0bbc4fe8115145912ee29c85cd0bde088425d4a1580c22852331c22100fe010c51b8a750302124c171827f036d05e653882df05ca05e450441ef9a66344c66e806d02c2015403f82bd043e3404285888f1b1a198c05681ee8cc7142c280807f1b1a133c50b8043010614c429b85ff0bda16c42c6866305a536361db8d8c8cc7142c331806100fe14046fb837d070202846c68df986060e7e05a839e9bef142c66e888f142e0edc6fb84931af228da6fbc1b5146535e6249834b1a7f365c4fe4d019a02029405683b49a0328f410f8a170086020c29885350a6e17fc2fd85ed0b62166c2c68e0919ba2a3c0308a1700fe14740928a9b142b0edc05c8d7907010496021834b0249147644781b505a50496030845b08ae0ccc1ea82f907060dfa036cde100da049428e82330452153651781cb14a914760928d331a36344c030807f1c0207c40c4851d13a6086c11282df1456285417781d31459147603081f1004a0dfc1c18381076e06240f681f3142e058402a80430a02020c29885ff0a5237f20f7ca3709262a22092c06d1a2633746998a1702c201540218a511452290c11281ef1c0234fc09241ef80da290c1168de4824b14fc03f82e304fe266c4e5406d9a2601846998a1702c2015402185011bf2027c109837d07020e0c012801505f20c0c0368987045634045228a3f0a9a00b405581250106018c298820d0bfe14a403581a70a3901b668980611bf2027c1c08025042637ec11481ef00da35de05580ad1333266468b8a5c80db07cc69984d71a263374030837d142e058426e8e090a16382c1e68d1700da0f7c4448453085221da036c0550086020c29885ff0a5201841be8383025201b46bb8995092637da705c501099d382651e81cb14c537ee68980611bf2027c1c082f906fa0e0c1098d331a0229442a68dfb014a04926fccd1300c234cc7008df90096261c6808e07076e35ea703c98714960d2c50b805502c2010c6e180830a6217fc2d8804b00c206ec0128e0586fe380e1c183d69c03018403f80a301560294056812503e2006405083b714ba08144d14df99a660b144e98d1300c2285c0b080550086140404185310bfe14a46fc8dfb03da07c40f9802503120e041bf83b7070637f626782051bfa37fe014806a9bfb26540e389929bf7142c6998a1700aa058416289d30086020c29c85cd0bde340451484bb892612ea6fcc06100aa01fc52881ed03e207cc012818906fe289c1c18393005601ac4d34df7810614e42e685ef097537d654b8d55111d37c6239888894d307340e58a6905de296a699cd331be20f0c6fa43e380c20f0c1f14df5897a08bc11c8df394c2072c51d4df19a6637aa6f6c3a300860bfc6f64def808637b61a583349bd7284407e816e944b08c40f88a3b0312071c5124d33898234ca6f4c043076234fc52b4999815602944cc4a578086166c19a83471462072c52b4de5947e378e0e58a289a6734cc11c822f0426027c04884471b1e33741be838107060be41818dc51bb728dc6e3c1cb14b937160b08055008602b41d3854d010629f4298835108c9363e52d81cb1469363603083e38702006c1f14a0780be07c400c8a0687c701841f1837c940f140402f81ed03e202840c48a069b1305ec0c081bb1469344609d808d012604f409f89bb1a2226821b2c05f04620d926bcc01b014134ce68983c30979344e2238d9b02dd0f8e1f180a0940f02dc1084a0380be08d40f8802507860e022a6c055015a0d2c2a644c59492017c118823506cb07c451a81890103071c510407f86ca020405580a5015a01fc4f4898f13ea345c2628dda8f272a7c20b89de8a43137426b832d0852290c4e58a4f14a2105c285893489d7269468b8a98876b269c68b8a9a841329e453a899d088e363a092ca4f132e292c2238d17149101fe04080ab01520ed4500807f1a5e280a03fc081015202944c880ad141a345c50583b5130e27fc2578a130936281403f82bd05fa21fc5038363072e219203fc081015202944c880ad141a345c50583b5130e27fc2578a13093602ac500807f06ca34ec04a84df09ae281415e89c5018204943c989fb0296061c104803709d635e414b4125808600ac0bf852103d102061b2809d0136049404089f119ba12f46ed49a994f20ba62828a7282a70af4099408181020d941da89871a76054c04e809b0086) (ReplayFast.packedGroup 6 0x166c29986010aca152c036807f06d6079c04f823908d6119c2088333069a0d2c41a422f845e363c093821f00aa057c02180830a6a17ec2cd85330c0215942a585310bfe16c415e81dd058a01b41b58a31112208f4330c4c11bb508be093821f00aa057c02180830a6217fc2d8806d00fe08bc11581e7152e0f242608467152211b469541e78096049c10f805502be010c04185350bf6166c29986010aca152c29885ff0b620af4036807f06d622441a584eb06660e0c1b383870822377c33081e708d607cc04683c900f2269a117c22f09862a5a117c127043e01540af8043010614d42fd859b0a6618042b2854b0a6217fc2d882bd00da01fc1b58a310de622442358467045e104454d833308ee29161a68a9c946301fc021834b09d60ccc1b3841103d211ac0c083c91479224603f80430de611ac233841106660d3425e8835953611dc54e46f387760f2454d44eb80860d2c199883507a9049e0af806d00aa049c0308cdd07820e0401284eb07c608c450181f1045235e41d98e0887c701841e08381060601fc1af82c5024235f452283b3074a0d1c5288a4b1a2e0f8c4cb814d045e27fc17a813f147e0b9c37944eb80fe0f04235841100c20e0418182f9004a3374162804309d608c450181f113a608a404185350bf6166c7048d7900860ccc19c8347092628c2275c07f0782119c236806107020c0c17c837d07060d7c0218d7d148a13ac1a385970b3617fc2fd85b10a6a0f540418a4b04260f8c6e1412780da22344488127075e366c39d41279122089c0af806d00aa01fc02180830a6214d42ff85fb0b62166c09389871492354c52383c5139611ac20f81051499354e4c3804305fe354c275c07f008611ac233841106660d341a584ea9aa70eec525834b1a670ccc2088dcd071d049e448822702be01b46838125024e01b46998a3980fe28cc1e289c908d6107c0828a389a6701fc699809f08d6340420f81cb14bf297c08289cc9a6701fc68083c508d6119c5038d2f883e1202093c22702be363c02a8043010614d42fd859b00fe0bfc0938a2b02f6027c235846708220ccc1a6834b144328e423b8a3682f7017c0f881891b29049e17f8043010614d42fd859b00fe124c6f68339082211ac1dd8dc6824b017c02a8043010601b403f8229040608140f681f103e600640bd81251326049c5434993878a11ac23380a1083e02e424041278a66180428b85310bfe14a402a8043143e267c0158126824b015402180830a66180428b85310bfe14a44c9802b038e28d44ca82ff0249264e29986010a2e14c42ff852900aa010c510899305fe00a4092c12500cd341e113805502be010c04185350bf6166c03f8a491452347452383c51a0e272a68ec07f00860bfc24983391bda10445258d13877611aa448c06d111a2242683c46b01820a24541c4111a91109e528805f046228f40e38426911b0f244468a57847212f2446c07f079211ac261892d111a295c20f852314d7293408289ca94af28b454383a309822a22516c3ab074a26662608a90925b08641118a2a911b01fc1e4846b0822057c02a8523145208244e54523846a12f2275ca4b08ee2932104c0c105123522036cd3300da148c44682d314f205e6104817913310b4e275805502be0af416944eb814a02b427542d3953e088466e8a8d0766018402180830a6217fc29482d314c237f454c8d17076e14744d242d399ba24b454f8a8d0766088402180830a6217fc29a85fb0b361564516804b0a6e17b42c685330c0215942d8807f0456285454c8a571bde06ec0df817b04fe07a425682d294af018417c8e04945b2a7c1108a8d008628ec0c08493036e0a244ee488d80da148c5278061046228ec446899983962982496ccdd151a0d1c1a58a8306f22a62446c06104522892291c06d1bd50d8e249888c840b08a410242099476000c69781ef94da0454508417980fe08b416f82ef039a29b2093cdff00ce0d8c092c127001501b6699807f1a2601b40f7812502f202a405280ad041208dc25d800282f301b46998d1303de049468d822100c2285c0b080550086020c29885350bfe17ec29485b10b3605e40018a551a3a198c53a8523041114760fb851c82f334cc50b805502c201b468981ef024a346c1108043010614d42fd859b0a6217fc2d8807f045628540bc892d00fe285466e8dfb145a198e03080430cc51cce1a5806100861cca0bcc07f0456285402a8161044204a40bc892d94ea34bc25d8555822a29aa0bcc22b0086020c29885ff0aaa337403f817900861cde04185310bfe16c429a85fb0b360184331c34b07b60f5c229838306660be41bf412582c2015415e8125045635dc0308125013e0e04012822b043e285c02180830cc614dc28585ed0b1a0b4c13f81bd809606f2092c04f043e01fc0928d8d1c151cce6f7833705f2114c683837e8cc7285c10f8043010614c42ff85290a02298c6f88061076a2a6c291c1f7076e14766cf8dfe824b285c02180830a6e17b42c6804b125a01fc50a8a170086020c29b85ed0b1a14d42fd859b0a6217fc2d8804b19ba2a3c54d81250e6d07be0368d131a6607bc28e8523015602940568209045a2662291cd331a2601b40f7851d1a36018404f838106060be41098cdd142e058402a8043010614d42fd859b0a4608b46bc8de9092635a2291cd331a36)))) (q (q (ReplayFast.packedGroup 6 0x20c0aa8a01039627f21b1c123005219821b0ca7508ee29da109c1cb146d048e014806d00fe0494233846d08d610440938dfd00d30d2c1d28043097a08ec10d833305f20bfc2d98a7280530cb4036807f024a119c23580550086135c26e8029073e01a42618d1b0a7604ac11083250106084c0918a908427126c109432582423562109c2ff0456012c208807f008614cc29a86010bf6169c2cd836f06660e0c1a381bb0026007c01283b50172120453f843d064904ae4c3846708d6135c26e8a4b024711dc2124069805208ac03f806d024a0e7c4c3846b0822049c02a83a5097a346c0348a7314920b8c1108a0b04fe05546c989d680d3010c092806d00fe11ac208846708da0d2c1d2852a80530494093806d00aa01fc02184c31a360ecc1bb82130a5a166c2fd8535010605540148a0b140a08b425d4029824a130c68d83b300aa01fc1bb8213008601b4296859b0bf614d40418123025605542cb85ff0a5204841af836306c2018c014806906ce0534377452d87660cb403f846b0822119c021852d05f20bfc2d98d55045e0cda2d9c0610701084e1098221044a274c16f8a29146e0bbc02f80b90aab348c050452d876601fc235841108ce010c1998339069a124c5104377824a130c68d83b300da01fc233846d08d6104402a8043069614b41bb8555092616cc11089db01051556021812500da01fc235841108ce11b42618d1b069615522d9c32d1aaa124c03083811452009429745558766086c19b437787660cb429885350bfe17ec2d8859b07aa0ccc19b838305f20ddc6aa452d869604942618d1b076601b403f846708da11ac20880430a570bfc199821b9a0a165a092c06d0a020eec1e484cf00fe027c093806d078a37dc03683c907761404267807f013e049c03683bb024a29d416f82ef0aaa2832092c06d07823724295806d0792346c092834b043514ae03683c11b920e8402a806d0792346c0928221008604ac04185350bf6166c29885ff0b620d2c17f8d328437126c42e412580da0f241dd8501024a133a096c21b044a28aa092cde1024e01b41e48d1b07820eec1d0809f0126015403f8043025a14b42958125040a28a41128d1d1aae1492092c12502aa2642295c50100c60e1c1cd852a8a5b292453981ed04960b7a295c86510ce12b4431412d824e01b41d0809f00aa01fc09581290a5604b4092820514860b7c17789ff022a2902092c06d0792346c1e083a1132e04944ca452b80da0f2468d83c10742292451a8125844a0492096c02905fe0e1c034852d0a5617ec300859b0b6613aa093c06d00fe137c26b82c5024e028c05480ab014a02b45008361057a264402d812d0e7a0ed41c88a0b13fa130c14e89c514261fae144876989361faa39ec3bb078a2a22096c12701520294056899100b602ac5008361057a028c03f812d076a0d8c68b8a0c876b012c11580a0825b01b41e0812c86c7130c5058a1313fa126c1b1436193fe08144c841ad93460814525412d824e02b405280ab00da0eec3798a9114ba268c102851b1495049e036807f0a02049c0ee82bd025a0d7c66e83c1035a0d841da839f14b21bb41c88a571332018c0fb8d0d0962083439e46ed8752197652b8d0c876b01b41e08cdd00fe119c51983b5098634021dac06107820df466e835f1a1a0ea41ef8a8886c306b4036812d0782049c15e821f07660e941b08a5700c20f0403f846706fa130c1ef8dda87270d341a38a8086c3018403683c107020c0c03f837d00aa04845428393076a0d1c509814d0dd906b6036807f025a0f04233846d08d61044030838106060be41be838319ba049c10f815f00aa010c04185310a6a17fc2fd85290b62166c0d68a7d005a0d8451c839f14b219741c881f700d519761a883d4873f01841c0830300360df4280822b142a0e7c0504361825a018403683c107020c0c66e807f08ce0df41c182f908d61044093821f00aa057c02180830a6217fc2d885350bf6166c0d681e9841227520d6c04309d60ccc1a68347150211dc53f412d80da01fc09683a108d607a40d68a87083e19744eb41ad80da049c096807f0742119c15e83af07460d841b488650ed2295c0d64769858a137c26b87690986277c51e8289053a1faa3b4c2c509be135c14e876905ea21324ccc2c514b2282417a883585ce21320f4c32d07560e944cc853a825b049c036807f025a07a428d8a87078a275c235841f0cbb041454941e9825a049c10f806d00fe079c23584110cb6295c51c81e90412275a32dc07f03ce11ac54789df083e041454e41e980da01fc0f3846708da11ac2088127043e01540af8043010614cc30085650a6217fc2d882bd147206040f483670412277c66a84c113b108260af80550411079e1e283c9151d04b609382bd00da01fc0f3851b025a119c117850710bd08be1a6834b152611dc548412d824e087c02a815f0086020c29986010aca079c28d812d009612ac15e806d0a02027c1dd8d8903c607cc267808d013e012c02a815f0086020c29b85ed0b1a0b3a096c1e709560cb4093821f00aa057c02180830a6a17ec2ac859b0a6618042b2854b057a01fc28d8a351bea35540c081b70cb619740f181cb059607cc52d884b099a339c5488a0b1bde3444003812c83cf01b411781e7152e08f61e48a5683cf049c10f805502be010c04185350bf6) (q (ReplayFast.packedGroup 6 0x86e54c8a4f017213120d6c04d005201fc28586b5035a028411487ec835b048405c80b5035a28340a6813f1ba506de0af80550086020c29986010b4e15942a580291536109c68680b9057a06041b5836d0cb204c40f1838300ca04ec0f9807b134d048e014807f0cc2048c24986ad10fa255415e850b0a0a293a093c0010052130c4e981b7024e0ee454c8a371536142c44082bd1496080c0e38a22836f057c02a8043010614dc2f685cb005206dc51d8a3d03d3142c22f8955065e23ca0dbc15f00aa010c04185350bf6156404f80930052048c249887d12aa0af4166850b149e34dc0db412380522a7c2138081857a1424440400183d20204517800100fe146423584670986104423681230696086c0514519805201541e283c9078229c468d8a7309260bfc6f6885d0b3213ae30085a6810302040f4c3a507520e8c2618d0c810300041e6807f010211ac23384c313a634bc0f444c580be08a405041e980fe11ac20884c300aa057c02180830a6a17ec2cd80a303d228ca1eac06106f9028e021834b024902060af80010052015402183c507920f044e980830a6214cc29a85ff0c0217ec2d885a70b3602045198a35147a0bfc1ea84ea810301540af8043010614cc30085a70aca152c1e483c5078200a40408a870aaa13141b6408180aa057c02180830a6618042a5802901020af4099887d0182124c4ef408180aa057c02180830a6a17ec2cd84271a0e124c1018ded010100061e6802900aa010c05183a7000229e45178a7102c2337453984c313a6346c04185330c02152c2d3851910b90e9e1d383a305d900060af8001014600a402a807f0086130c4e980830a6e17b42e5866110c601540af80430106014466e85330c02169c01480550dde264415e8881025a37544e3499199ba14cc30085a70052015421389990a1623ca377c5330c02152c29885ff0b62057c3774661951a2a3c28588810d660af452385058452017c0f6824d849a0282000c0a3005201540218093013e0e843308a7914e2058466e83c714e6274c68d80830a6214cc2ff86010a52169c42e8001132214145214991840a07b44ce81f3070e01aa42ecdd506da290c1c382051339146666e8a730052015428082f9000e0bf40978a6f038e04ec50e803f0a320e6c19346618742028c01480550086057c33089d3010614cc29b86010bda169c2e5812719ba264442e8865132a267c15e8dd51102271e2858a94933f0f3428089990a1611741e8836d122235f4102839a93332a54527836d040a0e1c4d249958146010c0148661074201540af89d30106219409385370bda172c4c8809905f22654208833c932b057c1d0820908be2772432c5330c0215942a5815f00aa3434213836b10c926460af83a110c728ec4a48a3c90bb337429b85ed0b9614cc30085a702be0e84014885d10ca218c4a4c50b10cf11c422e48638742027c049802900aa218a432c5330c02169c2a5815f07420234049802900aa3434213836d057a0e0c1c2838702622a144d3813b007201da431ca25152a3754527445f8a16117a42ec5330c02152c29885ff0b62057c1d086ef805201540038133025e071c15e8da302e60f6a093c029151a28cc547850b11020af4093466182be0e8404f809300aa0f0c1e38a871466088c04185310a6617fc30085290a9615942d3855506da00041b58a47040a07b44cf81f300d51556111808d012601541c18385070e29f44cf82050072291c6e88078898b057c02a836b024f291c0e38203143d028e014805500860e941a580a30986274c0938a79145e346c0b084930106255429885350bfe17ec2d8859b07b6116409241278146130c4e983a500aa010c0af812701050f566ea8387145208144ca43318a162552093c043074a0d2c26185350bf6166c09285330c02152c29885ff0b62057c096812700c2380c1be4127879a11f41a583a5024e37bc2498d3f147504b61e6847d00522a7c509842708e627aa093c02900aa001c17f8331025e282c0b98948824b0cb4199833705f20bfc2d98d55152d028e1a583a50052015402180a314f228bc0b084c31a36274c249808312aa14c429a85ff0bf616c42cd83db08b20cda051c3a5065a0f3402a804302be130c4e983cb0106028c02a815f0086020c29b85ed0b9614cc300854b013e024c01481210ef628941018417138e071c4e440a38a6a17ec2cd85330c02152c29885ff0b62057c049834b074a00a402a804306660cdc17c800706fe04cc0978383057a0f542138173092627f2036c0430a6614d430085fb0a96166c199815f0052015400382ff02660af4262402980fe01b40938029014602a405580a5015a28145008991045a0b7c02d8a0d05de0eec2aa4029825a00a4036807f024a119c235852b1a5e2a22295c4770d950d8e03f852a825b04941b18a570cc2000c0964661824a01b403f846b08ce00a41b18a571a360ea44c383cd08220154115812d05c609fc1928481083e291c4ea82211b250d8e1e6807f0a020d8c09684cf0a57137c26b84bb845a0b7c171837785de0a621b1c125025a0d8611d84bc82ab072c519412d805201b403f812508d6049c091ca71083e27440828a76805301b403f812508ce049c0148123025a295c0018361022e2812096c12300520494036805500860d8c68d83b30a5a04b42cd85fb0a6a) (ReplayFast.packedGroup 6 0xcca036c3c3079204b4046809f0132024c1a5800100520154021806d1b96020c29885330bfe18042d8854b1bbe0f6c1eb8383024a2a5453c8387057a2694098813b00ed049629a85fb0b360d2c0148043024a29cc17f8161066501b61e183c9025a261c1a58001005201540218a43149e28fc10c80830a6201b42ff85b107b6058622c88f2825b0f340008501099e00041e4812d02c237ca096c3c9000237cc000832503ba04b469a821d145504b6192807f013e04b416f82e507860d2c00080550086020c29a85fb0b360d941678a6914690b3e02a8043010614d42fd859b0a6618042d385310bfe16c41a5802905fe0dcc19984110ec2077c1ed846d059d0d960218a5b05fe1172192c09f025a024c00080551bca07c40c48365064a085c6ca4325813e0004192445d86660e7e20b89cc86cb027c049807f05be0b946f281ed03e6010c3b0809f064b28ac0e38514825b0f240008df300021534040c34b00020154021892d010614c42ff85b108e20f6a000c02900fe0004025822b01020e8409684bd1a360ebc19280b901421ad425886b0864b0e7c548412d87420e941d483a30cb90206192812d000208ac4c3804b0052048403f808108ba12f468d8d8506ca02e450a80a100b61ac40a6849b0c2e282c09f89a088bb0d941dc8d7e86cb283407e89d8866f1cf4095815302f20cdc11782e8866f29d41dc8a70845f0af4285888082f304ac54d83b9151d054e52583b9148d04ae1de83c7151102060968001045600a402a807f065a0204171827f02a6130c68d8365018208bc0bc846b025610441108d4882a70204000807f04560b8c13f812d130e00a402a804302a6346c1b2822f02f20eec1e08a4b1522088419b422f865a135c26e8451085208ba1b2c00100fe08ac09689870052015402189d91396285411089d7066f020c1c984eb0a6508be02a80c1082e24cc49a84b31a91054e196805509ae13741e483bd043611f42148a4b13b20b3c0608417126607846a44081825a000411589870052015403f80430102130c4d680830a6614d430085fb0b4e166c25d836502a60b4c233839f066e08bc17f839311210d96000822b025a0204261804b005201fc22e82bd1102196428580a101722a6a040c12d0002261c02a80430102086c4d6808306ca29d41dd8a7886cb14cc30085a7025a086c0008987005201541b282d307760f0437983931521086e1e483bd1531020609680010456261c014805500fe010c10d89ad010614cc30085a7010212ee5218a751a3628541c98a72810300a4040845d825a00044c387ec84370ef453a8081149504b6192812d1bce0002096c21b000208ac025802900fe11740968a570976346c53c8a7119ba264c0918a72897708ac4c3804b005201fc174846b0cb60e7c25a82bd10fe196424d8993150d12d6523841f14d50ba65468a4f153e337415e84b5152904b602a804304360004115845d0ace020c4c38029098604b45218d1b14e23374174445d843600044c3802900aa01fc021834b08ba130c4d680830a6618042d381531486346c1c9839f14e5054e29a85fb0b3614cc30085a70a9600044c3802900aa01fc02182d308d610441cf8333066e001c0a942d38052015454f8a4f05a60e4c54a445d843600041158987009600a402a8043098626b404185330c02169c0968a431a360e4c53980611af504b629b85ed0b9611440008987005204b4285888108ba0af423989fe843700046f3821a884f0f1c533439385fe37521b5c333000e0bfc07989d6859f220443c845910e1086e10d82cf02be049c1e28a70859f086c0008987098600a41678a4314e2346c66e83c513510b3e0008987098626b402a8043010614dc2f685cb043600a44328949059e0af443f8881095a21f2167ca4f078a291a10dc3250002261c26189ad005201540218083043614cc30085a7059e29e468d83c114e60bfc42e42cf8002261c26189ad00aa010c04185370bda163429986010aca152c10d808d0456012c0148365057a04cc00281e303e60b3a1b2c987149e0f0419bc5350bf6166c29885ff0b62261c6a98a4884370d2c261802900aa010c04185350bf6166c10d8d1b08a20cb426b84dd0852274420b8933066e12b449a421b879a0cb422883cb069600a410d82bd10a9086e1e680010456381a0dbca71148e0204546412782be058453c4125805201b415e84591101000603f84df09ae12ec000412380be283c35840018002048c2668a7482470004014807f09be135c09181250986049c0d68cdd053a1cec32d8d63051220bc258882c835b0e8403f84670052048429d8a891a2e0de423b814d14fa29ec54583530dfd049e1d0807f08ce00a4090832d076614ec54d8a1506f211dc114839319e62152092c3a10986285c54f83b3075e36fc330412382be000402a80430246049c26189d3010614d42fd859b024a14b451c81230002049c03f84c313a6119c2358411041214ac4ec412580fe11ac208846700862a6c32d8477148a0492093c0290126027c1dd83c10de61cf451b8a910926254c43e895509360b2468388c3049607b2091c001005201fc09384c3024628ec51b8a3d0a1602e444086b30d6a028415e8a528247000409384c313a600a4091832d19ba06dc0d682bd10fe34c444041ad99ba0cb4026807f043606b46be822906c9))) (q (ReplayFast.packedGroup 6 0x89c09189871a7636641e0802913ee020c28585310a6a14dc2ff85fb0bda16c42cd85cb0cc6219a091c00113f211544f28493025636641e089f702460cc2095c001024b080c0e389e2824700044fc89e509260cb411380ad079a0e840218029079627dc28586c9018b020c29885350bfe17ec2d8859b0e6501b602e8d270272005c063806d014102fe05480ad1419020607b89bc800f00041e4802907860e84049807f000e27cc54a8a350272275c05d82891b5d01b605a815080d303dc4d8404f800201fc4f88a471a5204e2003c00108aa0d9c003402982c6059c4ee400780b20d2c0218005810611942984003808601642928dec8003013c0008005000e00a468d800300da072c6b140298982000403480050742297452b8212800f00140008029000e020403680bf057a21fc44084b105ea284c061c2e7108902fe0028081142e01a46d28d1b14f233741d981ac810313040038005074201a401484df09ae29d452b82bd146e2764144829d0fc501ee6d68daa800f001403480010052137c26b8007142e01b468d83b3075e373c02f823105da06b417a896119ba0a7453982e71b5501b636b8a62800f00140038a4300da35f41af83ad111a293a036c3b1145a0f8c52740078742148a002c00100da0014062800500da01a403f823b05c6001c10a8125098209fc02a8a3714ae2764095821b018205746d7400780da01a42608a4b00be08c4109400580da01a4000802900aa010c0618081130e353404185330c02152c2b285a7025a05840bd800514ea346c5388cdd14e6048c24d8dd506e2001c0048383025e079409d81f303ee267405b807a800b0cdc6a680c300aa0af432c81330262382c00280bf018204ec0f181f303ee07d41c88d8102a905ee0b0812d00d2030c02a804300da000404089871a9a020c29986010b4e14c42ff8529005205ec53a8d1b072629cc0308d17076e14744ce417b82c204b40618055008601b40008081130e353404185350bf6166c29986010b4e15942a5802900fe0af443f88810cb204cc0988007000a02fc09d81e303e607dc0fa8e0b02f6055411784ad05a60ce4208846a82ab27044d38a27007605520bdc029057a19644408055011a0eec1db82d31bae142c03a89c10076289a0b0c12d00d2030c02a804300da000404089871a9a020c29b85ed0b9600a45218161066e291c0bd804b067d05ee5288029082212d422f82e882c305840408987148604b4061806d00023534014807f02f606de6d682f51b5505ee4c3805504fe14844e5846b01822a0a0b0c081130e01a45258a43025a030c02a804300da00046a680830a6e17b42e585330c02152c014812107761dea096c06901860154021806d000202044c38d4d010614cc30085650a9608e40b0817b025a29d20bdc0690052015415e8659026604c400280bf0276078c0f981f703ea13044de89a31446295c01d808d00e9058611c8987149604b61de84bc824f359451e408180da0784096806901860154021808113a6020c29b85ed0b9600a40928a3d146628e451b804d0772049c51d412d810201b409681ef000200a443f888110fa12b47044155816e01d2096c06d03c200a403480810186015402189d3010614dc2f685cb0a6a17ec2cd806d024a28f4514812d0a5a07a451d412d813e05ea092c1cb00d90206260806d00d2084a036c069000200a403f8a5d00da0494531808114b215d41dc812d147e126c02888f0825b08cc5034081800628ac53185010926254c43e81c70102077424d81df14b61d7c68b820c810328fc119851480db01a40008a5d00aa010c52a815f024a298c11380830a6e17b42e5806d14b20ee40268a5514c6057c014808114c2049e22f8411067d01b60008a5502be0154021812514c6089c04185350bf6166c034802900da261c0968a3e80db298c52e806d077614b2092c00100d2130452e4069800200a426f84d700d20e841d283a907460e9c68686ed06c215d40938cdd14e628d4092888c824f0e940aa4125853a275c15e82890fc501a61e680010a0201a426740c5839635a2040c07f08d6107c52f406980d201fc040823b05c6031452b8293084d031600080c5024e0d82062ca59078e0d82040c069005202044c38a5707920f1c0db40818102030e0af815d13a10206034808103c201a404084ab005201540218219010614cc300854b024a0af443f888102660314061887d090e139c24a8dbb0bbd04960348081024a049e1e38154810312ac000802900aa010c52a8a5902be33741e3852314b6295c51f89ab125a21fc4408083093a21f429984e70c0212542a585df0266180c06280c30bed01a61e680010a0201a4267406d94aa28ac5318a610a16124c4aa406980da0d840368a5700fe02040af812708d6119c208846d00d102061a58081025a05840f7c2bd03c3072c517416180522152096c055008600046e580830a6618042a581dd005226ac09980c113990206040806d024b148c6f140818002295451f8a03111a0204530406d879a000428084cf0792350c1e183c9025a261c04f834b065a0004014807f0086135c26e806d05be0b8c172827f052610a409281ef042a058449981e110e107be1a5800100aa010c04185350bf6166c29f836b02c207bc1678ddc82c30e7c5304125865a293c52489cb05fe266c20b85410b3e) (q (ReplayFast.packedGroup 6 0x361c15e800112ea25e44b8896d05ce0a243ed40818002260a03fc20912d901b6000897712f225c423082bd018500a66c1800112fa00044c184c313a6137c26b829d0052080c102814d00aa00044ba896d131625c44b98969008e0a241d7802f027e029c3738d4b06ce1b92014c4df09ae0a74261802880d70af43b44029800200a44bb406981720eec050404f936a01aa014c2bd005100ae36f82cb0dd500a6000897512da1fac4c54005899a1202001c00112e202c44c24001800600140148d91000601fc11b82e30526000408188868003000c03f823705c60a4c0008db9021e273a014c003000a01fc11b82e3052600043c040078b1e0ddc6854005814602041b180038002000c4e889ed00ba01fc01540038006001c002898700da00a40568cdd00c2000403f8501009e27c409c802300d20e02027c06100fe010c05281391b6e008c063838106fe0e841db83c10706013c041805713961a94527404f8a6217fc2d8804f06960f5a052c00100fe010c4f489c31a7627e405583b3010614d42fd859b014a16cc17c830313de0d1c1998411082e11ac4fb40a58a0201a61db84ce80530f0c52b4005800e3374030800100fe00144f88139018e05ea002c003000e00a466e806100fe137c26b84dd010204e414e8023070200141db83c113b228dc54d8a9908520a242858417104d00a6000807f078616cc01182dd0051001e00380a5130e049402e807f0272031c0628007014a261c092805d00fe04e4063800108aa261c03440a58006020402e807f0272031c09381cb0149049e4d989cc80d3048c034849b02a9048e09989de817f296c51f849b14c5001e0518006815b058c0ac89c4814b272407b89ae814701fc4364007800e295c0018081800200a64f4800103962792003c00300fe024c1e380290272031c0bd8003013e024c03f80290272008404c81bb000d01b66e58d4d147d001e049807f000600a409c80c7077a001c027c08113b1001e001892d077a02fc04f809300fe00a409c802103e2031c6b9805709be135c14e8007036d00a600083c900520ef405f83c70742010c4f489f313ea27dc4f8821900b20d2c04185310bfe16c46cb89e08007000403f800313da274402e802b8272031c07b89b68007130c03f85010056000c4c3822b00da059c09283cd00c20df41c08df90769000e015800100fe000c027806119ba0e044f880230271013e00184c30056000422a807f009e017409c806d018e08a40b081271492017403f8139018e000422a849b1ae5013e000807f13e2049402685048007130c4e9802b000201fc021800308d61044027835f00c20df41c08383004a008c17c830305ba27bc4fc89e51aa200b41a383b30672165c2cc859d0bfe18042e685950a2e157418e831b0a5e000422a8485008634ec4f381811aea002c0e3828b050e0fb46a7404f80fe130c436804e8007130c4e9802b000201fc021802900060d7c030838100460be418182dd13de27e44fb8d51068e0ecc28583350d92166c2fd85350106029405f8d17131d000e26b84c3065a274c015800108aa01fc26f84dd0a76000c051806d053a10a4114812300ae02b424d8d55152a275c285812a815b017403f8139017600a44ef8793147a0a246a480a91425028e000807f13ea27e44f289f7024a02e4285849300be08a436380a08007130c196853b000200a44e9802b08aa01fc02184df09ae02b4001805d027201b414e80c70452048c0988057010614d42fd859b0146058420b8d40800702b4196853b000227e44f289f30926000a092c0011bb100ae261800108aa01fc04f802b025a00a409289871b8606b40bc81530936078454383b9152106b604f80990986261c0b3809300fe04e401080bb025a0e8419681b904fe06b450a80bf15322764525841700ae35220d6c4cd0795059e000845500fe27d44fc8a151b310496000802b025a027c04984c300fe04940d681390042031c0f8816703c3337450a8a88835b27d41dc89f0825b027c049800108aa01fc1dd86f3078227d45488139093600840f88a4a824b135c261832d0056027c03f84dd024a285454d8a371532124c28589d9085204ae20b8942824b130c04f809300fe013c09c8021018e07c40b34123949e04b4095404f800211544fc89e5024a3662015c09f0132024c261807f0246013c01481ad130e370c0158139004206ea0d6c123009e00a426189d30359013e04f80990126000422a807f03ce264c1e0804f09362a1a0d6c09f012601fc01581390042031c0f8816719ba05ee4ea80f71371059e00084551ae60584093c49b018900ae05683a1013e024c0008455008627c44fc8cdd1b3227cc101820503da01644f1898f03e6020c01583871a8e01aa091c09f0132024c261807f024604e401081bb000b027c049807f027200840f880c70002115400283c1024e058c4ef89d70267126c4e541279b86000422a8133025a049c249816193be055607b89c0826702b41d08003018b275c07b89ba800b137c26b829d065a027c049807f027200840f88dc3018e008c1a580ad079a0e84021802907960dfc1c18131018a148402b80048263277407b89be818b370c0568043018a04b402b8736825b29442498a28818b370c05680430256015c062412b94a228a44e5850b051220ea091c0ad0742000422a804313f2) (ReplayFast.packedGroup 6 0x392027c04f0d920b3c357805500b2110c14d869e859f143c35d404f859e013c31342cf8d820bac122404f8d1e0ccc18d80cb0d82013c167869e809f101c17485c9009e0cc2167c315059e10e420042eb86661a3c26e82eb080e0c5434f4333861e1b04175c6c5090a0af424481bf0bcd0a6e175829a8663014c02b819904010cae01e832686470c8c00a832a864b02dc03c431d8372099218dc31b0d3e016402a82eb05361aba167c2cf0b750c6e20482eb05d10c362db85d3091213441fd430787e6102a182c3f308110bfe0aa856c85d3015402c83e705d10bb62e3854507f9036e06d840c849b091c12642eb859e1722174c44f0d5d0b9e06e827a85a706dc10042d19ac2154215ec05900ae0af2167c16700b2015c36086c5057b1214251429b87d6113a14ac3d51abe16ca149c273007606a2145c4a907390a1e0d281a704ba09da0a7c05b029d09162538502847b0c3418584e284730ee405d423187d6112a117c25b04e9089e01080e084471324281421f813e0f9210dc4a7041d01a6116816d00d108560b68214843312942814139827212da10ac23b19ad084e1e28028841309541604207804a06a2102c3b90051080e1dc83e483e3131c28141ef804a0c9a0ddc27f1a9100c60dd803083db02dc1cb807883d70c1c18284e283d30a5426d829a83cf1144352418d807606320f2c00108c1078e02b81e4825f015409740f3808a03ca0f0c05906d907062fe85c4837f17f42ea41bb8bfe36a20dcc5930afd06de2c98572835b164c2b141a38b26151a0bdc5cf0b7905e62e785ae82eb173c2d2416f8b9e154a0b3c5f30bd1058e2f985e082c317cc2d6415f8be6168a0acc5f30bad04ce302813282ab18142f141538c0a177209cc5910be104de2e685ee8017180400541358bf21352099c5f509a9002e28b800a826313cc67d412d80be338a03ec05b00f901e602d8078825701841bd412780c20dfa092c04b0381048e02581ba8243012c0df40ed80be07c2062c05f03d502fe02f81ec8177013419d407780b601da03ac05b00e902e602e81368167013419e40b1809a0cfa003c35f000d02be0008d6a815b012c21840ab80022622053c001130902960008980814700044bf4083800225b2036c00112d5019e2bd804f8be615ba018c5b107b100a60268340800f002426f84d7000e002401482db128a00a4018804f00121614416800112da25ec1428974809f360c004822d00520b8c0b6858502de111c50880ff14d900be2c885aa8053135c26f82990052002411682ef05be05b4000846100d900a60148009045a0bbc16f816d1ab201640188203040a34540f9800112de25c4230897312d20304017813f014e019c09785290bfe1522018c001006100a6004822d05de0b7c0b6809d138605bc027802900db36f4462404f801208b417782df02da270c0b789c5040a05344c6813f008f1bd42888714805312f409140098052002402382f100ba00044be897912f6013c11881c912e9011e000897d0012011c4c382f50052013e000897912da25c41738d8b000225dc4bc85011b3a031c4b4820d05ba07dc0b587490a122622023c4df09ae0a7400482f5000225d44bc896d12e235c407a896b04e60aea004c00112fa00a409084df09ae002414b8046801300a40908009008f03b402389870002260c018c9770986126c4c54009808e08ac4c3804b005200044c1897112da25dc02c8159008a087c261898b075e126c004804f1312142c01888d9097217bc2e6853902ea020a018c3af043e00044b6804512e2056402c8031010603d4053896b1b3a25a2027c05d02d601a2004c001130e25dc24d83af043e25b4022897102b20164115804b130a000c04185330c0215942d38031026a07cc0f2800902fe0dbc4b983870ad225a2018c5370bda163429986010a2e087c000896d008a25c40ac805904fe017417282b305a2142c4c4816b132604e40d189810176031c4b982ff12d605fc018800a808f36cc01484df09ae0a7409080ed00ba00044ba898312e225b4023822300b2056414484c313160ebc24d89771b42080c102822903e207cc4b989690042029c017804f05ba0d9c0b5882f0a162622014cd83000200a44be406b9296144445f40298002260c014806b05ea01b203fc187034d01b64c3800112f201b411e80aa80d736cc04084c30052261c000898b0a3625da014cd831b66020403f809b011e00a417a80a300d607b40568207014a27f450081c313f502960f984df09ae0a7403d892d02be015405282e7015e36c41b480b11392011412240b1808e0912052c4df09ae0a745158a630ab60bac059406b89be135c14e82f5125a029405889fd13fe284c4e2828900d502c603d815f00aa0b9c0578db106d2048c02280830a6e17b42c680b1093602e451440b182be28f452882891a1d029605f89ab143101fe00089830052028c0528d39016201fc061c00112e102e614480b38a0e1ffa03fc92d000225d468d815f00aa02bc02383af05ce0004059846b082201fa059c05f0002027c1dd81ed03e602ca058c02905ea028c000898b12e211844c482e70a16231a056c05f0a0216a40f640a580520bd405180a5015700044c5897712e2126c15e8834814b28fc28d8a62814700a4051805f046a07c40c48d39000235c44ba40a38052137c26b82f5053a))))) (q (q (q (ReplayFast.packedGroup 6 0x78e1ed8502821b0f8c086804d002e003427e81e303020f6407383f5094610c41d4845d06862cfc07c8ae088bb2cf407c8ade87530d4407b83a888630134218834b06a22f0a218c04d15960d0c56443d987c613f40868099012a10fc23483f508c20d2c1a18b4515ce2d6407c8405159d078e1f184fd021a01340f1843107b20d2c1a8845d021e040c5cb8405180d11760268bfb194603dc2028bb887b310c400083e303c610fc27e804d001a0064321867f01e211945fd850308ba12fc26481a907b1117624780dd08b9123e343861302e62f52218c3e309fa012c26a83e303c610fc2188643093e19fa218c3e303c610fc27e810d009a10c41e8848f093e191c2528653065e0294281449f81e20f8c21f8099012a11a457344318c9e141435141e387c613f400d800d09c6078c19484310c9e1a1c34d849f0d6d10c61f1810d09fa10c224fc315167a0a1456f443180360034194804d093e10c428482ab036a2cf459f83430d19142632183d1062a191c05182188a0b03c41558ada83c7043427183e309fa006c006832903c601341a583511946128c081804d180e0d2c23244e387c613f4086804b09c61414284810309462fb2284c04b003600341948c728a0b012c1a8864305562fac07e8c2689c7012c26acb1915ae03fc57744a38036003419444658556190a230c04d195e2d840818c1288ab034420043e387c6115423081e309a90f8e1f184610302003400c84d5038e06a425b43e388aa11845b3846509460f8c57e44a3857233dc0258b2315ca003400c81a91622070c59c82ef169a0a24316819b0ca11156230810d08aa01345b3834b199911d660880fd1885118623a84a305721182251c4e3022e0414251418189ea0ad40c044a389462f7a271c10d009a138c5708ad306920f8a271c10109462bfa23ac4e3021a01340068019035211d41a48355014a2c2c0e182231665138e271810c89d710545f044e3897211d623a8686897731340e88c6a896713cc25944b9809a012c1a48355163912760cd831c8937099c1c88488886319440da86be8843070c0e38b38863b0c74167410d893610c4210810d09aa12745728b6315fa03d45668273097612da24ec10d09aa127407e8109038e2e6413984b6893b13545ee80f7173e09cc0e384b6821b012c08681050222045c5c78bd104e6071c5e7410d80961274080810d15ae2b8c55c827315aa070c2668ad8893b012c5778afb15a603ec55e827315da070c2668af08843108424e8431001a00640d484b9094612dc0e38b630977070c2668b38896f2f9c58880fd1845128e251849d096d12e600680190352005c26a84c50972039c25984bb086618d40cd86b689ab012c5918bf101fa30aa262c04b098a2b5c0888b90898b012c08280fb158112e602584b8897b094c0cd8483059e13bc68c44bb801a00640d4804b0c661a9c0cd84b9960204145f044b7896612d625a86a3087619fa25ac433086a1a1a259c04d09630fcc21244a3894610e421b868689471a6c21d867c893f1a740da8648893b026404a84f308d11086218849f1832108424e80fd188d127e2188421093e127408b8bde893f10842188105093b01345b38ae7082a2d82210c431009a1084213449b8862013402584650842126c5b38b4515ce2c945b08285082a192c27a84fe893710c4232849b009607340ea8c85099a31ba24dc04d0842012c65a8caf180231e420a84ff09ea123e35481b50c95119604c809508c9118604c809508c2123c24d810508ca300224dc48f013202542328cb4891f118404c80950206046c60c8465868211a2230c099012a0d042348b67168a041c573445f95a6041c579443188aa10c2085c45d08be042c56280ff1571042e08580f515b5117e22e8ad3157a03e4579445d88ba045407e81091725117622e8b9b02062e3a22ec0f7021e2f5222ac099012a119a227c10f01ee2ff2223c0fd186d10c605584fd03e232cc60b810316c9109e355850f0d450fd6349850f0d0d0fb62bc826687c71a1c0bb866487b712a40d343d98d1a0f642498243168d0f660258b1918d2074462542438396071c62a41e38c8606d434641818096096c14c413982722ff45a080fd186504e609c8ae301fe2bea09cc11502062f6a09bc0490926016424d8181026e078c09c856a826f090c09b84b687af155c0a643cb82aa15da1e4c3f5064d0f1e18a84010b7616fc0ac81b9091e134c13443c3862a0ef62428488876b0c4c244430d862a0c321d9c14d029600d403c43af890a17440aa849e875b1214245831d863a176a1d4c10f17f10e9e067836e873f0664248439d88820d0209ac3fd02f604d21bfc4a506fd0e4e245839182b215ea106c05b00be092c106438784a633a21c0c43d060904de09b8dc086ff018402d83df07350df60cc836086f70244047806105c600221bbc48503be12821b9c43719e10dc621f8304851f13c4147436f87d210bc1fe436d87d610dc06883fd06d7099c0dc85be86d3016c02e814c841b129c106436582b212221b1c199059d0d86242848a868313cc27f433f84560cf60c381228677329c1a88cb086732eec1a88bb6866f0134210433586aa0d446054333807e009a18dc3c501610bae27a82b509fd01a617b806909010ba60da82a718e10b3e241848a8537054c2e840e98906353a072c0e90022) (q (ReplayFast.packedGroup 6 0x5ec2ec42bd81da00942d9429189fa2bca121c339158908760788cee842f0cec5a14201909e143c42341bf837e078e2888513124906fe456850f116506ee45e850f116d06260c487cf0a221e320d5c31519c1064628787d8831f0f7c23e41898a26143c3ca4179839a090a093c191052104261d1818e8003000466d40b980aa01644f98cdd13e2015c4f3898713ca280c24789f8813302e40118d27013a16cc0b480088033006404b80ed002e025416e8d3b0106360c060804d014a006c04c85b301020eac0f1804b1ace085c20980ab08d610440ae80091ab606ec17140c982d60322062c43f096501be03780c500a6016425381bf021206945be4109894e0802062c0c500de014c02b81bf094e06941008b78818b06fc25382d3070604240098015018a027c0954109837e129c169838302120094095809f017d04260df84a7025a01bc02980c5035608a41008aa916ee072c5bd406f837e12ec0938109016e11f405a808b02f2129c169838300b2014c02b82ff00de06246488c8f185a11cc31182bd0d710626045812d018a062410e42ff80b2015c03e8013006e03141008c508213129c169838300f200d401b820100b22c345d281091841049e0df82d30706049c04683d4824f0b4c1c184a7024e01e2100c19b032e18920bcc2d300b2014c02b8178824f0054093417985fe1b0c0ce82010ae205e41c683130d2112ee25384bb0a120694264805700b2314464481d11659142625d81bf094e04b428b808b018a004c0c484c9043b0164029821d05a60e0c02a805900fa14540a485088a2f06fc253812d0976145c26481a500a6016410ecb7d043a070c5c54517825a0b4c1c18079002600dc01a80c50452142228ac5151835142602c85090a2b145458681cb18b114560e181c7166914265d68c2902122c7a25dc1bf05a60e0c25ac3c107a9123e249804e85ff129c31442d385a6129434b42d3894a0bfa15ec2bd033a0b4c2f542ff894e014c02b8621033a1a6410082ff05791226068836e88eb110c27f437d880e136427f41bf894e186c31b863b057a179c0df837c845708ac090446f8ba6157a148c2910379119e0c381bc88cb08f411c446189c20a6222ec16d08cd044e0898ab88193032416e42fd8da61b6418c86d483c30c04102418f85fa0e140f0412d831e04b21d2c4bb03960e920c2cacd02062e620a1c10917b901b60368143010607c20a1c06d02860614218806d0106140a0c2c461068e0d2c604406d80da13f40c2444f87d60fea10ec05300b22e02036c06d01ee01b407d8655028608745ab834303e22d8a14ec4d909c20a7210ec4310a15061603686cf0286061456d834b03e2113a0c2c06d01ee061403686cf028611741a18464828701b423780cb02860872237c06d021208721d2c1c718ad0876036804d15c203d457c406d80da13f410e83378d9e07c210ec3a5066e013410e8b3f167a0d0c5a0446195be0d0c571441388a2026404a804d0036005c26e84d7010616cc16e8429082e079435043a5874a000428143a588260d441d284c7091d104e1d28337009a30e402680fd180d0e961a5834700020cdc0f88488866f061410ec4fd00d906163678460826f04dc59f8353194504de1a68345167901b60368451043a14240c283a5066e11e409b433788a20cdc23c84b4874b0134228833716ba2d7c570846f082611e43514185809a0e940c2847506aa072c64c4475809a11d2285c6550a051426036821d08a2026404a801b002e13040f885b305ba351400485059a5a34e2271c34b196112e61aa8caa843b1424111413788a20cdc57e8b6315ca11cc20b86a280db04dc10e806d097113560ce826b097f0e4424844b989720e961a68347069600042308cc6843b01b409b804d043a0e941aa8105181d0e96026800119920d442308cc4843b12e409bc06d009a04dc10e83a5097e2d7c5ae834f08c22d4225fc137043a12fc5b1834308c22d5a25fc137043a0d241a2846116a90e96036813703e2087604c8095009a137426b842508d5078e2848d388283057c1ae4137809a2d845b38349026e2d92036c10d00da11dc09bc0ab03e101b603681e309aa138c1a181370096006c00683e3163504de04c801b026e140c2d98509001233fc2824137874a142c56f8af702ae1454595821d097e05042648b5b16a604dc5984515812e006425380c48a17101425145098132012c00d85b3000f001c04045059a72140a271c1e309fa2d0226ac1e3009a04345b0806d009a2cfc0528099012a005c006846b087a039c2818273161601340258b1d0992127e0e18b3283c7127c0f144b9800207c224fc34706a200040f8848f809a303c07e8c4083c701b4086801b001a078c1f1c4050651078e02681e306960f8a0f1c1e30913302407e8c3a83c711dc60680fd187d0616026804b190212e463f406d80da01345658b9701fa2e72036c18503c601b40f841e3868e0d2c5e2806d0036003400c81e2830b2ae45628abd020213f45664183830a060c099446583e22d020f1c32708ca078c5d344658096071c5d743e3980e03f461c4143809a2f6407b8b9c8283026400d83e2827f066c6d3413d827a2af4550813f157504f609e8aa702822ba209ec143027a2a92230c5030863006c00684a5064d0f8e252812a87b7174c2e143d9890612221d4c24b05ed) (ReplayFast.packedGroup 6 0xeb229cc5390e0a03343d64539819e034436d41138a72044c31b8b9302222b6a31bc10501f62b12223c4470c6e2f7c0818afe8c6f045407f8ae68c6b136427082968c67092c17843898c520d445af411982320e2228dc2530a3506160d080df04f5044e0c281070236044a0c9c193024518be185840c866707ac199462d894a0eca314c62916ae0d2c663462986860d1c5b146278076038a2f8c5f1111e0b1c41d46259072234c163888a88bf117c3fc82cd1091117e16582c90fcd0e2e2f882cb05921fa21c4c38915fa30d40818bdc8713117c082811b17a907e63fb82cd108d07de0828111022e2e3a0fac1f703f207d45b841f796da07dc5f24385870a2f2c1c48b6a870b0e2c1c28b6888971c2406886dc85db0fac176844a8c470b2416587e48c43188438184390df9188621a842f0df50e6e1cd85110ae5164616585908c3f208443782c71165186e43b8827058e22f2309c7a50a221e0a302c6051142144c47a46058a22143c44c460380260094194421b81ba053a02fc05b00be086a300cc3101fa2fda0fec2c9059618fa033c59b00ce07f22ffc65f1b4d098613085ff155207d455645ff83ee07e4582426195562c0c0fd8b26841f00940118260816b083c05a80768bfb1f240cc8728840f00fc103832889a7066c0cb876484cb134c13245fb83321c8a298c16d08f50846277853080e301c410845f983360a8c12983ac83df004c0f7407d806a01f2146c25d04e901260da82570519010e021804500922b822fbc03d080d17d666f83e919d517ce1ef83988be3235c42582cd0ff508d611a80ec8bdf0ee405845ed8bda1ddc0cb87308bdb066c0cc871c823317b408c810101fe2d0a08cc5ed15b6046457245ed822e045407e8bfe8bcf179c08b80fd17e9179e2f68ad8825f04bc08b85e68bdb040459c412f9622040456a40c1818204ba161c2c315d603f45e643bf864e008c07042c3822e0404568428580220a12144c25705850a16011832685070a0c63a8289193d0a0e142828318f90c261df830900511466253820a87db03441f644018a3210022f0ccd1080d0ace159822e890b12140ac81670bc2122a2f5c1930379179e07e8be6884f109c2eb810d08b218f42f382af00d917a62eb810d09e619e422c866a8bcf19fc2f2c4590d2504ce12a81328bbb0a6c24c45d78bae01b434345d78bae06042ee45e38ba6179416785e18a9a06540ee820a8bbb0abc31a45d78556193a145c073051508ee66e8008845b08b411d45d5884a173e2d1842287ef0fdc16e45cd98e2071c59d4247841e084412380ec852b0f7c14a847883fb077c0fe44a180a20d621e5c1df0b360f2c25045af99fe34e2030c0610b5d172e2e58c8b171a07e462d45cb8b9607d40fd8b848b972dfc0fb8c528b9334e467f8008845302140488250817f08a405f42c183be0b022a0c0890a81171604d8d208a7314e40c2c185021e03e457245bd80a22d5a2d8c019029a054402e809d018e364401e80090b5f0c0c01340f581ea2e7c56680fd173116b60da89228287092c10840f581ea050c57240f581ea03dc57e4233846603b204ec02500420b7468f809d0b6600222d5cb43192a072c63b45a981861b3c07f80828b4f0f7c19245a5846e048a2d1c3c50175151e2a38bc08b230b243ee4559832e15620bcc591160e05e4625459f992e31840fa8c8c8b37065c6d3458584ba097c01341ed8096025c2c24039807207b22c8c59b0b21111e5a28447180116763fe84ad0ff5166e0e881c3163116661e8835c8b2f037413e459587de116c20c459385920b2c3f04547980a03dc5a64437886e151a2c8cc6902f22cba2c7c841059a1fc22c6c25504a61f922c2c09505be07a22bfc071029915d621c88f2873715d421c839a8aeb246c21a88e28ae715d421c85728aeb22a421a88928ae710bc44a439b885e23b21bac3df09010a561cd829506ea33622b7c4bf04c915b6036861e8ad70c04059456980a22c422b3c5110ead0f1e06883c68acb07c424045639156144448f451587d2145229bc06d0cc912d625a85368abb00fc193855b804a069a2acc051160d155e12982a50a35155626482f68a9301442a4839e8aa705d42ec450983361cb21b9c3730a1216ea2a8c3151209153624284a0836f06dc2ed454b8af2150a298c1b5092d113607884f107de114c226853108350db612982a506d915262ec817506b9151e21d843311b9151621c842f11cd150604e83e4876f0edc1ea452984a6065c294451b81a2146a29fc31119c105860b085ba8a7701b4317453997fe2d0c07b8bbc829f01740a7453799ba10a229ac2bb09fd14ce1f9843f080d14c60e085c6832306443e643ab88ae0eaa297c023002a038208fc051023d14b622d893688df0e4c13541d788de075a295c92106c61d62294c2a304c9145618c85150b760fea292c08d013e09421b5c36b080112ee25d85d88a4715ec0ac82ce8a4301b433e451d84a6099228dc36b091114662df81a3023d145e1ef84788a131214284451582b20ef2284c15909150e3628887d280cb01941c644bb82f61002259c19b059d123e18c8cde82570c241df812a847708ec26744138a26143c33d43ab88b224c206dc32101b50e8e06380e08677008401180ed013e16ca15ec09b013a0af219cc023002a039a17fc4ad12990b8e00a81a885a7))) (q (ReplayFast.packedGroup 6 0x6462798190881b0c5440742df81220b7a190c25d05f60c8408643fd97ee041459d436d87560db21fac38f19690e2e1c585f087df0bcc0b68428879309d413b8d6f0c4d034e069836a87731444476403b806e00ec0a843b181f233c21b4c36900110df627b85d486df009400a81a68023004403c41938c6a064a1b6c52d128d0da600385ae8667004c0d0827b006a154a17dc0df05f50c762fb840880530ee401442fb81ae009a173c2d701410a3e21e862484d311e422b845b11cd099e039814c801b0da4006847a84b309643f782590c9220fa12cc62f058e16444064251849e16e2126c129089905562e881550a9908560cb81990f3d06ce192848080970374025840f081200fc1e441838bce30ba034c3910b850036006806883030034199415b801a1782030c00d00c10436006858481cf003412640c5801a0852054c00d19cd028600680a0804f00340134097801a334204ac255063901b61298268809b037420682e68097037404a82e68083319c5b381c7190d00b65798b4508e62d0200dcb21161e070c59b4019812a09ea006c00d053e006c00c801784460bda006c06d018a00341ce83f4801b025c290806d0cfe0fa430480c5003601340258041085e00340c0864301e213c45f58bfb15b6042c065836f05e6128c2da8bd5058a2fe42c085c1030602a417d802d051e106c12c83b102b606cc28f400d802e0034073810a818b025c036801b056e0ae4062867f0a42190c28d853a818b13cc0268097018a110421283e7001a006c00b82b901ce0adc03685210c8614ec12980d104ce15f40bd83fd0d1a06d426240c580360ae415b806d0bae1484321853b06da1a0a04bc06d003603142218cf70c861a3404b80190d1612f429d82b90a0610c41be40c5818a19fc2eb85e50219025e062806d0cfe0fbc341409589c2102200dc09509fa006a043c63d0bce045c080812f03862b5a00dc01b0032091200dc095053e006c04b808704a215b412085e715e22f4c0828c2e84c3071c5f4406384c2172c0828062881b138420642e995a603ec55e42e181ba07b620684e104ed02560f6801b012e0254170842705d20b2c29b42e988c2012c174868c8a6f1a4c230c2a700d9109e321806d0562006a141c1c916090a0624184bb0919006e3278097012a013402585370cca109c1ce866b003613d417086770c820cbc1418c0305022fba00dc64f084e0e743358665009a006c00684ff088619a419486710cee014418a832f16a1109e29b864f009a012c2f4810d08a20aac320818108c210a4213465983a22c8a327c29f0a6d17f601f828682c7120c0b144d389a617f2300c7110e1a116c38d42df811e0b7a0b1c15902be058c2468359038e126207bc0f7167603e456340f781ee040c5da410f972a2fdc0878adc8b9f236c4818315122500ae01586010de1170e241819b091914b6296895a8b67115c22988ec8a13066428443c18cbe076a0b5c16b07820b7401185b28a47066c291813e876b120c1da413f855a04fa2a5c4f307e610fc29985c30ca60c7c2e7411f8a9610ec08f462f8b22217a314cac7020a2e52116c22d05bd00ae01586018c021be416686e08c4b0fcc203460185920b1c3744201840214442898888875b09541d645f385620abc3c745c389e6109222fc45f0c490f8e27383e28b6f12942f94519849614622a9c4a7048d1516180862e88f32394479845911dd118626c846087130e24314834d06920d145aa4389871211e41a9834f16b911e6661835516a10e261c48cc486af110c23c4237846e04820d4c55306ad064621f8652809313bc0244143894e092c0d48142828305040c844a988861022034c06905e503be254850281d703bc075851e894313f41d441418a8a1ea43d184a108fa11ec1e6842b0882110c02887bf0f6a0c4429f81410b751516250818e891f0c641b2848e8943128427984410a8a1ed41ba86528a8b1e8c3ea87d10f8a0fac18a848306ca10e41fd436586ca16ea250c7bf0942110c3da83e90f4610ac22887d50832170c2db81ab0fa112863d187d10f7e12841ba87a889431f54197848306260ed42ec8175086a12821c4c389199110de3008b3a87c7121c2568496851310dc2a288df086a245a11ec4050c9d07d601e83e280c7018c0fa8b6e841f083c11e4135826a1c843a9819b0eaa0abc06582578a4609aa09ac6610cb204d43a6839d0cb504d6397873904ae0a243a580cb07d213c413a84db09fe10ac3a98755090604d207ecc2717d603f458c4663846e0492330c2b5045d197619384fb03d50a2606e86d10196196c22182eb0e5e1d3c168873f05121ce2168c2b90cb90a260948171058e051416882888cb7196c3a8465d84ea136c27f465b8a1e1d5a32cc2b90acf159c39f465387e60c14203803d064e0c0421245798abe0762132c19d0ba615e4132848a835306940d484a714c9194607e8101156d15be12a856e8c9f00f419c832880c7018c0fa8be303f62fca325c2b105561fba014c23d00510086009802101c5112e22580cf019a1eca324c2c7059a228203bc03500ed191e11e80b288df066c237463f8b261fca31bc19b0c6e09aa31ec63d0c7e2bc40e38c248c7f07440e18aee8c7b307c57681cb183918b6253862c85ff254417f894e8c771f0439383630f850c86190840c8c6f0e4424643ad8336) (q (ReplayFast.packedGroup 6 0x9e467c822f000e0a641868195019613d427f842b05620a0444c430d856222b214cc29f01d609e467c822f000e065406584f509fe10ac0df82b10502162c1b9889685030f0c18a828111a90436158878681d703ac14f827904b60434012825b09ea07a20e2c2b1038909e613c80ea852f0ac43c44279878a0c32112c2af05621e520e2c2af0f2106c60cd872a82c706ac0b185ba80ff066c0cc87268043096c03f802104f203fe14c8d03052d01fe12d807e81d7071407f84f5053e0ecc27f80eb044a0ac42158899115a23240d88315059e10bc37b4225853e0ac40988899119222dc46684ed067e12b446540eb87660a7c075825b079206c612d84f500ff08bc67c80d900fe0a62075c0ff0a26181407f81c5053e04c427a84ff0856143c0288413089a235c45e85d10bb2120c276832f0b82054c0ba833f06b20d6c24c831707a60f3c2388225036203aa1d9c0ff061b0abc0c44283855e1e0a0e2c29f032a08bc07f81c4804300840f4c2970b4a0a620e2c4310a26134a081c219064503fe0038cf708560a7c0d282f7099213340e28131020603fa0e2c1a5071e140c06180a71a7a0ecc05541038a1206640e2819b0e560504390872307c60c342ef40ff81fe2bb40818bce832713d40c981e883ab34f428141d39742075455f41cf839e074c561411589160a0a07fc0ff022a2b52141c47905062c02245c1cf038a074c58b44738a5e1512179c44319ed0b5e16b82f28867174c16741a9862606a41da43f187e2154218cc5cf063210ca230c25b05be0a5a22ec3150626228a1fac26907e90ece23984d285c7009417140118766004416e444d91ae0d8c3a4415589a60552123c4590e1501de03b8246886f0c4c2b74433862623821e2c29f07510efe204831d077e101a126c43304990dbe241836e82db0a8c262400599ba00241e2845d02da11ac20f8004885304ec29c441d9ace140a20cc31108990fc618c831311c503ae1978419083a0fc40754077806a01da1ebc09f19f90c161d283d91615004600883d682c30fcc0b0830488070e041bec3f3087a0586297837c80cb058403243ff866a096405ac32f071501de05a8077011603b21fec5cd18b900de0a58151006e043a1ecc3a5093e2c720aac15506c1017e253805e86df13bc0da85dd06c50a362c185d307b106160de8467051904360c28275033e043219fc32f06dd056e18883150e01009e06b80df004e07ac0ad41f9867e188c0fc4105820a045c0808adc820b2bd40828bd6830710141db4125813e0492073c0e7096e07ec0c143ef987a31141a88afc876f14dc01e415b81be056a18fc3ef076e0c7a1f7ccb916920d3465d43b786a60d145a5410f876e054207bc0f7021d0ede03c808905b90dbe24184950536122a19fc889119a0b1c41b43358c3618fc1668593108502d605a820a8597187c2c782c905961f7a08dc5111135041e08d810707f90a5614a892a823730145a681031941041e083811b15b90c9e21b8327022a03fc56e432797ae040c57a431f969a0d1c65e42d18d9a2542159c3ff08ba10a214ac50f1245001e003829509ee0ae412d82b3063e153214ac2b907520a5426f82b904ea0dec26b84dd06de001c2a6858707fe0b4218fc33f05310c0e18a8b3c85a302a405d83ee852b088c2a6415782ae020a124ccdd0849072660a833515c9039e5b9865116e9001e0e480e704920ae4290829506460ca417b82f30432009418180070a3a198a14ac2b9043603742cb831f04ee157426f824484e3347c6b642498392039c15c84ff09ae136c10c827703db037419141c98392039c15c82e1088a0bdc17982490a3a04841db847d02da34920e4c2b901ce0b8400682890caa140c26482d105d6119c0e441a780a20762073c2b901cd062e25c84e281cf0bdc23083a904e2062c0d3851b007e157407381ec834f062c13881a7080e13742b241ed894a0a520d3c2710886062e26583a904e2062c27f84d909ae136c1b7821904ee037c193840683170ea41b780b30752154c138851b09f207b41c782690156062c0d341ed8a3613e419081ed0317004c0c58403050d07b628d81a7834e037c0f64553899a153228dc03f080a0a1a086c10d0a35138e65684e31685072614481c8881b1034409454d85720bda210c54d08422c440e58c5a8a9b31b432c8c4e84e30ae4138403d807a0ca2138c27109970bdc230c27509921182138c2b9021609cc13883a907910ede1ef84cb0a060edc00341c98b5615340e481cd1671153659181d518d914ee2ad83288a6f008c00a80e288f307540e981cd189109a613484790b6623d21d7c3af06c114b65578ab506862ac2290c03d007e09f228fc9590a1e258a190c0a701460d0c052431f880a0c7c19044b989722d041a48b3e89730d3425c440b84f61384205451d85720acc12d84f505aa0cf414c451b85f609da1f0c3e1194d1346028811c8977033c1e1c31509760f0a1ffc09f1ab90f865a1834719590a462af81da84230a4457e40e780ea0f8424040a189a20ffa038c487095a084202fc05f01ce01c405044f18e061c2419786fa86430c8413b44c58336147225ec1cb1925128e2cb80dd0bfa0b82230c4df0a05113602885988863066c0cc871e885f033c25d430b8616101a190c4e1064109462528250870f0a941c344278a02091a075c04501d5) (ReplayFast.packedGroup 6 0x6746d3857b0aee059c6b083770a0e0b020bcc3c11b4d055e0e1818102f2220c0ab877f03360adc00183a9034a286c10c41c5833609041328290838706043bf81c30fca215c44181ab10c1070e42b888310c20c4c0c0877f0006066c24885d902ea22141008cf7056e10ac1e3805101fe0d64098832f10e506ae189819b097e05b20c1c05115e5055e0ab81810efd055e0ab88848303001c0bcc8470a2222220abc7e50b1a0a8c24e414f833610ca09fc4fd0d9d04f60d582d30769004640a8735107a209c406882f10420d9c0084137890e0f2a09ac4bd167504be2848767032e1f4a093c00305621fc2067c00305621ffa063c0cf019a1dba01ac035018e05240704117836a03f2088cbab1762071c567410f855e0aac158876a82030a7c08c40ff837e040407f8759056e0ea2086c98700c5040640d81010f5e0a8c1298923093a2482080c81b0b5a06fc15c8185055603f207fc1f301fe1ebc080881b000621ac491859b072214aa080c92101fe1ebc0cc85290af60564167892281ff078c00388ac81f7066439240f5821a2e8c5d981d1158903ae316850281d3075c1b140e780061b3a071c2bd05b902860bd80a081bf320c64d81cb16c5007e00f8420818715ac2f781c88027004c1134061804a030c0de83691ace0054011802506be337403080af0642133426085af1a3636cc24982f50715030e0118025037a359c06180df100e202c4068809095a139c68d84c3095e08d469c82dd1b0e070c6c182bf01d20ebc224880481bf00940de8d67018606d447b88fd11f60b346d982db000e17e43d040c38fba06d442d409381261e6c00383b9112902fe15a800e81530b3402440678482019a049c8e90336024c429809511d5024e00182a31005019e0cb80668123144447c408f886a15a2043c7a51b4e217a042c4d302ee01a6218878f032e1d12031c11502f1017e3ad81970f610176486845b1211009e013836d127d016e64e8c7b039a2d22020c069027d00de16d8008805705441ef84050901009e1b682d0803f007c013802b03860f6420a8ad680572c2c20a8ad4804f0e940e881cb09d5007e05f841517ca098456c4019810e1082007c007001e0b6c004835f1b660ffc057400f89fa0064003800f029e09cc10d808f0122007c0de809300be08a421085650511003e00c808f000e024416c805b00ba003c27e80f5020a07dc09e860b0c1a0b1c308400f89fa0064047800f003b11ec6898480801f001c00c800f0432024c04283e50186191434086850cae1a241268614801f007400780e309fa02a200cc01904e6009c10c82451ade00da013c4fd003209b40138219050a07bc27d8180804f0064139840f003209cc1368007004e0a2402080eb0bde00aa020c25905b6151a013c01904e6001c073825905b6009a00cc4fd03e2001c02080190186018c07a40c384de037c07582190cb9018e16d8063086a0cd2020c04104320c8c00c84fd048a140c10c80c304be09bc0f880ff0711030e26380ea8083010407d8445018503ee27e80410032001c10c832301cf00ac03ec31b0bde11fa020c4fd00320edc13781f101d5009e0318546803309140208103004e13f400c40638c52044407d8adc804f0104013804d843207b2013c04104de060c1db821903de13ec013404189fa018c026804104f6049c0038503099201f2020c063009a04d42b282890082001c056822b046e09642cf4041800e10842e2852508d209a4020406380c6102c061c007015101f61cd842080c704d4003821900fa15941c78269018602b411580628187030c26684c90b8a08b412c81051981030e31e80c301cd03fe0598015021e052a045c08b043d00ae16d802a81d70e2427d864680570c7c015838b05960cd419780cf08722f22061c117020204bc2f381fb154502fe1ec8c56815303d42b981f70c4205c41744065826e0f82010c4730165000e0018021056219d4003802100060abc31c400380060a7c021c25b09ea03fc11740038006008414f83a90be500c622b8246802314fc1888064800703ac14f839d000600842f9400380060a7c01882f705ae093c008403181d60bcc072829f0215000e25280eb07be0e0c236829f05ee071416b82190152130c05f8d1b0186000c05381571b0e0e84021822100ae00c20e2c3090bde15ac1cc41b189ea11d2075c02101d60abc28787d2821b073c0e940eb855e1f22010c021053e03ac00384f508c103ae01084f5053e09e41ce84ff0856110c08681b106fe03aa0d8c02104f20a7c27a84ff0886043410681b0821b0abc31840eb85620abc14b81410a2a1e12010c29f09ea03ac27f8443073a008408681b1038a0a7c1d482b10505071618b842b053e0c541fd85b50b820ea41408225055e0a5c2ca81c483630a7c1ce84f509fe110c010842b062e06c41868315055e1e72186c3fb0b7605641cf863b0b861d7a0d8c1b1055e1c843d087a50f360d8c273845b0ba217642e0817b0762106a0f4c19b03321c820d8c31507f616ec2da81590b820e7c0d8848d09060abc39541b18a12066c0d885950e49043614f84f501d60e7427f8443004210ac086830d07520abc3cc87230f561ecc3db836307b61652010c25b004207a40cf822e862f0fac1f482af0f710436157810c861b0abc3d64299833617ea140c2af05621e2a075c0eb053e)))) (q (q (ReplayFast.packedGroup 6 0x3bc16d84df00f60184199832914dd01361fc804b11e60c5402688f30562014427e86cf009f040c59e404d85d625544178483036a0a9c24685db035a069a025c7c7009623cc18a80d10141012e00182a1105d00ee289894a802b066c04a40118022020400a861d0ce6013c19881b706c5004600a80d500a6015c1208011007607fa008c171002100ee008857102de0154029814680230204008860f0a22186200ac01101320912008c0810022104c33785110d790046008824500b2014c02b80b9002a265c06289a0802b02e404e8073002a08cc0768009013e0f5200ac0b900b2015c4e58a4903ce05ac527401180b2014c02b8011017236844cb8a491a2e05ac23e40118102140c252804d00de004422080bf04fa00ec143401180de012c044832300f2004424085a7002a08e203cc151009b01e4026806e80f3140c10c80790292022406c84c90119036606c805100a6131c29640d980b2014c02b812b17062acc09681cb1701023602c8053170e2e2c556834702562e22044c6670a221a5203cc14d043201bc06c832500f206cc23e8089011a110423540d58a2218aa040c00700b2015c03780b91b0e0204062c33b01c5026604c80b880df01bc28140c185aa0b9a051c29f014602be17b80a78b52088a051c003021d00be0f58154800b03540a5824501aa008c1f98005087a101400284d70afe00bc159800904ce12d2017c0a31b0604ec196841f19ba02bc04181e505160304101854f014e00bc084400586f6135c21282490012342421180831b060014062815d0a09038601183f3087e13cc0068425018e035e16d823a81ab0dc406e80d5004609c415d8130807b00f41f7834f03bd031e0778190807b00f457b402386e210fc1f9831d0a66031c011824501ae01cc2d840d789ee194a011c02301c1031e21f82ea807b0fbc1aa81de8047008c01e81f501ae0582061cda702ad02b6208860108b2078a047c051086a2b3203ac0ad0456082a036c4dd04890196068831108720daa02ec1dd0a05006600c80fb0f7500660cd8196801b1b2c006401183e20e22006c5030992003415c8245034a0bd40068cf705de08dc00c400d99ee0d040368011000e00340b18770801b001c008806d018e13fc26b8cf700ca05540068245034a017408b876d0bda023a02ec1bd00260172032c50f000e0044036834119ee1e943be80f1065e10d40618c1080bb119c11580f4802307dc27f84d906820174008840705110046008819b03ee098c06384ff09ae13640068407048a03940d282af17450176008819b03ee098c06384ff09ae13641a0805d001a101c12280e5034a2ea202ec05d055e0fd202ec2af00ca17bc10b4011802e07dc131806d018e13fc26b84d9068233dc100800d080e091407281a5024a03d418d8cdd016617bc089824f0a2e00540e68243022201d40ad8385054601740084201802e01b41a08cf70402209441c8831065e116421a82af195a0c6c65a4201840201b20fbc1f7002e0d042b58cf700da13fc26b8245024b098c0d28125104a1d741558558824b098c1978125034a17b421a8c6283ef13fc26b824519ee01b424181f704c617b4187848d018e176c0dc81fb855e09aa0fbc2a504a601b4241830f018e126a092c2a5086a32b2089c0b301620094092406d822633dc036883b0a1e20ca036c11303ee031c0fd819b00da15ec0ac836112ba07dc0fd819b018e01b42bd815906c2143c4b341fb8226147a036c2a300d9044e27f84d9022600340fb826309ae08641df411383ee098c00680e5022507de00387a103ee33dc10e877883ef0d0400387bc818f031c27f84db019609dc0fd844b042a13fc26d80cb04ee031c0fb87d6842b07ec06384ff09b6032c13b844b001a034414a42098a1e24e20fdc0cb03f5031e0638cf702c7058c08b420199ee06d415180fd02c708dc11582f0818f13fc26d80cb04ee13941a08cf7018e1dc43bc876d0eee0cbc0fd81630edd07ee27f84d90811031e06584ff09b2102427f84d7043233dc068881d1002207c1a08817101e06a407f800d018e1b8a0b1c42d062a058a0fbc00d03e5031e27f84db019609dc67b80c683e7143c0aa41ed8a2222ea0cbc1970eb907ae6da815683c7114c38a41178556045a074c1b501d1077e1f78afb06a630ea0adc15b05fa1c1c27886e306de1c220eec4a70349075e279826f03d6086419541d38a1e055a0b6c48302da066c1c940e98482066407441d1830a03f20e7c003056e1b3a0e6cac9178a0d545e340a1833609ac31b80a10af90726297832a838f13641f980bf09fd010e15a804280cf0ab403341c38006192a060c15d0181062621d8418823710e425d403f807e14ea086ccf5048a003c25140918a221fba00bc0170006201c04882a30f3d024600b8003100e001c153889a802f216447c80170f3e001c08d401784c60624403809111360adc08683a9034a286c00b418984c623e416680911136071c2bb8da7032a070c2c185890412077428c81888387070c47c41c784fe160447c8807038702a447b4189842a1d4a086c195056e065c3a9824b021a14620c0c2b7026105560aa8189030233dc0e18467015a14620e1c1550312060467b87cb0eea06d4253841c8303062425081558f961f240a087290f9e12b40aa815680e30d8c14d807082ab077c0aa416784aa) (q (ReplayFast.packedGroup 6 0xc4007870500aa1c4a01bc00f0146009c22180e50062015c27e8b9a8063003c02880310f7210d4010878b0db605c405182108063003c01b80310ee500de0138021001e1e2c36d8171014601443e084030f5a10a418a8439080100c6013844109e60084007827f0a69009e02c8021801e00840728061006e0adc001801700ae0144562402180c2016c01b82b7001a000c0c08031071e005c00780cd0042009c028819b158a06345834021802e2efc202802119522d141a38cae80630e3c00b803100a22d12030c05b001e01ec0aa405b806e005c0068443056e000c00780e500a214e45624057819a0344382403d862a005a01bc00f001a10ac00b803d0886110401b86db0ee61eb43dc8429074e03c405185bf0346134201bc00d007a110422180170856003c01b88230e16245412980a301a60c544984037806e003400b842b001e155c41580558336012a01bc00d007a110c00b842b001e1c1440c8429006d00f600b800d0856003c01e843f00f60554388882901fe094c05180d3062a251a01ec055007a008a02ac017001e1ee4411892f0e160e1c0b980cd0146047a01ec50f002e0034215800f02aa1c4441480cd006f028c1c380f10afa149c268400f800e008c040800f000e005c03786f50022046c462400f8002001c021801700b613f400784fb038e00dc030805500ae01c4183803d04de1194258407189fa01c420440618086003c14780710701016e0308043002e04c403b805b088601f40c583df099a07bc2ae81bd00c501de003801700aa015c0c14055800e0152030c0070086005c011806105be1934336861703fa0aa40288171020a0842030c4a7008601dc0cf808705f60184281408780ee06840cf8097081213f40854077810e09d426f80ef04ea097403b827c810f001c02184fd001e13ec01b80c681031444460407183ae02fa035c051002d019e1aa801780ce001c00b403789ba092401b406780ce005c00680a3027e140a00bc06b002e0222035c8fd002f005c0408001000e010c03380711142203407481b500d61d5a038c0170102000400380430a221fbc0da8087059e17442c080a900e1021e021800700ce066439f806b80d61072040c0170906023404880870f4a02040f94087802e066c00b8093000212cc2ed81b91b4e055c28780868127024400680170882110c04980a3096617642ed817b037212246d388508123024400b408d802e0234048c6130122228400b852310bd02460cd8511059e176c0dc80011b4e20fa046c01700ce02340d281e903a90236006801700ce092c1068091011a12ac25684cf04a21e9427e83dd02da18cc060880c8123005c033814102da202c0e78502811b005c000824b00ce12142bd808d0f4a066c043408d8496019c2f186070002139c2878d6d058a1434228818f02aa0eb40ab4071800e20fa033c4a7011a025403380710acd019e0338043011a02444064095811a23f4044c511113901c60008017011a03a444f80670086005c04688a10fde01c444e4067811a184c00b8089012a0234450875711fe019c42f4095811a02240008511113e1cfc0b3883e8103003422084430102024a046c00d09fa1552044c50104890206006842b000e1e5c247879880f3134c0618154806302b430080310e1d01d64a181ed1286250410480070f7a003421584431232024c06883c31279014e00085ff03b100460df8011094e22bc458889300a2014c22084f300ea010c3f881b500f233740408037004a0c0407781bd08ba2c6a03cccd3084901d600880530882224c02888af116200043c3819b00f201d404483450b86176c0dc8da710810226052824480eb337404082e3060201d2040c2390b4611fa03cc6550489014e4498051115e22c400088a90ae60cbc03c87870336014c2b580b319ba0b8c03ac5b700e9014e0298b3e80f322c4021800f0fe2061408b4011800222bc3a080110f0e22c41b185db0372166c420407588ba2c22008c741115e22c4459800106c617442c080430fe202a4420400b8022002a035c46700e9000615580a30002001c0e140018002028a02dc443038e101a000c08d00b60454040800700f20a7c1ce80890002088a02dc06b00f2023408084430102001c14f839d0112000401f81270856000c16d84e908b602641af85b7012a016c05a85f48133001c03c829f073a0224040845b07d213a411882ed0b8e070407c841a8003000c01b806100d6116c000409586221032046c003053e061201fc03f01de0c8a040c081014501e605180790103001c067407980f2143c040408980060ac43f9408180060ac43fb407b8a1e008a035c06b00f3001c051406f8a22008a035c00305620aac3fa40598046143c035405782e605c445f40558e22144c37a405389fa2d7a025c0a3078d00ee098843f001a0aea011c8f300a225444aa8023009620bc15581b5009a1f1c00388c703a200ec007891f09e613f41f986550bd62c8a026c1b5029e066c2bc404b92a2010c3e3819b00861f1c4a8804b0af605641b089568097000c6d38880804710ac2ba8051087610d448f894b126a00344a8839d053e231c147838100960ad401187c7038a1d8a025c4f3057612c406b81d6807701340ca82e50332012c3b1803b0cc223cc18a83f900a624441918055126a04f44aa405591e611042ba85bc80a7) (ReplayFast.packedGroup 6 0x340234085801a0212072c00d07fd038e00683d681c3003421840dd801a0cd206dc00d08bd0366006838a80d3003403440d7801a0b2a06ac00d0a49034e0068572819f00342ce40cd801a2342010c00d004100460068010818f003445340c5801a1e42061c00d0f1d03060068794817f003415d40b9801a1d1205bc00d11a502d60068848810701c401e80828167003416d40af805a028a056c0b10176152c19c409d80020272055c0bf005902a62bd856100d60152053c0710a150296289805992b602940aa815700b2257a052c00d005a010c00380bf03f201ac2a580ff09fa02860388b4c8097152c025402780de009c49d409d80d60842046c00d0a96023204cc09909fa317a03ec07f060901462888928801b003427e80ae809f000401e80a0809b02ec049403f829a02dc075402d808600b4003c00705b500b61938007008616a422f8001005a152c165803d00d6013a016c001007e07e404e806b0bde0c6c016403f80a2001c021804d073a0cd42d4800100de01ac5a184430596117c01e803f16790146003804305b6029c04b80f7009a33b40c3800100a203f2026c043000e0b6c1ce804d088601f4083809d8086001c1ff800100d62cfa026c043000e0e7402682cb07fe00040358b3f0ad62cf401e845e809b001c02182db030a013204ccc6518ce01dc58940819996333c03b8b6480831bdc38b80410e3101b609482c30289004e221801300da101a009c4430132027427f824509ba12a41df801301020a4c213409d8886136426b80ef077d026605f80978b52091204ac531003901261468048812701cc0494081872e1202039c073167a01e46514073810201cc59f4093994a2d0403d8caa8123259428888d0811f0de40f2408d8a220082044c3bb08c5021e1d280770841005e1ad801681070d7400b40818686005a03fc349002d01ee1a3801680f30d2c00b4077869a005a039c351002d01c621c801680df10d400b4065865e005a030c001026d016e000817880b300041d640498002012202ac00103b501460008134809b00041fe40478f22233c42583ad11a900ee3a388d5109a12cc1c8859a806f083c05d4031847a042a011c311002d008600081bb00421e2402187f300ea06d405f81d0804301d445c819b0002008400884430046032c207830f0b86176c0dc8da71085008e45c819b0002095c03a402180ea0056241800101a211ba007c3f1002d0016023801500de230401180050fea005c0078011062a10e401b88a506460f4445f884505b60b3465d803108821d0c01d8020806f00540378023000a1fd4252884505b60b346d985028043005c21c801500de00843c5400f802a01bc4608005001e00dc02680dd021a02fc26f8276809b01bc00a801700a2000400287f50f1601344614047802a01bc46080050fea015401b88b501e20164187803b008d0166002806f002a1fd400b8055006e22d407884350a921d0c041824480ab005c028801500de004418a843906ba16842e983bd1189011e051801700a20aec56d403b80de005400b800f000202fc17080510606004201bc01500de003c67a80e10a660dc43c58743061e032c05184d4802b00dc003802303e6001401b8015002e01ec41481ab128d00de00380a3000a00342208443002e00ec40c8037122900ee00a8017062200ec00380a301a2003421584550b7e06e46da81a3000a014408e804701e21f8a023c00d088221c201dc007014600140068441002e1dcc3dc803780a203c427e8ada802b00342158007000a00542208443007620443d38901120e094c06880a301e20fb42a1806b0239005600a803b006e240201dc0070146003409f8218806f243400387a7001a10ac01d4015802a003c0038219094a137401b80db00e6050a01bc007034a003421f850303aa008c1c7807f09a60eac055401580f6242a002c037000a073c15b8043002e086400a87c10f4e0c4c1da85d902ea05ec02387ad19c21ee41ce818902a9011e00b8043002a1f0401b8005039e08643d383b50bb606e415b800305e604c4122807903521ee200ac005002a21ec011804710d20bcc0e94047800a003421580430077015400b4015800a073c10c8003002e095400a890d0076019448e403b800a008c0e782b700060bcc0988ce5128e0e3c1d582ff196d005601b8003002900de00281cf0432010c0018017129a1f0c43e890f033610da002c06f00861e2c00b803b117e10ec030801700de00ec45f843b006e010c3c58003001e01642998005008e0dc202cc06f002e014446188b5065e13f402bcb5f009702cc2b5830a807701bc00b8051118600ec221804b116a10d41978b5f063617bc1ab404b807601bc021878b0006003c29980050702011e187874301961354460403b80de005c021878b002210e402d403780de005c02888c300861e2c0018037117e06c41ce8011116a03441978ac5067202cc59f403788da0162018c24505b636ca013c43b002d00860ce804a801f005c010804700de009c02b8021001e01c40188435116a0df401d4031801e00dc01880a300a22d0c007801300420a4c588819b118101c601380570062033401b80210702023c45a4057801e039401880cd006e00840288acd0872158a01bc031004e003c010842b088600dc02b817100c3004402dc0551181015e01384430856))) (q (q (ReplayFast.packedGroup 5 0x10c0d28005004211ec01384d300de01f46334001804a0014001800b004213d4021854b0062137427080c907ee00a423d809b02d2055c02c802700320a74164807d048a0cf4034800080630094021840708120c7401a83a30b6207c2005c00b0009009e010808d00b1002e005802100b202342a5838f004a012c0184021804a0084013865503e1009e236854b004d0086236854b0042009e2878026804300142a5846d071e012c018802102ee027200cc38f00fa2d3c6608077197d000e2a580ab0005002e2218480800f001c0058511019d005e02180190a960a6402f400b804a12b400b80330a9621d4035806f001500ee5808493161500ce02181410a22033400a8010802f12b40218141002e0244288803a802f12b40218141004a139c25584a70a22033403584830336014c019805b092615ec2bb823f02b2057c09984cf091a0f9c1e6830f009a101c0698016800f14440238025015609fc003854b002209fc0da8057018e01ac0388b5700ba2c8a02bc54b00ae0042031c06b00e200945a64047808e12b40a0405d8c0606f202bc06b014101362a5803d0021011e131827f0005000600080988077000401d40458002011a017c001005d00de0008db4806700046d3403186ae01f4033402d8086001a001c0bf0005009627e80028017019402b4003804a000c367800b00f20172005c0250006002c1ce86cf006e02c2005c06b023200c4208802500060134031841f00e601ec00586cf006d002e012800304fe00b405680bb05f22cf456d8b45158a00cc0228165017a03cc29e800b02fa05fc07e8987165101ee0128003160d01ce012802d05c6039c01b80ba80c7013401280030d9e01760f88092809b00c4012806b0a96000c0168207160e025c0428af2806f009404f80e3032500c6012803100060cda018c037013e02c40168119004a000c0188092806f16a409c80250006064c0718079016201ca012c5a9005a017408c802d006201ec03f80af004a018c266811909f216a40498037048a035201bc02d006d009609081bd013e022c01281ef009901fe25285a90a0501ee08c802d0146110c1ce807f08ee01e403d80dd00d6042c2238adb0672105c1028b3e80f702cc367839d023200b459d8c9d00f6327c10284f9041d01e603c810a80ff00b4051807f01660e742b5806b167e039459d407f823204e401680a300e61b3c1ce84f9041e084c23e4079823200b411e40678102019c5b0807f16cd019e0338079199901f6229845b00b1006e00d807d0841006e06f830500ee006a063c0d7007a036a020c011007a008c063400d801a0102048c00d012100ee006803a808f) (ReplayFast.packedGroup 4 0xc068804f000a258c288800680030004063402180020102007c001001d007e0008318803b00042e7401b8002035a00cc001064500460008010802f00044934015800224aa009c001104100360008928801700044374009801200941ba40098a220292003c045000b00040018009000e004405b80d109ce00040088005016a03341f58037090e04cc2bb4007800e00240008245004a19540388050800f00040048003000e1d9c49480b7025e034412080a903f5001e2888009000602e400380b500c20332004c00100120044288800300120004008852310dd002600a800380120e340014009800200243db87d7007a120c038836500021edc227800480131444001c0c3018a03040008483002200f400180e10922176c0d685d902ea17440a981a509ce001c24a8497065a06bc035808300aa0f3411f80250035000e00084a7002200940534001800a000c00580210086152c0128001004e101c204830f0196005c004801302ae0554017857d02de01b4006400986f2152c1338009003a0224047803e8013152c1228541012a002200bc025004e101c2a5800b03c210241bc800300860fe42668039034a172401484c100320e3c1dd846b0056026c0f78123003e021c03a801700762c52014c04303920e542814027801613740f840198006)) (q (ReplayFast.packedGroup 2 0x862002c0090009001e0128654800b001400380030086006c288800d0026002c0078048800f000c0218019000e00040358071002b00945ab4007800600b403140058006010c06c802d000a01ac00b8019003e2d22002c003008603640168019000a01ac5a4400580460072001c007000a000c28880148007) (ReplayFast.packedGroup 1 0xa000c0168011000236cc0388219003200840128cba8003000c021800100e201ac00a8019000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23996 : (runProg 6 (evenMask 217) (s23996,get4 s23996 0) p23996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h20 h64 h68 h75 h76 h80 h84 h93 h94 h100 h109 h110 h116 h117 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u120 (R u116 Z2697 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2703 116) 120) 124)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s23996 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5444 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6308 u80 80),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7254 u75 75),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3868⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1346,Z6616,Z1346,Z1346⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z7614,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,(R Z4480 u100 100)⟩,⟨⟨(R u12 Z553 12),(R Z5709 u109 109),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1689 65),(R Z6793 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z3197 126),(R Z5006 u114 114)⟩,⟨⟨(R u1 Z823 1),(R Z6004 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6965,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3572,(R (R Z5336 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5472 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),Z6380,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2237 u75 75),(R Z7405 u80 80),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z4211⟩,⟨⟨(R u71 Z333 71),(R (R Z5597 u100 100) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1395,(R Z6713 u68 68),Z1395,Z1395⟩,⟨(R (R Z2741 u54 54) u61 61),Z7737,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4590 u109 109)⟩,⟨⟨Z599,(R Z5768 u114 114),Z599,Z599⟩,⟨Z1756,(R Z6813 u68 68),Z1756,Z1756⟩,Z3325,(R Z5196 u100 100)⟩,⟨⟨Z907,Z6080,Z907,Z907⟩,⟨Z1977,Z7084,Z1977,Z1977⟩,Z3653,(R (R Z5358 u100 100) u115 115)⟩⟩,⟨⟨⟨Z88,(R Z5511 u93 93),Z88,Z88⟩,⟨(R u20 Z1193 20),Z6456,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u124 Z2274 124),(R Z7469 u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z4318⟩,⟨⟨(R u1 Z398 1),(R (R Z5626 u109 109) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6735 u68 68),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7791,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R (R Z4675 u114 114) u115 115)⟩,⟨⟨Z657,(R (R Z5807 u115 115) u117 117),Z657,Z657⟩,⟨(R Z1817 u115 115),(R Z6843 u68 68),(R Z1817 u115 115),(R Z1817 u115 115)⟩,Z3430,Z5237⟩,⟨⟨(R Z969 u115 115),Z6168,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u71 Z2018 71),Z7141,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3716,(R (R Z5391 u109 109) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5535 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1282 u93 93),Z6524,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2448 u109 109) u127 127),Z7535,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R Z487 u76 76),(R (R Z5667 u100 100) u115 115),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1604 u127 127),(R (R Z6757 u68 68) u75 75),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u121 Z2963 121),Z4953⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5853 u114 114) u115 115) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1873,(R Z6866 u68 68),Z1873,Z1873⟩,Z3512,(R (R Z5288 u109 109) u117 117)⟩,⟨⟨Z1038,(R Z6236 u80 80),Z1038,Z1038⟩,⟨Z2071,(R Z7202 u75 75),Z2071,Z2071⟩,Z3789,(R Z5422 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5449 u100 100) u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,(R Z6324 u80 80),Z1114,Z1114⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7267 u75 75),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R Z3927 u100 100)⟩,⟨⟨(R u71 Z320 71),(R (R Z5571 u93 93) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,Z6636,Z1358,Z1358⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7637,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z4488 u100 100)⟩,⟨⟨(R u12 Z557 12),(R Z5719 u114 114),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1698 65),(R Z6798 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u64 Z3221 64),(R Z5016 u115 115)⟩,⟨⟨(R u65 Z843 65),(R Z6020 u68 68),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,Z6985,Z1931,Z1931⟩,Z3591,Z5343⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5481 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),Z6404,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2241 u75 75),(R Z7417 u80 80),(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u7 Z339 7),Z5608,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u12 Z1400 12),(R Z6717 u68 68),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u126 Z2818 126),Z7745,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4602 u115 115)⟩,⟨⟨Z609,(R (R Z5778 u114 114) u127 127),Z609,Z609⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6819 u68 68),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z3372,Z5201⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R Z6104 u75 75),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R u7 Z1987 7),Z7091,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3666,(R Z5369 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5515 u93 93) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1217 120),Z6472,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2313,Z7490,Z2313,Z2313⟩,Z4330⟩,⟨⟨(R u65 Z431 65),(R Z5633 u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1557,(R Z6740 u68 68),Z1557,Z1557⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7823,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R (R Z4707 u115 115) u127 127)⟩,⟨⟨Z683,(R (R Z5818 u109 109) u115 115),Z683,Z683⟩,⟨Z1823,(R Z6848 u68 68),Z1823,Z1823⟩,Z3441,(R Z5246 u127 127)⟩,⟨⟨(R u20 Z975 20),(R Z6184 u75 75),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u71 Z2023 71),Z7154,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3738,(R Z5397 u114 114)⟩⟩,⟨⟨⟨Z269,(R (R Z5543 u93 93) u109 109),Z269,Z269⟩,⟨(R Z1312 u58 58),Z6548,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2452 u127 127),Z7578,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z4430⟩,⟨⟨(R Z492 u76 76),(R (R Z5674 u100 100) u114 114),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u64 Z1615 64),(R (R Z6764 u68 68) u80 80),(R u64 Z1615 64),(R u64 Z1615 64)⟩,(R u57 Z3030 57),(R Z4965 u127 127)⟩,⟨⟨(R u71 Z745 71),(R Z5956 u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1885,Z6895,Z1885,Z1885⟩,Z3524,(R (R Z5309 u117 117) u127 127)⟩,⟨⟨Z1049,Z6252,Z1049,Z1049⟩,⟨(R u57 Z2086 57),(R Z7216 u75 75),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3806,(R (R Z5426 u93 93) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5456 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1128 u94 94),(R Z6340 u80 80),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2189,(R Z7274 u75 75),Z2189,Z2189⟩,Z4072⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1369,Z6656,Z1369,Z1369⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7675,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R Z4499 u100 100) u117 117)⟩,⟨⟨(R u12 Z561 12),(R (R Z5731 u109 109) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1723,(R Z6802 u68 68),Z1723,Z1723⟩,(R u64 (R u62 Z3268 62) 64),(R Z5029 u109 109)⟩,⟨⟨(R u65 Z851 65),(R Z6044 u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,(R Z7040 u75 75),Z1954,Z1954⟩,Z3613,(R Z5347 u115 115)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5488 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1167 71),Z6420,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2247,(R Z7444 u80 80),Z2247,Z2247⟩,Z4276⟩,⟨⟨(R u7 Z343 7),(R Z5612 u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u20 (R u12 Z1411 12) 20),(R Z6724 u68 68),(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨Z2839,Z7759,Z2839,Z2839⟩,(R (R Z4636 u109 109) u117 117)⟩,⟨⟨Z623,(R (R Z5790 u109 109) u114 114),Z623,Z623⟩,⟨Z1779,(R Z6831 u68 68),Z1779,Z1779⟩,Z3382,(R Z5216 u114 114)⟩,⟨⟨(R u20 Z921 20),Z6124,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u7 Z1995 7),Z7104,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3689,(R Z5376 u114 114)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z5522 u93 93) u100 100),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R Z1229 u84 84),Z6492,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2401,Z7506,Z2401,Z2401⟩,(R Z4346 u114 114)⟩,⟨⟨(R u12 Z456 12),(R (R Z5639 u114 114) u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1578,(R (R Z6748 u68 68) u75 75),Z1578,Z1578⟩,(R u57 Z2945 57),(R Z4925 u100 100)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z5827 u109 109) u114 114) u127 127),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1831,(R Z6856 u68 68),Z1831,Z1831⟩,Z3451,(R Z5251 u100 100)⟩,⟨⟨(R u20 Z982 20),(R Z6200 u75 75),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2041,(R (R Z7189 u75 75) u80 80),Z2041,Z2041⟩,Z3775,(R (R Z5404 u114 114) u117 117)⟩⟩,⟨⟨⟨Z287,(R (R Z5551 u93 93) u109 109),Z287,Z287⟩,⟨Z1322,Z6576,Z1322,Z1322⟩,⟨(R u64 Z2462 64),Z7588,(R u64 Z2462 64),(R u64 Z2462 64)⟩,(R Z4446 u114 114)⟩,⟨⟨(R u12 Z503 12),(R (R (R Z5683 u100 100) u109 109) u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z6782 u68 68) u80 80),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u57 Z3034 57),(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R u12 Z770 12),(R (R Z5972 u68 68) u80 80),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1895,(R Z6906 u75 75),Z1895,Z1895⟩,Z3533,Z5318⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z6268,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2097 57),(R Z7223 u75 75),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3825,Z5433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5465 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1137 7),Z6360,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2210,(R Z7287 u75 75),Z2210,Z2210⟩,(R Z4119 u127 127)⟩,⟨⟨(R u71 Z329 71),(R Z5591 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1391 u75 75),Z6680,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R Z2637 u52 52),Z7713,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4539 u117 117)⟩,⟨⟨(R u12 Z565 12),(R Z5756 u115 115),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1729,(R Z6808 u68 68),Z1729,Z1729⟩,Z3320,(R Z5037 u115 115)⟩,⟨⟨(R u20 Z877 20),Z6060,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1971 u110 110),(R Z7049 u75 75),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3644,(R Z5353 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5498 u114 114) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1174 71),Z6436,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2257 12),(R Z7461 u80 80),(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R Z4292 u114 114)⟩,⟨⟨(R u71 Z370 71),(R Z5619 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u124 Z1433 124),(R (R Z6731 u68 68) u75 75),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R Z2849 u56 56),Z7769,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z4651 u114 114)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5797 u115 115),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1791,(R Z6835 u68 68),Z1791,Z1791⟩,Z3388,(R (R Z5223 u93 93) u100 100)⟩,⟨⟨(R Z964 u84 84),Z6144,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2010 71),Z7130,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3710,(R Z5382 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5526 u93 93) u100 100) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1251 57),Z6508,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2407,Z7516,Z2407,Z2407⟩,(R (R Z4392 u93 93) u109 109)⟩,⟨⟨Z483,(R (R Z5649 u117 117) u127 127),Z483,Z483⟩,⟨(R Z1600 u93 93),(R (R Z6753 u68 68) u75 75),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u121 Z2956 121),(R Z4931 u114 114)⟩,⟨⟨(R u7 Z713 7),(R (R Z5838 u114 114) u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1842 u52 52),(R Z6860 u68 68),(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z3501,Z5270⟩,⟨⟨(R (R u20 Z994 20) u52 52),(R Z6216 u75 75),(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨(R Z2054 u56 56),(R (R Z7195 u75 75) u80 80),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3782,(R (R Z5414 u117 117) u127 127)⟩⟩,⟨⟨⟨Z296,(R (R Z5559 u93 93) u109 109),Z296,Z296⟩,⟨(R Z1338 u122 122),Z6592,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7594,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,(R Z4466 u127 127)⟩,⟨⟨(R u12 Z549 12),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1659,(R (R Z6786 u68 68) u80 80),Z1659,Z1659⟩,(R u124 (R u116 Z3105 116) 124),(R Z4990 u127 127)⟩,⟨⟨Z782,(R Z5988 u68 68),Z782,Z782⟩,⟨(R Z1919 u109 109),Z6947,(R Z1919 u109 109),(R Z1919 u109 109)⟩,Z3564,(R Z5322 u115 115)⟩,⟨⟨Z1082,Z6292,Z1082,Z1082⟩,⟨Z2136,(R Z7249 u75 75),Z2136,Z2136⟩,Z3840,(R Z5437 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5445 u100 100),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1103,(R Z6312 u80 80),Z1103,Z1103⟩,⟨Z2166,(R Z7258 u75 75),Z2166,Z2166⟩,Z3875⟩,⟨⟨(R u7 Z317 7),(R (R Z5566 u93 93) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1347,Z6620,Z1347,Z1347⟩,⟨(R u57 Z2509 57),Z7623,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4482 u100 100) u109 109)⟩,⟨⟨(R u12 Z554 12),(R Z5712 u115 115),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u65 Z1692 65),(R Z6794 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),Z5012⟩,⟨⟨(R u1 Z825 1),(R Z6008 u68 68),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1924,Z6976,Z1924,Z1924⟩,Z3574,(R Z5340 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5473 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),Z6384,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2238 u75 75),(R Z7407 u80 80),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z4227⟩,⟨⟨Z334,Z5598,Z334,Z334⟩,⟨(R u20 Z1396 20),(R (R Z6714 u68 68) u75 75),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7741,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4594⟩,⟨⟨Z603,(R Z5769 u115 115),Z603,Z603⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6814 u68 68),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z3326,Z5198⟩,⟨⟨(R Z911 u84 84),Z6084,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u7 Z1981 7),Z7085,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3656,(R (R Z5359 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5512 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z1194 20),Z6460,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u124 Z2280 124),(R Z7470 u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R Z4322 u100 100)⟩,⟨⟨(R u1 Z404 1),(R (R Z5627 u109 109) u115 115),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6737 u68 68),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7798,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4679 u114 114) u117 117)⟩,⟨⟨Z663,(R (R Z5810 u115 115) u127 127),Z663,Z663⟩,⟨Z1819,(R Z6844 u68 68),Z1819,Z1819⟩,Z3433,(R Z5239 u109 109)⟩,⟨⟨(R u20 Z971 20),(R Z6172 u75 75),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2019 71),Z7145,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3718,(R (R Z5392 u109 109) u115 115)⟩⟩,⟨⟨⟨Z247,(R (R Z5537 u93 93) u115 115),Z247,Z247⟩,⟨Z1288,Z6532,Z1288,Z1288⟩,⟨(R Z2449 u109 109),Z7548,(R Z2449 u109 109),(R Z2449 u109 109)⟩,(R (R Z4418 u93 93) u127 127)⟩,⟨⟨(R Z488 u76 76),(R (R Z5671 u100 100) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z6759 u68 68) u75 75),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R (R u121 Z2964 121) u122 122),Z4956⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5856 u114 114) u115 115) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1876,(R Z6874 u68 68),Z1876,Z1876⟩,Z3515,(R (R Z5291 u109 109) u127 127)⟩,⟨⟨Z1044,Z6240,Z1044,Z1044⟩,⟨(R u120 Z2072 120),(R Z7203 u75 75),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3801,(R (R Z5423 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5450 u100 100) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1124 u94 94),(R Z6328 u80 80),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2186 u122 122),(R Z7268 u75 75),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z4064⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5576 u93 93) u114 114) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1359,Z6640,Z1359,Z1359⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7639,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R u12 Z558 12),(R Z5725 u109 109),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u65 Z1700 65),(R Z6799 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3231,(R Z5021 u109 109)⟩,⟨⟨(R u65 Z845 65),(R Z6028 u68 68),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,Z6986,Z1937,Z1937⟩,Z3593,(R Z5344 u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5482 u109 109) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1161 71),Z6408,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,(R Z7419 u80 80),Z2242,Z2242⟩,(R Z4251 u127 127)⟩,⟨⟨(R u7 Z340 7),(R Z5609 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z6719 u68 68),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2825,Z7749,Z2825,Z2825⟩,(R Z4618 u127 127)⟩,⟨⟨Z615,(R (R Z5782 u115 115) u127 127),Z615,Z615⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6821 u68 68),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z3373,(R Z5203 u115 115)⟩,⟨⟨(R Z915 u114 114),Z6108,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u7 Z1990 7),Z7092,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3670,Z5373⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5516 u93 93) u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u120 Z1223 120),Z6476,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7491,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z4334⟩,⟨⟨Z440,(R Z5634 u117 117),Z440,Z440⟩,⟨Z1560,(R Z6741 u68 68),Z1560,Z1560⟩,⟨(R u120 Z2920 120),Z7824,(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R (R Z4718 u117 117) u127 127)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5822 u109 109) u127 127),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1825,(R Z6849 u68 68),Z1825,Z1825⟩,Z3443,(R Z5248 u100 100)⟩,⟨⟨(R u20 Z976 20),(R Z6188 u75 75),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2024,Z7158,Z2024,Z2024⟩,Z3754,(R Z5398 u115 115)⟩⟩,⟨⟨⟨Z270,(R Z5544 u93 93),Z270,Z270⟩,⟨(R (R Z1314 u30 30) u58 58),Z6552,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2453 u109 109) u127 127),Z7581,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z4434⟩,⟨⟨(R u12 Z497 12),(R (R Z5675 u100 100) u115 115),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u64 Z1616 64),(R Z6775 u68 68),(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R u57 Z3031 57),(R Z4966 u93 93)⟩,⟨⟨(R u71 Z746 71),(R Z5960 u68 68),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1888,Z6896,Z1888,Z1888⟩,Z3525,Z5314⟩,⟨⟨(R Z1072 u117 117),Z6256,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2089 57),(R Z7217 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3809,(R (R Z5427 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5458 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R Z6348 u80 80),Z1129,Z1129⟩,⟨Z2196,(R Z7275 u75 75),Z2196,Z2196⟩,(R Z4074 u100 100)⟩,⟨⟨(R u71 Z326 71),(R Z5588 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1372,Z6660,Z1372,Z1372⟩,⟨Z2632,Z7688,Z2632,Z2632⟩,(R (R Z4510 u100 100) u127 127)⟩,⟨⟨(R u12 Z562 12),(R (R Z5738 u114 114) u115 115),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1724,(R Z6803 u68 68),Z1724,Z1724⟩,(R u64 (R u62 Z3280 62) 64),(R (R Z5030 u109 109) u114 114)⟩,⟨⟨(R u65 Z853 65),Z6048,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1957,(R Z7043 u75 75),Z1957,Z1957⟩,Z3620,(R Z5348 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5489 u115 115),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1169 71),Z6424,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u12 Z2249 12),(R Z7448 u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z4278⟩,⟨⟨(R u7 Z344 7),(R Z5616 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1421,(R Z6725 u68 68),Z1421,Z1421⟩,⟨Z2840,Z7760,Z2840,Z2840⟩,(R (R Z4646 u109 109) u127 127)⟩,⟨⟨Z625,(R (R Z5792 u109 109) u117 117),Z625,Z625⟩,⟨Z1787,(R Z6832 u68 68),Z1787,Z1787⟩,Z3384,(R Z5218 u117 117)⟩,⟨⟨(R u20 Z922 20),Z6128,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1996 7),Z7118,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3690,(R Z5377 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5523 u93 93) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1239 57),Z6496,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2402,Z7508,Z2402,Z2402⟩,(R Z4350 u115 115)⟩,⟨⟨Z459,(R (R Z5642 u114 114) u127 127),Z459,Z459⟩,⟨Z1579,(R (R (R Z6749 u68 68) u75 75) u80 80),Z1579,Z1579⟩,(R u57 Z2946 57),Z4926⟩,⟨⟨Z705,(R (R (R Z5828 u109 109) u115 115) u117 117),Z705,Z705⟩,⟨Z1833,(R Z6857 u68 68),Z1833,Z1833⟩,Z3456,(R (R Z5252 u100 100) u114 114)⟩,⟨⟨(R u20 Z984 20),(R Z6204 u75 75),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2048,(R (R Z7191 u75 75) u80 80),Z2048,Z2048⟩,Z3776,(R (R Z5407 u114 114) u127 127)⟩⟩,⟨⟨⟨Z293,(R Z5552 u93 93),Z293,Z293⟩,⟨Z1328,Z6580,Z1328,Z1328⟩,⟨Z2463,Z7589,Z2463,Z2463⟩,(R Z4447 u114 114)⟩,⟨⟨Z519,(R (R (R Z5686 u100 100) u109 109) u127 127),Z519,Z519⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z6783 u68 68) u80 80),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R u124 (R u121 Z3047 121) 124),(R Z4979 u100 100)⟩,⟨⟨(R u12 Z771 12),(R Z5976 u68 68),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1897,(R Z6913 u75 75),Z1897,Z1897⟩,Z3534,(R Z5319 u109 109)⟩,⟨⟨Z1076,Z6272,Z1076,Z1076⟩,⟨(R u121 Z2112 121),(R Z7227 u75 75),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3830,Z5434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5466,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1139 7),Z6364,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,Z7326,Z2212,Z2212⟩,Z4191⟩,⟨⟨(R u71 Z330 71),(R (R Z5592 u100 100) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1392 u75 75),Z6688,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2735,Z7723,Z2735,Z2735⟩,Z4562⟩,⟨⟨(R u12 Z566 12),(R Z5760 u127 127),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1734,(R Z6810 u68 68),Z1734,Z1734⟩,Z3321,(R Z5041 u127 127)⟩,⟨⟨(R u20 Z879 20),Z6064,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1974 u110 110),(R Z7072 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3645,(R Z5354 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5502 u115 115) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1175 71),Z6440,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2260 12),(R Z7463 u80 80),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R Z4299 u117 117)⟩,⟨⟨Z387,(R Z5620 u115 115),Z387,Z387⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z6732 u68 68),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2850 u56 56),Z7772,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4655 u115 115)⟩,⟨⟨Z652,(R Z5801 u127 127),Z652,Z652⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z6839 u68 68),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,Z3390,(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z6148,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u71 Z2012 71),Z7132,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3712,(R Z5384 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5527 u93 93) u100 100) u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1265 121),Z6512,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2413,Z7518,Z2413,Z2413⟩,(R (R Z4402 u93 93) u115 115)⟩,⟨⟨Z484,(R (R Z5658 u100 100) u115 115),Z484,Z484⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z6754 u68 68) u75 75),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u121 Z2957 121),(R Z4944 u109 109)⟩,⟨⟨(R u7 Z714 7),(R (R Z5842 u114 114) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1843 u52 52),(R Z6862 u68 68),(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z3503,(R Z5271 u114 114)⟩,⟨⟨(R (R u20 Z996 20) u52 52),(R Z6220 u75 75),(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨(R Z2055 u56 56),(R (R Z7197 u75 75) u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3783,(R Z5418 u93 93)⟩⟩,⟨⟨⟨Z297,(R (R (R Z5560 u93 93) u109 109) u114 114),Z297,Z297⟩,⟨(R (R Z1339 u94 94) u122 122),Z6600,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z7597,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,(R Z4467 u127 127)⟩,⟨⟨(R u12 Z550 12),(R (R (R Z5698 u100 100) u115 115) u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u1 Z1663 1),(R (R Z6788 u68 68) u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u124 (R u116 Z3106 116) 124),(R Z4992 u100 100)⟩,⟨⟨Z811,(R Z5992 u68 68),Z811,Z811⟩,⟨(R Z1920 u117 117),Z6948,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3568,(R Z5323 u117 117)⟩,⟨⟨Z1088,(R Z6296 u80 80),Z1088,Z1088⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7250 u75 75),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3854,(R Z5438 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5446 u100 100) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,(R Z6316 u80 80),Z1105,Z1105⟩,⟨Z2177,(R Z7261 u75 75),Z2177,Z2177⟩,Z3881⟩,⟨⟨(R u71 Z318 71),(R (R Z5567 u93 93) u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1349,Z6628,Z1349,Z1349⟩,⟨(R u57 Z2512 57),Z7624,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4484 u100 100) u109 109)⟩,⟨⟨(R u12 Z555 12),(R Z5716 u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1694 65),(R Z6795 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u64 Z3219 64),(R Z5013 u109 109)⟩,⟨⟨(R u1 Z827 1),(R Z6012 u68 68),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1925,Z6978,Z1925,Z1925⟩,Z3575,Z5341⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5475 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),Z6392,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2239 u75 75),(R Z7412 u80 80),(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R Z4231 u114 114)⟩,⟨⟨(R u7 Z335 7),(R Z5600 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u12 Z1397 12),(R Z6715 u68 68),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7743,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z4595⟩,⟨⟨Z605,(R Z5773 u127 127),Z605,Z605⟩,⟨(R Z1760 u100 100),(R Z6815 u68 68),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z3328,Z5199⟩,⟨⟨(R (R Z912 u84 84) u114 114),Z6092,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨(R u7 Z1984 7),Z7089,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3658,(R (R Z5362 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5513 u93 93) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1206 u56 56),Z6464,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z7479 u80 80),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R Z4324 u100 100)⟩,⟨⟨(R u1 Z405 1),(R (R Z5628 u109 109) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1553,(R Z6738 u68 68),Z1553,Z1553⟩,⟨(R u120 Z2914 120),Z7799,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R (R Z4695 u115 115) u117 117)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5813 u117 117) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1820,(R Z6845 u68 68),Z1820,Z1820⟩,Z3437,(R Z5241 u114 114)⟩,⟨⟨(R u20 Z972 20),(R (R Z6176 u75 75) u80 80),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u71 Z2021 71),Z7147,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3719,(R (R Z5393 u109 109) u117 117)⟩⟩,⟨⟨⟨Z267,(R (R Z5538 u93 93) u117 117),Z267,Z267⟩,⟨(R (R Z1310 u30 30) u58 58),Z6536,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2450 u109 109) u127 127),Z7549,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,(R Z4422 u100 100)⟩,⟨⟨(R Z489 u76 76),(R (R Z5672 u100 100) u109 109),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1606,(R (R Z6760 u68 68) u75 75),Z1606,Z1606⟩,Z3018,(R Z4958 u109 109)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1877,(R Z6875 u68 68),Z1877,Z1877⟩,Z3519,(R Z5292 u114 114)⟩,⟨⟨Z1046,Z6244,Z1046,Z1046⟩,⟨(R Z2078 u100 100),(R Z7204 u75 75),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3803,(R Z5424 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5453 u100 100) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1126 u94 94),(R Z6332 u80 80),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7269 u75 75),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R Z4068 u93 93)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5577 u93 93) u115 115) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1363,Z6644,Z1363,Z1363⟩,⟨(R (R Z2584 u52 52) u58 58),Z7656,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R (R Z4494 u100 100) u115 115)⟩,⟨⟨(R u12 Z559 12),(R (R Z5726 u109 109) u114 114),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1701 65),(R Z6800 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z3237 u61 61),Z5022⟩,⟨⟨(R u65 Z847 65),(R Z6036 u75 75),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6988,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3610,Z5345⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5484 u109 109) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1163 71),Z6412,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2244,(R Z7428 u80 80),Z2244,Z2244⟩,Z4254⟩,⟨⟨(R u7 Z341 7),Z5610,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u20 Z1405 20),(R Z6720 u68 68),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2836,Z7750,Z2836,Z2836⟩,(R (R Z4630 u109 109) u115 115)⟩,⟨⟨Z620,(R (R Z5785 u117 117) u127 127),Z620,Z620⟩,⟨Z1765,(R Z6823 u68 68),Z1765,Z1765⟩,Z3375,(R Z5207 u127 127)⟩,⟨⟨(R (R Z916 u84 84) u114 114),(R Z6112 u80 80),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R u7 Z1992 7),Z7101,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3675,(R Z5374 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5517 u93 93) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u120 Z1224 120),Z6480,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7494,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R Z4340 u109 109)⟩,⟨⟨(R u12 Z452 12),(R Z5637 u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1566,(R Z6744 u68 68),Z1566,Z1566⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7827,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z5823 u109 109) u114 114) u115 115),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1827,(R Z6852 u68 68),Z1827,Z1827⟩,Z3446,(R Z5249 u100 100)⟩,⟨⟨(R u20 Z978 20),(R Z6192 u75 75),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2030,(R Z7184 u75 75),Z2030,Z2030⟩,Z3756,(R Z5399 u117 117)⟩⟩,⟨⟨⟨Z271,(R (R Z5547 u93 93) u117 117),Z271,Z271⟩,⟨Z1316,Z6560,Z1316,Z1316⟩,⟨Z2454,Z7584,Z2454,Z2454⟩,(R Z4440 u109 109)⟩,⟨⟨(R u12 Z499 12),(R (R Z5679 u100 100) u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1623,(R (R Z6779 u68 68) u80 80),Z1623,Z1623⟩,(R u57 Z3032 57),(R (R Z4967 u93 93) u100 100)⟩,⟨⟨(R u71 Z751 71),(R (R Z5964 u68 68) u75 75),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,(R Z6903 u75 75),Z1893,Z1893⟩,Z3527,(R Z5315 u100 100)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z6260,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2093 57),(R Z7219 u75 75),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3823,(R (R Z5430 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5463 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1132 7),Z6352,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,(R Z7283 u75 75),Z2198,Z2198⟩,(R Z4076 u100 100)⟩,⟨⟨(R u71 Z327 71),(R Z5589 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1388 u75 75),Z6664,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R Z2634 u52 52),Z7693,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R (R Z4511 u100 100) u127 127)⟩,⟨⟨(R u12 Z563 12),(R Z5753 u109 109),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1726,(R Z6805 u68 68),Z1726,Z1726⟩,Z3318,(R (R Z5035 u109 109) u127 127)⟩,⟨⟨Z864,Z6052,Z864,Z864⟩,⟨Z1962,(R Z7044 u75 75),Z1962,Z1962⟩,Z3632,(R Z5351 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5490 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1171 71),Z6428,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2251 12),(R Z7449 u80 80),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z4286⟩,⟨⟨(R u71 Z363 71),(R Z5617 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u124 Z1424 124),(R Z6726 u68 68),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2842,Z7763,Z2842,Z2842⟩,(R (R Z4648 u109 109) u127 127)⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5795 u109 109) u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1788,(R Z6833 u68 68),Z1788,Z1788⟩,Z3385,(R Z5221 u127 127)⟩,⟨⟨(R u20 Z926 20),Z6132,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1997 7),Z7128,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3707,(R Z5378 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5524 u93 93) u100 100) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1242 57),Z6500,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2403,Z7512,Z2403,Z2403⟩,(R Z4354 u117 117)⟩,⟨⟨Z473,(R (R Z5643 u115 115) u117 117),Z473,Z473⟩,⟨Z1584,(R (R Z6750 u68 68) u75 75),Z1584,Z1584⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4927⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5831 u109 109) u115 115) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1836,(R Z6858 u68 68),Z1836,Z1836⟩,Z3469,(R (R Z5253 u100 100) u115 115)⟩,⟨⟨(R u20 Z987 20),(R Z6208 u75 75),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2052,(R (R Z7192 u75 75) u80 80),Z2052,Z2052⟩,Z3778,(R (R Z5408 u115 115) u117 117)⟩⟩,⟨⟨⟨Z294,(R (R Z5555 u93 93) u117 117),Z294,Z294⟩,⟨(R (R Z1336 u94 94) u122 122),Z6584,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u64 Z2471 64),Z7590,(R u64 Z2471 64),(R u64 Z2471 64)⟩,(R Z4448 u114 114)⟩,⟨⟨(R u12 Z547 12),(R (R Z5692 u100 100) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z6784 u68 68) u80 80),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R u124 (R u121 Z3048 121) 124),(R Z4983 u109 109)⟩,⟨⟨(R u12 Z775 12),(R Z5980 u68 68),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1898,(R Z6942 u80 80),Z1898,Z1898⟩,Z3550,Z5320⟩,⟨⟨Z1077,Z6276,Z1077,Z1077⟩,⟨(R u121 Z2117 121),(R Z7244 u75 75),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3833,(R Z5435 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5467 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1141 7),Z6368,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2214,(R Z7398 u80 80),Z2214,Z2214⟩,Z4203⟩,⟨⟨(R u71 Z331 71),(R (R Z5593 u100 100) u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1393 u75 75),Z6700,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2738,Z7733,Z2738,Z2738⟩,(R Z4570 u115 115)⟩,⟨⟨(R u12 Z570 12),(R (R Z5762 u109 109) u114 114),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1735,(R Z6811 u68 68),Z1735,Z1735⟩,Z3322,Z5193⟩,⟨⟨Z882,Z6068,Z882,Z882⟩,⟨(R Z1975 u110 110),(R Z7075 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3649,(R (R Z5355 u100 100) u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5505 u117 117) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1177,Z6448,Z1177,Z1177⟩,⟨Z2269,(R Z7464 u80 80),Z2269,Z2269⟩,(R Z4310 u127 127)⟩,⟨⟨(R u1 Z389 1),(R Z5624 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,(R (R Z6733 u68 68) u80 80),Z1461,Z1461⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),Z7778,(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩,(R Z4671 u127 127)⟩,⟨⟨Z653,(R (R Z5802 u114 114) u115 115),Z653,Z653⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z6840 u68 68),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,Z3424,(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z6152,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u71 Z2013 71),Z7133,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3713,(R Z5385 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1270 121),Z6516,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2425,Z7522,Z2425,Z2425⟩,(R (R Z4404 u93 93) u115 115)⟩,⟨⟨Z485,(R Z5663 u100 100),Z485,Z485⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z6755 u68 68) u75 75),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u121 Z2959 121),(R Z4947 u115 115)⟩,⟨⟨(R u7 Z716 7),(R (R Z5843 u115 115) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1844 u52 52),(R Z6864 u68 68),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z3505,(R Z5279 u114 114)⟩,⟨⟨Z1023,(R Z6224 u75 75),Z1023,Z1023⟩,⟨(R u120 Z2059 120),(R (R Z7198 u75 75) u80 80),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3784,(R (R Z5419 u93 93) u100 100)⟩⟩,⟨⟨⟨Z298,(R (R (R Z5561 u93 93) u109 109) u115 115),Z298,Z298⟩,⟨(R (R Z1340 u94 94) u122 122),Z6604,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z7598,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,(R Z4474 u100 100)⟩,⟨⟨(R u12 Z551 12),(R (R (R Z5701 u100 100) u115 115) u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u1 Z1666 1),(R (R Z6789 u68 68) u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u124 (R u116 Z3117 116) 124),(R Z4993 u100 100)⟩,⟨⟨(R u1 Z814 1),(R Z5996 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6953,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,Z3569,(R Z5326 u127 127)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z6300 u80 80),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7252 u75 75),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3861,(R Z5439 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5448 u100 100) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,(R Z6320 u80 80),Z1108,Z1108⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7265 u75 75),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3882⟩,⟨⟨(R u71 Z319 71),(R (R Z5568 u93 93) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1352,Z6632,Z1352,Z1352⟩,⟨(R u57 Z2518 57),Z7627,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4486 u100 100)⟩,⟨⟨(R u12 Z556 12),(R Z5717 u109 109),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u65 Z1695 65),(R Z6796 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u64 Z3220 64),(R Z5015 u114 114)⟩,⟨⟨(R u65 Z840 65),(R Z6016 u68 68),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,Z6984,Z1928,Z1928⟩,Z3589,Z5342⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5480 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1149 7),Z6400,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2240 u75 75),(R Z7413 u80 80),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R Z4235 u115 115)⟩,⟨⟨(R u7 Z336 7),(R Z5602 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u20 Z1399 20),(R (R Z6716 u68 68) u80 80),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7744,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4598 u114 114)⟩,⟨⟨Z606,(R (R Z5774 u114 114) u115 115),Z606,Z606⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6818 u68 68),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z3337,(R Z5200 u109 109)⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z6100,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u7 Z1986 7),Z7090,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3663,(R Z5365 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5514 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1212 120),Z6468,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2310,(R Z7483 u80 80),Z2310,Z2310⟩,Z4326⟩,⟨⟨(R u65 Z418 65),(R (R Z5631 u109 109) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1554,(R Z6739 u68 68),Z1554,Z1554⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7808,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R (R Z4706 u115 115) u127 127)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5817 u109 109) u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1822,(R Z6847 u68 68),Z1822,Z1822⟩,Z3439,(R Z5243 u117 117)⟩,⟨⟨(R u20 Z973 20),(R Z6180 u75 75),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2022 71),Z7148,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3737,(R (R Z5396 u109 109) u127 127)⟩⟩,⟨⟨⟨Z268,(R (R Z5541 u93 93) u127 127),Z268,Z268⟩,⟨(R (R Z1311 u30 30) u58 58),Z6544,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7561,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,(R Z4423 u100 100)⟩,⟨⟨(R Z490 u76 76),(R Z5673 u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1614,(R (R Z6761 u68 68) u75 75),Z1614,Z1614⟩,(R u57 Z3029 57),(R Z4962 u117 117)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5865 u115 115) u117 117) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1879,(R Z6878 u68 68),Z1879,Z1879⟩,Z3521,(R (R Z5302 u114 114) u127 127)⟩,⟨⟨Z1047,Z6248,Z1047,Z1047⟩,⟨Z2083,(R Z7211 u75 75),Z2083,Z2083⟩,Z3805,(R (R Z5425 u93 93) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5454,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1127 u94 94),(R Z6336 u80 80),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7273 u75 75),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z4071⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5580 u93 93) u115 115) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1364,Z6652,Z1364,Z1364⟩,⟨(R (R Z2585 u54 54) u58 58),Z7673,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R Z4495 u100 100) u115 115)⟩,⟨⟨(R u12 Z560 12),(R (R Z5727 u109 109) u115 115),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1712,(R Z6801 u68 68),Z1712,Z1712⟩,(R u64 (R u62 Z3267 62) 64),(R Z5028 u127 127)⟩,⟨⟨(R u65 Z849 65),Z6040,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1951,(R (R Z7038 u75 75) u80 80),Z1951,Z1951⟩,Z3611,(R Z5346 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5487 u109 109) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1165 71),Z6416,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u12 Z2246 12),(R Z7440 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R Z4266 u100 100)⟩,⟨⟨(R u7 Z342 7),(R Z5611 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z6723 u68 68),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2837,Z7751,Z2837,Z2837⟩,(R (R Z4631 u109 109) u115 115)⟩,⟨⟨Z621,(R Z5789 u109 109),Z621,Z621⟩,⟨Z1773,(R Z6829 u68 68),Z1773,Z1773⟩,Z3378,(R Z5210 u100 100)⟩,⟨⟨Z917,Z6120,Z917,Z917⟩,⟨(R u7 Z1993 7),Z7102,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3677,Z5375⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z5520 u93 93) u127 127),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u120 Z1228 120),Z6484,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7497,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z4342⟩,⟨⟨(R u12 Z453 12),(R (R Z5638 u114 114) u115 115),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1574,(R Z6745 u68 68),Z1574,Z1574⟩,⟨(R (R u120 Z2928 120) u128 128),Z7843,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,Z4924⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5824 u109 109) u114 114) u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1829,(R Z6853 u68 68),Z1829,Z1829⟩,Z3449,(R (R Z5250 u100 100) u109 109)⟩,⟨⟨(R u20 Z981 20),(R Z6196 u75 75),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z2035,(R (R Z7188 u75 75) u80 80),Z2035,Z2035⟩,Z3763,(R Z5402 u127 127)⟩⟩,⟨⟨⟨Z284,(R (R Z5550 u93 93) u127 127),Z284,Z284⟩,⟨Z1317,Z6572,Z1317,Z1317⟩,⟨Z2459,Z7585,Z2459,Z2459⟩,Z4443⟩,⟨⟨(R u12 Z500 12),(R (R Z5680 u100 100) u109 109),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1637,(R (R Z6780 u68 68) u80 80),Z1637,Z1637⟩,(R u57 Z3033 57),(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z5968 u68 68),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1894,(R Z6905 u75 75),Z1894,Z1894⟩,Z3531,Z5317⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z6264,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2095 57),(R Z7220 u75 75),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3824,(R Z5431 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5464,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1135 7),Z6356,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,(R Z7284 u75 75),Z2207,Z2207⟩,(R Z4092 u109 109)⟩,⟨⟨(R u71 Z328 71),(R (R Z5590 u100 100) u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1390 u75 75),Z6672,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R Z2635 u52 52),Z7701,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4531 u114 114)⟩,⟨⟨(R u12 Z564 12),Z5754,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1728,(R Z6807 u68 68),Z1728,Z1728⟩,Z3319,(R Z5036 u114 114)⟩,⟨⟨(R u20 Z875 20),Z6056,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1963,(R Z7046 u75 75),Z1963,Z1963⟩,Z3642,(R Z5352 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5493 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1172 71),Z6432,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u12 Z2255 12),(R Z7450 u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R Z4291 u114 114)⟩,⟨⟨(R u71 Z364 71),Z5618,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u124 Z1427 124),(R Z6727 u68 68),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2848 u56 56),Z7767,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4650 u114 114)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5796 u114 114),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1790,(R Z6834 u68 68),Z1790,Z1790⟩,Z3386,(R Z5222 u93 93)⟩,⟨⟨Z943,Z6136,Z943,Z943⟩,⟨(R u71 Z2007 71),Z7129,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3708,(R Z5381 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5525 u93 93) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),Z6504,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2404,Z7515,Z2404,Z2404⟩,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨Z476,(R (R Z5646 u115 115) u127 127),Z476,Z476⟩,⟨Z1585,(R (R Z6751 u68 68) u75 75),Z1585,Z1585⟩,(R u121 Z2954 121),(R Z4929 u109 109)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1839 u52 52),(R Z6859 u68 68),(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z3473,(R (R Z5257 u100 100) u127 127)⟩,⟨⟨(R (R u20 Z992 20) u52 52),(R Z6212 u75 75),(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨(R Z2053 u56 56),(R (R Z7193 u75 75) u80 80),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3780,(R (R Z5411 u115 115) u127 127)⟩⟩,⟨⟨⟨Z295,(R (R Z5558 u93 93) u127 127),Z295,Z295⟩,⟨(R (R Z1337 u94 94) u122 122),Z6588,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2485,Z7593,Z2485,Z2485⟩,(R Z4450 u115 115)⟩,⟨⟨(R u12 Z548 12),(R (R (R Z5693 u100 100) u114 114) u115 115),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z6785 u68 68) u80 80),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,(R u121 Z3060 121),Z4984⟩,⟨⟨(R u12 Z777 12),(R Z5984 u68 68),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1918 u109 109) u117 117),Z6946,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,Z3563,(R Z5321 u114 114)⟩,⟨⟨Z1079,Z6284,Z1079,Z1079⟩,⟨(R u121 Z2119 121),(R Z7248 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3835,Z5436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5468 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1143 7),Z6376,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2220,(R Z7400 u80 80),Z2220,Z2220⟩,(R Z4206 u100 100)⟩,⟨⟨(R u71 Z332 71),(R (R Z5594 u100 100) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1394,Z6708,Z1394,Z1394⟩,⟨(R (R Z2740 u54 54) u61 61),Z7734,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4571 u115 115)⟩,⟨⟨(R u12 Z572 12),(R (R Z5767 u109 109) u127 127),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1743,(R Z6812 u68 68),Z1743,Z1743⟩,Z3324,Z5195⟩,⟨⟨Z895,Z6076,Z895,Z895⟩,⟨(R Z1976 u110 110),(R Z7078 u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3651,(R (R Z5357 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5509 u93 93) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,Z6452,Z1182,Z1182⟩,⟨(R u124 Z2271 124),(R Z7465 u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R Z4316 u93 93)⟩,⟨⟨(R u1 Z392 1),(R Z5625 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1464,(R Z6734 u68 68),Z1464,Z1464⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7779,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R (R Z4674 u114 114) u115 115)⟩,⟨⟨Z654,(R (R Z5806 u114 114) u127 127),Z654,Z654⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z6841 u68 68),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,Z3425,(R Z5235 u100 100)⟩,⟨⟨(R (R Z968 u84 84) u115 115),Z6160,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u71 Z2016 71),Z7134,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3715,(R Z5386 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1271 121),Z6520,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2427,Z7528,Z2427,Z2427⟩,(R (R Z4406 u93 93) u117 117)⟩,⟨⟨Z486,(R Z5665 u100 100),Z486,Z486⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z6756 u68 68) u75 75),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u121 Z2960 121),(R Z4952 u93 93)⟩,⟨⟨(R u7 Z719 7),(R (R Z5849 u117 117) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1871,(R Z6865 u68 68),Z1871,Z1871⟩,Z3509,(R (R Z5287 u109 109) u115 115)⟩,⟨⟨Z1032,(R Z6232 u75 75),Z1032,Z1032⟩,⟨(R u120 Z2070 120),(R (R Z7199 u75 75) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3786,(R Z5421 u93 93)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1341,Z6612,Z1341,Z1341⟩,⟨(R (R Z2505 u80 80) u128 128),Z7613,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,(R Z4478 u100 100)⟩,⟨⟨(R u12 Z552 12),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u1 Z1672 1),(R (R Z6790 u68 68) u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R Z4994 u100 100) u109 109)⟩,⟨⟨(R u1 Z817 1),(R Z6000 u68 68),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6955,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,Z3570,(R Z5333 u93 93)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z6304 u80 80),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7253 u75 75),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3866,(R Z5442 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23996 ok23996)
