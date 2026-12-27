import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s30982 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 737291) (lf 999917877283504190) (lf 57349)) (node (lf 15503515811) (lf 12483035194) (lf 15503515811) (lf 15503515811)) (node (lf 99740291233317385788735498) (lf 5682263782215928414216) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 206716307161204) (lf 999880488116797460) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 221195) (lf 139646433181707) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 136355548954736) (lf 7449468967) (lf 7449468967)) (node (lf 14564237461) (lf 6494019600652427411464) (lf 14564237461) (lf 14564237461)) (node (lf 3490077) (lf 882790196339834906) (lf 3490077) (lf 3490077))) (node (node (lf 1543675923) (lf 126450682920988) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261812) (lf 8634112164368642523208) (lf 136352328261812) (lf 136352328261812)) (node (lf 1892455) (lf 7231790286609372577804) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 8781650066171335786528) (lf 3457357) (lf 3457357))) (node (node (lf 12819095707) (lf 9150611975841031946284) (lf 12819095707) (lf 12819095707)) (node (lf 55530505150469) (lf 1117018059967332448) (lf 55530505150469) (lf 55530505150469)) (node (lf 132507192058063) (lf 7674728317161321299980) (lf 132507192058063) (lf 132507192058063)) (node (lf 3375485) (lf 8781505956480817807402) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1138823) (lf 102263910137914) (lf 909835983359918150) (lf 1138823)) (node (lf 101166211170440) (lf 13422395464) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465223) (lf 7305586267904576503816) (lf 5436465223) (lf 5436465223)) (node (lf 140203773386943) (lf 7305658333195195957270) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 79174300680324) (lf 1080992562758418538) (lf 79174300680324) (lf 79174300680324)) (node (lf 62126769446957) (lf 9150611983537613340730) (lf 62126769446957) (lf 62126769446957)) (node (lf 69825498701911) (lf 855785093397463048) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309867) (lf 7674593220167616217120) (lf 3309867) (lf 3309867))) (node (node (lf 12147925139) (lf 131948912312348) (lf 12147925139) (lf 12147925139)) (node (lf 69823350956091) (lf 136347495694412) (lf 69823350956091) (lf 69823350956091)) (node (lf 1071983720075411622) (lf 972859992279531532) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3244383) (lf 972881984123027492) (lf 3244383) (lf 3244383))) (node (node (lf 105563922088080) (lf 7379562419573154644020) (lf 105563922088080) (lf 105563922088080)) (node (lf 98530627489893313900199942) (lf 9150666049822886068324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9372022478413690945710) (lf 6051225691885624573972) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 229387) (lf 891809490222497840) (lf 229387) (lf 229387)))) (node (node (node (lf 1409392645) (lf 1035933476740448320) (lf 122060287049822) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 17046683724) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 7453178234893030866952) (lf 14966972615) (lf 14966972615)) (node (lf 3482023) (lf 7674728322658879438870) (lf 3482023) (lf 3482023))) (node (node (lf 1302667) (lf 1116991671687872540) (lf 1302667) (lf 1302667)) (node (lf 132503030833297) (lf 1116998268757917760) (lf 132503030833297) (lf 132503030833297)) (node (lf 1585320401457250336) (lf 7305793433487435923464) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359035) (lf 855785095008075808) (lf 3359035) (lf 3359035))) (node (node (lf 85231410240267290920763402) (lf 9150395803058917769260) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1144019871287591070) (lf 126450683084886) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 13282196222757368004680) (lf 828750301761896460) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359079) (lf 882806693175001126) (lf 3359079) (lf 3359079))) (node (node (lf 12013854883) (lf 1026919677798481972) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 101165808132128) (lf 40136939708425) (lf 40136939708425)) (node (lf 958563) (lf 7010483405318030360596) (lf 958563) (lf 958563)) (node (lf 139646432673803) (lf 107764488405060) (lf 139646432673803) (lf 139646432673803)))) (node (node (node (lf 73735) (lf 9328869462) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 15435874400) (lf 95119232770189) (lf 95119232770189)) (node (lf 131955422773448) (lf 6272631650169745866760) (lf 131955422773448) (lf 131955422773448)) (node (lf 3244303) (lf 7010483408616565243930) (lf 3244303) (lf 3244303))) (node (node (lf 5435957257) (lf 105559156588572) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 109957203279944) (lf 1482805) (lf 1482805)) (node (lf 15772442819) (lf 972891877848776712) (lf 15772442819) (lf 15772442819)) (node (lf 3342661) (lf 882793494874718240) (lf 3342661) (lf 3342661))) (node (node (lf 1302559) (lf 9150449846254446313516) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 126450683084890) (lf 4765294659) (lf 4765294659)) (node (lf 1071985919098699946) (lf 972870987395973132) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3375473) (lf 909818391173873702) (lf 3375473) (lf 3375473))) (node (node (lf 125905692565667) (lf 1035926877187604532) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455598217) (lf 5534653800828964536328) (lf 114912455598217) (lf 114912455598217)) (node (lf 958565) (lf 882806691967041556) (lf 958565) (lf 958565)) (node (lf 1035926877187244043) (lf 1071978769453793374) (lf 1035926877187244043) (lf 1035926877187244043))))) (node (node (node (node (lf 548869) (lf 786443) (lf 7674737355146901635140) (lf 548869)) (node (lf 12416508069) (lf 136351925076026) (lf 12416508069) (lf 12416508069)) (node (lf 128656485138570) (lf 7674512142180183867400) (lf 128656485138570) (lf 128656485138570)) (node (lf 16712122552) (lf 6272613643467817746454) (lf 16712122552) (lf 16712122552))) (node (node (lf 1269899) (lf 131950724382816) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 864793389076840506) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672326) (lf 7305676339897124077576) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227941) (lf 6125057710773940551712) (lf 3227941) (lf 3227941))) (node (node (lf 10403094675) (lf 139646433067036) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629402) (lf 8855491107652069310536) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 61029808136231) (lf 972858892767887372) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 7305676355290286866468) (lf 3244369) (lf 3244369))) (node (node (lf 14966841503) (lf 105565196386356) (lf 14966841503) (lf 14966841503)) (node (lf 11953940561512800755716) (lf 1117019159478976608) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 140203773485287) (lf 891789699013197836) (lf 140203773485287) (lf 140203773485287)) (node (lf 3473789) (lf 855785096081817648) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1204363) (lf 1035930178205564986) (lf 8781587036667273412678) (lf 1204363)) (node (lf 58827831877675) (lf 125357748158536) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 8191029983444245594120) (lf 6375989323) (lf 6375989323)) (node (lf 140203706269886) (lf 972874286601994262) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 647185) (lf 1144050654123114616) (lf 647185) (lf 647185)) (node (lf 11216124835161333678096) (lf 900825484362317888) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 69825364451415) (lf 118759604944904) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522861) (lf 7305676353091263610912) (lf 3522861) (lf 3522861))) (node (node (lf 10256777031044682629126) (lf 1053967664244621340) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732696719070832476190) (lf 1117018059967332428) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 62129454243941) (lf 6272586616372495335436) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375457) (lf 7674728330355460833316) (lf 3375457) (lf 3375457))) (node (node (lf 105563922088080) (lf 8855301945472603127860) (lf 105563922088080) (lf 105563922088080)) (node (lf 113812943986883) (lf 9150666050922397696102) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129856716849) (lf 828747003763834900) (lf 62129856716849) (lf 62129856716849)) (node (lf 5771591691) (lf 118759067811888) (lf 5771591691) (lf 5771591691)))) (node (node (node (lf 4630683653) (lf 1144019866924613643) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 15435874390) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412365) (lf 6125039683181291503624) (lf 53331750412365) (lf 53331750412365)) (node (lf 3211529) (lf 8781541974282720559126) (lf 3211529) (lf 3211529))) (node (node (lf 1695879) (lf 622620) (lf 1695879) (lf 1695879)) (node (lf 132504104607889) (lf 1053947873035288640) (lf 132504104607889) (lf 132504104607889)) (node (lf 6913040483) (lf 8191237149027105013768) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 936849888300892192) (lf 3309887) (lf 3309887))) (node (node (lf 102815008776339) (lf 11543347244) (lf 102815008776339) (lf 102815008776339)) (node (lf 175926223028272) (lf 1080989262411497558) (lf 175926223028272) (lf 175926223028272)) (node (lf 61030076604459) (lf 7453205258689818394636) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309929) (lf 118759605190694) (lf 3309929) (lf 3309929))) (node (node (lf 8338730055520019054755) (lf 98962087002164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874309) (lf 87968782811168) (lf 57729796874309) (lf 57729796874309)) (node (lf 811091) (lf 7674566191972782178324) (lf 811091) (lf 811091)) (node (lf 94567328858156) (lf 108864000032838) (lf 94567328858156) (lf 94567328858156)))) (node (node (node (lf 1122439) (lf 136347495612423) (lf 1122439) (lf 1122439)) (node (lf 96768634470540) (lf 126459138850916) (lf 96768634470540) (lf 96768634470540)) (node (lf 1080978823360086160) (lf 7453223270889304653832) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3227927) (lf 7674566195271317061658) (lf 3227927) (lf 3227927))) (node (node (lf 9731940489) (lf 1080969471201902620) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740197) (lf 1117002666804428872) (lf 101716973740197) (lf 101716973740197)) (node (lf 55531981545509) (lf 118756383457288) (lf 55531981545509) (lf 55531981545509)) (node (lf 3260743) (lf 891800694129475616) (lf 3260743) (lf 3260743))) (node (node (lf 6375612447) (lf 94564443144236) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 1117018059967332442) (lf 13624713411) (lf 13624713411)) (node (lf 62129856929871) (lf 972874285930905612) (lf 62129856929871) (lf 62129856929871)) (node (lf 3539313) (lf 999917875672891430) (lf 3539313) (lf 3539313))) (node (node (lf 12148056197) (lf 8855464075059188760628) (lf 12148056197) (lf 12148056197)) (node (lf 936859236700815496) (lf 6124949611188743929864) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121147495) (lf 101165002719252) (lf 8121147495) (lf 8121147495)) (node (lf 1116991672963498036) (lf 8191237178713918963774) (lf 1116991672963498036) (lf 1116991672963498036))))) (node (node (node (node (lf 548875) (lf 15436177510) (lf 7674755369545411149892) (lf 548875)) (node (lf 12416508041) (lf 12885639232) (lf 12416508041) (lf 12416508041)) (node (lf 42336231399437) (lf 5682272789415183171592) (lf 42336231399437) (lf 42336231399437)) (node (lf 3113076) (lf 7453205264187376533526) (lf 3113076) (lf 3113076))) (node (node (lf 24740957921293) (lf 1053967666459263076) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040452267) (lf 8855337977568157040698) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224275530) (lf 8191120055436793167880) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227943) (lf 7453223284083444187168) (lf 3227943) (lf 3227943))) (node (node (lf 12013723795) (lf 136347495612444) (lf 12013723795) (lf 12013723795)) (node (lf 105015911211163) (lf 9372026963314640552008) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407143526567) (lf 5682272791614206427148) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408215) (lf 7305703376888051138596) (lf 3408215) (lf 3408215))) (node (node (lf 53330676293663) (lf 12080382004) (lf 53330676293663) (lf 53330676293663)) (node (lf 15369576645) (lf 1117024657037197408) (lf 15369576645) (lf 15369576645)) (node (lf 140203773485231) (lf 999917873928060940) (lf 140203773485231) (lf 140203773485231)) (node (lf 3383707) (lf 972881984928333872) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 1144016569262653498) (lf 999907975907491910) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 136352864600136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 6051225685288554807304) (lf 7449862223) (lf 7449862223)) (node (lf 3227907) (lf 936849887629803542) (lf 3227907) (lf 3227907))) (node (node (lf 647199) (lf 1035922479140667420) (lf 647199) (lf 647199)) (node (lf 12953460911) (lf 8486403099391829803072) (lf 12953460911) (lf 12953460911)) (node (lf 14966964382) (lf 7231979435594699227144) (lf 14966964382) (lf 14966964382)) (node (lf 3309873) (lf 7010555469509138186272) (lf 3309873) (lf 3309873))) (node (node (lf 10604437638) (lf 1053968763756265500) (lf 10604437638) (lf 10604437638)) (node (lf 140200686117039) (lf 1117024657037197388) (lf 140200686117039) (lf 140200686117039)) (node (lf 62129454243913) (lf 7305604284502109274124) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490145) (lf 8191246171619522560036) (lf 3490145) (lf 3490145))) (node (node (lf 2885984291) (lf 900818887560986676) (lf 2885984291) (lf 2885984291)) (node (lf 927851487757353094) (lf 9372063010803357253738) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1657386792661942320) (lf 7453178241490100633620) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 9328918556) (lf 118760007991358) (lf 9328918556) (lf 9328918556)))) (node (node (node (lf 11074084997) (lf 1117002666804314119) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 786522) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 7231844327605877866504) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178765) (lf 118757322981398) (lf 3178765) (lf 3178765))) (node (node (lf 7600842271574581133446) (lf 15301640220) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557187619) (lf 8855464081656258527296) (lf 3557187619) (lf 3557187619)) (node (lf 7181492323) (lf 972886380290555912) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 1071957877122252832) (lf 3440961) (lf 3440961))) (node (node (lf 837756402512576650) (lf 125355869110316) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691323553) (lf 1117019159478976598) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407411962059) (lf 720652913172807692) (lf 131407411962059) (lf 131407411962059)) (node (lf 3441003) (lf 7305766428382346068006) (lf 3441003) (lf 3441003))) (node (node (lf 55528894341157) (lf 1116991671688151092) (lf 55528894341157) (lf 55528894341157)) (node (lf 12101532530700077023300) (lf 1071961172771455038) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 2023651) (lf 6493992585651732906004) (lf 2023651) (lf 2023651)) (node (lf 1080958477897957420) (lf 118761215950928) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 1122313) (lf 139647305891926) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 139653278580836) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 6494001586253917896712) (lf 1728659) (lf 1728659)) (node (lf 3195163) (lf 828753601236353050) (lf 3195163) (lf 3195163))) (node (node (lf 10805715081) (lf 109957203165212) (lf 10805715081) (lf 10805715081)) (node (lf 101167217918116) (lf 1144024264971337800) (lf 101167217918116) (lf 101167217918116)) (node (lf 13134604253569890156580) (lf 5682263784414951669772) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3162443) (lf 972891879459389472) (lf 3162443) (lf 3162443))) (node (node (lf 4228112407) (lf 1144008871808516140) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 1144040757645852762) (lf 14161600707) (lf 14161600707)) (node (lf 110620845065368920025317422) (lf 936849886958714892) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3375481) (lf 7305703380186586021930) (lf 3375481) (lf 3375481))) (node (node (lf 125906229502117) (lf 9150620987438333214772) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 7231754255613330292744) (lf 1663051) (lf 1663051)) (node (lf 7986798679) (lf 7674737328758622568468) (lf 7986798679) (lf 7986798679)) (node (lf 13422878792) (lf 972886383914434622) (lf 13422878792) (lf 13422878792))))) (node (node (node (node (lf 1138821) (lf 16644104312) (lf 936856481612562500) (lf 1138821)) (node (lf 12416589961) (lf 128655746220096) (lf 12416589961) (lf 12416589961)) (node (lf 1495237412451287052) (lf 6493929528659879837704) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1720444884563640382) (lf 720658410730946582) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 81000834017446539126980612) (lf 1053968765970890854) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 1116994970223034426) (lf 1450033) (lf 1450033)) (node (lf 12765570287405265141786) (lf 7453277314084833198088) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162411) (lf 6272640670563140157472) (lf 3162411) (lf 3162411))) (node (node (lf 7748434236364146507923) (lf 139646433181724) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816283967642) (lf 136347495612492) (lf 102816283967642) (lf 102816283967642)) (node (lf 131407143297191) (lf 6493929530858903093260) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440987) (lf 999900283352629284) (lf 3440987) (lf 3440987))) (node (node (lf 53330676293661) (lf 131953475846196) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026930679425286276) (lf 9150621013826612281444) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9372026984762366017710) (lf 7674521155976508391444) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3539327) (lf 7453376415266868084784) (lf 3539327) (lf 3539327)))) (node (node (node (lf 872488965) (lf 105559156588555) (lf 1071967769371410506) (lf 872488965)) (node (lf 129204227498147) (lf 786508) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040730831) (lf 828747002958528520) (lf 16040730831) (lf 16040730831)) (node (lf 3326211) (lf 1071957876451164182) (lf 3326211) (lf 3326211))) (node (node (lf 1187975) (lf 98961147199516) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 1053947873035124800) (lf 11879686289) (lf 11879686289)) (node (lf 139652943691934) (lf 972881982243979272) (lf 139652943691934) (lf 139652943691934)) (node (lf 3424565) (lf 972874287273082912) (lf 3424565) (lf 3424565))) (node (node (lf 2214764553) (lf 1144042956669141020) (lf 2214764553) (lf 2214764553)) (node (lf 864796144299262110) (lf 131948912263254) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 66527500738633) (lf 6051252709085342334988) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424613) (lf 999889284209819684) (lf 3424613) (lf 3424613))) (node (node (lf 11476967587) (lf 8855337974269622157364) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 720652914045222924) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175186096) (lf 6125039689778361270292) (lf 16175186096) (lf 16175186096)) (node (lf 128652189450268) (lf 891820490707484740) (lf 128652189450268) (lf 128652189450268)))) (node (node (node (lf 13221601413) (lf 126453166161996) (lf 13221601413) (lf 13221601413)) (node (lf 1351104630041640972) (lf 16107044954) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553901283135817486237712) (lf 972865489569316872) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293453) (lf 6125039693076896153626) (lf 3293453) (lf 3293453))) (node (node (lf 3288473613) (lf 17046683676) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 9150666030031676768320) (lf 12148170899) (lf 12148170899)) (node (lf 15369789603) (lf 7674755336560062316552) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 7305793446681575456800) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 139649520484396) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624206496) (lf 1117024657037197398) (lf 106115624206496) (lf 106115624206496)) (node (lf 130857656139978) (lf 738667311682322444) (lf 130857656139978) (lf 130857656139978)) (node (lf 3244399) (lf 7453376409769309945894) (lf 3244399) (lf 3244399))) (node (node (lf 10773348927598900822020) (lf 1035926877187555380) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 119311039013063) (lf 999913474338046032) (lf 119311039013063) (lf 119311039013063)) (node (lf 1859763) (lf 6494019607249497178132) (lf 1859763) (lf 1859763)) (node (lf 98965375254580) (lf 122060287705182) (lf 98965375254580) (lf 98965375254580)))) (node (node (node (lf 13490069641) (lf 128652189450330) (lf 13490069641) (lf 13490069641)) (node (lf 3154468903) (lf 139653412798566) (lf 3154468903) (lf 3154468903)) (node (lf 1728661) (lf 7305658325498614562824) (lf 1728661) (lf 1728661)) (node (lf 3326235) (lf 999900282681540634) (lf 3326235) (lf 3326235))) (node (node (lf 14027071633) (lf 1080973869248479260) (lf 14027071633) (lf 14027071633)) (node (lf 12953526453) (lf 8486529204579442917448) (lf 12953526453) (lf 12953526453)) (node (lf 15369781412) (lf 6272559594774731063308) (lf 15369781412) (lf 15369781412)) (node (lf 3293515) (lf 999917875270238240) (lf 3293515) (lf 3293515))) (node (node (lf 10805829783) (lf 1144008871808548908) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 1144046255204073562) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140203907735787) (lf 1071957875780075532) (lf 140203907735787) (lf 140203907735787)) (node (lf 3473785) (lf 118759605223466) (lf 3473785) (lf 3473785))) (node (node (lf 1324083581831888902) (lf 109963645616186) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 58829979639883) (lf 972854494452875272) (lf 58829979639883) (lf 58829979639883)) (node (lf 139654621749478) (lf 8191291198819703324692) (lf 139654621749478) (lf 139654621749478)) (node (lf 704523) (lf 972888582937722942) (lf 704523) (lf 704523)))))) (node (node (node (node (node (lf 90117) (lf 1138778) (lf 118760007335998) (lf 90117)) (node (lf 15503581351) (lf 125356808634426) (lf 15503581351) (lf 15503581351)) (node (lf 129206509461699) (lf 5903624711100845686792) (lf 129206509461699) (lf 129206509461699)) (node (lf 206716307144808) (lf 5903651740395191353366) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 352267) (lf 125353654517856) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 139654083887216) (lf 7449600047) (lf 7449600047)) (node (lf 1613973) (lf 828755799051681800) (lf 1613973) (lf 1613973)) (node (lf 3522845) (lf 936833391868379162) (lf 3522845) (lf 3522845))) (node (node (lf 1812111379) (lf 128649974611996) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 8855473093253559795784) (lf 1531963) (lf 1531963)) (node (lf 61029942616135) (lf 7305577262904345001996) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490125) (lf 1071944679627227168) (lf 3490125) (lf 3490125))) (node (node (lf 14966579355) (lf 9150666019036560490540) (lf 14966579355) (lf 14966579355)) (node (lf 11953832472922519257092) (lf 1144039658134208608) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132507192058031) (lf 882782499758440460) (lf 132507192058031) (lf 132507192058031)) (node (lf 3391869) (lf 7305793452179133595690) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1204359) (lf 102263910252602) (lf 8781560015069509140550) (lf 1204359)) (node (lf 101166882275464) (lf 13422477384) (lf 101166882275464) (lf 101166882275464)) (node (lf 6376005711) (lf 7453160220494521352200) (lf 6376005711) (lf 6376005711)) (node (lf 140204243271902) (lf 972868789043773462) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 94567664820362) (lf 1117021359777448042) (lf 94567664820362) (lf 94567664820362)) (node (lf 62126769446929) (lf 8855473085556978401338) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332690001951) (lf 891813890416492552) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391789) (lf 747685506053357600) (lf 3391789) (lf 3391789))) (node (node (lf 12147925125) (lf 136347495694364) (lf 12147925125) (lf 12147925125)) (node (lf 69823350956079) (lf 139646433230924) (lf 69823350956079) (lf 69823350956079)) (node (lf 1108012517094375590) (lf 5903651734897633214476) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3277151) (lf 8191210142822503530532) (lf 3277151) (lf 3277151))) (node (node (lf 10805821584) (lf 864790090541957172) (lf 10805821584) (lf 10805821584)) (node (lf 98531217785703672605851654) (lf 9372026978707803340900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974385) (lf 6125012668180596998164) (lf 1974385) (lf 1974385)) (node (lf 1138716) (lf 8191291214212866113584) (lf 1138716) (lf 1138716)))) (node (node (node (lf 2483134469) (lf 1053947875249963072) (lf 1071978771601277022) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 737366) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714439) (lf 7674539163777948139528) (lf 16040714439) (lf 16040714439)) (node (lf 3514795) (lf 7674737329858134196246) (lf 3514795) (lf 3514795))) (node (node (lf 1433739) (lf 12482723868) (lf 1433739) (lf 1433739)) (node (lf 12953460881) (lf 1116998268757950528) (lf 12953460881) (lf 12953460881)) (node (lf 1585320401457250336) (lf 7453367386077380771848) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391803) (lf 882806692772347936) (lf 3391803) (lf 3391803))) (node (node (lf 85232590831888008332066826) (lf 102266124582956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019321196232862) (lf 131948912312406) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 13282196226605860044872) (lf 7010483400919983849484) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3424615) (lf 891813892429758502) (lf 3424615) (lf 3424615))) (node (node (lf 15235080355) (lf 1080962874132234292) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 855771897982861344) (lf 57729796874311) (lf 57729796874311)) (node (lf 974947) (lf 7231844334202947633172) (lf 974947) (lf 974947)) (node (lf 11543863340) (lf 1071964475802632260) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 188423) (lf 6443155467) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 16107044960) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912791167120) (lf 6493992579054663139336) (lf 114912791167120) (lf 114912791167120)) (node (lf 3260687) (lf 7231844337501482516506) (lf 3260687) (lf 3260687))) (node (node (lf 3288604689) (lf 1026926274868150300) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461703204) (lf 109957605933128) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15772442787) (lf 8191291192222633558024) (lf 15772442787) (lf 15772442787)) (node (lf 3162439) (lf 7453376406470775062560) (lf 3162439) (lf 3162439))) (node (node (lf 2214846491) (lf 900814489917128748) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 131948912312410) (lf 5033730115) (lf 5033730115)) (node (lf 1957999) (lf 8191120057635816423436) (lf 1957999) (lf 1957999)) (node (lf 3408241) (lf 8781559997477323096102) (lf 3408241) (lf 3408241))) (node (node (lf 12148121765) (lf 1116991671688233012) (lf 12148121765) (lf 12148121765)) (node (lf 119310502109321) (lf 5682227753418909384712) (lf 119310502109321) (lf 119310502109321)) (node (lf 958517) (lf 891813891221798932) (lf 958517) (lf 958517)) (node (lf 1035926879670681652) (lf 130854232637544) (lf 1035926879670681652) (lf 1035926879670681652))))) (node (node (node (node (lf 548871) (lf 1138784) (lf 972886384317087812) (lf 548871)) (node (lf 11208532105) (lf 109964048269376) (lf 11208532105) (lf 11208532105)) (node (lf 1053955576127045770) (lf 972858892499451912) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136905708208312) (lf 6493974572352735019030) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1400971) (lf 136347495694343) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 9150449853951027707962) (lf 16040468655) (lf 16040468655)) (node (lf 16711885001) (lf 7453250292487068925960) (lf 16711885001) (lf 16711885001)) (node (lf 3326245) (lf 6493992592248802672672) (lf 3326245) (lf 3326245))) (node (node (lf 12013707411) (lf 6040502300) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814563866) (lf 9150639012831959007304) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 108203214782563847118798918) (lf 8191020978444014092300) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260753) (lf 7453250307880231714852) (lf 3260753) (lf 3260753))) (node (node (lf 8191210140627843104918) (lf 109963242962996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490495683) (lf 1144040757645852768) (lf 13490495683) (lf 13490495683)) (node (lf 131407411994831) (lf 8191264172823892541452) (lf 131407411994831) (lf 131407411994831)) (node (lf 3506557) (lf 118759605272624) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1335435) (lf 1053944576715079738) (lf 999917877820375110) (lf 1335435)) (node (lf 58827831894059) (lf 126457259802696) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 675614717875765256) (lf 7449731147) (lf 7449731147)) (node (lf 1148553160883421374) (lf 855785094336987158) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 385035) (lf 864785690750451740) (lf 385035) (lf 385035)) (node (lf 11216124835161333661712) (lf 900825484630753344) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 105785658228184424664121374) (lf 999900281473581064) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178801) (lf 7674611234566125731872) (lf 3178801) (lf 3178801))) (node (node (lf 86871553228934) (lf 1080989262411497500) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691405487) (lf 1080990361923141708) (lf 106115691405487) (lf 106115691405487)) (node (lf 66527500755045) (lf 828747003226963980) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408225) (lf 882795693897973796) (lf 3408225) (lf 3408225))) (node (node (lf 12886220944) (lf 9150449850652492824628) (lf 12886220944) (lf 12886220944)) (node (lf 127007083520195) (lf 9372026979807314968678) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454063665) (lf 7010456383720266088468) (lf 62129454063665) (lf 62129454063665)) (node (lf 9328836636) (lf 999895881279586352) (lf 9328836636) (lf 9328836636)))) (node (node (node (lf 4630814725) (lf 109960491647048) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 16107044950) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 6272613635771236352008) (lf 62128917192783) (lf 62128917192783)) (node (lf 3227913) (lf 7674755344256643710998) (lf 3227913) (lf 3227913))) (node (node (lf 1433759) (lf 704540) (lf 1433759) (lf 1433759)) (node (lf 8855301943827497320592) (lf 1080969471202164800) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7181475939) (lf 882780300735184904) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 118759605141536) (lf 3350935) (lf 3350935))) (node (node (lf 86871821664394) (lf 11543429164) (lf 86871821664394) (lf 86871821664394)) (node (lf 175926223028256) (lf 1117018059967332438) (lf 175926223028256) (lf 175926223028256)) (node (lf 1630363545429098570) (lf 7674566187574735667212) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3342697) (lf 999900283486847014) (lf 3342697) (lf 3342697))) (node (node (lf 1351717) (lf 98962489655348) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 101166210785318) (lf 44535120437257) (lf 44535120437257)) (node (lf 811059) (lf 972865490374623252) (lf 811059) (lf 811059)) (node (lf 1035922479140667403) (lf 1071965575314260038) (lf 1035922479140667403) (lf 1035922479140667403)))) (node (node (node (lf 1237127) (lf 136347495612427) (lf 1237127) (lf 1237127)) (node (lf 95119165653132) (lf 128658162139236) (lf 95119165653132) (lf 95119165653132)) (node (lf 131955422724240) (lf 8191093033839028895752) (lf 131955422724240) (lf 131955422724240)) (node (lf 3277079) (lf 972865490777276442) (lf 3277079) (lf 3277079))) (node (node (lf 10805715085) (lf 1116998268757737500) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 1144024264971305032) (lf 101716973740181) (lf 101716973740181)) (node (lf 57731139018789) (lf 1071975467697684488) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293511) (lf 8781541979780278698016) (lf 3293511) (lf 3293511))) (node (node (lf 2080595991) (lf 1026915279752052780) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 1144039658134208602) (lf 14161584323) (lf 14161584323)) (node (lf 69826572574823) (lf 792710507210866700) (lf 69826572574823) (lf 69826572574823)) (node (lf 3359091) (lf 118758396723238) (lf 3359091) (lf 3359091))) (node (node (lf 15369412773) (lf 9150611980239078457396) (lf 15369412773) (lf 15369412773)) (node (lf 972888033719779464) (lf 6272523563778688778248) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121147479) (lf 7674701299961603538964) (lf 8121147479) (lf 8121147479)) (node (lf 12483387450) (lf 882809987549134910) (lf 12483387450) (lf 12483387450))))) (node (node (node (node (lf 286739) (lf 15704612970) (lf 909834883848290372) (lf 286739)) (node (lf 12416589989) (lf 12885688384) (lf 12416589989) (lf 12416589989)) (node (lf 44535388872717) (lf 6051207670890045292552) (lf 44535388872717) (lf 44535388872717)) (node (lf 2089087) (lf 7674566193072293806102) (lf 2089087) (lf 2089087))) (node (node (lf 42334217805837) (lf 1117018061242564708) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 1080966172667117626) (lf 12819226791) (lf 12819226791)) (node (lf 1558297154224275482) (lf 8781415865796572561416) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260711) (lf 7674584212968361459744) (lf 3260711) (lf 3260711))) (node (node (lf 14161207443) (lf 139646433148956) (lf 14161207443) (lf 14161207443)) (node (lf 104466155454634) (lf 9372062992111659581512) (lf 104466155454634) (lf 104466155454634)) (node (lf 127008828350631) (lf 5903633720499123699724) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424599) (lf 7453277329477995986980) (lf 3424599) (lf 3424599))) (node (node (lf 4362346525) (lf 125356405981236) (lf 4362346525) (lf 4362346525)) (node (lf 13490495621) (lf 1144046255204073568) (lf 13490495621) (lf 13490495621)) (node (lf 140203773452495) (lf 118756651892748) (lf 140203773452495) (lf 140203773452495)) (node (lf 3408255) (lf 7305793455477668479024) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597603) (lf 900825487650652224) (lf 8781650087062056714310) (lf 1597603)) (node (lf 102816082665643) (lf 139651399532616) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 6125012661583527231496) (lf 14027448523) (lf 14027448523)) (node (lf 3252619) (lf 118759605059606) (lf 3252619) (lf 3252619))) (node (node (lf 647215) (lf 1080958476085461020) (lf 647215) (lf 647215)) (node (lf 16174686383) (lf 8855337980866691924032) (lf 16174686383) (lf 16174686383)) (node (lf 17047478430) (lf 7305766411889671651336) (lf 17047478430) (lf 17047478430)) (node (lf 3326257) (lf 7231916398394055458848) (lf 3326257) (lf 3326257))) (node (node (lf 2214780949) (lf 1080990361923141660) (lf 2214780949) (lf 2214780949)) (node (lf 140200686117023) (lf 1144050653250650188) (lf 140200686117023) (lf 140200686117023)) (node (lf 66527500755017) (lf 7453178237092054122508) (lf 66527500755017) (lf 66527500755017)) (node (lf 3514795) (lf 891802893152731172) (lf 3514795) (lf 3514795))) (node (node (lf 2886000675) (lf 900818887963639860) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 9372063014101892137072) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657386792259289136) (lf 7674539170375017906196) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 125353654517788) (lf 999903583229689918) (lf 125353654517788) (lf 125353654517788)))) (node (node (node (lf 13221568645) (lf 1117002666804314123) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 15301640282) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395921) (lf 7305631303900850290696) (lf 53331750395921) (lf 53331750395921)) (node (lf 3195149) (lf 1071975468637208598) (lf 3195149) (lf 3195149))) (node (node (lf 1187857) (lf 15435874332) (lf 1187857) (lf 1187857)) (node (lf 3557187603) (lf 9150611986836148224064) (lf 3557187603) (lf 3557187603)) (node (lf 15504023779) (lf 8191246156226359771144) (lf 15504023779) (lf 15504023779)) (node (lf 3473729) (lf 7674701306558673305632) (lf 3473729) (lf 3473729))) (node (node (lf 18143888236565) (lf 126455380754476) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 1144040757645852758) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407411962027) (lf 7305649320498383061004) (lf 131407411962027) (lf 131407411962027)) (node (lf 3457387) (lf 972881984257245222) (lf 3457387) (lf 3457387))) (node (node (lf 55528357404677) (lf 1144013269855027252) (lf 55528357404677) (lf 55528357404677)) (node (lf 114912455614661) (lf 999907976779907142) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023635) (lf 7674584206371291693076) (lf 2023635) (lf 2023635)) (node (lf 1116987274916986924) (lf 999913478834339920) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 4899020805) (lf 6443188235) (lf 4899020805) (lf 4899020805)) (node (lf 3288719399) (lf 128658296356966) (lf 3288719399) (lf 3288719399)) (node (lf 1777875) (lf 828753600028393480) (lf 1777875) (lf 1777875)) (node (lf 3244315) (lf 765696606027989018) (lf 3244315) (lf 3244315))) (node (node (lf 11879456905) (lf 109957605818396) (lf 11879456905) (lf 11879456905)) (node (lf 101167217918100) (lf 1080973869248675912) (lf 101167217918100) (lf 101167217918100)) (node (lf 13134604255219358924836) (lf 5903624713299868942348) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3195211) (lf 8191291205416773091360) (lf 3195211) (lf 3195211))) (node (node (lf 6375596055) (lf 1026915279752085548) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 1117021358502264922) (lf 15235342531) (lf 15235342531)) (node (lf 110621361578709332567638062) (lf 118759604977676) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3408249) (lf 972874287944171562) (lf 3408249) (lf 3408249))) (node (node (lf 125905692565637) (lf 9150666023434607001652) (lf 125905692565637) (lf 125905692565637)) (node (lf 50033081294923) (lf 7305541231908302716936) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114800375) (lf 891794097059708948) (lf 17114800375) (lf 17114800375)) (node (lf 13422362635) (lf 8191246185913173721150) (lf 13422362635) (lf 13422362635))))) (node (node (node (node (lf 1204357) (lf 16644137080) (lf 118760409989188) (lf 1204357)) (node (lf 828759099600830600) (lf 131954281152576) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1495239061920055308) (lf 828744803935240200) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1720444884563509310) (lf 6272631657866327261206) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 81000834017453136398098442) (lf 1080990363735162982) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 35737416622125) (lf 1116994970223067194) (lf 35737416622125) (lf 35737416622125)) (node (lf 1826911) (lf 7674638242969750470664) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 828753601639006240) (lf 3195179) (lf 3195179))) (node (node (lf 1220629) (lf 125351037239324) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 139646433149004) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 135805189808295) (lf 7231799293808627335180) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473755) (lf 101166076461092) (lf 3473755) (lf 3473755))) (node (node (lf 4362346513) (lf 136351522422836) (lf 4362346513) (lf 4362346513)) (node (lf 1630279) (lf 9371981942711529554020) (lf 1630279) (lf 1630279)) (node (lf 8855513644349823500462) (lf 972859992816402452) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 94567328481308) (lf 7674737344151785357360) (lf 94567328481308) (lf 94567328481308)))) (node (node (node (lf 1409359877) (lf 105562445135936) (lf 118761215295568) (lf 1409359877)) (node (lf 129205167038635) (lf 15301640268) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 7010456377123196321800) (lf 13893198023) (lf 13893198023)) (node (lf 3350935) (lf 972881983183503382) (lf 3350935) (lf 3350935))) (node (node (lf 1302673) (lf 98962489376796) (lf 1302673) (lf 1302673)) (node (lf 16174686381) (lf 1080969471202000960) (lf 16174686381) (lf 16174686381)) (node (lf 53332689952801) (lf 8191210127429340741640) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 8191147090228696973344) (lf 3473717) (lf 3473717))) (node (node (lf 153933775536136) (lf 1117024657037197340) (lf 153933775536136) (lf 153933775536136)) (node (lf 1144019871287689390) (lf 136347495645270) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 66528037642313) (lf 6125039685380314759180) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457381) (lf 828755801064947750) (lf 3457381) (lf 3457381))) (node (node (lf 12013838499) (lf 9371846808334429126708) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 891789699885613068) (lf 1646665) (lf 1646665)) (node (lf 132507124760752) (lf 6272613642368306118676) (lf 132507124760752) (lf 132507124760752)) (node (lf 131950724382748) (lf 909834889216999492) (lf 131950724382748) (lf 131950724382748)))) (node (node (node (lf 11074183301) (lf 128652189450316) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510409228) (lf 16643981402) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 101553901350691461298454544) (lf 8191075019440519381000) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3326221) (lf 6272613645666841002010) (lf 3326221) (lf 3326221))) (node (node (lf 5435957261) (lf 1080966172666970140) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 9372062987713613070400) (lf 12550824099) (lf 12550824099)) (node (lf 15772475619) (lf 972888579313844232) (lf 15772475619) (lf 15772475619)) (node (lf 3178821) (lf 7453367399271520305184) (lf 3178821) (lf 3178821))) (node (node (lf 1279039888305635348) (lf 864785691555921964) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 869299194036617376) (lf 1144046255204073558) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 130857656139946) (lf 828753600296828940) (lf 130857656139946) (lf 130857656139946)) (node (lf 3285391) (lf 7674737338654227218470) (lf 3285391) (lf 3285391))) (node (node (lf 11611185315) (lf 1116991671688183860) (lf 11611185315) (lf 11611185315)) (node (lf 114912455614601) (lf 1071971068376105040) (lf 114912455614601) (lf 114912455614601)) (node (lf 1728691) (lf 7674611227969055965204) (lf 1728691) (lf 1728691)) (node (lf 98962086723595) (lf 14497022056) (lf 98962086723595) (lf 98962086723595)))) (node (node (node (lf 900799099506311300) (lf 131950724382810) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243499) (lf 131957099724906) (lf 4228243499) (lf 4228243499)) (node (lf 14161584277) (lf 7453232278088559411208) (lf 14161584277) (lf 14161584277)) (node (lf 3375389) (lf 101165405372442) (lf 3375389) (lf 3375389))) (node (node (lf 14027202705) (lf 1117002666804314140) (lf 14027202705) (lf 14027202705)) (node (lf 136902151184565) (lf 8634103157169387765832) (lf 136902151184565) (lf 136902151184565)) (node (lf 125909249589412) (lf 6493920523659648335884) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342667) (lf 118757994070048) (lf 3342667) (lf 3342667))) (node (node (lf 12819112095) (lf 1080958476085887020) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 1144050653250650202) (lf 1613893) (lf 1613893)) (node (lf 132507192090831) (lf 972881982512414732) (lf 132507192090831) (lf 132507192090831)) (node (lf 3539321) (lf 101166479114282) (lf 3539321) (lf 3539321))) (node (node (lf 10847144907794593103878) (lf 12482871354) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 8190984947447971807240) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2039929) (lf 936830093333495828) (lf 2039929) (lf 2039929)) (node (lf 1138774) (lf 972891881472655422) (lf 1138774) (lf 1138774)))))) (node (node (node (node (node (lf 155653) (lf 786439) (lf 999903577860980798) (lf 155653)) (node (lf 1035923583015338118) (lf 126456320278586) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113263322349706) (lf 828743704423596040) (lf 113263322349706) (lf 113263322349706)) (node (lf 136905775325369) (lf 7010456384819777716246) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 614411) (lf 126450683084811) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 139654620758136) (lf 11879702699) (lf 11879702699)) (node (lf 118761350267028) (lf 7010528434717234380808) (lf 118761350267028) (lf 118761350267028)) (node (lf 3277089) (lf 999917874867585050) (lf 3277089) (lf 3277089))) (node (node (lf 1812127763) (lf 131948912148508) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 9150620998433449492552) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029942616103) (lf 7453151215494289850380) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178833) (lf 828753601907441700) (lf 3178833) (lf 3178833))) (node (node (lf 12819095703) (lf 9372062976718496792620) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 1053968763756265568) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140203907735759) (lf 7674737324360576057356) (lf 140203907735759) (lf 140203907735759)) (node (lf 3416479) (lf 8191246174918057443370) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335431) (lf 102263910301754) (lf 972891882009526342) (lf 1335431)) (node (lf 101166882259080) (lf 13422510152) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449747535) (lf 7674521149379438624776) (lf 7449747535) (lf 7449747535)) (node (lf 140204243271870) (lf 747680008495218710) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 94567463469188) (lf 1117024658312331376) (lf 94567463469188) (lf 94567463469188)) (node (lf 11215908654132681342992) (lf 9372062984415078187066) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 69825498701855) (lf 909828288926007304) (lf 69825498701855) (lf 69825498701855)) (node (lf 3457325) (lf 7010528447911373914144) (lf 3457325) (lf 3457325))) (node (node (lf 98966046916740) (lf 139646433230876) (lf 98966046916740) (lf 98966046916740)) (node (lf 69823350956063) (lf 1035953265466703948) (lf 69823350956063) (lf 69823350956063)) (node (lf 1108016365720617126) (lf 6051225687487578062860) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3318163) (lf 855774096133701668) (lf 3318163) (lf 3318163))) (node (node (lf 12886220958) (lf 8412580087702768582708) (lf 12886220958) (lf 12886220958)) (node (lf 98531217821735768226848774) (lf 9372063007504822370404) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856913489) (lf 6272586620770541846548) (lf 62129856913489) (lf 62129856913489)) (node (lf 102263909990428) (lf 936845486496284720) (lf 102263909990428) (lf 102263909990428)))) (node (node (node (lf 4630618117) (lf 1116998268757737479) (lf 130856380121192) (lf 4630618117)) (node (lf 8633913991695816810634) (lf 786518) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040845519) (lf 8191047997842755108872) (lf 16040845519) (lf 16040845519)) (node (lf 3383707) (lf 8191246163922941165590) (lf 3383707) (lf 3383707))) (node (node (lf 1695883) (lf 12885426204) (lf 1695883) (lf 1695883)) (node (lf 16174817457) (lf 1144019866924826688) (lf 16174817457) (lf 16174817457)) (node (lf 193520556703776) (lf 7674728314962298044424) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522875) (lf 891813892027105312) (lf 3522875) (lf 3522875))) (node (node (lf 85232590957989897477251082) (lf 105564659515436) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 136347495694422) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860028488) (lf 7231844329804901122060) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3178857) (lf 909828290939273254) (lf 3178857) (lf 3178857))) (node (node (lf 12013887651) (lf 1116991671688069172) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 936836691275677728) (lf 44535120453641) (lf 44535120453641)) (node (lf 974931) (lf 7305631310497920057364) (lf 974931) (lf 974931)) (node (lf 837764098019508268) (lf 936857586492899398) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 319495) (lf 9328918614) (lf 319495) (lf 319495)) (node (lf 96768634470564) (lf 16643981408) (lf 96768634470564) (lf 96768634470564)) (node (lf 1080978823360086160) (lf 7010501413119470108680) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3293455) (lf 7305631313796454940698) (lf 3293455) (lf 3293455))) (node (node (lf 5436088337) (lf 1035933474257109020) (lf 5436088337) (lf 5436088337)) (node (lf 1387172460461703188) (lf 1035937872303800392) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8634112179769926238370) (lf 936823496263729160) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211591) (lf 7674737335355692335136) (lf 3211591) (lf 3211591))) (node (node (lf 2214846487) (lf 1116987273641558060) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 136347495694426) (lf 5033746499) (lf 5033746499)) (node (lf 62129856929895) (lf 765688909446594572) (lf 62129856929895) (lf 62129856929895)) (node (lf 3457393) (lf 936839988938145830) (lf 3457393) (lf 3457393))) (node (node (lf 11611185285) (lf 1144013269855109172) (lf 11611185285) (lf 11611185285)) (node (lf 119311039013001) (lf 5903588682303826657288) (lf 119311039013001) (lf 119311039013001)) (node (lf 2023543) (lf 936849887495585812) (lf 2023543) (lf 2023543)) (node (lf 1053941278180196404) (lf 7674728344649111994430) (lf 1053941278180196404) (lf 1053941278180196404))))) (node (node (node (node (lf 155659) (lf 15301959780) (lf 8191246189211708604484) (lf 155659)) (node (lf 12416589991) (lf 12885524544) (lf 12416589991) (lf 12416589991)) (node (lf 44535388921925) (lf 8191020976244990836744) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905708208312) (lf 828750302432985110) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1663115) (lf 136348770959456) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 900822185156345914) (lf 11745452199) (lf 11745452199)) (node (lf 16644776136) (lf 7674611221371986198536) (lf 16644776136) (lf 16644776136)) (node (lf 3162407) (lf 7231862355198526914592) (lf 3162407) (lf 3162407))) (node (node (lf 14161191059) (lf 6443155484) (lf 14161191059) (lf 14161191059)) (node (lf 1414162721943142426) (lf 9371999941716876279880) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 108203214782563847118798886) (lf 666609717644263436) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342673) (lf 972870989006585892) (lf 3342673) (lf 3342673))) (node (node (lf 1318945) (lf 12080300084) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 1117021358502264928) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407411994799) (lf 909804097522712588) (lf 131407411994799) (lf 131407411994799)) (node (lf 3539325) (lf 101166881767472) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597579) (lf 1080966174479351866) (lf 118760544206918) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 128656283091016) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 8781325793804024987656) (lf 6375989319) (lf 6375989319)) (node (lf 3187075) (lf 882806692101259286) (lf 3187075) (lf 3187075))) (node (node (lf 385031) (lf 94564040146972) (lf 385031) (lf 385031)) (node (lf 11879702701) (lf 900825485033406528) (lf 11879702701) (lf 11879702701)) (node (lf 105785658223678075989245982) (lf 101164197412872) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211569) (lf 8191120068630932701216) (lf 3211569) (lf 3211569))) (node (node (lf 86871553228934) (lf 1117018059967332380) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691405471) (lf 1117019159478976588) (lf 106115691405471) (lf 106115691405471)) (node (lf 57731273498697) (lf 7010456379322219577356) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440993) (lf 7453376408669798318116) (lf 3440993) (lf 3440993))) (node (node (lf 1335331) (lf 9371810779537410097204) (lf 1335331) (lf 1335331)) (node (lf 127007486189767) (lf 9372063008604333998182) (lf 127007486189767) (lf 127007486189767)) (node (lf 1657386792662138960) (lf 7231817312605183361044) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 6040027147) (lf 891817192172601406) (lf 6040027147) (lf 6040027147)))) (node (node (node (lf 9463472261) (lf 109960223260744) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 16643981398) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 6493974564656153624584) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293449) (lf 936831192845123606) (lf 3293449) (lf 3293449))) (node (node (lf 1695903) (lf 737308) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 1116998268757999680) (lf 1466419) (lf 1466419)) (node (lf 6778806339) (lf 7453376393276635529224) (lf 6778806339) (lf 6778806339)) (node (lf 3375425) (lf 999900283084193824) (lf 3375425) (lf 3375425))) (node (node (lf 102265185853578) (lf 11543461932) (lf 102265185853578) (lf 102265185853578)) (node (lf 175926222913568) (lf 1144039658134208598) (lf 175926222913568) (lf 175926222913568)) (node (lf 1630363545429098538) (lf 972865489837752332) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359083) (lf 101166210678822) (lf 3359083) (lf 3359083))) (node (node (lf 55528357404707) (lf 1026919677798563892) (lf 55528357404707) (lf 55528357404707)) (node (lf 57729259970569) (lf 114361558278224) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 720657311219318804) (lf 679987) (lf 679987)) (node (lf 1035922481624170540) (lf 936859785516154954) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 1368199) (lf 136348770959446) (lf 1368199) (lf 1368199)) (node (lf 96768634421388) (lf 131956697071716) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107619411) (lf 8781388844198808289288) (lf 6107619411) (lf 6107619411)) (node (lf 3326231) (lf 720660609754202138) (lf 3326231) (lf 3326231))) (node (node (lf 11879456909) (lf 1144019866924613660) (lf 11879456909) (lf 11879456909)) (node (lf 99517816152213) (lf 109957605965896) (lf 99517816152213) (lf 99517816152213)) (node (lf 13134604255219359170628) (lf 999873891047030792) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3342663) (lf 7674755349754201849888) (lf 3342663) (lf 3342663))) (node (node (lf 4228112411) (lf 1080958476085805100) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 1053968763756265562) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574799) (lf 882806691430170636) (lf 69826572574799) (lf 69826572574799)) (node (lf 3424627) (lf 999890383721447462) (lf 3424627) (lf 3424627))) (node (node (lf 15369281669) (lf 9371972909123995729972) (lf 15369281669) (lf 15369281669)) (node (lf 972891882211819656) (lf 6493884492663606050824) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8523800679) (lf 7453367392674450538516) (lf 8523800679) (lf 8523800679)) (node (lf 12886007872) (lf 7453376422963449479230) (lf 12886007872) (lf 12886007872))))) (node (node (node (node (lf 548899) (lf 16107044875) (lf 972891881875308612) (lf 548899)) (node (lf 11879620745) (lf 125357211287616) (lf 11879620745) (lf 11879620745)) (node (lf 1495239061920104516) (lf 6124994647185017716744) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826438225983) (lf 972865490508840982) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 80999653353768227677749252) (lf 1144039659006836836) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 1116994970222952506) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224209946) (lf 7010555456314998652936) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309863) (lf 8191093047033168429088) (lf 3309863) (lf 3309863))) (node (node (lf 12013756563) (lf 6443188252) (lf 12013756563) (lf 12013756563)) (node (lf 104466155454618) (lf 6443155532) (lf 104466155454618) (lf 104466155454618)) (node (lf 135805726941383) (lf 6051207673089068548108) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359067) (lf 972874287541518372) (lf 3359067) (lf 3359067))) (node (node (lf 6509830173) (lf 126455917625396) (lf 6509830173) (lf 6509830173)) (node (lf 125907571875973) (lf 1144050653250650208) (lf 125907571875973) (lf 125907571875973)) (node (lf 140203773452463) (lf 5682272796012252938260) (lf 140203773452463) (lf 140203773452463)) (node (lf 3441023) (lf 7674728336952530599984) (lf 3441023) (lf 3441023)))) (node (node (node (lf 7158066364012550996100) (lf 105562445021248) (lf 936859780147445834) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 704588) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448519) (lf 6272586614173472079880) (lf 14027448519) (lf 14027448519)) (node (lf 3293443) (lf 999900282413105174) (lf 3293443) (lf 3293443))) (node (node (lf 81605370723245044590002182) (lf 1116987273641295900) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607919) (lf 9150485886046581620800) (lf 132504104607919) (lf 132504104607919)) (node (lf 139652943691934) (lf 7453340364479616499720) (lf 139652943691934) (lf 139652943691934)) (node (lf 3375413) (lf 7305703374689027883040) (lf 3375413) (lf 3375413))) (node (node (lf 1543675913) (lf 1144040757645852700) (lf 1543675913) (lf 1543675913)) (node (lf 140200551866543) (lf 125351037190230) (lf 140200551866543) (lf 140200551866543)) (node (lf 66528037642341) (lf 7674539165976971395084) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375461) (lf 936838889426518052) (lf 3375461) (lf 3375461))) (node (node (lf 3422904355) (lf 8412616116499787612212) (lf 3422904355) (lf 3422904355)) (node (lf 1035937878814244998) (lf 747672312786239496) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507191877809) (lf 693635713455046676) (lf 132507191877809) (lf 132507191877809)) (node (lf 126450682527755) (lf 104465953521726) (lf 126450682527755) (lf 126450682527755)))) (node (node (node (lf 10000375941) (lf 9328869452) (lf 10000375941) (lf 10000375941)) (node (lf 1351106279510458404) (lf 15435874394) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62128917192777) (lf 7453205256490795139080) (lf 62128917192777) (lf 62128917192777)) (node (lf 3244301) (lf 999881587628425238) (lf 3244301) (lf 3244301))) (node (node (lf 1140957193) (lf 16107044892) (lf 1140957193) (lf 1140957193)) (node (lf 12550840499) (lf 9150620994035402981440) (lf 12550840499) (lf 12550840499)) (node (lf 15772459235) (lf 891787499989942280) (lf 15772459235) (lf 15772459235)) (node (lf 3506497) (lf 972881983854592032) (lf 3506497) (lf 3506497))) (node (node (lf 18143888236557) (lf 131952938975276) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624272048) (lf 1117021358502264918) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407411765419) (lf 7453223273088327909388) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506539) (lf 855775195645329446) (lf 3506539) (lf 3506539))) (node (node (lf 10773132750418740527108) (lf 98962489688116) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119310502125765) (lf 999910175803162698) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023603) (lf 828753600833699860) (lf 2023603) (lf 2023603)) (node (lf 12080021515) (lf 114361558171728) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 9740205138888510980100) (lf 125353654517850) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 131956831289446) (lf 4228259887) (lf 4228259887)) (node (lf 14564352197) (lf 7010510420318724866056) (lf 14564352197) (lf 14564352197)) (node (lf 3277083) (lf 792718203792261146) (lf 3277083) (lf 3277083))) (node (node (lf 14026940553) (lf 1026930672914726940) (lf 14026940553) (lf 14026940553)) (node (lf 99517749035156) (lf 1117002666804510792) (lf 99517749035156) (lf 99517749035156)) (node (lf 125909316706469) (lf 6051198665889813790732) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244363) (lf 936836690403262496) (lf 3244363) (lf 3244363))) (node (node (lf 6375858207) (lf 1035922479141044268) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 1144042956669141082) (lf 14161633475) (lf 14161633475)) (node (lf 110621361578709332299202606) (lf 999900281742016524) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3424633) (lf 792726999885283370) (lf 3424633) (lf 3424633))) (node (node (lf 8412526040113556504708) (lf 9372026952319524274228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 50032947060803) (lf 7453115184498247565320) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712130791) (lf 7674755343157132083220) (lf 16712130791) (lf 16712130791)) (node (lf 13422911560) (lf 891817186803892286) (lf 13422911560) (lf 13422911560))))) (node (node (node (node (lf 1335429) (lf 17046790270) (lf 999906876395864132) (lf 1335429)) (node (lf 101166882275492) (lf 136352327729216) (lf 101166882275492) (lf 101166882275492)) (node (lf 1695823) (lf 7010438362724686807048) (lf 1695823) (lf 1695823)) (node (lf 140204310388959) (lf 6493992586751244533782) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 95117487743109) (lf 1117019160754192486) (lf 95117487743109) (lf 95117487743109)) (node (lf 62126769446959) (lf 1116994970223116346) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332690034775) (lf 972874285662470152) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244331) (lf 7231871362397781671968) (lf 3244331) (lf 3244331))) (node (node (lf 29139004465171) (lf 126450683084828) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564735) (lf 126450683035724) (lf 1564735) (lf 1564735)) (node (lf 1108016365720846534) (lf 7453160222693544607756) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490139) (lf 7305766427282834440228) (lf 3490139) (lf 3490139))) (node (node (lf 6510092321) (lf 139650057355316) (lf 6510092321) (lf 6510092321)) (node (lf 47833655337027) (lf 8855491123045232099428) (lf 47833655337027) (lf 47833655337027)) (node (lf 9372026984762365821102) (lf 675621314945531924) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 98959536390155) (lf 972886382974910512) (lf 98959536390155) (lf 98959536390155)))) (node (node (node (lf 2483101701) (lf 105559559241739) (lf 999913473465630800) (lf 2483101701)) (node (lf 102816082649251) (lf 15435874380) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972619) (lf 7231817306008113594376) (lf 14966972619) (lf 14966972619)) (node (lf 3416479) (lf 8191210135125922136086) (lf 3416479) (lf 3416479))) (node (node (lf 1433745) (lf 1026919677798285340) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 1116998268757835840) (lf 106114751766673) (lf 106114751766673)) (node (lf 193520556818512) (lf 855758702970912776) (lf 193520556818512) (lf 193520556818512)) (node (lf 3506485) (lf 792721502327144480) (lf 3506485) (lf 3506485))) (node (node (lf 1269787) (lf 1144046255204073500) (lf 1269787) (lf 1269787)) (node (lf 1144019871287689374) (lf 139646433181782) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 13282196226605860044900) (lf 6272613637970259607564) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506533) (lf 828759099599880230) (lf 3506533) (lf 3506533))) (node (node (lf 15235063971) (lf 98961818484788) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 999876090942701580) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507124760752) (lf 6493974571253223391252) (lf 132507124760752) (lf 132507124760752)) (node (lf 136347495137291) (lf 936856486981271620) (lf 136347495137291) (lf 136347495137291)))) (node (node (node (lf 13221666949) (lf 131950724382796) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 17046683738) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595529) (lf 720650714149552136) (lf 132505178595529) (lf 132505178595529)) (node (lf 3162383) (lf 6493974574551758274586) (lf 3162383) (lf 3162383))) (node (node (lf 2214731785) (lf 900825483422728220) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 1035937872303718472) (lf 12550824083) (lf 12550824083)) (node (lf 15504007363) (lf 8191264170624869285896) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 7674728328156437577760) (lf 3195205) (lf 3195205))) (node (node (lf 1279039888305635340) (lf 864785692898099244) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115221553312) (lf 1144050653250650198) (lf 106115221553312) (lf 106115221553312)) (node (lf 130857655943338) (lf 7305676342096147333132) (lf 130857655943338) (lf 130857655943338)) (node (lf 3309935) (lf 972886382303821862) (lf 3309935) (lf 3309935))) (node (node (lf 12148056227) (lf 1144013269855060020) (lf 12148056227) (lf 12148056227)) (node (lf 119310502125705) (lf 1071978764957499486) (lf 119310502125705) (lf 119310502125705)) (node (lf 135255098540210) (lf 7674638249566820237332) (lf 135255098540210) (lf 135255098540210)) (node (lf 98965375369268) (lf 130856380727406) (lf 98965375369268) (lf 98965375369268)))) (node (node (node (lf 1138699) (lf 136347495645195) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 136355146301546) (lf 7449468971) (lf 7449468971)) (node (lf 1777861) (lf 8191102041038283653128) (lf 1777861) (lf 1777861)) (node (lf 3391773) (lf 8191210137324945391642) (lf 3391773) (lf 3391773))) (node (node (lf 7674638256168252833928) (lf 1144024264971190300) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622837) (lf 8855464086054305038408) (lf 16711622837) (lf 16711622837)) (node (lf 125909249589412) (lf 828743704692031500) (lf 125909249589412) (lf 125909249589412)) (node (lf 3375437) (lf 1071975469308297248) (lf 3375437) (lf 3375437))) (node (node (lf 14966595743) (lf 1116987273641721900) (lf 14966595743) (lf 14966595743)) (node (lf 55530505150531) (lf 1053967664244621408) (lf 55530505150531) (lf 55530505150531)) (node (lf 132507192090799) (lf 8191210129628363997196) (lf 132507192090799) (lf 132507192090799)) (node (lf 3187075) (lf 1071957877793341482) (lf 3187075) (lf 3187075))) (node (node (lf 1324114368157466630) (lf 12482953274) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 99740291179273090748661770) (lf 8781280757807751200776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1693419988264583272) (lf 8781587009179482718228) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 737287) (lf 8191291221909447508030) (lf 737287) (lf 737287)))))) (node (node (node (node (node (lf 286725) (lf 1106016) (lf 1071961172301643838) (lf 286725)) (node (lf 11879637157) (lf 131953878499386) (lf 11879637157) (lf 11879637157)) (node (lf 128656686538890) (lf 7305577260705321746440) (lf 128656686538890) (lf 128656686538890)) (node (lf 16712122584) (lf 8191048005539336503318) (lf 16712122584) (lf 16712122584))) (node (node (lf 1155211) (lf 126453166162016) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 7379562422871689527354) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 7231889363602151653384) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195173) (lf 118757591416858) (lf 3195173) (lf 3195173))) (node (node (lf 10134659219) (lf 136347495530524) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371814629418) (lf 9371981927318366765128) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 57731273252903) (lf 7674512144379207122956) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211601) (lf 7305658340891777351716) (lf 3211601) (lf 3211601))) (node (node (lf 14966579351) (lf 102266661453876) (lf 14966579351) (lf 14966579351)) (node (lf 11953940559313576148996) (lf 1080990361923141728) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140203907735727) (lf 8191246158425383026700) (lf 140203907735727) (lf 140203907735727)) (node (lf 3441021) (lf 118758665158698) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1597575) (lf 1026922978950807610) (lf 936857581124190278) (lf 1597575)) (node (lf 1400875) (lf 13422559304) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 972859992011096072) (lf 5302214727) (lf 5302214727)) (node (lf 140204243140798) (lf 6494019608349008805910) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 385041) (lf 1144046256076603504) (lf 385041) (lf 385041)) (node (lf 11216124826914795126800) (lf 900825483691229248) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232909938767) (lf 936849886690279432) (lf 52232909938767) (lf 52232909938767)) (node (lf 3506477) (lf 7231889376796291186720) (lf 3506477) (lf 3506477))) (node (node (lf 5838659603) (lf 1035953265466703900) (lf 5838659603) (lf 5838659603)) (node (lf 11732417495893935505438) (lf 1080989262411497548) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9076870067985174806694) (lf 6125012663782550487052) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342687) (lf 7305793448880598712356) (lf 3342687) (lf 3342687))) (node (node (lf 105563922088080) (lf 8486367063997741006900) (lf 105563922088080) (lf 105563922088080)) (node (lf 98531217821735768159698950) (lf 9150639029324633423974) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856913457) (lf 6493947549655459119124) (lf 62129856913457) (lf 62129856913457)) (node (lf 9328754716) (lf 999917876343980080) (lf 9328754716) (lf 9328754716)))) (node (node (node (lf 2483200005) (lf 1116998268757737483) (lf 1071978764487688286) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 15301640278) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1712209) (lf 693629116385280008) (lf 1712209) (lf 1712209)) (node (lf 3178761) (lf 891795196571336726) (lf 3178761) (lf 3178761))) (node (node (lf 1302663) (lf 13422362652) (lf 1302663) (lf 1302663)) (node (lf 16174686353) (lf 1026926274868412480) (lf 16174686353) (lf 16174686353)) (node (lf 1859683) (lf 972885280778911752) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 909828290536620064) (lf 3277119) (lf 3277119))) (node (node (lf 85232590957989897410068490) (lf 109962706092076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 139646433230934) (lf 35738356162593) (lf 35738356162593)) (node (lf 1925227) (lf 7305631306099873546252) (lf 1925227) (lf 1925227)) (node (lf 3228009) (lf 936849888703545382) (lf 3228009) (lf 3228009))) (node (node (lf 15235113123) (lf 1144013269854945332) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 999887086058979360) (lf 57729259986953) (lf 57729259986953)) (node (lf 974899) (lf 7453205263087864905748) (lf 974899) (lf 974899)) (node (lf 864785695783780396) (lf 999907981276201030) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 581639) (lf 125353654517846) (lf 581639) (lf 581639)) (node (lf 792728653582860428) (lf 17046683744) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131955422773392) (lf 7305649318299359805448) (lf 131955422773392) (lf 131955422773392)) (node (lf 3326223) (lf 7453205266386399789082) (lf 3326223) (lf 3326223))) (node (node (lf 5436219409) (lf 1053947873035026460) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461588500) (lf 1080973869248593992) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1876069) (lf 999917873659625480) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 8191246169420499304480) (lf 3227975) (lf 3227975))) (node (node (lf 4228128799) (lf 94564040491052) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 139646433230938) (lf 13356277955) (lf 13356277955)) (node (lf 69826572574827) (lf 7305703363693911605260) (lf 69826572574827) (lf 69826572574827)) (node (lf 3482023) (lf 8781587019075087368230) (lf 3482023) (lf 3482023))) (node (node (lf 15369347237) (lf 8486529193584326639668) (lf 15369347237) (lf 15369347237)) (node (lf 972891882211819716) (lf 6051162634893771505672) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8523817079) (lf 118759605043220) (lf 8523817079) (lf 8523817079)) (node (lf 1116991671687872523) (lf 972885284402790462) (lf 1116991671687872523) (lf 1116991671687872523))))) (node (node (node (node (lf 286731) (lf 15436144742) (lf 891820485338775620) (lf 286731)) (node (lf 11879637129) (lf 12885606464) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921869) (lf 666607518621007880) (lf 44535388921869) (lf 44535388921869)) (node (lf 16711876792) (lf 7305631311597431685142) (lf 16711876792) (lf 16711876792))) (node (node (lf 1155085) (lf 1035953265466703883) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 900822186498523194) (lf 12819226795) (lf 12819226795)) (node (lf 52232909840411) (lf 972870987127537672) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 7305649331493499338784) (lf 3211559) (lf 3211559))) (node (node (lf 10403111059) (lf 128649974693916) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276715) (lf 9150666034429723279432) (lf 105015911276715) (lf 105015911276715)) (node (lf 131407143526599) (lf 8781316788803793485836) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359063) (lf 765702103586127908) (lf 3359063) (lf 3359063))) (node (node (lf 53328528793629) (lf 12080332852) (lf 53328528793629) (lf 53328528793629)) (node (lf 15369543875) (lf 1144042956669141088) (lf 15369543875) (lf 15369543875)) (node (lf 140203773485263) (lf 936825695286984716) (lf 140203773485263) (lf 140203773485263)) (node (lf 3359103) (lf 1071957878195994672) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335443) (lf 1116994971498381370) (lf 1071975471858434118) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 131954818023496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 5903651732698609958920) (lf 7449731143) (lf 7449731143)) (node (lf 3195139) (lf 891813891356016662) (lf 3195139) (lf 3195139))) (node (node (lf 385055) (lf 94564442800156) (lf 385055) (lf 385055)) (node (lf 132503030849709) (lf 8412616123096857378880) (lf 132503030849709) (lf 132503030849709)) (node (lf 17047478478) (lf 1071957875511640072) (lf 17047478478) (lf 17047478478)) (node (lf 3244337) (lf 765699904562872352) (lf 3244337) (lf 3244337))) (node (node (lf 10134634630) (lf 1144039658134208540) (lf 10134634630) (lf 10134634630)) (node (lf 140200686117051) (lf 1117021358502264908) (lf 140200686117051) (lf 140200686117051)) (node (lf 66528037642343) (lf 7231817308207136849932) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473761) (lf 7674737337554715590692) (lf 3473761) (lf 3473761))) (node (node (lf 2617548835) (lf 900818886621462580) (lf 2617548835) (lf 2617548835)) (node (lf 127007486173379) (lf 9150666053121420951658) (lf 127007486173379) (lf 127007486173379)) (node (lf 1657386792662138928) (lf 7305604288900155785236) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 9328869404) (lf 936853188446388286) (lf 9328869404) (lf 9328869404)))) (node (node (node (lf 10000343173) (lf 1026930672914726923) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 17046683734) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418185) (lf 828750301493461000) (lf 62127843418185) (lf 62127843418185)) (node (lf 3326217) (lf 999917874599149590) (lf 3326217) (lf 3326217))) (node (node (lf 1695919) (lf 786460) (lf 1695919) (lf 1695919)) (node (lf 3959857203) (lf 1144019866924875840) (lf 3959857203) (lf 3959857203)) (node (lf 6778806307) (lf 7674737322161552801800) (lf 6778806307) (lf 6778806307)) (node (lf 3408193) (lf 101165808025632) (lf 3408193) (lf 3408193))) (node (node (lf 102264984453258) (lf 11543511084) (lf 102264984453258) (lf 102264984453258)) (node (lf 106115691389089) (lf 1080990361923141718) (lf 106115691389089) (lf 106115691389089)) (node (lf 1630361895557480490) (lf 8191075021639542636556) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391851) (lf 1071957877524906022) (lf 3391851) (lf 3391851))) (node (node (lf 55528894275619) (lf 1080962874132316212) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874249) (lf 999903578733396030) (lf 57729796874249) (lf 57729796874249)) (node (lf 13651122103079349665842) (lf 6272631656766815633428) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 1053936880133685292) (lf 111063023288394) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 1630343) (lf 139646433148939) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 136354743648356) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 6272640657369000624136) (lf 1728707) (lf 1728707)) (node (lf 3408153) (lf 7305649328194964455450) (lf 3408153) (lf 3408153))) (node (node (lf 14026940557) (lf 109956263641116) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 1117002666804461640) (lf 101716973625493) (lf 101716973625493)) (node (lf 13134604255219359170596) (lf 5534689831825006821388) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3490121) (lf 909815092638990368) (lf 3490121) (lf 3490121))) (node (node (lf 6375596059) (lf 1116987273641639980) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 1117019159478976602) (lf 13624729795) (lf 13624729795)) (node (lf 69826438324327) (lf 909828289194442764) (lf 69826438324327) (lf 69826438324327)) (node (lf 3252619) (lf 8781650069469870669862) (lf 3252619) (lf 3252619))) (node (node (lf 99517413499013) (lf 8855473082258443518004) (lf 99517413499013) (lf 99517413499013)) (node (lf 972891882211803272) (lf 7010393326728413020168) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8523800663) (lf 7674728321559367811092) (lf 8523800663) (lf 8523800663)) (node (lf 12886040640) (lf 7674737351848366751806) (lf 12886040640) (lf 12886040640))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16107266160) (lf 8191291225207982391364) (lf 77978150488493595035746308)) (node (lf 12416491657) (lf 126456722931776) (lf 12416491657) (lf 12416491657)) (node (lf 1495239061920104460) (lf 6272568599774962565128) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1720444884563640414) (lf 8191075027137100775446) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 81000833945388945089052676) (lf 1053968763756265483) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 1080966172667199546) (lf 16040583343) (lf 16040583343)) (node (lf 1558295504352788506) (lf 7305703361494888349704) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326247) (lf 738678306798600224) (lf 3326247) (lf 3326247))) (node (node (lf 14161240211) (lf 136347495645212) (lf 14161240211) (lf 14161240211)) (node (lf 104466155389082) (lf 131948912230476) (lf 104466155389082) (lf 104466155389082)) (node (lf 135805726941351) (lf 6272568601973985820684) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391835) (lf 792723701350400036) (lf 3391835) (lf 3391835))) (node (node (lf 53328528777233) (lf 128654940913716) (lf 53328528777233) (lf 53328528777233)) (node (lf 15369543813) (lf 8855473108646722584676) (lf 15369543813) (lf 15369543813)) (node (lf 9372026984762366017742) (lf 828744804740546580) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3506559) (lf 882802290967740464) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1089541) (lf 105558888153099) (lf 8781650089261079969866) (lf 1089541)) (node (lf 102815948431523) (lf 737356) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 6493947543058389352456) (lf 14966989007) (lf 14966989007)) (node (lf 3318163) (lf 101165136936982) (lf 3318163) (lf 3318163))) (node (node (lf 1187979) (lf 12080021532) (lf 1187979) (lf 1187979)) (node (lf 12953460909) (lf 105559559340096) (lf 12953460909) (lf 12953460909)) (node (lf 139652943691934) (lf 7674701293364533772296) (lf 139652943691934) (lf 139652943691934)) (node (lf 3391797) (lf 7674638256163890004000) (lf 3391797) (lf 3391797))) (node (node (lf 2214780937) (lf 1117021358502264860) (lf 2214780937) (lf 2214780937)) (node (lf 140200551866527) (lf 126450683035734) (lf 140200551866527) (lf 140200551866527)) (node (lf 62129454227529) (lf 693631315408535564) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391845) (lf 118758262505508) (lf 3391845) (lf 3391845))) (node (node (lf 11208532131) (lf 8486403092794760036404) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278150) (lf 666609718516678668) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175186128) (lf 6051252713483388846100) (lf 16175186128) (lf 16175186128)) (node (lf 126453166161948) (lf 1071961177267748926) (lf 126453166161948) (lf 126453166161948)))) (node (node (node (lf 11074117765) (lf 125353654517836) (lf 11074117765) (lf 11074117765)) (node (lf 1351106279510458380) (lf 15704342618) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553310987325458780586000) (lf 7674566185375712411656) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3260685) (lf 6051252716781923729434) (lf 3260685) (lf 3260685))) (node (node (lf 2214731789) (lf 16643981340) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 9150639008433912496192) (lf 12148170915) (lf 12148170915)) (node (lf 15369789635) (lf 8781541966586139164680) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 8191210140623480274976) (lf 3522881) (lf 3522881))) (node (node (lf 15944730714125) (lf 136350985551916) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624272032) (lf 1144042956669141078) (lf 106115624272032) (lf 106115624272032)) (node (lf 129207851638955) (lf 972867688861040652) (lf 129207851638955) (lf 129207851638955)) (node (lf 3162479) (lf 8781505954281794551846) (lf 3162479) (lf 3162479))) (node (node (lf 10773348923200854310916) (lf 1026919677798596660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 110514274869385) (lf 118761215402064) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859795) (lf 7674593213570546450452) (lf 1859795) (lf 1859795)) (node (lf 864790088797028363) (lf 1071971072872398928) (lf 864790088797028363) (lf 864790088797028363)))) (node (node (node (lf 13490004101) (lf 126453166162010) (lf 13490004101) (lf 13490004101)) (node (lf 7449485359) (lf 136354877866086) (lf 7449485359) (lf 7449485359)) (node (lf 14564352149) (lf 7231871349203642138632) (lf 14564352149) (lf 14564352149)) (node (lf 3293467) (lf 936849887898239002) (lf 3293467) (lf 3293467))) (node (node (lf 11879587985) (lf 1035937872303685660) (lf 11879587985) (lf 11879587985)) (node (lf 101167217803412) (lf 1144024264971386952) (lf 101167217803412) (lf 101167217803412)) (node (lf 15369781444) (lf 6124985642184786214924) (lf 15369781444) (lf 15369781444)) (node (lf 3260747) (lf 8781587015776552484896) (lf 3260747) (lf 3260747))) (node (node (lf 10805829787) (lf 1116987273641672748) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 1117024657037197402) (lf 15235375299) (lf 15235375299)) (node (lf 132507192090855) (lf 101164465848332) (lf 132507192090855) (lf 132507192090855)) (node (lf 3449251) (lf 891813892698193962) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 9372062981116543303732) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 7674476113383164837896) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114783975) (lf 972891878654083092) (lf 17114783975) (lf 17114783975)) (node (lf 1106006) (lf 8781541996272953114686) (lf 1106006) (lf 1106006))))) (node (node (node (node (lf 1597573) (lf 864793392365174842) (lf 8191264204709729747014) (lf 1597573)) (node (lf 96768164659336) (lf 139650862661696) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465227) (lf 7231799291609604079624) (lf 5436465227) (lf 5436465227)) (node (lf 140204310388927) (lf 828753600967917590) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 774698310208405636) (lf 1144040758518464614) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416605713) (lf 8855464078357723643962) (lf 35737416605713) (lf 35737416605713)) (node (lf 69825498701915) (lf 8781442887394336833544) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260715) (lf 7305658338692754096160) (lf 3260715) (lf 3260715))) (node (node (lf 3557007381) (lf 128649974775836) (lf 3557007381) (lf 3557007381)) (node (lf 35738356244511) (lf 136347495645260) (lf 35738356244511) (lf 35738356244511)) (node (lf 1108016365720846502) (lf 7674521151578461880332) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539291) (lf 7674701308757696561188) (lf 3539291) (lf 3539291))) (node (node (lf 87046201075363972919820304) (lf 9150422829054728552500) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630687899719) (lf 9150639028225121796196) (lf 56630687899719) (lf 56630687899719)) (node (lf 9372026984762097385646) (lf 5903651739295679725588) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 98965375057948) (lf 8191246178216592326704) (lf 98965375057948) (lf 98965375057948)))) (node (node (node (lf 4630585349) (lf 1026926277485690944) (lf 1071971067906293840) (lf 4630585349)) (node (lf 129205167022243) (lf 16643981388) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714443) (lf 7305604282303086018568) (lf 16040714443) (lf 16040714443)) (node (lf 3449251) (lf 7453367393773962166294) (lf 3449251) (lf 3449251))) (node (node (lf 1695889) (lf 1035926877187244060) (lf 1695889) (lf 1695889)) (node (lf 132504104607917) (lf 105559156768832) (lf 132504104607917) (lf 132504104607917)) (node (lf 193520556818464) (lf 8781505937789120135176) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522869) (lf 8781442900588476366880) (lf 3522869) (lf 3522869))) (node (node (lf 50031738724379) (lf 1144050653250650140) (lf 50031738724379) (lf 50031738724379)) (node (lf 9371810785588751483038) (lf 125351037239382) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13282160193960349040712) (lf 6493974566855176880140) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3539301) (lf 855785095410728998) (lf 3539301) (lf 3539301))) (node (node (lf 11476983971) (lf 98962086920244) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 999883787524096026) (lf 57729259987013) (lf 57729259987013)) (node (lf 16174940336) (lf 828750302298767380) (lf 16174940336) (lf 16174940336)) (node (lf 136348770959388) (lf 118760410644548) (lf 136348770959388) (lf 136348770959388)))) (node (node (node (lf 13221798021) (lf 136348770959436) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 15301640288) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178546321) (lf 6125057697579801018376) (lf 132505178546321) (lf 132505178546321)) (node (lf 3211535) (lf 828750302701420570) (lf 3211535) (lf 3211535))) (node (node (lf 3288473609) (lf 105558888153116) (lf 3288473609) (lf 3288473609)) (node (lf 837768498751226002) (lf 1117002666804346952) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15504007331) (lf 909801898499457032) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 8191237162221244547104) (lf 3227973) (lf 3227973))) (node (node (lf 1279039888305586188) (lf 8412580083304722071596) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1597507) (lf 125351037239386) (lf 1597507) (lf 1597507)) (node (lf 129207784521898) (lf 7453250294686092181516) (lf 129207784521898) (lf 129207784521898)) (node (lf 3342703) (lf 8191246172719034187814) (lf 3342703) (lf 3342703))) (node (node (lf 15369281699) (lf 1026919677798645812) (lf 15369281699) (lf 15369281699)) (node (lf 119311039013061) (lf 5460866824533992112136) (lf 119311039013061) (lf 119311039013061)) (node (lf 991349) (lf 855785094202769428) (lf 991349) (lf 991349)) (node (lf 1026919680415924276) (lf 122058139566174) (lf 1026919680415924276) (lf 1026919680415924276)))) (node (node (node (lf 106507) (lf 136348770959450) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 139653681234026) (lf 4228243495) (lf 4228243495)) (node (lf 1777813) (lf 8781397851398063046664) (lf 1777813) (lf 1777813)) (node (lf 3440925) (lf 7674728324857902694426) (lf 3440925) (lf 3440925))) (node (node (lf 1204243) (lf 6443073564) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 9150611991234194735176) (lf 16711688377) (lf 16711688377)) (node (lf 15369535652) (lf 7010429357724455305228) (lf 15369535652) (lf 15369535652)) (node (lf 3440973) (lf 999887085186564128) (lf 3440973) (lf 3440973))) (node (node (lf 10671579287) (lf 1144008871808598060) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 1080989262411497568) (lf 55530505183301) (lf 55530505183301)) (node (lf 140203907735783) (lf 7305793435686459179020) (lf 140203907735783) (lf 140203907735783)) (node (lf 3219847) (lf 972881984525680682) (lf 3219847) (lf 3219847))) (node (node (lf 1324114368627269638) (lf 12482986042) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 99740291233317385855918090) (lf 5534689829625983565832) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1693419988264583272) (lf 118757188763668) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 1106010) (lf 936853183077679166) (lf 1106010) (lf 1106010)))))))
set_option maxRecDepth 524288 in
private def p30982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46a607d91a7886e03428d2c2b301a1468e0678342a34316a422c519f8dc6191a3b4c7690db21b5c1a6519d8ce21b928cdc36522f1447688e80b4a33309e4882519781f6464a8cac6e50de71dfc379519381160a140684407811a101a32ec061016a19743be864700ea001c8845191858203428c7c0f70345102e046840aa31b01b414380d0a31705b404081050cd145f68be840aa31300e404c518781be109c8b95183883e01841b29182a30b01848c1c3c50745460606f842d0a0e45ca8bfc70508b145f601380d08ccf199c05a517b816a19743be864700e945e62a48400a2ef12ec83f51758c961c228b9c3c70c67018431951718cba02d287fd0ff0551442688481faa2d345a405a509380b6424a8b7c64b0d5d45b61a382a8a2d712ec22d511da23a07fa8b4c6630d8f1d6c3635113802e02d4889862e8d431c943505167820e458a8b2c28b0b41458e035818702591b7e3b786dea2c306e4134515f820e4512376c6cb0dd9197e32f80b4a22b0c1405a9115028141fe05a845b20fe19728aec28b0b6d08b6182822ca2b711b424e8492a2b312745c15157810608b28a7c5df229d1b0e3c286c2a2ab1d6c34f51538e1a1b2c32d46598d421c9432c51518eea1b4231ac7250c6917fe2ff87838c221dcc3c2878288d711ac25f514f8bce17fa38bc7850e2d1dd63bb87748ccb199405a50ab859e0b9234cc69921560a928a6c2cf05c7178c171514b8bde128430d463f8c7e18428a4c52b0e6d446e075911a8f1f1e443c79070a28f10e406846e781d21b9a87ec0bb018243f28a2c06b030a04aa8a1c0b522261a6a8a0c77d0d3144fe3b786908c971dbc325466980c602d433481288d831e44360513d819a0d0a89dc69b22460a9a329c77f0ca5440688082a6a273438430d50e98bbe43a289bd05b0e6944be84c84eea23f1dfc34d511da23e1a4245fc065225d194605a80970cba1df432848b181b2094c15346e7810e013404f468d916222fc0e889268c77159c49a46378dda02d431d86668c5b1a3434a862d0c6e191c375911c8cc3198405a4633816a1974330862d0c66191c373911da23a01d289ac0b507461984899c76f0dcd44c634a87250dd544be0d981faa25b0614895c06b026144a61b28487074d449e06880290259449632991238efe1ab2890c08d08660342334c669223f1dbc33046b18c6e1ac288ec0090745446e04390fca2331d6c33a50ada15a0a92887d10f0d19445e3be868c8ce31dfc33846e38efa1b8a88ac67122271dfc32f414d81120532888c107025519ae335875b0d25443e3be8646a20f022c883510d8c6e1a52885c4cb0a961916322874c8e9f1e4c3c2874ea2131a5405a86370cc9441e147824482a302240a85105836607e20a8c10f02a1440e1529101816a43fe355877d0cb943f602a809ea1f702f41a147658b5e19063208764a1f317b487bd0e10c310cf6044815086770cf4065833aa1eb15fc31250d5a1aa1b020e1c1c103861772724d0df097938867248e210a0a391a879c5f321e30bfc30450ef8916181a876c07907d143ae0ca84bea1d3438483850e7827e056a838c5e70c3518f631e878320e11ade3c286b68f0f1e1c83850e581f2069a871c5f1073e122286cc611098243643c150e18f1e191632287818f02184286fd0cd0e55190e39886430daa0d2a86ec19d0695436e3c38610a1b31e1439550d788da124a86ac7910d69425e17286b98c22425c35c50d3833243461a590cf8d9e433631e87830c21432e22385b68c03177c300476d8eda173a38ac7150f2219ea864c5f30c49431e07c835ca18b1e4438a470f8f221c3a861c315062e0b6c121467f8cfe43063bb86b8a17f0b2415a80d0a17b00bc01884e4a177071c148824285470a3c120419b8546066c1a650b9851a090a3b0c6170b5a1e3c3c88760a16f17f485ac4bd08d71dd43bb872c88c3118405f846aa16706ec0dc8318a0f70c5418c808b03720a3c1214b2d865e0c52595c36f20f52ca6046843b06de102a593c2f905e12c965928b270a5214d45964b27966214ac5954b2596522c9c2978b24a16333841e18cd0a15f0a9c856c68d21571df435550a9817602fc25850a7817e03340d143b180de0ec2852c06901e201ea851c6e921431d6c335509f85aa0bc284ec0c5019200d284dc5e109e642663088739212f1ddc3c341bd837606f42ee509580de10ec1d8509385de0492848c06f0c0e17d41dc508f80d203e41f2807aa11b16dc2df828b211711140685089886e421e0be84b08c1b17d43065085893e13020d5c0f100d20f8c03d41a5835602ec0d250838be6182a840c43708d141fe3be8704a0fb0a2c2cf507b811a10ec202507983d613fa839c08d06d241ca259c43500de0f4c1b383b2895f12cc06684aea0ef01a421a83db076541d603480f507c201ea839c4330809414e30883490f061e14367463f8f0e18fc35c87830c7a1dcc82950718bbe1842837c3f720db1244835c6110e2a1e443c05069837e090239bc5df0bfe13bc3b987850e6d419e12a90658c221a943b38788a0c70fdc24b50618a32414282fc61920bb1dc482dc7910f1d41662ef85eb0c01415e08b814aa0ab11bc2388034a0a718042e382e2a0a306fc1468204a09f1274826c46d09210f4622683d0a0970a8412a45fd8bbe17f2824c44f08aa2c821e8c39f07a1) (ReplayFast.packedGroup 6 0x49de2f38600a4eb0b141ae5273833a1312938c4d909ae00d28c8c2af232149be2c380d0a4db0c741a5526b8476156a934c6830c21499e26a84f8a4cb08ec18952638af216da930c7010e35497e15f85ba861b0b3c186525d8bc21e0292dc1b9048549660428083248d495e3ba8750a4ab177c2f292538f061802928c2b706a9493e2288416a49b020403f924b83320572924c7750c01491e265854ea48b01943759133221a198400791aca487021421587329cfb021c07580d09c7b0d9c1ea83b09c0f01640504e059c0a05ac71e4e059c0e38140b98e7c9c0f05c40b681751c0d38f60b7816d1c7949061b283c7247f0e8c8cfd19f00e948f60bb9056a47705f407c91a6a147018c2438767214604a291cc03f01be48de1e68074a46b136c2ac523384ea0d1c33286ad064d3b6e6a484131db548c69188c5501aa3522918c0dd01ae2fd2917c04d014148b614585b50872166a915c4db0b3948a62d285030ae144ee12681b12275489e0bd81a8a377138c8dd5225886e12da287c50f0a2a1772911c0f72443015405051fb82de47ea90fc28905951a7613c869c86e30dcc1b885dca22b020c13d9114a287020c13d83052285487688791aca43710d41d952198eae1c64248469d83660c14118869d227e466290bc5850c4544c689881fca42b0f7403d521388461cca908c58f0c45483e26a84f6a41b15e42ae51d584f206cc04180650cca1a848ea51b180d646c2905c0cb034148260678462a40f062419c5205865a03428d4c289031246a2845c1892115480e2cf859d2403136c2af51ff86c20e828fec57b01a147ee216878aa3e311148f851f988820ee28fbc2730a0a169c2b8508b852e422a8fac441076d47ce26a855ea26344c41d251f18c42476a8f7c2cf060d47b621a91e0a3d7104c04b51e9817a02ec19c51e7886a0ec28f2c43508c5478e38e8490a3c30d9c1d851df80660e62857c2730a0a169c85791aca3bb121c094517f8e6645fa8edc2970b3d47268e48338a3b31ae417151d786ce0ee28eac23106060ce28e9c5010771474631084b8a39f06f40fa51cd8c9601d28e5c44306ce0eca8e4c2970c45471e2838361074546ae21a83b8a3370a5c8c5c44301a144ee138913b045d462684c84f0a30f00bc08882f303e94616077809ea303020c12681b10d3145e607c81a2a2e3030c19c516d8dae0d2a1b5c36d06d617728b5c16f0e6544a639884bca21303e423147918e061daa3c6c1ff22620e8a348c0650d211a6613886988f1701948844789810a461a3c2c273230118b6033862c8ceb09ec33a422d810608b23bfc42322d51df613a916c8eef02148bc476f810a466a3b6c27f23151d9e21491288ebf01bc8d5475d884246123adc07f231101d6030807489e317842784141810205020fcc06503f1026603f8098845f020c11741438102050a0a3c081028d0e8e03383a2812b01fc04a43fd810a0ff21d0c06707410e9e03383a6874b019c1d24145810205120fec06503f907fe03281fe8253018c09443fb810a0fea1ffc08507fd025e03f8096813701fc04d42e58bc60b92173c5e305cd08c604182308803021420046038bbe180a279c5e109e513b62f084ec89df178427747578eee1db23a1c7770e851c4e3bb87128e731ddc39c46a38f0a1a8a33ec7850cf918c63b786308e8f1dbc3a347338efa45c2378c77d0ead1b663be86f08daf1b6436b46c58db21b1235fc6d90d7d1aa636c86a88d071b6434147318e661cc238ec7330e391c0e39987028ddf1ccc37746818e661a023a9c7670ea51c063b387008e771d9c39d45cf8f22173a3a6c7910e991d063c887408d971b2c3af474b8d961d2a393c6cb0e4d1c36365870c8dc31b2c37047258e4a1d723a4c7250e911c8e3ad87228d0b1d6c342462f8efe18ba36ec77f0db91a1e3bf86868c231e34308476b8f16184231cc7890c21173e3b585ce802f18e400b46318c62005a317c62f002d4716182816d04f60c9a8e1c28f0af20cbc124519980ca4662855c5e3215547062fa90eea177022c85d50b9811642e2151c08b054546fe07c9080880b023420240a5810e0292830c06d20c110260468408840b01b4102424981160922120c08b0481090e0458242848b022c1225069811641a2123c08b048d0ece03783b280f701a403d40a1810e028204fc087013d028e04380a2825b01ac09650578112415a0a5c0890295053e044814e876b01bc1da43b780de0eda8dec5f50c0d42561b790948357014c0d5505180da414234cc699045d44460359110a377138401a46a5820e04be035812e8d371d9c352412b80d604aa0fdc0650d3a07ec34d4dc79b8e05540a98d049b8f35240ab8dc6a2d309d40718347054904c60358179026119d6041816d060a19d40a05123a2461a6a194d169065146e60be81a2a36f17442af43b980de0ee28dac3d908d145562549105893a299a33ac675046142b60be84b68df7429c25b46c98af218a233ad1550ce91ab639286c88d2b1b2c37d4691a20a08a4856468980fe03641298043012907ee3b7877f0d121a4435681d703f614a41534635802e18d434a51b38112060c8d4412b82f204aa8d8c17901a144d61e19134a287450c118507580a641d28d7c2910b4143fe1dd845a816b02d42d490fea35b01940fd46638cc602d288ec065223946ae07d843501a1)) (q (ReplayFast.packedGroup 6 0x1a4819cc292066316a9c7c2ff035140ce0998c0c9edf40cc7b68f5f0a063dba819d38f20621414819538f8a0e1424823538da5421ca29c5c06f1f8d390e30d8c49a2521e5a426c3490dae1e62407c80f0be643c43f6c807033a1fb2407ce43018e02e42f990f103520324037806d00d2312462e8c5718a6141c4079389091611a2419c84d033a20ca6ccc13702723662721c0b90be643c4064848b08c6390a9c4c06f00da15fc2924e43818e02e40d493891c861fc29c4c06b1c9a04dc77a4e43818e02e40d4806f00d60f1c72181371dc94e1e1978358a70b07c494682f0a707134c291538184e61e2a316c62d23594dfe2eb85db03914df60d7937b850246b29bcc457239b4734384404d809a03a403d5377803e009c016803320aa12129bac44307654dce26d8560a6e3033405f81a88cef162c26d851c82830da420240958206055c0a14005860a093c04a8141000a004c32c40958cee44643508657045a001c04a536f891e051a32cc2710cb14db60b5810502514dae03181730cc94da61bb85dca6cf044c0965365887e15441bb840aa6c717ac52553618ea61c6a9afc74d0d69449e0359126a6bb124c38ac71502b94d6e2f98606a6b315fc9abc5f70c454d562f485fca3570fac8d583eea6a7132c276535186fe14e4276534782f64b0a2e4c49f268e17242e2854b0e9e185a9a3c49f254a4d1a9a7c4d309ed4d36049934b8c721c0420d534985b2048417a5347893e12429a2c56509a2152a9a1c38d072a00d29a0c05901494806046808b24014cfe7e18caf07823f2a994c5e326514a3e26584ef0e7f4a3c39f533da1820b8a99dc087011607c4135521d83c6099a8dbc1e305ed43d690e80749c833dec6bb824f1f191fee3fd87ea9a3f023404591b690e317dc87a4865863a1892430c86110ca127c4384d1b9c82347c2068d1a9c83103c2088e40a67317cc30453378bea1822401c4511c911fee40187fb0f452efe2f1880ba1be12fa3fdc13f10160314060808909621fec8ad849d0e3a2efc3b55335858a16fa999c4b10c514cc62bb85b8a65f1804996d3030ee54cae0f584f89b5336fc6d4815519f937062ef925287eb0fd46e087c290cf41644334da783ce099a688c08701160afc1344813823e0b921fac7eb018202dc0d187a305fe206c17c83f4898f36dc0aa8cf487eb00a400c81251b4a08a4988808d01160fd4409813f23e6157c26384db265621dc43a87dd0a56074439b43f5805200640928da5010e02246d3932d1a2204cc69143f387e60fd4889532d849e09440ac8e5d0426395a6d3c087011233c412782511b4e084c6d0532b8bd22042994c6b922994c9e26584ee9b7708a46d2c08b1b4a4c9c0aa81571b754c9e6d28087011633e40a98d3ca64b0fdc2a5532387ee1242990c4cb04524c7e1fb854ea63b021c0458268a63718e432085ac8ecb1d9431c53198c721cec2764da5810e022c0448d291cb605646d2530b8ea6153240ec81d06421fba920c4272481370604580871b811916322854c8b6318e432085b09cc30234045920c9b830adc1344d4383c609aa696cd2d261637040ab8d429a5b34b47305317a0d6124a98ac21506b94c4e1679096a62300a4060812c9a6b05640a98d34a61f1d5c3ca530d8af216ea6d5c5df0bfd34b66d581591a594c2e0a9815519fd4c2624f8822a60f016404f53058b86172424453038bc64332980c56f21f10c1e11487810d820c1a0e2c1c5038e177297fc5dd038e0c6297ed04f25f7127497cc7170e5612fa97bc08304e2199297ac4b70176119a8cad19508014bce07d8466a5e302142148732a5df09fc0ba8660a5db03640718be4a5d703b412f809e8c3317b430c52e981ee4b9e0bd80d0a5cb03dc971c17d01a13efe7df83cb1fa14b8622183b6a5bf0a1412e92dd8372090296dcd77008237a296cc05100f52bf629c853516051e3e29785330a562bf23b8c78f0ee113c626584f0a5af4b0c068808906314b56207840d1a014b4e1509052a4af495c2a652d181f203ac683519f88420f148cf83a4a59f09348ab52cd8a9244ea965c48f07f5196612780950cb2455a964c51904094b1e0b5810502814ad602192b4a2eb45d422c52c58a9215ca961c08b051e0342960c101020a33c295fc62f0c914af602f8034a57706c41289156a24709c4152912322ad4ae613881b1049a08ba95bc42f0a060e8a95ac40f04a6026489282a6a56716a415452b182fe4abe087812ca53310ec94c52ad83020c441478338a5570c4415152a98a9a4a9e18e822706254a9638e87970e361d4c2b3854b0b86185a951c0ed013d1b4686086d09f0308a42b38f80a543416c30b529f899213ba94ec7410e69225e8a584bf111f1cc43cb4885856e0d723f0c2ff0c1d1f2e0f182f08f6b159c30c45c18b821ed43aa45c18b821ed644286810f6a020403f819502b91a9e33e872a8b831dac35380850106170444b807f010617842f1888f0fc2135427c81cb03e209643e5529b851e0d0294cc36f07654a5e39c8750a52b178c31c52938c7219042d952918c0e174427c528f8d7e0b8a946c5d909f91e463c884188c7b18f43b99276a5170b5418c449989521262944c2950b414a1e16285b8a50b18e43a9854ea50708ec18c528189aa156293fc74d0df949f639584bca4f70e4427b5279893e125244bc54f112d) (ReplayFast.packedGroup 6 0x4d52a56c2c506a952ae3a38660a2bb45742df51658b6e45942df54a9833a4f0aa53c13d02b552961488312a34b0b1c8d254a38be6188aa50c1d11295527e2b185b6a93b015c052549b853216f29b4c37526d15266268856f0a95525e10685b8a2db0a648b6541fa83e090a12cc09304b11e460498790a92b015c0505493888e105aa48c1cb291f0a6413253558a564d52a46c2bb28f1522e15d90cb84ca09a42df81e501de0282272c56321950dde1bb84e4a91310cc21f85b6a90f072c1715485844a520e917826ca903513c20545bb886616eaa3fd26902b551f62ea8b2ca8f7023c136516d888e16fa3ccd16d0f3151e60f38264a7ef4fdc3135477863251d61898181029551ce265912ea8e312a4248546f83325142a36c5ef095244e2a35c195278551a60ca880aa8cf06544715465819a0d0259ac4a11669518e29a8537161551862ef85e113d54ef69de834ca4fb1c5c93e545f805e0cf2a2ec2bb04d9516e2f19312a8b317dc293544f86ee513aa0fc285283d515e18e90f6a8ab14ec2fe545381f211a2a28c49d1015513e1b484f68c5b0cbc316544d887e1672a25c53518055126269943ca88f06640af5445a4d2057aa21c4c90a524c62a20c2b7284550fe2f6856b0c2d50f62fa851ca877085ca1cc21904d92c0e2b3856f160550de2b3856f170d4e562f99216a16342c49ca4b4189522d028bfc0e722fd3efe7df8ca8a1ab130c86287288b7710fc2dd430d861a43548a65435837213f244bc4a10642066444b53dba7b62c22a19c5cb05c950c686082e4a85f15ac30c542d8ac616e2a15d0cd0ee6453aa14c6b905cd509e0f384fea84b079c27c542383ce09b2a10c455278549262f59248a83f0a442dc541d837e0a34124462d8c52189c2fb862ca8370f6429054198be6189aa0bc19915b1505615d85bea82717ac92954118bce26729eec199278538362948e0ca6f303849bc400584ea001288ac16d2229450e0b69142a30f041c8c3469981061a6232cc0d90cb14ace07392b2a5df019497752f5886e4bd28cfc0e1233d428e0b990a2a45310bc91453b3888e4f72807c043201d4eae03293b2a7130f1c9c45397a7564e5a2e4c5670b914dbe0b7936e95fb14ac57e51eb81b647aa974c28925d112662368498845b09ec116477f81ca1dfa3bec0e30ef91dde21587768edf109c3b7476780ce1d9a9e8c41f27a14f360c193cca81f060c0a553b180824ec2976c0df25d95036294929ea5930a54964540b81d602823adc0d50eb5502616a8312a80f060c82b50bb8aa642ea834c28d20d109668328258a80b015c0fa540384860a4414285bca80308642de53ff8a1203229fec29101a14fee2208e3ca7f300cc10253f78baa0c4a9fac1d104b14fce2f58daa84af419412b53f18bc618429f7c5ef0c2d4fb62fa90f0a7d7174c30353e98bb2148a9f3c2d506294f9607780a2a2d309348b4462d887e0a442aa859a8193032431653e3888a4f860c491d0a7bf14dc298853b17314f761e29008960f4f6c583856516194f6e2b5856716014f66269851ca1632c1485853a58632097483d539599d22c169d2939495f314a429b853516091e3e57f878f15f14f5e0d793d584fe07e2917c0e9245d4f4e26f8034a7a30d8c20683faa79f0c641a150b9837e42e21c2c04b079213ac1c253cd887a12d29e5c185068116660db82048b2f165c0678598a79308ec132507f84ea039c2d5907ea78f0204082816b22254dee284937aa0bb185c82e8600a78b1a3c8d653c3a1be13129e0d1570d424bda9dfc34d098a4ef639886d4a77704d465453b985420d32804d00907960f3481353b7842613e29dac13318414ec60ac93b0a767020c0d9862ea763035c04b538987864e22807c253013140268079008a75f06bc0fc53ad826e37129d5c3c1078e406a9d4c1b30f154e9e13c92baa74b0f1c1e2903aa74714149be48bf84f222fa9d0c25322014e7e6688cc7077e33a29cec33919654e6e2c48624a73333642088bf6a01f0f3c8075397a0160f348165395a04a0f3c8165389877e3312292c4d309f1148629285d10a41399600883a69a6334c473281571a8d34c60ac81531a6148fe2e685c7091145be2f386169c8f17dc9c44c2f8bce494a601c7830c05203e35b82e28fe31fc46018bdf02aa30023f8c7f117ca055c61747f182b2054c5f147ed802e1bb41d340c9802a001c91f406b80d645bc24587f080d7031c06480b90352203c03587ed272901ae037806b079e0f1472381371dd14e56037806918ba0f0c629538b899213b2915c2bf06b903268b7848b0fe20bfc40780690c1203249c583c5078633b28b7c80f22de48ac037806919ce0f14815522b8192181a8b7c80f088e1fc4037806907d9383639f929e906745bc153480f9c1a032440786068193032406388329c1b383417f880f00d6393c91580c7017206a49c8c1371df148ae0348ce69fb3148c91585249c1b203c70647618bda15ac3b04e0d8192031c7ec860b106717cc25b480f8192031c40784b71065306e0998c1a9b2f383409b81391b2d38366df81351c1904a68d6866b02514e3e6128133181120ce06380b9272a4e3c2459395106611fc9c84833a72e0bfc419539780de04dc77f8ee7078e1fc29cac48b019202e42318fd2a72704dc766483380de01ac72a8e451c2e0f1c419539180d6))) (q (q (ReplayFast.packedGroup 6 0x556aafad5d50b7157ce02f84f6a3d701148f54dcb85aa0bca6cdc3690069302e70a8dcb181604dc6cd55f1857e09b270ad5f1184e04e470a55f1826604d462c55ef851e09221bac37508092ceea6b8b3b09422d92ae0c5db0bb25702a9cc0bb2a7157b614b85a0abd73bec67481371ca157a6190834aabcf1354940855f0372575aaf2ca11093e284aaf1c5bb080d574e2df95d30b71571eae38a1cabc30c844fc4a9d953a128454c55df86ce534aaeecf911e4209347bf55db82261772aecc3c3079e328aaebc55f0afa0902a69c2d705b200d2929c5df29a6494a02cc0592309575605e80bf0b4125e64bf8979093a25c2ae9c43908c5574621b8462a0bf179c82f505d8bce4172ae7c295040957360ce844d09892d9e9a482f505ae00d2591cb2307ee2d9aae5c32113f93ec67d88f8b068e3b2a6efcca11bbe04e476055c98bf21772ae3c32114110436085810d0bb956be2f395aeab8b0b3c500520589aa50924e1c321285d26e64e1844d13710cae19592048f071784a1546018bc21e0c30055c3817a02ec1a055c186f2544aadfc367076956f6265854aa2fb10fc8be55bb84464b6410e55b98a5a2ea2adbc2f924e956d62f58b1aab670a241a055b1ab420bc2300c6010c0617ac29a8a4aab5f17bc52655ad85f60d5aa39c3350b0e18929b0c5290aca51ca831d36120c530be2ef90cd0ee630bc82c8b4ca827177ca0955aba17e0d72ad4c5e1101547662f091d8a9cb539427755a78bae11bca7b53d389ba4f4aad2c4a912d11cfe39f84f0aa6b126ca9a55a389e20fdc39a90c5092956860ee81e90069567e1a0829705261482924c5df21b6492452354c38bc2530aaced15308ad566e2bf93590b7246a42db54738bc243343c094730ec61d342d7824d2aed4f0613893c0ab33039c2d482772201565e163845f0b7952a622894a8ab2b122c5785261a4c21052ac9c3f728e156462f092d2ab1f2c542548b22ab1b122c9ad553da83255c4258517d811a45f2a1bd4372a7a2e4a377c6ef0e791cb639c872ca48f0fdc92352f9893a06742e2d2f9209d124e2e28492ab1711449e15589863a4b4aac3c2fd0c15561686686cf27714e369c684beab07127c2508b38ab0317bc523557f8ace55daabec7932af717848665579809a087aabbc4cb0a994bfe97f94d4a67b1dac86d871d0926173499e557585fe0d5a947c1d1251d55ce866880b0d9e49b23b4c7690b654c2e31c84cb26151b4636882e4aae343242229418aadf10f4258556da6c2152a8c5c06f231547660e891d8aad3178cab4556b8a5a4a7aab4d0cd0d9e0674405926d893649b4a0c556787ee1052ab2c2fd2671558e24e84beaac316fc10a83e8aabf0dc41dc555d8bc251ca82fd05f0c011b4e32086d2aab703342315559a5e603ec06782caaaaf033c1489332aaab044c09755538bee1892aa8c2fb2671553e0668466aa9b4334272c72b0f261392aa5c433080d55262ef942aaa8f04f418e93e68ecb0a843b245b1854216c2272c5ef09421392aa2c4a1287d550e24d831d283155062ea8608a90f0b34a43529b86324a6c18a553f854216baa9ec565171554ee1428312aa7302fc25b550d865e5432a9bc43d081554d62b18622aa67161422e85b6aa6317ac521552f8936189aa8cc4912a32125a85ad0b50c0154b6029821eaa5707b427f5257a4ae17f2a94d513062508f601281c9047a0342a69c5e729a5549e26b84f6935f114422a89aeaa4b113493e552383d60bd2a90d51f1b81546609e9518aa3f17ac4c649ddaa3e277424e89d2aa3f128424f89c8aa3b0d5c10983589807177c6015037893e15bc1fb9036aa370c5418b808b2a25546624d947caa2f02240458316aa2b11148434ed59daa3fec25d9000aa270b6c16e8034aa1b0c5c18a808b0baa5432a3ed47d2a0554461978356aa1f433436790dcaa1b0cbc861831705221892a85c4b12a1311143125507819e12c2a82c31321761772a81c32f0c4d54063c090c520c553fe1b4840a8b930fdc2e454fd84121822954c45116b549f624e927d209d44a63b584a122511866268856f25521862a7dc4a10bde53e687086168e9f0fdc3a753ef89524fbaa7bc5230a3e53d622183b0a8e311b4a3854f38d9e0d32a78d4e102bd53be2288093082d53b626984faa9d7178c867d0cf06993a2e15081931d1553a625090eaa9cf094c17354b785c61adc38852a186d210228f1c7810bda15ac25092a0973b1224389871896131dac25491e295f72c2429a853b15f52c265ce8539161118b631694b6901f1cdc3b985cb101d53962e3873ea9c706540ad54e18bc649a2a40c43329012cd624f8b34a9bf0b3484bc5e3212d4d4e2f09352a9bb12843a754db89be1772a6cc0552545535e254849f1689535618c8315051e090aa18c5df2861534e2f485eb16a553462ec8312a99f13640ef84f8a8634cbc86d85c72861078626c81e109f1533684a8520a9970bfc162821ca86b50d4121549986820c4a3a7d4990e9e531a9a9d09926a550d626c943489cb185c27284bca9831afca6054c98bd24cbaa63c56f0bda185aa62c4a9167d530e0e8863ea983171c17154bf893a2d32a5ec243062550cea19854aa913522420354bb8baa176428e54b98bc64762a5bc32f27ed52d63a486eaa967128430b5149899217a48a454b1858e16faa57d0cd0ee6) (ReplayFast.packedGroup 6 0x120466856fd810e0064045802b198220342758c6705fa084c13481f49127023466688930a522294b7c8e6111465bee42f83f710fd5be645480c50182223425b8cd3094221b2b7bd3390c120314061802b1a3e168410296f599ae141463c56f3818a030c9ad91bd0b415bc6b74808b191202346668cd70a92228ca248898addf00cc01882dea9b717dca6d56ed89aa00c411d926b23e65bae21f8404add3022c04691f2adcf08ec9e496e584d65b8e07680a0adc3078c13256df85a6047417256dd84be1b9ab6dd09928195b6607892d8adaf172c17156d5835e5b4e13991acada3132498c56cf805a0ee2b66c40f26f145be2b1916ead97161c2dc56c988be16fa05ac0e701695b1e2bc85b72d5e16e292bc4d10aca14bc92b56c582ee463ab61c2f9295951f60be817728f95b0617f9250a91f089ca4745ff8bc217fab12c2992c4904360868034ad7f162426d85f70a3d5af6197835490cb158c43256bb83a2203ab5cc5890a39477e00e91dead6f01540525609888a5822b5ac301043935860c18d60ad6701840318067184159d606f85ab2ce9067e25d819ead6314d449356afa94646a486456ad893e45ba85bc5eb093a42dab53c05723094c8e2369322ad3f159c2a6540f84760c5c1898115281d3c3626d8f0c9a575a9cb4f8d2a899b094c00a80090d1e194c343900f03ae13341be93188ec314a43b056ab8aee48d2b54c08b0522582ab53c1591a55349e0ac81531a4d5a9613f81fead47141cb33478d8a0e09fc3c64e738106020473953ff885e4ffa81cc0d500e9408e2cb859b088a189a810c29104913d8e21a83b68927127c82d90c50926185a7b0c37f09d93d667318f612042142481c4e639cc63d642818f629cc7141c28290229a5f34bc0ab81531a8934be69781591cc536be6d78d029b47368c67b56a19b5a05546e14daf9b8a05546d74da39b4605546dc4d2b9a82054c695569f82ae397a6dacdcd1a1a05546da569d82b2055c736569b91261f4c0e887e89c670a5c2ce4ca9995204dc7194e29993a04dc7145699805e0492b4bc02d07315a560868124ad2707141204cab891e32aab48ccd3091e3332b47c43d0281367609b8d9cad1b0db41cc568b838a0a8ab44c50701915a1e13f8732ad0b0f4c8f6568386ca109c1d156818bd6288ab3fc0bb019a1192b3ec43329fd59de00d96769b2b061c8954c019b2a04dc600567b80be00d41c7965c9a53020c0408d28816b09dc05a512383620934891567999f633d48c08cf8acef00c41cc567584e20aa232dc6e10cb559ce48e819d11c923de47b8537126523c647e88f3093e23c2b38d5c1062559be07881a8acdb44ac09780bb003601eab35c43b06de0ee2b34c50526fa1a5c3a5853eaccf49141d196658022598e00a878aacc3128446fc19d032a237aa72d4e5159e065447654e5833a064c49253c586d254da9d5d3ab2789203e40785c329c9203e40785fc9067037c4198074acbf107c22c565d80be07d2b2dc2fd03d65966aa082f0acaf14841ed8222acab0b542ee530fa61e186ab29c43d080959460bd964f81e2068ab26d57b0ee516ee2dd857b0ab1592e16285250b7e16e427c84ff087213542d095d5052a087c02983e100f5592618b835902ee582a89bd42f226e5032881c0e70846440ab12c4cb0e761d4cb1284eeac8f0afc1ac564580be35a26aac22704a23552985c5e12615590e28485051f91468607391a08fdb02cc05680ab0fd945ee030917aac8310341c251a781ea01a40c491a6ac7f022c14680d0ac7b109c1b283a0838f091412081c70ab147760b991dcac7703bc21980a1003e1012705cebb1d6a121c705563989aa156ab1bc5790b7154be22890d88fff15e42ad47f78ffe1fda40cc31d2a5d201e06f80748fff201c40c849d0ffd20660359413103158d60e58220ac67136c9354e17826a04e470b53938396087a71ace35272632aab18c555081558be0e8940cac5b04fc8ad562b8476166a184c2cf061158a61e09018ac4f04d40998c5c8b9f0b3c2e752bfa57e01d2b12d5770396588e1138264ac4315e4940561f857e16e2b0ec0a104d9586e935823b29a151861c8934e8c6b06bc31a93d6a56709dc959500f81b2403a919c5e328c10fce04283f283f709cc0fd469182ce48ca115c22b0d21539e86690db0d9e4304a73834cac330aec0f18224ac2f17cc3118297283158560f38524ac27013c03d56118bee1654312560fab3621c2b06c4f7299e4d0ab05c0f9228d19fe873867f215549be2c2926eac130a2c972560786660cc406846d18da257a2995c4d326551dc63b8914eac0b02f405f859ca73f032c066859c8a4f156c8348526a72f4e5c9cf502ba08240ac1e38ce6ac070acc2c185bcac03174c2ea811889af135c1c784f6abff02dcae9545f872e54aa5e7cbcf22714eee06084b6a6bf145c2ee520b8866118a6f3ce332776379a7c5c0bd24153de626c84f89ee709ac13682af0491313e226912884ab08a412a4c1b9b2e313c60d8c049e2b4d7c2a64f13873e2d72786c5770ab53c2e044808b063135566aa8f13049e3c2a6cdd45f048135ce7bc8f8b049e35ca6b4c08d1b3535860c483149aaf355c7b98d6904a23c526abcd57049a094c6b04d579aae093c78649438642250aafec5df219d57ee1428244abf30a14145855aabef0a14120555b8176)) (q (ReplayFast.packedGroup 6 0x216419787ee90b31dbc42bc0050fd7148c40d476f9022025606180052dd203142d0802b040a0254b7a4091800a5ba40488899012b141c04a452389a617d429194fd0a491c8610f85250409196699c80b70032196237cc21709f11bde10885228cb3085c03d929107c613fa0a2c0870116369a002c005028a206a1ccc5d527d105160a280c5018602dc00c807b07320bf4ab286090c1e17542fa8d1f07ca16842de821505e10e660a28019016e01ec06283992672182430785f51a3e0f948b24399828a006405b807b0052049424590ef0ba6347c24296f307c250020a2c0b7003205141cc935a895b33d42758d00828b4e9c25685f51a3e165c0a244ad8c0e02dc00c8399891601ea0a2c1450732215c294885c873302341cc88a71112228481b887a873314a444a88831122172443a41459136221c44c889f10ee172442c40218576099a002c00500420e640a28095818600ac10280c50182022c0448c6f186602542d0822d0bb24f3c63a831b17ed0256061802b040a023463d808b012a31fc281855d11310e660a280290182030c0158205073204b460a4399818600ac1028613018a03041cc84b118f90e660448c3302d6023463d8365084e00b400c8487091e12b4390913307420eec1df839918ed08b6046808b0abd0246061802b040a031404585470b42024404a81458a0e204204acc6f0a9231fa048c0c3005608140468e631021001606180c1011602240028091012a17549e740958122001406180c10116022404a81450a3902560028095018a030c046808b240505162ec93ce812b051404a8091000a008406180c1003200acacf83431a221fb49f6969b03ea21b42438c6a812b02540a2c005274d0256988802118520234611836501123044216848f010e2f84280809508020fec0a296fa812b05bc21686f50dee44cc88c83a3012a0efc5ff8c270902307a0a2c5f5011a308c0438be1005a00642088c1f21de0e62048c0050a020084033808d010e01f401680190116022440d93110cb24e9c70287eb18222f8460b8c291846123c13d842d06ca218461280910ede10041fd8c2d0a8e1044b798c1f07be0e62048c27b091e0c1437c86f70d2a1a8488c866726de051404880130459218603380db22691fae99b93110cb214040438029011602243f58bfb188a3244182827b10c21b9488f867125764b1c635815721263032430c08d19ba0d94213802d00320e8c1dd83bf073233223f5c48710c11966280808d011232d461d93a7183a32ec08290a287eb545c3fd40058042196440d808b01124ce4002831707e90016a0c933910e2022c0448317018200a40968501011a01f40458089000a083410987eb111a30d46458c8517ce31bc630816d084e06bc13f878a911b02340438089111a2fbc65a8c3b183a31d46328365020a09e40d98043275522360468089060a30cc620842706ca203440b85370f190016280808901ae22340028c95186e2fde18287ea800b140406b888d000a47043fa400587760f0c06280c1016e021c04481a908d232dc5fb8c4318ae05b40aa8004911b019c05b808d00fa022c0448c3519163214640842706ca05b413a866122660e8c1dd83c32102323232cc8930cb24ce4451808d0116320c652888d0a9232ba446c659011a32940448c3926721884655887e8fdb022c044928a8cb300844468659065e0fd232cc659112617dc28080c30182021c014808b0112312c3f6833917fa0c0c104820d04ce04b46098621287a175c2ec92fe9827004c0448c4d036230c46358767182531360458089186a305c64887678ece46749b74c4b97fa083406bc0c1010e035c5f692ed01ce43945fb40d781b2036c06b8c9b21ca31325fec5f717f92f9e06080b7010e022c5f580d70352312a3f6c65906ca109c03380c1010e00a4045808917ce30d45f587ed0c421484649820918c20834021812d1902305c13b93c68fdb022c32c8be7011230d40438beb06ca109c2fb850100ce03040148c9117fa08246308043025a305c08284870fda4f1a5f3c5f717ce2ff629185d917f91f463e888a1045220b25fec0c30182022c044831906712f9e043808b041208341338be717da318c3e1c2510f852f9e04387c3049e09345f346598186030405b808d010e022c5fa8c8b17fa31b41048c6927da083402181b104a20ce41338c9906061f1c32c819303423152636c08b011a322c0448c410a0201f463d852104f206cc31091fb19b92ff6046808717ea030406d923119b20d3c872488d9126228c5fe862111192ff6043808b0a42082410682670fa635545fe854917d631841298c8097fb2ff464f825318d93556046808701162fd46aa8c8a912717dc26d96b8911b4d6445280c5016e023490088a310fe2234233885f08a20fdc66c4021811a022c0448ccd191230fc449939d2402008445185492df2335c310969110fd4e9e06293ba8043022461f808b1912008401680191966546c182882ea73b17d430485f527da0bf4b7b8501011230fc0458c890186030400c802b18f2148c0d988bf0bb21a3c88f93a718ce07d41258319045a4e729d3c08b191206cc0448c3f010e2fcc06180c104a24e9c116830327395bde0458c89010e08341048c9704ce319c12687c29127030405b80291022224cb7b96fd05fe04b461096ff0352314ab7fc133180e) (ReplayFast.packedGroup 6 0x129483841918b5209dc073850307861084033801103220e9437591330e921c9438486610a8615d422d8325094a43a20c8c0110b5209dc0738503078610840338bb703221c243ac866108b615d425185ef064a44e20c8c015001200442d4827701ce221c153824b0a060f0c2108067176e192c89f8075235a2f7c67b820b19ea093467c90b90a8e48a436586f10cce1c1422d81910946202a443c503078609dc2d480e708421abc35586b322661bc438692b7074a48a42ba845b06be0d9425085471a0a54dc685487b99f609dc07383c527fe33dc43d8883841233f243dccfb1a1a140c1e285a901ce33d401e8075233e19343a494130a8521de0b0912a90eb4ac4678486d85765b82433cd2b1b51218650a83211405216e50b83211409215e4a2894312b121562cc82249087571c5424841908209441268d18908334541278e1c907f1464221829527f20ee241dd2d51bdd20d641a8df50822341a41ac413081a3412415c0e1239a209a414c361256d209e206965e90430a0432e481790ae09aa3f2d15308b11f7e13e92c48fbb0c640c083128fb3072c9e447d1aaf61caa3e7c32114011f3607a96128f9357e42be85b88f8f01ac25747c5833a4ef425f47bb832a2efa3dcc05300f51ede1e283bd19951ec61e4902480d739842bc96c72946126c03547ab89a24c923d2c88f21091e7e16282248f37524c2de409588a21312002c02900320014092879e800b1e6c3d28095000a1fb4416852f265620a23cdc7b10f361e7e43087a52dd21eac3cf479b8f620c0c3d288612676001404a96e90f3614bc99587b7113236ec3e647b3872253b23d8c02900321fbc09247a7832651fa3d2c095000a1e9429a88168f4b00142ef90cd0ee6219a3cdc7bb0fa2369204ac8610fb21f743ef80950fc61fb400285df0c721d4c3cd95b7108620ec41a883f2642207a3cdd5b70f8d025643087d90fba1f7c3f680050bbe023404487e30f3602544a487cf0f921f943e24095812a022c044885510421ec409f81931cb502560438089012602543d2882b032604fc6914095810e022c04a81931a791e96049808d010e0fdc0c98d488f371ebc3d287b30f4e1ee43cd84cb07ee08a494247e5827e064c1fb8e668fc7021c0458d428fbf1fb400285df011a022c9068f0d0aba21b42b185e72b6e43dc00287df0a56209c190883e8fbf20a419088408fbb1f643d58861000a00a400c808b024a1f7c3cf852b1e1a1f8a3ecc7ab10c200a400c96e90fde04943cf47b1904208a442d479f8fba1e7c3ec87e507ee1ec23d5c7ab023e21d23d8c08d010e02246e387b11cce056469947ab800a1eac2ef863f2992072c29287b68f571eac00285df010e022c3d994c30c7e1e6c010c1cb004121b6002889f0a5622523d8c08d010e02246e38db08f570014436887710f650c408f96e90f721e9c3d883f708a249f43d5487b8f5e21e608f943090ef001443685352862047c3d9486d90da21d6a18800490db047c3dd4861818202dc0d14857803200ac42b485da6c6370242cd26921cd0016002881a90af0aec0fa4491893a3922016c3f72ada1242002c005018a00b41dc8005018a00b48e083b0909709441278dd090470aec2dc48118bc2442a002c0050fdf1fb43fd47eb85fa4cda3f4c08d01164dca3e1c0390a8a40e43a5864e8837072c13343f58126106a002c00507ea206a3b7cec1026e38aa1fac3f50ede0304014812d016e00640448125034201c43e181350272380a3e1cc011b3d1b4616786d08f470f1c804476f87ea030405b81a10edd0fd606180c10116022487883f50baa17cc9e7476f818a030c06080b70f46449c3e1848b07f2023409a81391c2e3844707848f0edd1f0e0388e148f4700640148125011a021c04487a301ae371c3e187ef0186021c015819319e6035401c92410a02141c1028db88f87030401482ff025a365a3b7c3c710951a7e6de8d3f02ae3972263c4c71b41196669c8e5702ae36da1fcc0c5018212c20a3c199219d0256411822910f102462838cd680fb055c69d4005800a1fac03e80050186021c045802b040a051c1fc80910cb2084c4088861012a1f0c633850718bd0256644850718dd0246002807d028e5ba406280c30b42025404896f08cb3001403e8147018600ac1029339113a31cc2838ca287f3001403e81472dd2031406180c1010e022c0449441284a0aec2ec85d10b360c6419c86250edd051e10a821909f21744304881a828b178c829407d800a5ba406180c1011602241fa831d10ae1fec3f6807d028a0cbc9e785d521e2228c3f488a9113a178c9804145818603041a086591035035e6988dae80fb00140a283f510ae1fec42c832f10ba0c0c061802b040a5ba4060808d00fa00a40458089025a035c1fc87cd0d3e051c64b8c99190230dc6388c19084e09e40d9816b0f15051eb5980052dd2139c046807d0116022414d824f0542051c61a8c8b182e14f40b5842729551a7e046808700fa022c0448beb17ea2fcc5f18bed17d22f840d9842702d64e021fcc0870d3e0fe4430cbf30a0e2fa234fcc970a0e31c21fcd6b3018a030c046807d011602240a385030a0e31bc63d8c33182a31fc1278271084e05ac2cd85a32201051eb59808d011602246668c89187e31e461082790366093c0b581050f9e455c9e0869f07f244640a3485d87ea)))) (q (q (q (ReplayFast.packedGroup 6 0x33dc638816118d634140428c81018e343c13e8c8319fd3216018812e990709fc88e850125c132061ec8d0898fb07141244c7589b6155428f4c7198aa342c2168d0308523414635cc751a11319e059863319ee141c0ff4c55830e05f462a4c61acd63412319c1610c6633cc374817702fa05ec5ef8d0919e2342c67f80c70102343c67e820d0412343467d8cf501be09d401e8c670c2b0f3c30a463398d6058409b80c71a1203746778d0f19fa06140bf81870412083467f8cf11a16343467a8cfb04ea020401e863318c2319e6838c671a060f1c216917a98cf14641ec8f6298c301841e7842320fd18ce09b8cef19fa082467a803d02fe33c4040820d19f6061467f8275030e342c0638d0f01ba058406680bb0976341c63091690efa33e42d1905120c211a42808d03077610b43194c618d5e192c03a83bb2ab5317e07180df104333cc3748bde8d2709dc62f4615884645ea063c615018e343230acc7b1a11031e0b080cd0176031c67b82810a0a20846778d09026e33cc0bb817d02f633c49608d0b19fe020430a81ff223a1a4c34b80e121421b2c68391dd0aea340c2d191b490430a040b0817919e603746388820818f0184038816118ce031c13e8cef19fe05fc0bc8cf119e6020406e873319fa1aac6304c7b885e10942158d031a0e341463ac3d9212931c61dd83c7079a0f3c6818d0123da341a637c4870749319e633817b18db33cc09b8c6b83562f7a633c1ab17be319c0408cf102ee31a609b8cf298cf2f7c67f828302c204dc67e8cf3041a08240be8cfb1a1a33d468580df0b4e00f4218861526d645ec39283c7079a0f3c2ba8d031a02341c28084b298cb33ec631c20d19f931861068cfb068e317e2d382a884fb05ec62f40c7819a02ec0638bdf04fa0a0c67c8cff268e317e0c28c55986633ca61bcd091c7a340244ec06f000a0344961826f05260a2467c8cf719f606cc61b91ad0d2e1b2c8fb8549113a3412252c281083a110421a843b0aea342c6838d05079e038444c84a508b53136070917a98971464622c4430771310607b91b09873107c1b183fc981b110c2cd453f9a020d8429f4bed841e2f8467d46e9802606ae1088cfc80272fb40098c391a05004e6848c0d1a1606ac6808bed19ee343400280f100d2141c1df8361085a0e8c3759133221a1c2445f8cf90522004c67781792362582c21f8d071a0a2fa467d80e703fb16ac413401399ee34342838d09035634041df8361181a342c21683a30dd6443437490a103fa004c8ee4bed97da06ac6844bed9a12343c6228d0d19ee14145f68cf5095a31049be83bb0d2e1d2c29e85fb09192fb668680f100a24b6484783dd1a0e2fb46814c459a1a169c5f54c4199ea12b4b344c3b87760f341d983671a0130e668483dd214a007ca7a4c37800a141c2828d032336343a61ac28d19f2020c1438cfb052a343c031826f019e032c07384250b52199c36585750c261854094c4b91a1500360b88063001a1984334913f002646b2006c00d001e04a2618d1ad0cd64db2600c5a922fd21d604185191a06019c68680d3017e02ec05e80b710ea2f7c07a80f11832341c6798cfb084216ac138824d1802440243ac1b1039614646818d0d0a02034c05f803d078e01d492086470c9234148a088750d0e33ec12692b903ae151ca7f84ac90eb03ec68388750842109468185191a1d21d607b8cf301a602ec041887504fa343c2888517186230ce09b8cee986304b408895da90eb018409b873319de058c43a4c2d826e1d62614c4870eb13096371906120a2340c28083a5078e3432611c42322ed308667e820919e9307e2a38248983b226c67a4c1980d203cc0684c1782ce09d43994c15810609ec33040a9815202c4210841f084610946818d051a16343c046966b2c12165467d4c1384e609e467d919719f1304621c91d086d70dac95e4c0d81e246e2600c16102ca058c67792af19e12ffe1e18d0c97fb0e8c5fdc5071a192fde0b9816f10ea33ba5dfc0f125a22f7c5df803d17dd228621688a11a152fbe070807497db34240d58d0106c2343c0c885a519f6085429f4beb99f62fa610c8cfc97cf039c2d5845a97c7141c8d64be1832234325dfc3c5077a2f7c68481ab1a012ede21f8555080d281612682a68a7f140c68084ad077e4adca5a853e94074254681495981064ea24a1c0e705020f149ff48a7800a3432450c42708423414683808d234d227e2d3850504e6227c0418081001e33e467890af235a0c44147824b0d2e091436585470ae1227e13980650f16199488081ad03661c941258cf90ae24aac1518547061e5352410c505112a208244ec43b00de169c2828273258633e445f86970d9615c42a38b289137085c67e48879a0e140413988950cba108421284231a06343c685859519e604dc6778187110d2256001800f21e91656280817d088201bc28c8cf71a1a09cc00285952476034468380f117be0f3c44c88951a092266042841f0cb9225668680f117be146467b8501112a33fcb478d012d4a443c91c48958882222631090ac8b2b16544444891883e223684a8d04911305f422084b6910f04b49b381110a1d1d660968cee8947184c25b4191910e4acc28183c304ee16a4073842100ce2edc0c883a30dd644cc3a487250e1214fc2a192290aea116cabd87810f261d3492c8661064a) (ReplayFast.packedGroup 6 0x110c222843f1a06342c682848f26de0d940564511804600a400680d301c2034421c8d068803598c1d342bd8a0a3432154c00d225504a618a82488227144c28d85dc815b10041818c1e815700bc13780ab0552343c10280ad19de044408980ae815b09bc05682a91a1e00bc05582050b16162415e8d0301fe144400691dd02511446014826f0046003405682a91a1e00bc05582050b16034468685890a020af468180b30cda1bb425583c318de04a2255cd0725a203d41ffccf3074704dc5ef42bd81560af41548d0e857b00c462542a9855202aa056c0ab015a343c154c27718c902b6055826f005e081405684431a0610fc6828365088a342c21c8d07015602cc07f80310036008c01485011a1a0f0c1d186e50ce20aa4181951326de02bc08b8cf0855302b42c9826f005e00341248cf904f60d0c67f40ad815609bc0118029005e003406880ad049233e41388cfb055221d461042a9858e166a056c02904de008c0558031003600bca8980ad04bb0814057c51126bd02b601880290046006ca898303015609bc07f802f001a044c08b8cef081633c468282050a02146468183150ece474468540ab84de00c400d8023005200bc0068cf7050209fc13982791a1e33fc67d8cf901564ba460c8cf317be02b4a898311015e090c9d2919119ea16742cd803d0c3e09740898c3284bb140405385dd0a1e340c686924126ca3412057ccf704fe33fc05582811a1e02bc9f08d0a815f33dc13c8cf90502343c2aa8d050a8e09fc67f80ad062233c418180ab00461b7468380b301fe123c9b786790d2a10041ff836525aa340c71e8d08815b33dc1398cfb001a00a413780ab04fe33fc01180d104f233e401782a3057a0ce2055ccf704fe33fc137800d01560d0c1408d0f087e34142218d0306ca111468580230dba341c13c8cf904fe33fc05980ff06060c44678936f0ce644cc5ff8bfc81570a04687843f1a0a110c6818365088a342c01186dd1a0e09e467c827319f609fc67f80b3015e02b4055826f01fe00bc309858f0486092412e8303062233d467881af091e4dbc33986790c621c9c01e84ab17be12ec15446dd8502343c0068439182518ce31185d10ab114f60b48c22894b141414091ad0d2e1c3436584a4804b00bc00687590a0200941008cf6804b14f40158025001a18cc041808519f23414142843b0db730640688bdf0cbb03dc63446338502109407081ad0f1514f6015802502e605940b88d0b19e633fc22092e8870b0a042438509186109f628085190eba340a00ac2730dd233cc071844302ca01941ee80150a020ecc94c91f506be0d9c6828d0b1a024bc496a86db070a343200ac27301c606bc8d6868f221a1b7400a8d0b08464dac042888c802b110c84a93fb07623414680835f2c823432009c28b228d003613e8013002a341c0068d03019a0f2c61b4013802a341c00984231a1614f462a8bde8a7b00546838013083e34140068d031a1212b61ee90948027004c13ecbdf001a340c06680bb1a120f741d880c7803e01ea009c01319e6031c0408cf102fe30ca063c0151a0e0384063863319ee058413e865c8027005468380e1018e18cc67b8161002605dc0bd8bdf19e233fc040827f0cb9038607080e510410aa63748cf2818f14040068d03018e2f7c15482e187ba3422154c00d1a0603341db40c78a0200346818161019a0b8415483b325320d9c6828d01010a031a170c63304fa33da154c5011a120034681816107aa340401f917b010a3182063c03f22f500363198cf7001a33bc0c28cff04fe0054683817919e603940638bdf078a108406485091a1e0054683800d19de05e467980e5084205fc678808102c218cc67b8065030a33fc13f81871a1612ec0638bdf078a308c2d186630e46033406585010b3e184c255848f1a0a45ec0a0803f1a01031e0068cef018e59b20ecc3bd23fd031e00a8d0708420034677817f19e202040b0863319ee01940bc8cf301ca061467f827f0cc244cc1548d08801b005468384210c6633dc03281611a12076467980e5001a121c6858189030633fc678827f01021984899913f026e2f7c06382a987760f8c68691c71a01031e3198cf701764b64063400d802a341c0ec8cf301ca10843198cf700ca05840068cff030233c404082e1055219848998bff07490aa63198cf704e633ec0ec8cf3026e0aa2170c63317f633da006c0151a0e0764679842101ca18cc67b827f17f600320ecc0151a0e10843198cf7002605dc0be817b17be33c46858cff01c2121c3b6401583b233ec00a82a997d22f7a0ecc01517be07641f28d0883b3033405d8469002a2f7c3748cf301c618cc67b82731a1a01940b080bb0b46226c67a81d9035e41d403d84ad09fe007c42782a90d5e1aac89f8733235a319c28090771a050aa667980e30c6633dc13982a9032623d20ecc5a3002a2f7c83a8d0d095a18cc67b8cf5035e0a6410e801517be1ba467980e304e6343405d8d0100960efc681807b003e41dc28091ad0d1e1a5c89f86870e961abc0ec853d05520b842fd83450601031e9eb8cf4802b34343198cf718e231ac06e8cf302f233bc0be8d0b02f633fc00a8d0301be33ec06680bb018e342468783d90b6a11a200ac507078e121c3c68015226131ae638863319ee05846358d030a0e0f1cb33827d84fe09f467f4c6b8c66)) (q (ReplayFast.packedGroup 6 0x224433286b10efa33fc67e889f042e343c00a8cf4895b342404284ad1a0919a6687843f1a0a11146858bff06ca021403380e1083a008c00681bf19f209c45fb8661226630a41d0457599f616ac62f84430876343c6828205036e06fc67a92cd19f1155e1e78061010a09dc20e8c0122f64b5401b83672139100668493fb0e463404b35803f1a0a34346318cfb0b5620aa1d1c44718be221a1c2c4d509f90b865ef825d81ba33cc62f8cfb01c2341c0068cfd06a64392056c00d00da58fc67c864d0d62191c3788061000a03448c68295052633ec6878cff18be169c21592430d260c943ef40ab82e221dc677401381f6004a011c03105c2340c0568cf1022a045c011841d085e10b42138d0f1a16341420585510bba18749e64023870a342c00680232a0e1002011c2e11a060aa4677825d19ee0e146858023005202ac0b2817119e633fc374851117be343c1d1923b1a0e250c67d92e506a24dc21d1c0cf210d02ae1708d0304ba33dc1d18d0f0ce62fec055825d223a33da1d1c3a304ba33dc1708d030156142488e82e11a06097467b85090ac60e146858031004600a40068083010a170467c8d05087a102c06895390aae51621d1c25d19ee0e1468582e11a0600c400680cf0746020c0428cf91a0a0a442058d0f0972155c28494590b810e8e12e8cf7055233bc03180ab0cc244fc1d18d0f0522466467c43a385c2340c055850903fd09761548cef18da097405e83852372342a12ec0ad19e2045c08a802f04ba0e8c2ba8bdf05c2340c631887a84bb0974687457585c22fb46814511888a22221d1c3851a160aa4677802300520034683923b086e33cc1d180d08803008c014800d01a6038406884371a0d0e161c28cf7055233bc0b982e11a06121c0558c6319f633f462f8211041210045ef8cf5007a01d4327857522f61bb42808e648803084468683c717bd0e162008cfb05c2340c2888d0f0a120e141708d03055233bc07f828519f219ac8ee43858d5a0e12288c40119f60aa4677817305c2340c24380ab01fe0a2c28886690ce700c4041808519f20e9c68246718aaa4082200cc5f070b0aa4677817305c2340c24380ab17f60e121d3c43f2c610e169229665074d02b61708d03055233bc03180ab010205ac3398cf70db633ec3388c5f0a0202b46858487085a199c3768400815b0e1468780ad19fe188401486db19f61e34011800d18be1a44a9c80d0815b1b6c0568cfa8db70e1468782a919de008c014800d0516144436d8691870a343c1548cef02d602041708d0300c602ac20e843f088a10e43338d051a16341c3768365090e2ffc1d0467199f61e341708d03055233bc0118029001a02b467f8671083a1084450880701a119c667d80ad19fe317c1c28d0f055233bc0b5808105c2340c05580ff001a19a42438d0b23e230442df40ad8f1a317c1c28d0f0ce633dc1548cef02d602041708d0300c602ac00687670cbe1db434886710de6121c67c8d0b015a12c23b3c2e11a060aa46778023005200343b34807a5a20ffa3c6cc5f070a343c1708d03006200340678297052233fc67c8691085a109c6858d050816164425c4385870a33ec62f878c870b201c06782e11a0619cc67b82a919de00341428cf903660e142588d0a900f0b84681867319ee1424356878d85c2340c21782a919de05ac05580810ce633dc284911c8d5b0b8468182a919de03fc0118029001a034c07080d11a0e10dc2198d0b21463412339c02f0ce61ab462f8cfb0dbb0a1c10246ad8ce61ab41548cef02d602041708d0301561b746878cfd042234345ef850322e51e2e21b84b08dbb19cc01795ce8d5b0b84681802f085e573c68743a381ea0e8a339c6731a191a461548cef010205ac05580630cca1ab418291c50d220d140d28cf28ce704f41708d03055233bc0118029001a19cc14a86dd0ecf107421084ab01a11b7615482e1027a19cc14a85110a020aa4677816b01020b8468180ab19fa08448b98bde8ce75804a5d851d0bae04620d5c1ab19ed15d6055905119f2020c8bd42e1855233bc03180ab00620b8420e8441087610d42218d0b1a0a341c6878173010a0384333870d1a1215d41da83bb07aa340468685a5104d15d617084411a160aa4677841d02e610d468380e101fe02ac21d8d05010a19a403186670e1a199439284431a1e02fc00d8501075a01ec5ef8d0d079e169422d84a10ae90b8601882e10761128e403800703f10b861548cef006200343c58cff05c202c40b9816502d6342c6798cf1022a045c36e8cf70772128c28792d10cdb19b468744a38ce633ec0558031001a0ee4280850f03fe343c34b85a90d96128c2ba42e18f1633fc1dd82a919de02ac018802300520b841dc8bdf0a02342409b8e3d07b233cc6808d071a1a4ba401f80e101521d9a3c5c3bb055233bc0558031004605c41dc850105c22f7c68481371c7a0f646798d011a0e3434054803f01c219cc3b3c72719f633dc2d5851922f61d762de88148e4f225488e4673855233bc03180ab00621c9c1438289050a33dc67f8cf902e2020c339866101c2341c64083b08cd719ac45f4727855233bc0118029001a1b6a391c3cf1a191b761548cef006205940b58cf319e248f408a86dc8dcb318c67b46dd82260ee2339d13f23a622fa336c89d1a19144e68285012cd502b620e80ff005e) (ReplayFast.packedGroup 6 0x2f7c62f8061001a0d9c0648661010a341421d80d10522343c0c88501112a0eec84a419180da33dc15e85c08193009c68180c9076203240138d030876341404283b50a0206aa05ac0ab1a0e02b40138d03002601b467b8273002a2f7c62f8061001a020c0d9895925ee198428086a10e4a192c0588d0106ce032494c93750766341468780cf0a9216a405a82310ae60d1419091d519fd032600a8bdf0156341c32580b11a02009c68183d51a1102c601f83cb17dd02ae05680271a0601bc009806d19ee09cc00a8bdf18be018400684350162343400280d1052233e404180ab0cc225643258501247212cc68040ab8162009c681806f086a0034686800501a20a5c0558cfe816303240138d03045602c46828d0f004e340c21a800d00de032412e8191258633e42a4806d19ee02b40098273117e1a5c36585710b46119212ec0b11a0a02140d580271a060324115c5011ec506ae056801300da33dc1398c5f2239064667f8435001a05d40b38d0b19e647d48df8871096d03260138c811a0502c60138d032cd601b4058941b1a1102c60138a02815b342420e80271a0601bc0068c7b1a1e02b468584230852341c68283d922424a642c18468815b31ec68782a919de02c40138d030026317c00a93fb1a0202b468383d907fe165497040ad802a2f7c05880271a06004c0368cf7083e0f2c68283a32cd5009e011800d015a02c40968026815b00545ef801318be01b467b827317f608ac6864027802601b467b8273002a2f7c62f8cef004e1404686822b085a342c1ff80ad2112341a013c01300da33dc1398c5f004e343c284842f0b824472013ccef015a341c009806d19ee09cc00a8bdf001a343421c85070b821e243c28d051a160ffc0138cf9117e445c32392391a1234041ef8462804f5aa42aa80272a6d02b6009806d19ee09cc00a8bdf18be0f142108bfb019101b60098299002a2f7c0c882951a1e0974683806d10f6340a036c06d03220a54687801304ba341c1498cff051a33e41378c5f002a2f7c68683cf0502080c67a9299015901b60c882951a1e004c12e8d070b5210941468cf901060a4c67f826f018601b462f801517be008c00683bb050233d40db8be11a0634340d58d0b080214040968cef02e230d20d5c01517be018401181750c2a1ccc01b870503550a060418061007a09340d880750c8e19348a086b12572455c14082a5063e15a4399425d83220a3467c82951a1e004c62f801517be34342d3888319ea44ec14085470a921abc682864b2cfa48e468040ad836e004c00a8bdf03220a3467c82951a1e09bc06780c300da008c6828549015a48e4680805f006a0d9c1b68d030ac20f1c281820316010646036800d0322341c8908d05050e097468142878322341c036800d086a0a1a12ec1911a0e01b4006825d1a1610dc143c8a701a109760c88d0700da3434009801517be003400280d10872343c281827717ee1e220c8c06d00260a640068d0d000a034412e85751a060644334820484bb00545ef8d0d0026317c011800d050e340c28c84410876343c6858d05040204b412e8556850f140400a8bdf079e004c2d58c5f001a06446878445087e162c6858d0523061bac89986b10e121dfc67981a9068a59d41558cf9049642e2140c271140909760b98cee8027004c67d40e1878a2fba009c0131a1900966168cf280271b940098005001a14142838d0f1a060a2c8c540138fee004c6878005002a2f7c0068347004a33dc290828101c2464c0688cf905c20a2404188bf19fe44fc12e82a919de34240b88c7b0e4d097600a8bdf079a340468493fb18f64bbc6854025868e004c6878005002a2f7c006918d004a340c1038cf504ba0e92012c287000a008c006875f075e0eb468384a5006e009484e44a5802a2f7c1438005001a1d7c68383cf0b4a2fbc32687490a8617ec2468d08868f0d1c37243a5802a2f7c1e3803d083a008c006924100ea3414323843d0dc6342c61483a4868f004c687801517be003414080e1232633e417088bf222e191c1a38d03085e08aa1a3c01517be30ec00a8bdf00ea00fc6808d0906ce0f541d940e18502001400a8bdf001a033c20e80e10456340c3af84410876341c6858d050b4a0f3c44c84a502de05d40d98cf119fe33e418892df035e33d2115c3c70191038600a82e08027001400a8bdf001a004c1458d0701a2038420e8443087e11146818d051a16460c04286eb22664434920803d19ea081c67b92ef117e08ac67f8cf90b1e4b7c188830f274908ae00a8bdf004600349778cff185a0d041a88cf2835700d41b3836f1a0234141e48826802b2fac44d8d0d0456343c0028069002a341c07a800d095a10d40688cf5035634342d3826f18be1ba46798505035e46b4857913f049a1abc67c877d051e33fa115cd0d000a01a400a8d0701ea0034256843501a2317c14c86e919e60a54148829719ee33e467f8347113633d4b3c822b224512b600a8d0701ea343400286e919e601a40068d03095a14fc687843901a20a54148829719ee33e467f88bf227e1abc8b48c1c8a7f340c00a8d071a1a169c44d90750a7d12b607a8d0d000a01a400685070a0633dc6878295228d00560d58023001a1d641398c5f1a1a1ba46798165002a340c21083c32d4500563748cf302ca09cc0328d0d0b56317c2568d0907ba))) (q (q (ReplayFast.packedGroup 6 0x20862f0852d104120ae2f082e0905355ec3674821899242647b04815842616e2403d16f0b791f7e2f090d08f1f0adca3c478d8526414418947898f8e45923c2c1d11c190aae16782aa8edf3df46bc824f1f1d1a263448ba90ade2eba344c5670ad62e9a317cbad176615945d844cd8ede32820eaced11c7204dc657411d835e0194129804300fe1a3c26686530d0e18bc34481d505a6047484b477182d2059c3b8425b8126419412d477f8b1248d23b6c1e70a4a499c8d7948c89470bf425147678522167a339c6731082345a3afd6ef06e11d7611f81c88eb31284ad447279d36387c09b8c7285270a4c102472583020d02391c2fb0e451a9e87386a72ac51c8e17885d50c151bfe0d28c1a8de30fdc37846fd840e16e2378d0630a951ab635686268dd70cbc35695028dd3114494946e58842116232dc0450706196c04b46e38bc618e4308873b0d7e5b5c277442f80ce10ba36dc32122951b2e161835c8d6304dc5fc46ad86ae0d54b04862480df01bcaef4691998a103c66146799a3638fa339c08f1082386c1298e268cdb0dc41d8466b8526481a334c5f70c4d19768e486268caf09ec13f8e988c6f3a2469d82511d31185621984048b8b10a49654595816e03040d3457584765bb4a3b4573a35e57b418941f183e22d9a2b4cd5108223b82288ceed0822352a0bbc10902ee052a20cc419149d128eaa082f28833290453f8511094610642b483f70aea15cc5ca457589162bdc2b9c49d032a17122b4d59516f5106653f84a30832297488285688ae30dc41da456988da4c8c38c87170e261cac8718b8b089a0654261441994fe128c23e83bb091a4d3c2b48b2317060dfc2b884150832111c227808f01262e4c4bf83470b6e06942c0840729ca3b6a2b8c4cb0bea0eec37f86fd0e721d347b095bd0a6e158c3048b930b6e16e410680fb23ca14822b4c44d032a15a45b585e127ba4fb4562456987ee127486a904e8a23128c2ef8511171e2dd40ca90df2ac62d5a288c5110ad256d46e0456987ee504c59e451194ce128c0ca9413167a177c31c93c31b821d4c22385110b86152ca4f8b5a8aaf14e460140b983e202e2251c939094624bc265890912320fdc492891308da127493e802d088e11442b185b71279128e2b4893f121224641fb89250aae23f4a308913126a11b424e84d1094600b22b4c90912320fdc492848b11fa5494489455792122494226890912320fdc492927d122502e605c928d05e914feae58a0e8a27127c9c6451188a24bf458d44ad8abe12ae21f8140894b2cec5ca401180224f7c25285390a662e5a252d3df1742139c9ef95b8894717ac236904f093a1c643ba87130bfa140c244442f905210bc31b4401831221c21ffc23b04d50fee0f2945c874b15e431243a385665b2a1b6d60d299e49c49a1952a868f0afc2df431f8afa47f2170c19321a10af615c821e8557047c84b42a98bd617a459b42a58062007c0924297930625f42288964851b023421e92e28047008c6b58d59049a3592143c93b023e27ca140ce311bca04d4653427d84fa40f42d38fa284fb16942d48faa84f312745ad426f966e12845b0425d96c6560c5bc4231893e2d0a115c1772c9d07be0c1956e835708a41cf8f7683230afc1aa4171977251120b5c3f7254a12520a1c3f724c24c8a080d2812d1a1562070c27912b103266548eca81730e3c1cb848316cd02d62b196388167062425b40ad8476157a055c1ef02460bd2054c1771b36372c039c109029501b659d8616806f0a5c9734027820218d2012c04f2429002621180db081e123c0a1867922321a5432b83fb0012025a011c0231eea094478b402384a6093c7874015851616d4165401381ca484a008c78f15fa2be4587400f8b2e167c21f855e80070aa4677801517be31a4001801301ee33ec13a8cff04e233e413b8d0f04e633dc05982a919de00545ef800f1a0600443238c25090e14446854011802603dc67d800f1a06000c1398cf7177e3082007c00304e233e413b8d0f04e6418467b4003802602e4001800f01524b42007c2a919de00541ff400d85aa0bd2001c003055233bc00a8bdf026e33cc67e834f0349000e1548cef002600545ef80030cba33ea001c01301a600545ef8061055233bc67f81710006198489f87330c8e02fc0088d01001a33dc88e84a3004e140403980e123ae340a006c2a919de33fc0b8801517be018400980d300061ccc32380111a02003401b803d19ea06dc00980bd017202dc00a8bdf0046081428080351ad20d9c6828d030f123432006c2a919de33fc0b8801517be018400980d300061ccc3238023001a30b4679806d25a1000e00980b90046020c042800f19f234140018cf50372591468080110c8e445c0fc888319ed0046009801517be008c00680b125a20092001c299002a072c10f8013015633cc96880f9002a2f7c0418cf90022000c14c80d320a234342d583cf00ea191c371827d0eb902ae00a8bdf055230ca036c01517be004c069872300e9009e1548cef0956004e0138d03002601b42208bf71a1501b60138d0300260aa4677817119fe02b4006816b19e2022403781731a16422c33640138156341c05680271a06004c0368cf704e600545ef8c5f016a340401f83cb22f622540428512816b02d467c808b015a009c681806f002601b467b8273002a) (ReplayFast.packedGroup 6 0x5bbc3364dd1865e542ca814dcda80e052c16e950499af23eca2588f881530cbc9f38cd705aa0be4b5e95110f960ac40544c9981da028a3fbc7f719311bae3fb86ea8d131fdc3444beb8fee2faa0f9c7f703e524be3fb892e806f1fdc01b46ad8fee1ab26e3c7f7234907c63fb81f081731fdc05c4b678fee2d9a146c7f7051936f63fb93d2863f1fdc18f4dbb8fee44821b5c7f706d536e63fb96449b6f1fdc9384db18fee5aba6d7c7f72cf536a63fb96a89b4f1fdca944da58fee59c26d0c7f72c0d367e3fb960a9b371fdc9374d978fee58221b6c7f706d935e63fb96489aeb1fdcae04d698fee35a2195c7f7065535ae3fb94d29acb1fdcad54d598fee56826aac7f72a2535263fb951a9a871fdc9a14d3f8fee464a69ec7f725c934ee3fb92d69a731fdc9744d378fee4642699c7f71cf934c63fb923a9a571fdc8d44d298fee46ca692c7f7217d348e3fb908c81a31fdc06840358fee00d268fc7f720a907be2bc926b047617642e8920d063207bc3114d1d83260d3268dc49d08d5051e15081469a331fdcb078871018245c268bc5d50bb20b5c1d282a30ffd34563b9849b26aa4d645154d0f8492408414786249563436c24d877526b24d54558452789b6149a686c1d10dc5342e32096250b5d342651785351461341e6118521088219b20e3c28f038e0dd4b454cf3a41a33cc3ff4d058fee15e42db96371cc218cc2ac91a90ba20e92681c2bb2c6d31ae4498b2b0efd0dd62e9837518d64842680c5f7273533fe80e9013091e3a0267ec23b29a202b225bc0a52682015c1c24445888a12da3e2c8dd0f8a23ca67dc7f7237533e62c4963299ef1fdcad84cf583de1562369d3b90da654fa679c4e12ca502d611380b48c87190c2624cf18b124d5a677c31102991a463488bf099cb14d4b5d4cdd863a0d62229c4532225335e16a8c3099ab06742614ccb83d6499a662d0071eae141c7fb4cb58bb60bca657c48d019132ae1c89078994b0e449074ca3890e394a631cc631c7513b6264852909d932862f094428dd70cbca8b86ea993f2bd429b8b9099371c4c9824c99ac0e1ab23dbc7b719ca58a48134c958c5e401a549c5590abe0a44b494a91851e2dd23dbd3b30f6e3352546ca93151a11445484a93889a11545494c939b2a44b4a0c4c91a12a4a022a5c5650a9616b2646c5d124f5322e26c81b709f12bee207875a8cb33b3c71b81371959131e32c84c693bb27740ab81551b91277600181531a95249648a890d095224924eacafb173e518c5d746598cb205640a98d24939727744e589d4990735dc0ac8ece99030f5cadf4c6f98de01ea63dc623068531c61b383d718df02fc1d847b1877e1ec2636d01b205a0ef481d4c6981ce31a2635c43d06e931a60728eb498cf3b346ba81551cf10cfe06087ed067d319675e8d6b02aa39d22b4c5691ddd2d862f58b60883f107c207845722a60262631d001090e3fc2630c3ab297519e668d86791a3a104c72544b98c4a12e222dc4250b52116a62fc0f706a20b2a62ac5e924ad312e056843f24d530ee14c87d8986f138c11c855a986b08ec13441fd81ce0f240fe4c33810245aa4f2c1af17c5272e4f284a913952e0ea628b8295d7127c24e8aea8a9710342a54c31865e0c4a086c06300ca3892034c069009e0432616c0d92301212e425800298532eb45d9852917491a2631296090c4d020e04182710cc118be344862e83e707cc0f093428f331e64a174c258bc21842611c5d50bb2147a610c52d09923d8260fc239039130762f6849f0c35304e0c1814c982311442d9441b811e106a600d00f224a22c244cc53911312ffeb4e8d5102a634da5fec0192d2d2fee86688198e561b3c0ce90dd103212fa5fcd0730ab12fde0f382bb09fe16fc570826c97df0c848684beda45e099a0f9c1f309ed2efe2c6923483e749c40f984fe91872efc4614beb83b6079401a4bbf977e23125f4c3bb00e92f8629d8c02930f0c844c346d1823e1b425efcbc321a12efe19088d897633734b138e1895a32b4475b85a71ded2b462d585a51d7d2a7e7d78f890b523eda368c1930da126964ef88bd0332269244acad1153e22545d14b9d835e04749ea4ac991362b240c9891e972f2e44a0b893a971f57141724b7b91ba06744794b79a0a2081414a963890c321845384b758baa176c63e4b63822a053a244c46d095212225b0c5e7149d2d5ead78a84967b11b45ce9322828712742268142966f2cec5bd4b23aa2e430a01bc0f9006d22560ce8894960317bca5947b787861eda57ec4252341280e501887092b3032c4ac41d98842076200ac0fb00292be601c903895e30f943e6417f80fe34a20a8c17f02a12b860778e06847b0b6c11e463f8bc618fa562c4252b31281606c92b49407391cacd49598662555a4a1c01b230d24e65708af109422bb2497c5590abe110c9fe485590aa088a484c5df0bc6276a47ec3db0f99229e1398be2914303649d0489f8522155492d489d8ba217642b8489b832a067447348998bbe436c6d587390b864d4244ad5e922a249da377c199277d0f4637783d091231284721488d8bc24f0a444d0cd08aa1cac98d95350979221e2b5931a91070b24b64487b8bd23702235c46b20b121de2fa852504124e0a43ac3ef23ae0fb237dc17d0df5213e09f9316908317d4269852529fa53da01bc439006d)) (q (ReplayFast.packedGroup 6 0xbda69dce171ab20bda67bc337066a34ea37bc6f707d12c9e2fb847105f22c9c17985dd03d2396a238c2f90bb611c42378cf6a1eb0e1c60150cf870e36aa708c2b704492eae78b90c28a6708047084387870e14cc8678535249114ce655853297472e8c2958baa84c7098c95150e787560faa86ad0d50a5e5ac2708c2370391254e7088d1e870f54841c3852f0a6643d48738391284e254a87ad0e728c214ca873c3870a6a402643c88d0870f40241c389cea1bb2dfc2958b86a1ab24cc295892a92a7177c3b588d314c228f44a98a7314aa1c0c1fb94ee870f402443c88d4802f005c370838698f710dc21c8c7aa19f402442e50c78722509a708c2371c21430e21c859ca17f0e4427f50b5867606940c550a3966a2d7a850c5d70bb2174408c8187830e0614313509d813a0fea6d1c2bb1b4621b272cd22f043d368e82881e31f1d076e00e81db2c390526018801b1b4e3524119814901a1216e42d8a789a4f0b7419b8149063501f66d18d2700fa3962804d00920bb37045a0c5e920b909be137849f1681350e2ec82d705b2350c27b509994e214ac53c508f858a423611282230b320a542dc508b87260e2c6b55089858a52b41ae817b0686160c10196572c05420631e8a1e9d4b08a4752472585aa427c83b872520f541de16a909f24b60c4a838c0cb048641ae1969408806f16e41aa85bf006e0d72832c3ad09613a26a098a4e8f3715243cd487b823e0b9a403d3e51d1114ce299880710f628aa831d55b1b3d418643681e305764144abc826c8a6714cc4038dc120bb17ac5244ecb9d960992829cda12bd9404e1d18204900f404cb0a8806a07303ac1344cc19982574a403d0392026056c2fd8aaf0bbe231c5138a330f02416c8298a0b0332201c82ac49f1449414eb0f8a250ac65ab2809d0392026177c3b58703145a251c51788c71442289c049924f07ee2892809d013207214940e5934f06f6177c4a388c71442096c8b6934ca07314ec804885c9b9b060c6e64ccf871e0b5c70b4cc181de09a23d1c7a3271233041e48cce9f8b576465383c71f8940de0268224a04752fc5b54d5f87ee08a40498d5ea02719dc0ad853b0a724024a098b48a01319dc0028a029f7b35640064fbb86863ede05e82032b753eae6de851e9def13d477b4fa3817e0b2a7c7d483043d3e2662291f90c453df6b1c91f31eef163c2024f7589a64e0c1b394f69ec344242df4f57a99e07b401a4f17817a033c2334e85a5e6431c23341f19c2e07c26c8cd911d0a055477c4f0f832659ca77bc4750bb93b6eaad90e49d9752541344ec1893a2e2a0c8d61f068e00dc0c84eb98bbe434274cd3410dce028c05283e92b2e007c6224e89a6821b9c1f74e81886e16da73ecdc7043d201e2ef90cd21b257f43c984470532201a5afcb8316bd39e668f85dc9ceb0e4c1f7804f0909399e22e845f01a1399605785bc9cc708dc1324d2b9a5616da70bc1231c2d39767188137194d396e0908dbc80bf017ca964e47886a19b270dc109029d273ea0989ce9c2f048401a484f88da12a44274d15894234526e8c1cb0c7d345682e85a521690af603c82bc9a13529c18a446b894211aa67ac195012933ce1958da699af0b5417c87ca956b2ad45184bfb8aee4a1a572d6c32b6e2b8e0bd90fb03452ad60ad863d14652ac649c849f09522b8a557c15b146628a468495488b17162c2c680d091eb23d45054aa98b563fea33bcb611b8110ee2c58677087648d247ad5e11465056e0ad85f321e223d21d2c32f074a540c6e890870306591ca864a8f838a091a543d2b127cd27e60498170838f15e40e383a491eb056c5148a0b0be6386c51348dda6b20fe450148538af20e9436485d50ba233d418a415b82b628c2428d6470af21b24844925e82b7056c51485df118e289c0ca90cd1a2a202a38ac3f725f90ca65188a290bbe231c0ad8329155a0654558880a8653056c5148329118d125e38a8496865317840c990cd21a21dcc18e905926aa21c457241c7838e33ca0adc851065228a42f088c7144e262c0ca811f0c221a0c0ad813d10a627e4a6f8b2c90a7047c9894851865255445594735a0461892334c7350e9a55da225c31d0cd10ca61948aaf11ba2aa455681950bc2202c24e8aaa865328a4194844b151e289a225c32917f628a2194c8f514522a1c55a86130bc20c0ca25876b219a214c4288af50e621b3c0c993dd21d6434c0cd834d089605d413a8328950f2a1c99c8ab2951f06645474bfb91e62dec547c5e12b52550c86848f5951e23d255ac85d161d2ace5148d091c8d2a3e2f08cd6950f2ad451485e105fa2a1c24d8e1715652a1e3b5871d151e23745438aa9155a58b45554a8fa83217cc18e8a8f17f6262a70bce17145d2fee167878121a2425c3608b7b02a60c22547cbfb151d390ea838338956b2ad46848a28956b390c2f08ab49c970ab415c80d09c8f390c51896810bfd390e6018afe9c7f40841344d6f86a21a226b6ccfb0ac12fd671f8bf5081e10346b64bf59f76104c6b746918d224e64206841317e938fe6b88fcd08223ef271dc2711e7538ae3fd8da09c53189ca8a86249c4f178c8354e25893a436270ec49d1005386e2f08bfa9c2f289ca548a209c2b38a475c4ab395662a9c4018aac956b300c55a8b0f15be52a457a4e1184024dfa703c221043a3816079807a9c07) (q (ReplayFast.packedGroup 6 0xc455a92df11f22ac6b3f8cc694330e6424182f293ab281c39180b3241e275417882f7044a08843f785db05ae2ad409182b105862554102851b212a100c23287a293ab07744ea87b713aa088c0ee81e90166483c50387231f6e1fbc23889550a360fc484a889308c21e8c5578aff15d22bbc58985e108da2c2228dc4db06f2044c28d8af705aa5a4c2b049d583ba07a4059920f0e460b0c4ea808d212a255420184650f462ad24eac1dd03d2281c39180b30fde11c44aa84e106f228644ea95f705aa02a4ae44a1989c20de491a855f15e60b54afb4a0783c63842446ca6f11ae29944468a8093ab42546474191832248aa391c60922fe183a17dd09525c24a02059c0b305ee120c05982f113aa427c3fd85d905f61c8c27e8ab5272e4cd4aad843522f2359217dc2fb0919275605982f105ae0bdc091909f0ff625544ea848106ce333c39181ab156927560598a190e460bc423085d909fa2c0a059c0b30a9356dc16290a71ec10ebe2fc965481670ebc50c80b303d611840088aeb19d22c34adf8b04875f286430681eb03d2077487a8461075e1fbc81b895506ce42c40ad8aff15d22bd45898ca90eb10ebe66b8a1908c20ebc0ee81e918f20bb411187ef08e2281c4aa8cb502260de21d7c1dd03d207ac30682c30562081c12187ef08e225547ed83af05e62c9c24189d5156242545798549156a0f345834a19891a02ce2fd8345016628621adcae706b52c360ad8597208a29ee53d8b0c95d72bac0ad8939095e410265ac40718ff429c1ae49559ad6255263cccb509093136107839881ab31348bd80d51ae102460488c790a0631fa0eac1d52c861c9a6b6c58b040648d420180d0998f119421c8dbb018a35b2647d2e10ac131f62db920b0ab12bce57992e0969f003c2ad4a87a25a2a1a5a4c29104812c462ad855d011a33ea583d01b202a0f3c66342fb85f65962581cfbf15692bde28c92e0832334440c84af3a9ea14541b840918a0a0242575d01b19d24e5c1e58f6320752b9e05e80cb03450ebe2ea8c23073242241d7859c95631374290944d06f12a5e05080bd18f924e6558893915d62bda01dc03b0072000a2a4cc8f19d6152466d4a7b960e44f23dbc22305260d523d1c7a30f6d29ce1ae8ae306a925b696c807b02460bda47ccfc5152d1b2e88d86cb013d09e60d7811d2da506ae23090b081670bec0d580b30c16420c2fa85971fba2c1c13c40b3a7da460c059427995e62c4447c8ae7032a2c0c53d40b38b2e25b45178b0714460bec81b8e39016656b485386fb04f102ce0598a7304f33f841db84871f9506ae17d860f2aa209e40d54a97995a3f541e28fc884f355449f6859712da0bec9f682792b5a429c1db86090baa0bc417996d90902461a4b6c2fb232109e69f682fb14e60edc30485d505e20bcc0f48481230e429498a425d8fda0b546e58a0722dd091613c825c83574fb4b2d8cd703562d6c5a78b4912da15bc2f0930b2602089c114831d28122a5a0d5ccd727da0bec88395ad06aa429c15883b720ee09140d5510799ae4fb417d9107232311fc6e55107a20e29cc1db81aa940f176426e84df12ab385c17941ab940e29d40d58954a31b47d497094a2a31744b46ca8626a30f4cfc2b2856714f1460eb2d815aa3032e540ca893ea27b2c0c5884445a73e11125e0c44d166118ee2b2863a84bb2d0c5c984a904b909e6ac1827904b929ce067913c816706248d180b2943328645398bc09da303e42334a7f8516166a53dc4a11da21bec7f04a7394fa0bec99b848b14f6420c2cb8fdd14e615ac53f51719f963d3c2838fe2978328648c082f9171a2c2c5d78455126e0654262872b219a45c45e0518185f6183c17d860922ff17548bbc47f05e545ce7e29104a2e30634853945308aa2f34a1040b9a70a120405c516f88ee1772446c19508aa22327b9c45528d52c369ed8b0c9377056c4dd4d07a6b215fc68342c1858202847b9516d852a1892407c1cb101d45ae1c3954888a70df422948178116021c40b8268a2d317548108a910c49455e6db84f8a2a70c643ee80729cc700cc15d8beb1cc545462f590ce92bb06544ae514b83262b1a8a3c38f1ad52dd60978c1a858302f41608b7504c944ee097912b256244b4088802f019604a289ace670b7d37fe6ff8ce902723bea74cd3e51d3122ee0c988baa263237c4864ac791d2067449041f1a676135c0f084ff072e07c2471c8e30326519c5634b41968236aa0a4c02902912abe2fd8aae8b9f178c2e74e2b865e38aa22dc0e708b512262f78488833f03940cf4cef830233ba62fc28918bd2a461878a90a24f178ca5751258bc6539a256c4ad0ab5009e03280268c6b019431a512380c24afa6bcd5171af13696a8b8da4847b00ac11e41fb835e07ea890c3c72d11305e0718c16802705a4009400982de00220cfc169033d02e699d80b89b4f545c6d348e391c6067448d48bb833a22ea88ec11f11a144167e08fc9077a3f5281bc6a5025e0b641794cd785f246dc0918cd7056e4414a0e9036839308040e451198fba5262889d01d20620f04676510b84da09ac1568248a20b1f2c0f1821b009a01ec90e80bd16e939e62fb8e78a06f078c81b921ca113164c3fb4e65834603c407c8e6504453eeea5682c521123eea450c07f114143ee6de81c89cf336f473c433f81860cfa72dc1e900ba) (ReplayFast.packedGroup 6 0x8142cf83b7161209bc1f88c1906ae2a7c4618857024e3a2c78c95e5143d049e0d2885b10c223d442b8673024e53942b5876e824f074c2f086370c6a2084a10812716290d5e50d8a6314b24be452542f9814a1184007909f06760694703851b212a09bc10782f91e3224e412283571e3e3c941e18f1c85f3118419d81a505f20d5c7da847111c614dc27589391fd111c675885ab1da50d5e43088f510ae14dc01142f9867609147d98c67118509be71a9173127102a64b682f7001e069435284af019238d424682450fd609bc32c4069a64e50345d3400f8fde0be400781dd03d2255417c80690152175417985f7001e1fbc0598357211e0e2c23f83ef08e20faa054c2f9001e07740f487ef01522552238c4351d0902a617c80b300d21fbc00780a906ae1ab4199833108e20e2c36582f30bb22c943fb8c7f0962188c847859a8fef0b0c3fb83a916052c961d58b0387d2552c1bc46cb81660e2c17683710d4f11fc1f5443d8b1e100c2ac435780f2085463f8da106a902a600781e300d20be40f4843d0baa0bcc36580a90d4e07ac0ee80b30fde2d7cab28955071617dc1ab861f05462c24b3584031b423a148764357964a0d5c1aa90a7042a3a141f4836f17e910f603480a9001e0be405987ef1606078c0ee82f900d21fbc35682a3066207a44aa847109c2177421e8da118d60b0c42a46a796a2003c0f1806905f207a45a085d505e602a408d81eb03ba1fbc5af956512aa2a042fb81cb16961a9c30f82a3031a2c241ae8403058636825a5c1cb06ae0634353cb0d17022a844968b4b0d4e2da25a8cb410bca36aa5a0c2f900d21bac00781e32aca2d043f786ad0666077415181e903d6072c5af895508e213842ee843d1b4212c41618cf10abe2a041ae83f1031a2c345c08b4b25fa2da2586c5e1161a18e439d929f16a22e2424e8b6e968301a417c87ef0d5a0ccc00781e303ba1bac15181e912aa11c427085dd087a12c46788b40961b18e44058b0d0e762dc6a068b80960701e410a8b0286b756bc86687930f6a0d6c5c684a116a92dae5d7955d17412d7e162803695cb2e8c297853517352b8e5998259127d29ce8ac8b6a8f2f09bc12244bf8b1614821add5af227101a617c80691b962b941ad82f900d2372c007903715c629cc10a8c1a86b70be40349037001e0d6c1aa82151bcd0d6e17c80691b96003c0ee81e306b6090405982f30baa18243f781e91ad617640f5908b06aa54741618215031a429c23383e906de0eac2af920308321e5c1c3862f097d0d6e158835a80d30be403494ad24ea05ec162800f0fde0bb40f481dd0166347c0d18ae71cca01e442a4b0989c215822a4c3e3044501a658487ef001e0bb40ee81e305f211c40908d3b00d211fc3f085f914e61774270854896a755ec5d0406982421fbc00781dd05f234ec23f8068969f2cec4c2406981660eac1c583eb07ce01e41058068967724fc8c089f916652c2600787ef16120be40ee81e912a92cd632c8b3b1c6a09be5a7826f0a522cd4811426f84de2dc424e8b52969f2d3c2948b5e969f09bc5c54b3b848a38d259bc26f14f12c2600782150fde0bb40598471071611fc3f0879f87d60eac1b995c88f2f12bc5a0862f094a411a034c5210872119a007c2f90166427c17b82f10fde17542ec82d70f3e01a400795b7058a5b0c0bd821d05263eec2bf8c60801f0be417885d50fde1e7c0598079001e1e5c581cc7f0fed129659d84a5166e12745ae479785f2003c84f8a72897f56bc59d806d0f261e5cabd8731097e2e0234ecf6b1f0e3a1c34e9002902359ac1b4840308ce0f9a007c2f9213e0bc416b82b1056e090417b85d50bb21fbc3cf8069016601e42ed908b001e1ab419987f7075210f41bc917d1611003e17c87ef01661e7c17882f7056e17542ec82d700d22bfc84f82b1048218246a18811169e003c2578b03070e18bc6148b3b20852c0e8228b410c5d204605982f905e2175430487ef0f3e0bdc84582b70bb20b5c0348aff213e0ac412080791a86176c012837907e22d3c58183870c5e30a453e881116962e04a6e8b98960702cc17c82f10f3e0bdc2ea85d905ae1fbc0348aff213e182415882b704822d3c2cb8b4116052c9e86a85df048a51a486e4aff875631323cfc2f90f3e0be457f8224961b202c5c44aff85f20ac457f82f105ae0b643f780b31a76422c1d583e9297610e4979443d8bb217542c78623087a1582584c43d0c452c1e24e8b1a960b472c8584b038c5e3f8a57fc2f104420b5c102406f97fa01ba004c10300112bde2478cde95e73bd41e28ee895632ec409c8d9c94330cacaf7483b81ae1fc41e08d2f000628640aa8dac906b20d441d8dec9433370c1e08dc48d6334843588d4c940f2c1c50383c9079633a2503cce1079a40ea4eacb0f15be114457a40b385f202ca3dbd627185515262a481c525fe41ac039454985aa535483880728a4f15dc29340b3816625b416180f106b902ce2a480b30e46281c4ea8e5b0f6e4d24178909f05ee499c11287ef05ae01bc55a95f709020ac41618ab121611ede3f789d503ba2ba450c8e5b140e02cc4aa84e10f6e3edc57584831b952bae96e855e95d3396c046836912a9286610381dd13aa396c39187ef12aa00c41b38a1915d20b5405485f906d52ba60f587230166275415882c30fde077472d895506ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x86e5728c288173069405c414f899214a41ab4127832a064c56640b98bc2238c5e140a9843607a40f181dd0152003c0a7825d0c1e02e410a826f05e6048409387ed1a3e16e41af80cb04d61c92093c0a90436053c12e800f03ba07a430780b9042a09bc179820b00f2049c0028244824f347c093424586760912137c2ed18f20f842df40b984de0bcc17887ed01710bc670b8d1f07161e7a135ccfb0aee572212ec0a9029e086c007847f05e609741f283dd07c6558212ec2d9025e1bfa0a7c00f043607a40f581e303ba02a40a782f100f20be4179812104ba1fb470b8d1f07160d7c06580cd0c1e1c942338cfb07ce17741d585f884bb003c10d814f03d2077419d826b0ba6347cac3825c84d7003c19d80a90436078c0f581a5029e0bc410582f905e6085403c86e703d207740938089000a3ed44618857103a319441682a1103d049e090812f06760694257860f024e43d442184a52001049e70d818b024209ac67d812685f3072c1768c7906f6422c002909b10190bc60a7821b0152003c13782f30242069409780c884df0b5417680b9211631e20a7c14f22ed09ae70b84e1097e5722116c379086618d4233414f8436003c16a833b01520b6409782ed091606940f584af18360f7410583990e462184421814f0a6a2c9a10dc21b045a092615d9484845b02a4178821b045a1f8c845422d81520bc42ed86730436003c84f85d905ee1a94116922f00f20b5c70d84af216a1f8ca42826b1c2e0ab460c8aff04920ea44088378845b0694064421ba13e003c05482f10bb219cc93d85d52b0e0cec17b934904360be403c826f0d4a386c25790b5067e08b418f87c91cce16da19fc4af067643d442184a51f6a3fa479184eb14dd0be616b909f001e088411280b90566422c70b90e70409086e84f800f0baa561c19d821b04df422c12ec005048b053c7da421b8baa086c03c909f02461a9400780a52b0e0cec2ec8e1b095e42d41229069041e097425782d71f6a1c8c00282031c2e0eac6308d6d21860f9a12ecd5710ad0916257833b043a0b2c06195f905163eac87a88430e45086e00781a5043502e619d80b8829f300c42141279c362cac0c5892e8153003c05480b70fda0cfc4b680b9a622031406081a5096a133471a881d104a4c2441840a981521f2c0f185d50a360b5c8db800f034a385c05c860b08e102e605481e30a36586405c87cb05aa003c16c812f0c6e069425782448153003c05481a5024e053c16a8dcb0e4a0be405e896d0192003c16a8725213e02f44b682b303ba09743c68222829f003c0d2833b094609bc17b82f303d20b64052812f029d09be251800f034a048413786e721fa13f2137c4a3001e069413787cd0242556c27ec12d019109be09181210236003c09384a30c1e0cec05490f5034a09bc0ee81eb05da347c55a812f0cb203247d7896d042a16f47da95d50786143c7f8426f801e128c30780a906760bc434e85db0baa13f44b680f3151e09ba34ec1210236003c19d90f5034a0bc42ea86090cb203248b1860d9daa2992251c47f05e61754304848c824f02a4007812705aa372c392812101960d7a12ec6ad04b9049e0548127039607ac34e896d01ea128c306860f0edd183687a860d111a2ad2251c69d12da049c054960501ea082c0f581cb08fe0bcc61184a30edf43d455a80111faa41245b547239f6a1e5c7d9469d824e07740f489550d3a003c0d28c8501911a7609381dd03d2003c0d2869d0d9711fc60d46ad8bea123234ecc8512a9049e007833b015243d40d282f705e2048c2ed85d505ae2a3c339821b12da03cc05e8127009a003c3068d571f62258227ec5d9199e13f2339c47f05ed19660d288572b8e2cea31bc33b034a23d426643af819e3e8a122c33b1c6a133432c82450a6e2182054c0a90f96078c2ea851b001e0b640d283af025e182c657451b92da0134079826c875f02a423f91b686af1784897414f85e617542ed8dcb183625b410a80bd1f625a4c6b989448203250c09740a9815207a40f581dd001e347c4aa84e1029e1c8c1ab896d042a03d4ae185bd0aee0ebc2de85770062138428d8101156a0dbc31b8fb51f5a0f0c7d7463790b62184296910486af1c8c05481dd03d22554018800f034a0d5a28dd5d70ab104066b495d70201053e05481dd03d2255427080311a3e003c0a782d50bba146c4b6863581760d7a28dc031034a0d7c065840308e217d442a447180620d5e0978cae829f00c40f581dd0a8e003c0d2833b029e11c44b6804d042a082c07a80bd017e090428d87eb0482167c1db8b0907e22ba4257833b06ae18d447a893914423ff46be84131fd118d60d291050a622b44293cf0f142d146e2468fb10d3a287450d8535142911c6018812f034a306c018812f09c2069417685dd195e17d42578b348807032c05d82ca86bf052c94d42f9a562457c18a421b8d4a0322054c2f105ee02a4667838481530bc417b810b213e0b5c70b814f024617642ea85db001e02a454984031656149c35284af216a371c09380bd0afa25b42ad90690435049e1028e0681530bc417b810b213e0b5c0a785d50bb602a405e80bb017e04b409180a5213e0904007833b034a049c0648c190c1609be0d28ab51aae3ec44ad89571132257a093d09f0482048c052817f08c2003c19d81a51c2e12d41af848105f2) (ReplayFast.packedGroup 6 0x8d656b936112c108b6008800f01520bf411a822d10862a145408a1d047a17848668793285e29da11ecb990a7224b211ac00f01520b54086801105fa080c116800d042e06160d28184845b0044929420385aa1fb4090812306be33ec3ee823f0139061629d8a6f02d72a0408bc52914ed0436958929b030a0c5204ecd1f2b91004605482fd013a43d4542800f01520bf404e90f50022210c19d80b9021901de10c8bec80df064c46b401180ee078c16a8117015200343f6800f013a00449a48e17057201bc1d5852104221a9a08bc4df0a6501de00780a905fa027487a81ab00ee1e7c42185e1021b0d6c5404077815201dc1748209042e07a417781cb013a004417e800f0fda41ec09e92b1021a1c8c29083ab1ab2045c2908b29017a43d404f816b28360f540898a3e82d706ac87a848506f6129452d8a3f2b4629f2086d25b223101de00780a905fa027487a816b108616740d585e1002208b403b820d040611fc08682f50baa1764a5d908b21861bda086c3d9094a12bc086827d150101de04e816b002208d400780a905fa167403b82f4846b08b4007809d01520bf40b58011046a0f74290856321ea210c0d585e1021908d600780a905fa167403b821f2bf61bfc29083ab0242048c87d8e16845b003c05482fd013a05ac2ce8011045a176c175908b090901de0078c23073258141d5828b1ad601dc10f422d801e02a417e809d21ea05ac421833b045a083485c8234845b003c04e90f501520bf40b58843067606ac11682190752400c7c8907515522a0211ad5dd12ad08b617a800f01520bf404e90f502d6210c19d80110a020eec10f94d92bf63d4c65c8d7b1efe2be488788be835743d4537416b813a0b5405482fd03560c7418a813d21ea28fc2528a5b150a2a040b58a7c8403024c12b41ab801a11fc007809d05aa062c0068121035601bc29041ab80220274054800f05aa062c3f6800d0242048c0d588070bca36f408d90f505fa0eac1d68e17040201e410c88fd047a35840d284a512ae2cec30d879316a609f41eb4201843e100c1af41ab80de3eaa0c5c20321724462086c245150902760868011001e08040f1920103560bd419d85d505b210ec845812f095e06945b1818b1c9609b4b70922f046a0344077809d07d20eac5b3420181520bf40078201045a0824135852116561c92116c00f01520bf40868201045a09ae2b1869d0cee0f5a116c4db045a11ea100c10d09b6003c05482fd0fda0b5400681cb03ba07a41048d1f0bba179410085630b1a44641138dc1094a2034a7c826a8403136c100447b98460bd2116d0690ab508062908b2b0ab1044e41a8691026a19e2086c47f015200440868211040223f41f081128403004405482ef05d6043410882fd0402086403c800f04590f5e1eb8ba5130a2eccac88ada87af2034122422d867648bc11683d70d3a14047f88ffb1af6400c7908f911ea6108403f80db000a06bc9c08161097d08b61f38b2b0b15080609087ed045a0ae43fb83ab022713f4290410d81520bac17784db0022003c08985610242048c23f8201071611ec1e985dd021a480428b8e1684030fac1d583ad0401162e19d8677108628fc7f38ff9082235ea100d2f308ce087c05b82011c2d15862418011059711fc1f7411381520bac17780110fda044c11682b98716385a116c4db0571044e0d587ed01520bac17784db0022003c08982cb043e08042b083eb024211dc1168e168ac31fb41d58e1682271fb426d83e907de0eac23b8e1702261d7229cc1930f31145e26d8201183d0b2e07d921f2a760b2a238c0cf0d5a52f215cc2010eb906ae16a87ed09b6078c9e4926b04760ae43ee858a821b06ac086821e8357136c10090690a2e35a42b0410d802a1482037d39f06bd004605482fd001e01bc0d58219042e084424687ef08e2013400882f52692176c2ea85d905ae12140298d6904da2a4a008c7ef06760134008804f0f9a01ec05d853f2222043429c8843200514e600881a51e6e41146c98fa91df640ec03f825329ca1dc4562406f801e02a417e81ab042e084429c82f5073212342ed848500a601ba29cc7ef034a2ad419d804f0f9a01ec24695390a72210c3064539867614e45b0879720051fbe16a800d009e01ec05d929b02121ede05d814a8a772ac43db8c0e8a7314ec29c889516fd06ae05482fd091a003c05481a505fa1fbc8ef8bfd2cee2ad40d58367025e385c605480d8bc229ba3fbc7ed1c2e3ef23f7c461140e2aca3f1d2e11ec616da3d8c05320ea52c403d479fa1ea2a123cbcdc1108511c62cb90f5067611c23b7c397228d167687a80c3018a1672392c4db177e2baa190c9fb06422832238c84308e11c8e0678e3329491bfeb02828a8dbb1f34266469d8cee210a2cec59d0d391ab6067946484bb09742df469d81160cec45187d3105e22a445288431f0119ce8038ff7078e32fa32cd353174d142e264850b253a13ba31bc5050a063d4231ac5291a15182e0f583848a7f02f405f859e85170a2c16544fd87ce10e427e451b8a7e293a27ec46700f20faa266cc6d0f6240541e1900a896b32f47ff83c51fe90cfe870833e89475b941324471802232521d4cf211fce13ac801433f95422e845698ba513862e6217cc2250dba0882178d0f514ed09be82489d484d72b8c4c2425d842a0fba122d5af21ed)) (q (ReplayFast.packedGroup 6 0x1bc488892328a2245a01dc00f04060bf4201803b023628744ab80ff947e069446b806f13f100ee201803b00fb003410b8a8705fa080c00784b88077080c17e84710862168c201800f046e069453785e108f64ac489d912d225604bc0bf80cb019a00bc01880ff143a08141dc806f147e235c03e80d71a5a195c9a481cb042e084c3f8869f00764bb486d8739097e0dfc1be8833224606cc12c44bf89e613c42838ba688f7003c10182fd08e229bc218840308f6085c25cc1a5143a01bc51f84bf11ad11ee00781a505fa08dc1018a1d00de28fc46b82f516c6131c23d84fd12ad11ee10192a108f612e4002908a89fb024c6a884eb1a8912fe4ab809300062f9409a8d12897314ec6a88eef07c228fc2078ef488f712343d88c0a88e307ac1edc4ff09060f6a218c403001e0bf41018431023611c4406833f061511c6218848320f10cfe19f8a8086170694185443187b610c208bc11714dd10c600782fd0406100c2188a81001e0bf4101847a875311c456983a9130111ee53785e108e314a419f8ad488630694218835b1662260c49d8b9701263542218c1a50bc2238c5e44403a93a326437380a3014a087c05e801d04090f6e0f584ff001a548c3fd876e87af2b5c55e8ac100da2b3438a8ac2875b328432c43a980de5612174d16305d10e56308868311ae01bc0af435f91d62a2c561806d10b10c2e185896086b70cfc50e4349871e182a151c2410546032c067859106910cfe037833e869312e4315433f8c221b5c9dc8956861723ac55e806d13f10bc62ad855d09c21012174d1450c4d05360a68181054f060c313428b8946157c2ad801f1eed09f693390f484bb212c6e7424583ba385c270800f0572091411185b90b7e227c1ed8378848b085423f825d07d60054b35855881c70674071423d8992143211bc011038f15e40e385d10ffe15642bc96370b6e57dc0198614840743d40088c6b20b9071e2bc81c70c45072630092488357084cb1b40e3832622ba02ac2092d7d00460d580e303d60044933932b00aa09f483041ab81520bf400780e3299e01540f59267048e43d4421833b034a06ac0378bde835706944b08ad7151601b475240e381520bf407190f514ca06ac00780a905fa015407190f51086080a0d5c00f01520bf412280e381520bf400780550d3a02a417e81c914ca0724533800f00aa00440d5886d044e0724509824b0b4643a482f927708621dcc3bd86c30dae0d2c1a480e304ee0a9c3558a010616201461941c981520bf402a8237001e287454281c9033a0d2c366905b0db629320e4c1c9154108de0079081033a3ae2116ca670f9e284a101ca6f039306743ef41ab81520bf40078055067600440d5884301722874a878a648357494cb558f0d20d2495463a409d824e01b40ce892280ab027400880551b45027602a800f0356027416a8573019a11c4017835e813b06ac16a8011001e15f488c8553001e0b5488c823f00aa1fb405482fd040600340f4809c835708b46558011045a565c02a82d501520bf400781c9014606ac08d8815001906ae87a81a50356178431c90cd0ea61e4c5a78a770c3229f2101c055001e02a417e8202845b02a4008881501520bf400781c9002208b402a82d50fda08f4017801d21ea08da11ec78d08e2095c73e422d842e50043e6800c83930044054881501520bf402a82d50fda00349a48123162233ec11f85591c2e17e49b4418b8bc25b42057d4d504ae01ca036c12711d5015600882d50fda01b40c581e30576003413680550392254c0578e588393565c910418b80224cac11682d501520bf4007818b0b06446411390f5047a29ba0c5d32b002202a440a800f01520bf411690f500da0b540c5852114de0eac3f6800d2692385c0918dbd0392089c11ed0f50bc218e43a98a7d147e491c52d406d80220b543f6823d00da078c15d826d001a013402a821f12a602ba036c00f05aa08b40c58011047a160c88c8243006642ec054925b29ee1794292856321ea0bf454290f500da55f453742578196090c3ee423d802202a440a80a905fa003c11690f505aa00349a48123046f12340d2810d06be12bc25280bb1df2393c03d813719cd08b600887ed01520bf46658f0d0aee08fc1168815001a19dc70b83ab0a4208342de8447094a29bc2f08e4914c908d60ce8642845b02a400885772d56525ca66401181520bf411690f51502003c116801101520bf411b8235047a09f412b879e84fb07aca13942503c20e542eb85d122162a5c2514257a1ea210c122895705e20a84426942e847b00440f587b3046b003c11b833b01520bf411690f5108608d42cb862f05e228c42989006846f00440f590bf04fa00440f5822d21ea02a417e82350c5e0a2c1c793490fee08dc1788a3111ae14c411e4237846e095a145d079002109f6007822d21ea02a417e8a1c846b4cac008422d9996004600780a905fa004411690f50b2e18bc11a833b10862f4413e8ba921f22eca13ec011001e08b487a80a905fa18bc11a833b1086165c145827d05e10a2e87a88430c5e165c19d8bd1067d09f62949006846b003c05482fd002208b411a8257044e43d43178a6f04d743d49858a7c84af078c16a800f22320ab41324245a1ea287211ad0f5150206ac87a862f046908f64ab81930da508d62f090f514ee14a411a876512ad) (ReplayFast.packedGroup 6 0xf5c29a842f08d626a2217c3d70a6a10bc23389ce885f50446e0441fa3be597202ac41f116e10bc00285350a56015447688e91406239202ac3870202072c218846721aa17dc02a93290dd6236a218c93517f624f2217c8b7101e040220fc5e70202072c20f8387229e1cdc3b984cb2606265a20fc7830a6a04040e59149118a234c5fd88d48203003420f827d0202402220fc27d0202264a201c3f1044e157a0c2c2a10dd104060808185147223240cc8a371a3628d20c2c41f1419040621881010a6a2172080c43104fa107c217837f155e552487a847b094611e48938101095a066420184db0b120612201c40314e912b66358a608203233c08088cc894700344cc8991116e0664201447b9436284c2288a11216e283a218c4310a56001431e847b14063a2223dc41f21ea29e450b8a6111a658dc0cc82992bf911de04993f488d714ac002800d1312264445b89950332280c4c6846b133910c62189549083e5aec87a847708f215e4b1b85b70576111c4a7894b216e253223cca6711b229740cc8d1b149d11de50f8d03128910c6aa4841f21ea00344c48991116e26742bc96370b6e0a6422386ee885f177c2ff85c32631107e13e8431083e11dc0068a6d0bbe43346e0872b0b8e10bc88e909688ef119c601442f885e2702238c09307ee3632233c2b5070d10f60e8906686af13241ab4431883e300c1c38535056a217220fc27d083e30ba217c8bd19ea246c43c89de86af07441ab441f980614d431e8a83070e09f45fd90988807177cac543db8a6a26621ebd64d0c050eb60158e628753323487743958bde34521afc00d2d690d6e00691ce808f0efc2174027808e009a1a4c0e50a790cfe2f78890856b3414b1b8579057e0ad416485b71b760ccc31286c90baa34a459681c6865311b4016430b84765b9c00d801f06161764a3a9282861702b46258404860f03d4ae942fdadde4da217bc0db083d0bd609a8e0e85e70e5c01a42ed8af258e2175c32f10a50b6619784d52a224edc1ac42d7847612b216ac51b11ea0e7c42d42cb83060342160c1af023a4dea15ed267070d0ae6b1c92810482033c0a042a38176553a131c7a307d2056a122c2a3048d080e21c84370c5107ae334932683c716442c780d0838b08a418388650c89015e02b8262830b17dc9ab86250a3a06248324123838a343a090c3312c21040646a88cb1192114485b407d90a215e419883331cce497a01dc96f01262c62008c0fb08c5003e9078386801b00ec00787ed05aa00440068123024239e423c94da801b003c00681e31b96527403e400f80761fac00782030076004408085d903d60914b0a82b9101a0b5c1eb88d7030a0b8414c831d007600442fb862520425b8215cc03b18d600420f5c5f726b221c42bf81ea848b080c238800f04890926002853a83d719ac28f4101807600440078d190406003c08081e303d60912080c00f04060f6c53785e102022a042f0835a8203040417a4245943a29bc2f0833e8473178472441e9854225aa0eec5650c89049e7898b128203046c1af8127072a02a614c947a80df585c2cd4069816e01ea01dc0a900764ce4034803b213e077416a87cb1b9602bc0f487ed001e080c03781eb08fe347c8a9878d048a20347ed83a9150101be101803b00d20b543e5909f03d6003c0ee8dcb015e046ca4e81e90fda04844aa848308fe33ec0d28101095e12940374101865210f408083b70dba0322054c03b015107c61cf850a80d300ec03480a8833717848c4406f861601bc77c417f8bc212a4a7c41178a223b7207fc455089e23fa036c55f0ab2164496e406982fe01b401d93390246003c01d8203033629bc40680ff03c61f2c16b82c1150228fc1eb8781219a18e408b806f0e9a1d8c39d83ad00d213a4ac58b890a962e320cdc2031036048c09081eb22ad05fe01d9339007646dc00781a5040628744ab88d700de28fc04982f7293a3502036c03b2672066c01d817f05da499c0f88249001e080c4068a8104722af4036958b159908e60378a3f2b1629920f8c1f102ff080c0cd82d70baa00ec00791b71a2e0a8c11c82f7039620345378a810c72045c39d8b0d02fe01b211cc3491ef9066e0cd8123024200ec11c90830be611dc2ee87fb19f508e60cd803b0f9607c6007820301ff046c4ab96b701fe0c2a0cdc03b05e50616866806f29e5049e53785e1219a235c3678127069905fe0ce8b8916e22e42055cd2f2d42000a03bcd99271d00ee0c282eb023600ec6d181e300220bf4101800f0156066c406817f00ed066e0f181f082ff0f5c037817f0c224344341831d1a1101de352880d02362a0470d8a6f022e0b641dd90db075a1ce4034823900ee39cc02590cd0d9e069451f83d70336235c1be806f28fe38647578c5d020a06c48914239a0a20af491090cd0d9e06941eb88d700de0b841a68d51173a3a8a055c1850076368c0f1801105fa080c9338a811036045c16c82eb1b46078c00880ab0242128c67d823920a2385c21e82b9057a4884233826d04320b2a16cc15b08c21234824903a830b00ec6d1818485170864a41418585fa00ec0f1800d04060bd416c812f0bb2509416b8011001e06140d28a81022e14ec8b48076846f0814149916c830b0bf401d81e304060bd416c812f0bb25094008800f051641447c78219030906ce30a85b682ff))) (q (q (ReplayFast.packedGroup 6 0x19c3f58f4708461fbc069827708b61c143998c3302e61fb21fec5ab1e990dbe07680e90445002e7a5800b07fa3d141b788071ab603b440648079e96002c1fe8f4506de201c63980f3101b3cf413b82711e9e0e9c79d48078fd63d1c21188071e7a03dc74d86d902723752403c7ef00ea1c24402c64b15f11e660aa8e708db301c405d880487fb1fac7a3842301760ff438487070c961bcc32986d91e7a03b407b80f31ab63a6c20793b10f31201688887268db31fbc3f58f4704ea09c479f8f3b0db2356c4028f4115f231c46394805a7a2123c6778e708db303a40758c731d3604e4393915f1ba90ff63f787eb1e8e034c22b840f1ab603b417b8f3c80171fac7a38f4b08461fbc0058d5b01d203b40758f3d05ee31cc03087eb1e8e108c069870518661c9c9588e7080eb1fbc3f582f71e8d002e3f58f471e96108c3f780d3017e01fc0058e1f00c605cc399880480171fac7a38f4b08461fbc06980bf017a02dc0058e9b01e231046398f3d007201d4327870d05ef2f9c7a6407998e600e43f58f4708461fbcb66400b80fe1fac7a38f4b08461fbc05e88070db2004c0308001001631cc0798f3d00f23d1420782f707fa092c129824f0a8e3c1492d8f3a80f3018463980792129201e3f787eb1e8e034c05f88058e0a115c2098f411c7a3d223f7c7ef1e911fde0398dd48fdf1fac7a380bf0fde3d341e48e3d1e811fbe3f58f471e860f0c7a647ed9ce24ac470f407382aa01cc73847eb81ea03ec11147cf8e4e04e48b38dd48f331e6439347cba76237523d9ce9b18e61e7e39381390f3344446ea47978c3206a20eec4d103b91dee07a84688153066436b8683069a02a4a234771a24a53c20a2c5e30c221b1499481cb028a523c8f7432b865e0afc1a3961f08720cacaf680ef186918b611d961b19fa503c316843f0a7e41f476544e9960a281a25cc5ed15091196109860e860312846248b0085271e7c4c941c1801a0704149877b041211940e0829309d2122c108800d034a12e400e802f024a0c0225cc205019e122c78b887488cb42fc25c4301825e302a0e0c79720a20a4c10681c10422003424590ef0ba20c0422e846507d616e4839855f2511119625983b9054a1642180c5bd107e0fb2149c20d041200343b882930f320c02149c209041a13a40e08771001a533c10280cf017a499c2328597040a02f406581a9133214f41498531134206744d94771801a1dc427c85bf09b2162c1024771932a1ec429687708f6300344c547998f3226dc29489b48f3314dc29889e6860327a43cc8a2e838313a40068301041207042f98f79046d070600681c1132626543cfc52913311e6629b852d13dd12e625c89ea8527269c0ce89e083831e6414981c1001a13a410887970be618344c9935b091606940ad91df0a5a149c3014799801a0834b1b89970ef61e64a0c862913e227144f1856309a227444ed802d88da00b23ccc00d09d20c043098211001a4d6c2f990c9046e20fc3cc848b13751e661dd91df0b3a1e8a3cbc4e90d851dee00685fb060213a6104877b00aa09f43b8425d89d209723c1c01d2d311dee00682ff13351dc600689928dcb1b943b883c70786315a3b8cee5079e314a2d2c5a508b11dbe0aa8d768ebb49ec2464737a5022cac9ec43858bbe1844a608daa85af135416b83848cff047c0ca867e8e4b08a478a90aa8e47079c13e471585fe064237fc2ff16bd1bde26d96ab212a50f2377cc9128911bae2438e508db717842f189b480d30064034431f811a1b6ca278409080a02fc066831e8dcb2bcc62e46dd919e024c4a746db886652040a0920e8da714acb23466180ce021421386608d9b2b1c0ca914b159518ae31590a3169906ce0d98d048d87003418046a7a6ea486c2db469f940e486c9cb41b38aaa06ca301c603077e0f346294635837200340fa42859a0a498c219963701f615e430a82f100660a1469f8241066e214a2b2c5650c6919de0e886768d23380c1d846798bc650a233bc00d1335020e06c80828cd7141c762466981be09cc8904659878e150232bc3bd0dc9190e073910104961b9a315d0a314e518660bd817d283118361b88f888c17281c72393968c073b641e38c508c030f3c1e18cb28bff14b401145a98b6a36c22ced0a92ba116469f584848b1b095c0a594d48b1702f4904457d9b92315c09a8e128ae72dec0ca8193155914e63f88539078a035a063c3b7076a02fc06345618a5a59ca2a9c4390b3d152e017801b03e914f65688ef51e0616a475e406f80de528a29cc9dd1cd2277469a8db2885f127c21740ff91e603fc4904533854a4dda295d0391d95147e5f582668a3b178c288402d893a00b228bd4e9111e5512288c4d10c8909461288f70897b128425e450d913a56fc27b44bd897a223ca1f450b8326243218fc31f0b6d13f697d915a89e7131425e966129c913a6001884b04a63762184c13f0611131e875893683e3074429681f0897f17848f143d186fe0f4461044b993e614a44f8426f84de2e445e08b0e895b0eb401a4127824e2eb202dc05b03e9128e06580cd0b4111ee22084430c5111e618e913688d73fd42848f54887b178421e446784764462218d32d0bf901562738054885f128448543db8aee587a02ac00d00a90f5e018814a80ab01546e8810080ab01541a283d708d60f6a02ac05510f2) (ReplayFast.packedGroup 6 0x44b41ac4159a0ea4b6427f41559ff23e4465c8ff11ea6109c3344153a76a314a0a8c13905e905066a78d47090e344a09dc937122e0fdc4834135abe613e2095ce7b0ede3b3a087c0050fa61efc451885f08e221fa061c0c3018a1682082c32d06b103f60dc941e81d70214213803881d319dc53740d582f62b9cb27885481631b7451c409b801a266204cc4b50c023fbc1e38cb6812f079c16b408d86f6003a041c4d309ee38f443b40798066007c0fa4075859e1e12039c599052a1bf2038c44308720f9a031c5e909710106020800080973d9481f8509204d01167b3850720510106b21917080731df460b86aa804b12ac15c40138b7e085427c400b870e29da000cf49002631cc0058e9b0002068c0bc8e1f026a11fc6ea401380263d1c0058e9b00023d241f292d903460694b3f94cb0919004e0098025245e31ca012c00b1d3600040d1801300163a6c0bd81791c3e069409a835524463752009cf490002004c7a080251c3e00e403c4025801604c474d401781b61f9404b401380260f247a640139ab6104c0228017004a004c020808d1e8a0d8c1c14041853231cc030841301b6002c74d8bcb008202c4324864f0c96194c386875b08b2092c2d1918f18be058479f8c152c6a419a009c01718e6356c3708012804b005c6398f3d1ab6201420986550dea1c243ad900f15fa092c1278f051e9e3cec0dc889f0522090c7a285471871005e6ad801700a2013c7828dd51e9a13ac209804500c6002c74d865523d6055c1158e70802f002c7a680171ab6085478280251ce213ac0388413008a2f2c02580638dbe0e22025c65523d6055c866866f0275010621284231e9e365c7a5402580165b1474d40179e9a356c79e821d0b56104c06d800b1d36000400b81fd08b23d142118f4b15ce0a3200bc413008a036c38487070dbe194c04c824b049e3cec31a84e70711002e000800b18e6010470f81331e9237540128039009e2bc47a18f411e8e0d841de800d01ca01d473880171ab6055403940178082387c0998dd5001631cc02780011e9200e47a08af11e8e00947a18361077a003403a8e71020a0204210816500c63d34000809f002e3d3479e821d0b56190c1308e3a802f08549758f051e76012c27581b1002d01d6084812480e7104c32d4041a562002c63986a51e923654000812f003601ec1ee8f4300ce0f947a3842101ca3d341dd80391e8239c46ea810302a6058c7a584bb0106356c020912d1e7d0106040907f222a3cf4b6e8f3a80730f8c0298e07042a56ea009c64f15f1002e038818d027237543528726800302ec03a80011ab603a43d94001a1523d2c03a8e9b0fd63d1c25d84230fde034c03f800b08ae1c1c382870b0ca61a14020819f012e0004021803900263c1463982151e7a0a6c04d40418082375403a8e9b017601ca020c7eb1e8e42a47a580751d3612ec21187ef01a601040ac80831e820354ace809681ab1fac7a380bf081e05047a2407581aa37540788c7300ea04d40758e1e81ab42a47a581771ce205bc03a80fd037602ec05e80bf1a66356c03f80f118e600e407b8f3d0fd63d1c8548f4b08461fbc57c80d50c9209d413b82710ca63cfc7a78f3b15220c3c120855504962bec7a240fd817602f405f8d331ab601fc0788c73007203dc79e87eb1e8e42a47a584230fde034c7828af901aa094c324827704e2194c7a78f3b15f602641d38f4481d704440954083882656748f5407998e604d42408dd48017002c3f58f47081e3d14209968f1e8101d67a487eb1e8e034c03c8f4301d6356c03a80f301e23cf474d80831e82104c0228f4d0b56195c383865301f9020e03a83e301e63cf43f787eb1e8e3d342d585bf145d01d60758d5b0fd63d1c03c8f430842002c05f80bd016e31cc0418e9b1a7a3cf403a80eb18e6356c3f78805001603ac6ad87eb1e8e103c7a284131e824f1405b80bf017a020c74d8d3d1e7a1fbc384810f08a242b49868549145d043e3f58f4700f23d0c21087ef05ed020e0c6808281fb034c05d93b10fee025a075c00b01d203ac041ce9b0f9e31ca03cc07906de356a03cc0bf00163d349fd8f410fde1fac7a380d3082601e479e80f701e631cc041810f1e9e03f4b35955f1e8a187441385a320f9043e21285a481fb3d043f58f4708263d340059539267216241c38a3e81073a6c38386530db21f2a03cc00b0fd63d1c04780bf1e9a1fbc14c85ab00f20f7484380fc80f347d43368a2f0a2a16f203ac7ef0fd63d1c0698f4d15f216ac8ba400b80161fac7a38f4b09763a6c07880f70445002e7a5800b1e860dbc6ad80751d3603c404180791e89020e0788c730072116c3f58f4708461fbc9bc80f71e7a03c4639807f00ce1fac7a384230fde034c05f80bb08260e9c7a08f3b06d209c420585470106447c350865f26d605bc70f92af1ce1020e127827100ce08bc95c81ad1e0a36e4402808302de05cc738810f1c3d01d603f80670fd63d1c3f7807506921e7c63980f307fa3cf203ac45b0fd63d1c21187ef0f3e31cc0798f3d04ea09c479f8f3b00ea1c2438391330de6194c3388f4506ca103cb1e85c5090e39c470f831102a119c63f58f4701a602f42aa83a7201e3c140dc925b0ce2092c188879901350e9e20983a706d23d023cfc071031a02ec3cf445b9e9e116c79e80f301ee02ec3d9445b80fe)) (q (ReplayFast.packedGroup 6 0x72c87a858901690aa66728a5321ea09f494081cb1656224c05aca1114aa0aa405a41ed94ba0cb41c1897303da0e1c29789750bee162439b41ed84fa072c0f685fd0ee61adc173811f11590e0e29a8dab03db17ac4b341df94ba0cb41778a2514ba0e0c1c28a5b065e09f40ef81ed2a3a51f41eb8227194a090c0908a5718aa29521c2ca5d0706296c13e81cb03be10dc1c2402583be1354012920e886f0e1c00784d5004b0094036438394a6015452d432d801a0bbc4ed8383001a0e1c29a852f065a275c4ec85f70e6d0e0e177800d13b60e0c2f589c8870700341778dab13b50cb600683870a5e16244ec42efab1a2892165c24f04a63c2201fc03f246d091e21b82ca810b27144608093128102060ef81e7048e0bbca4e811b03960a942418409010219e44cb89c51182276c4cf8d5f128100b656f8aef161600b457a4081801e300a03fc7f90102416403f40818eea1e1c03fc7a110020e0c040807f010a20f441b849d08da06549ae408589320cb4040808500fe125424b8862892b0204042924d033219ec34090c50daa49b424a449989321f041c1884911020204042807f10de125e236849689331694040808510e6170433d90c50932218a2e0c5a50f420e0c2e0883c892f064c24b45a5810202142d287c10f5a49e438e800d02ee1e722d2c3830102021403f85a5110221240cc849708da21ba2d2c00d010202142d2924d0cf61a0c862927927e21f6a2d2c383010202143eb85a510710cb62e285e3065917169348383108e1ef42e0c08100fe064c0ae457d865e554a1c1c809070615f40ca87bc8b4b389c93c457d90120e0c43e808525fa21aa1c1c00d10021f540428383209e1fe21c1c0810e321c7c389868307064fb42e0857d0f5211b424e90e30fe515f624587e0865b00343f34037858a00dc2df94ad065a45e493a4037858a1fec01b404980921c922b6d5cd0e5a30822b3cb8f132115964838abd03322c82004c8671b7e3b247668d411cbe0024763413b90ce04ec47d8907124611347e6407780ee15f22aac6c3034a3b3c04e805511c50f5e6d383d7062d153e05e80bb226915268b0826c8a2f047c48b4515857e1b4a286c55b0a135bac2af435586aa59441ae445b924a128422d44fbaaaa104c2ee44c780ca5a1a260d0b12b7e281a038c0710ecd12f66138ce7090e334225ccd390d1112d6294852d145d12ae1c38385132d11c6006899088b7127448c410b805e042c05744598a6a29da22bc61921c9111630c966e81c7038c4ae88aa88670504705824f1d523ab42438e08884b0dfc1cac5e10c22066c35f96d685eb329487a422b894208ac40181950c260bd411585a325ea114437d8bc485eb08ac22883010ada15ac2f784a105ea168c5ec8461077606545e384c11da21cac21a84330e2e2f4c5ea962d06ca4654b4142f58b46184c2a3856729f20bd497a844517b50bd65ee8bab17b108ae17a889704550bd625081952b5228ea115c39508ae109422c8aa708aa08ac18082f5157111669f6842488af0ea41caca3f072a4fca212c457084a145c56e4425884a28f222bc901084a23ba229d4371709112613881b1259d0c36269830c887717d4302850d11f1109622a84bc88374c0c40c428d8c060a320d3c17d034d0f4629683d0871303341c44413822204ba1d6c02f0759100e42e89f287fb112422943a79b9a304a1c4c0cf18f50e0e08f94e286df58e4113904a82af28a41b78a2f1466231c2f1838324ce135490781cb03ce0dec0ab89468707231c51387f50bc62fdc4a3861122d61a0c51886ff1442282c049811f288d0dbe5148a3306de499c5168a21144a1724513436f8bc6231c86d90c1039621ea0abc15714410d8eb0a961f068e078415f8d1106c65b240f9836f240a0d9a1b7c1e12c2a0d8c15f96c91a220d1cb0f84391b421db21b3c01b08720afcb238149281638fa1b1d61f068e10e4688858b2ab64424175964723860cac1a143618aca18e20acc0f502b1020e2fa843b01050c362fa8f7509f5095641493b8816b14bc2fe87730ef21a8c320904b016a54fa0abc25908061e42024c1d109960b3c114914d061a1cfc35d86b500921a6c3a986c127ea09542a6854f23de03640ab8411050610ac0b6865086932e5c0068ad929d627ca188c3b32b7e549a17bc5f50c1246f49a7887707aa0d9c42042f58ac61bba175c2bf19820d1a15ccc3d077e30fa14dcbf1077e2fca14ac29511ee249a14ac52d0a6224aa01dc03b12210a367748ee107823172115c567060106ee245822b16ca06ec0ca89168377122c0dd822b16ee2d94ac58b1e84ef1f64171422b891608ac13b81950916235a13bc48b14c908be15b93868377122c52d848b037608ac0c6809d1a220afcb238331066644d2115d0cd0e562994ab18a4c8377122c00681bb013a08ac11789db122e25dc561811f04c353848929446845f122c00681bb013a08ac405849d149908ae4f18acd124625f408f877083fb44940af41bb891607f4175950d027a43343c0872b218a06ec52d822b22b611b4a808b2083fb1e0486281fc83772d545c68b73093a06ea0fec48b14b608ac0fe8a648457122c52641fda2b6235c09f8a088377131c5c640e981d2255a0cfc11f124505ee265819a82f34c0c39541778bc61daa0b9c391001d05be2bb86f682cb106c92541638262) (ReplayFast.packedGroup 6 0x43e0ca813f09f903ce17f8036818b18dc23540b781ce108c178408784220c32040c47b077101ce07080d11b3616e41448624805b060c18d4013836601cc016953309ae102c0438143002600b485f81b30b7216fcb53927b21765b2403980c5034a366ca3084d71f1249ec85f839128be0db41d2814d214211fc04091ab0416000487a88d714ee0274335812a805b004c2df95d301ea16e42c3802d09f21364390402d802616fc2ce95d301ea02ec05b85b90afe158c0a184d700e606cc062945f299e347c07985dd09ea00b4246860a81e7355432e40138286135c070801328c20e4485f8f892ac203b62da86250c46062425840138026050c07080110b6e15fc2b181b300e600b424684e901e6584a016ca2322a200b453b401780ae03b498384fe8027050c07080110b6e15fc03985a30366135c20583b1053605a464c801714ee021c2b1802d0b4606cc26b814301c2102c0088c99002e16dc8ae813b11f2053410a8013183213fc26c90bb1a4e0bca00bc27d070e085447c8fc91faa37a46bb92db1f9e1084641840f002d021e04390f5021d0a6e0a180e1018a07862ca84b882d3031403986c281c31614740921681a701dc29d86e5079e0f0c9da8c0680e7050c303933911ba43bc8c681b30bf603142d1861309ce069423e847f09fe03f40398217293a0facae980bb01a642a4a9e912d065214ec0708a2305360782070c1a5051a038c0b480e087d7084c99c43a59b6e349c6cd4359872e135c77b82132bfe355214dc49d0ae610cc4b140e1853610b41e383bf18ee321c28380e085370d641d2824f05360f346bf43a59f260f3464b435999120f347c14329834a0504889828d01c60c1c7c28d87049e3e7a183c3c7077e33220a0c1a5144615cc62d8eff0f8605020a1c5f70be606cc87a8a770ba249ec26b84f709f21a9c1bd92a1028616e42db821307f9050e2fb85f30c3e43d453b8563005a16142d1800d07d6111c916910914b6050c58c8b552ace49fc3d54143a1ea00b40a18997171a178c2484143873e134451f83290286222c23686f1091e129c7cc8fed00723b8a016ca231616134401641f389f208541838012818b031421881f303660e941c89287266a0b1430f955b1b3e0d62062c437065e10dc19981f3036610c41d28391018a115c16485bf01ea120c878912b091a302a22bc0d11b360e242db443783e60e44313859d26690e96044950d0ff503161d280b7018a38ac71443a59ade16e42df858720c50bb61978da683e706cc9438585086250d417683a5269e07cc7158883266a03d427f84f70bae10dc24290f1091910de8788081211d07ce1d28627250e4cd42da81f30b390e962e884f685db30c42ea83a483675884a2781b305d910c606580cf0662161c9994425868e367cb0f4401859a0c6a1fec2070b6a01021f5c5bf042a084c47c407f80fe131a01cc07f00710f5e03f83fc808f01fc023402780fe009a1c2c07f22050e0e03f866686df01fc331436780fe1cca178c07f0cc90abe03f8630845301fc88041df951a28020d0cb2f12ca08a454a40b5935e26e2024c4510b6218e493385630d36072c1b740298be6184c05a800d03be01f41dd82af05e2182410c82c7231a0d9ca0c94a3009216d46cd8089003200a40438125034214e43d743678c2601f41dd80b503be0bc48c685f30c0e182410c83f90b5211f43d142f1a66e083417841f1842618220efc00d03be07c4309807d06ce30844df43678e7a1cc400681df055e268c309807d137e57344c841df83be0d9c0e8894c86cf184c03e8425146d07c652a81f10c2602d49ac857f0f1616f20f8c613016a0d9c52a8613009243242b181df00fa00344a6898f148617c40f840498c2602d4035836703be00340c483372946158c52a84c9129a01fc4c787fd14ae01244ff436788024d62196c18103065062178c5f31a0d077e30980b5282a184c03e83bb2ab6184c03e83bb016a23747b185f3055e181c22b878b10460aec035939508c6158c07a80ef08fa09a4136828d044e072c5649577252e077a177c4632ba24e52157c61302b5077eab581df06fe2c720efc4f12ad62db20add0f314b902d603e8a590a6e1784528807d14ba17cc444407d94ba02d40ef807d16ee5634517407d94ba02d40ef81e100fa056c0358e61140629dc00689090af2498c68296372a6641cc59582f120a206ec020821907d5078652e80b503be01f40ad958d16d22dcc0068b1f03c216e42b189db055e072c0e889772c464c2a157ca5d0b7221fc2df845f1b36111c1578a9b001a4ca44ed42af96ca29740068909122e0aa49ee8ac2855351f49c341e1801a276c4848299057625dc0e8825b122d01f6006807d03c22bbc4d88aab2ad22bb20f0cc8d21de07820e2c2cf0389078600689db217e072c28b86788147161c15785b880fb0aa40518d1100fa0782051c00d110654cc71580a305de38a41d4890916ca25dc48b8b1f012606ec0ca8d4c85df17cc52d42a9a1e62bba0f9d533110638ac1ac927b0ba238a20f0d53311063444b0f834703c236841b381f283bf077ca098b3883bf43d46818284816b02d40ef872314ba077c1968a530a6a54c421841ed8baa30c44ac85f7065e166c3148d612665077e0ef8a5c816b297405a81df85de296a05aca5d03be0cb40f682a9016a339452940b584fa)))) (q (q (q (ReplayFast.packedGroup 6 0x10e48d790ca823b11842f180b517b5046e2f0836080cb019405bc0d3146501963d8811b023a12d42f08a2f0ad617b4b6d925d2af6221c87b94f9039e1d043b18175047a16bc032827f016e44340fc411d81e24814514411b818a002451485e10bda03c40698715282a0aec41185630af6046c61a80ef08c5046e47a90f681e303c427380d3001a04ea078c0d31466251c51487b10a020314abd835703a203c43c9811b0ac615bc28185050b7228b414c843d044e156c2ae85d1253218240f8820d1e0d046e2f6861720aa289a08cc56b0bda436c87b957b263653e43a1876302ea08f42d7827f070903c625a835681a7034c00680c50be6262c505841b144d034e87980c4816b02d44c840c5946243d455a800d09ce03140d9813a818b03145188a2f0bbe289c0698947028e231a069c7231461031651884e7001a04ec02c8a0a8133047414e93ae8103039c114406dab12340202bc02505b101460129386809713242688b9e804b51f40d180f9266a429c012832f03da38a2012c02527da00942fb85890c4a0d3c3f48d6f19e20484698930d0936063402c800d009626444e2840308a22f3486c404b947e4c340c6804b14c9009602b802505fe01641a7818d001a068c0be86c900a2266a02bc02505fe0164006899b004a0d4c07c930d05fe01640c680508097178c02540518bc628fc532804bab162a0201dc19f1321009601d84d5284a499c02582152d7a0092025d3390076483c09880c50906379a01dc059267229dc01d82b7263a4944198833310aa03c46d081e3186e0814020966b013100ee02c933914ee0ad42a3800d068a012c01d96bd1f1a015c03682230dce01446bb81f50c6a03640d68f7b1c821a62036c1cb1f1a082c0db9069195a50147bd80df1c821a644a08981130606d470640579f1a089410e8f1b0dce41a46bb8c2d1ef500ee025933900b200ec0748f1a8077012c0068079040e015c6bb803b005600640fa403b86a20ac402c933914ee020499c80591f9201042c78d9718823f7c71b84870075012e15a933900960164537404ba67201640b54045808a012a02cc0b10e464954058800d04fa034c02c84d500da0dd417e81bd048a3df202cc0b101a609f40e5805881a702c413e9255065e1894a819517001a0e9c596950d21660b746d7920e818b329424640b1a8260154523409faa12189a04cc4410c6502461978d79270e0aa46d44059a19e177c00685c30bca17aca8f84ab13fa07144a540278f4a3072004cbf70026002401393a72a72489469140278752033417b80090f121f1c23180112be9005e6318a49018a3312004c3a90132009c17b87e30012533c02c82b3040a024416382c517ee517c03d8017002a027caad912a813f027c59b81d51c42084c27f84810a7602c40a893ac813f334c72281371dcd005e02c82c70122517c03d802705ee1f8c00684e70b6e005c109926709fe128c240912b01a604ea00bc059058a0bdc163809128be01ec01387e300120a645fb86090ba213dc240801718364ac406b843b11e21f1204cc09900b20b1c5fb82c501220bdc04f82130c12174427b8119042a009c3f180091f8e10ec49c4119802a2fe204cc059058a0b1c17b80270131027e01382f724ce02669b8846322c9002602c809100120b140d2409188ca4a42004c00900b20b1401395b30302030419d82b32796533ca2f84d71a3e355401a847f0231009e5fb80128013016400482132522122c5fb94cf00b200241099267283e4edc2ec84ff25220864a0c839b05660bdc10282c7058a17ec27385a328be120404f809905aa0c6c958814101a600540488f6f14920e7408d8f391caa38040138f6c82370e6c1e380b081230e6c59b853b078e0242058c091166e40ca04cc39b0236026400a8673018a2cdc058411b92720a22075c48116e9002602c86090ba213e410a84f7026a183c1cd82c7058a2fdc2458481013e0c7c60d92b12256556c47c8573001102c665d83c7200901662df805901620f940ac40b180b202c42df83d90b7210e4b42934f062102c618f80590916148c058920f0b722fdc009811a816301642df83df17ee423430280b124ce0d64af340b180b216fc1ef85b908722fdc2c580130b4101662df91bd0c0e174427b84b30c1e4a4410b85b926b602c4251912b2d6657543f081a92cfa10e4af68bf700b208242fd84e70b461ac40aa95eb03ce0eec3e18c9d18b2336c0758cd083cf16e48de935b0162046eaea95d2816316fc8de86070ba213dc2598bf700b2183c9ad85b901864a4410b81cb0fc2003422385630f920ea414d82f302361a94831902b13960b9c35e87310d6202c40f384c485e70ea430385d10f9216fc8de935b0b72030c948860f042e0bca180c45b124a10bc489429b8752181c2e887c926b616e48de80c30c1e4a4410b85bf05360bceaad906305e344ac605429b875216fc8de86070ba213dc2598bf700b24d6c948860f042e1f842fd84e70b461a940a0c93902810a266be8cbb0f864012123c31f2bcd079e46f830129c905560aa900283b70d8ca4682bb03ce50741af4045808a14142818f5a829b50942ec85d11e1603840a68627066e33dc69b85bf01de508a0b4c2470306348a0abc5b90c4a34ac311414d9ac212c2061d6e90185050e76581db204104ee0ab898a825734441a3955b0849) (ReplayFast.packedGroup 6 0x134af88d11057e0d1cb0f821f087258ec0779051037e5aac50c4037820a024401b812b19de0a3c113800f00ca0d8c02a8d11057e072c0dc821703ca0d1cb0f8d1f0ac64f8c8e1955b06860cac187823b0a1e02c4af184cb03d615343a8873909e20dec1e6817c8257024417541059a22591c0828ae708490416b238091019604aa048c00d012202c41ed810520a20504af882bf1cb105060828091016208ec1b18191035609dc02a85e1001e0504aa68224820b041415f8eca820b344415f854e8123587c0828547068e344415f845d08be414cb23852b028608cc04891ae820b220cb0f85831a220d1c22e80d10ac6111c15f8a0306c6015426585472196050c11381050a9a06343aa871d0e620e3400784c3081d108e5fb9233071a0cc400780b10ed61c7420dd32305f9103e18f932305b1102e254946d2a8e435a02ac05514dd052602a8148828301540a0404b80aa012a01dc0550075068602a81a0810b015404243fd80aa2a721f5c05516ad0e9e02a856481d3015407441bb80aa06ea04ec05501390d2602a8348874b015453b412780aa049a1cec0550cb109be02a826e871b0154252438780aa327a1c2c055172d0a1e02a828686eb0154317429780aa0a5a1b6c05529ad0d8602a881a86b701542a0435980aa15121abc05511150d4e02a8868869f0154422433380aa2d62198c05514990ca602a8a98863f01545a2431b80aa2742188c05515150c3602a8acc860f015456c42fd80aa28fa17bc05512c90bd602a89c485e7015458c42e780aa2af216cc05516410b5602a8906857b015449142b980aa24ea15ac05511690ace02a89aa856301544cd429d80aa150a14dc05514390a5602a897c851301544b0428580aa261213ec055172109de02a8a64848f015456d424580aa2eca11ec055166508be02a8aa4845701545ae422980aa2e52112c0551509088e02a8a94843b0154504420b80aa27da0fec05512ad07e602a8a8083e3015447541ed80aa24fa0f3c05512dd078e02a894083930154460413580aa2442090c05511ad04062968064816329f402ac101039604d4058812121ea0a1402a41358392048617a813480ab015431e863f024102c639180b083bb1a7c03241d5801e25e424f95a4838b0c749328860837b0c5c196814a836f05940718180836b064c08f81fc836758b400741ad804a08ba0d4c32f062d067e627806482cb067c0b283c9077a362479982531f4105960b281790786360c1298f2a833f067c0d483bf1f2a3ca41298d8083533e9479a82531b1d067e6c28f9b04a63cba0c0c1811dca3bd41df8edc8303060477083c31db106061e483bd1dd1017e02f821f08ea0d6a0bec17d0302123c15c4181860e334a0beccc3077e33320bccf2704a635fa0bacc3d091e330a0b9c29500c905ae3d1806482cb3e5c1e18f9282b717cc006869082ab0cec0d2862b11c6218476b40178676005c28d822d10b612747b74151a942291a0a4c6c3013a069476641479d2a395c2478e9082832744488867f153104d60a08135039600342fd80650c7e2f84201413584fa04d20a0c1350e4604d487a9267048e04d487a85fb00265ba4933813b09aa533c26b945f1a3e3554ae4413bad5615dc37e94cc826b49242ab8064812f322c5bc408da2e6019203ec53100c901660e883948053113c032400f801a263c0078059001201f40148a5280fb233452e8a510276290a02cca5b02aa003c87a81b314ba179c9978148801f2964046809700b2003c03e800d1346178c7b988e080b3003c02c8097011a2a24470822b157d025e006898f00b20234466809700fa11540cc85e32785025e2f1819917de27fa046c059001a264448a85e3023e1ae42b3405980b22334007800d131e28445288a590bc606640468a57219a4a543b586110d9e1d4c34086bf028e434c1a6894d063a0a6404b822703ba2954b0a957314a655fc52e409786260c5c166813d02ca0b8a046c00d131e003c5088a590332178c0468a5321a6436c0a3957b063a43044a686cf24ca0d34166829904ed02362f18097028e253202cc05921ea296a02cc8cd14b2003c508800d1212294452d814700aa253404b8a52801f0544007872302a9003e046815500b229742f3800d02822424866877328aa01940ad8387001e0af426a838d03961434113813482b7016452e800d02822424a15408d811a05440aac05514a5023604681518282296a046c00d0282242402c8a5d14b20d8c4668a51129a023451b4149801a263a046c08d2a9205cc032408d889a4d3404695488283290c0ad800d131e2944466813b82f253a209ac8cd129a096451b4121801a27b208ec1490959046e1398c008017141c00540f18a521162069c519259200cc1d940c58dda0e0a05bca710ad629b2032c0c500ca4fb450580d31466289c0ce8a2701a6003451187590275019651580b7028215bc09080b3018a0194069850101e2002409a8597023903c60a08121016602dc2b780f10bda28a436d811b261643dc5178227063a145209ac50101a603c403280b70bda048406287152d8229eca2b41218f62178c86685e3016e019406985010ec61e4c0908a2f14f650bc18e88f5026a089c288814180ca28b209ac0f101a601942808a7b145e0c4c2ec9425145212d4b6d94910b5d048603280f101a6140415d94151046)) (q (ReplayFast.packedGroup 6 0x22e22882f481130adc9e481cb04761e3c02a85a3074a11e431640738b1215f2035d69f254e1ed2034c2f505b20b5417383a704c1017e0bb86810369016e0d5805b1aba09346b3405b85960942025c00d041500ce15a8199051100b600480f5088e000401685b5058a086410786090c1e17542e883e5018e01ec63e95d1003a006c007858d0832055425485e11ede44a4530402d81ea00b41f295d2805b41d40068009088e0004303860f0fc216442ea8217042223f43e6804f0d4a049474c845d005e00c408484050b7212bc0d2802d063a0c545a488c3045a215c0ca8432805b069400084af0066012c0168b371b21012e257800f1f3a40b4025817900b63cb4798848f1cdd016e0d2825309d6238c6a3404b834a12bc07181d51dcd00ce00084af0b460c047d38033005a407c7988f5f201a361c208811a8067247419f8934805b00b428386eb208100b67b484871c4500ae016802b0a061baa016cca3205d00ae7ae8505205900561bf8064800300040354013851a0192005c3e7099a0192000c001002a5052000c001001a002c2f98013246606ec000800b0be6123200cc4c100c9000600a80010b6e23742c28018800300542db85bf0016187c015801524c6004c2f985d511ba0c4c85c82c504320002015c00b0baa174c00a926311ba320424280af0b6e00cc622400b802a498ca39800b05b6500c07085bf00560864304836100d23062015c01501c216fc01581e1005a005407085b711ba0062016c0150b7e0b1c46e800b0bb6070c16d802d0c1208840258c1b030e0d84039404b801a004c02d402d80561b0c00a9263005a120400582dd05d216fc16385b705b6500c02586212a2e01a46cd404b8492012a016c00b002a16fc2ec93b7058e038446e8263005a5b3c025402d84c6237424591f4805700542df947324c60cbca8695030592545c0b4400b802a498c005940301c216fc78582c71b8e012c19b802c8017533c00a85bf0056005493188dd058e0b14025860d00be083c10c8609000302742aa81a50002002c762405f805e098c8ef805f07da069c36180ea80bf43bc8ef404b8c46189c19b8d9a803321d42748064802b006400a88dd20a2012ca398237003a00cc16d82ed00be0cdc153831480bf237411b802b02ae16d4070801d230a06e42cc905100e6399c6cf80f500ca034c8ef81430519012e00a81dd11ba41442ea801907460814017806902960c6200cc01511ba00642ea83ad0f1900660518019002a23740ab85b520a21664132401580be005419b80cd2ab6012c2da808901d9012e19b81ef001a2fdc05d88dd0b723b2c2b1822701165064025408b8ac62374006861d21de012e1d280b12466012c322405f802a0cdc060805f0b6a055c044c6290baa358202fc015066e032cb1b805f065a2c8a034c33701962c8c0c193f680bf0054b1b833701962c8c0c193f70552032c92d835e802b00540678587066a4cca00ac8dd002a399c03280690112017c0a680d12ba616e407c80ef01ea158c134826d044e072c08a808b074a02c402a852d03d5022e0e5806511ba17cc303941923ea11f4082808b01f50456ae980ef04da072c13482270a9216e42b180f501f2053403288dd0c3e0244956830f0c0e463407d8165020b04540824165acee0daa08ac00d051a04544d2851d124d04562b081ea81f7019423f847d107503462d48090811358dc68280fb1b7501a61978025270e080c692405f811200549f28e6700ca237476d8069001216a417780bf01a2017c082c903123e24a4498856d11cd0346004800d00ca237402f80d1124e2404346817a81a3002400688dd043e107c03c83b3001200342f9854b0c12424c032828d05d2238c296853a80bf00242f986090c0e23742f9800d00bd022e0a59057022a071a02fc065043e017c03c854b21260ecc0a5883a80d3022400a8e6700ca23741d280b100d203ec00980550a5a4e4caae40698162005446e83a51cce00346cd80d11b7647947ac8203063a004c0344089802a399c46e800d01ea366c0688dbb2ba2479417782030c460e94058831d065e17447ac81f300d348cc00783f70209005600c801506c217cc30383e500d10066006814d102d005604580890352006400a836107f2528a00cc0190056003410f81f500120d820a1c8e30a4e17fc071406b83b6050c2f9806b1c521864721865c80d7050c2f98609036e11f40ed814311ba17cc877806b283242a48c682ef00ca50543d181810432085c0268164836f4d6c0a1406b828617cc303847d028601ac0ed91e911ba17cc877918d00ca093c10c8069042e013403d801d0036007c687851f05de06da0b2c16501c5093e0a181db23d223742f990ef231a0024177826283b743cc0a141c7a17a17720e1c1c3046d050e0ed8143038e02c20edc1431a0602c20a1c143043a076c02a81e5059e47640fe41e5801a0ac20edc01302870aec0ed80650b7216fc22f85470285076e46e854703b601541d2827706620f4417e41dd91ba41443ff85d109c608da0dfd1ab03b906e646e94cf202506ae7848d53049e3c420bdc37f02f5064678683a4831b0bd40e882f681230244a45417da92a0c2a0a0c44d00c904aea5c820a81230aec0484105874e43441734091801a08ec0588bf700aa132c9198227016250b43224037820a024409580372be2) (ReplayFast.packedGroup 6 0x1cc409d8001001a02741438095007504ee006813a816f0fdc00694330561023e902821d00aa000467c80b7001a023a0bec73b0c8213bc61d85b2811f0ac491980550dc6072c9e48299011e0bf43748276813f12c404f84ae812329242548ec080d70244035823b03460b740f7831703861edc0be41c3847617642ad8c4b07fe30d4103907d0bb208ec0e1855e83df08ec0d185d90ab6312c2af95c323b605f41ff8c35040e070e5958398834708ec23392650fba02f4ad98eca80d702c40fc81c300aa132c2f0800d05624a543c090db0ea6416c03581a3001d070e5fb800d0562178c86d90c103de070c2ba41ef8bc6436c86087810e9a43343c98121016207e4035881283d7024c15e406b8b960b342e3806b0449078600a818a83bf3a0c81e848f206907760a88120828730246fd81431be1076e66c848f19c507560ef945b0169071e7798eed091e39a20e2c0fb0b5906e60dc80548387521c16b408b811626420d0c3f7034106ee2f1933c83730a840788c108117022c2014035806a08fc2848b10836f0034159414f84fa0a544c881d1029d06ae186904f141d068e1f5875708da0cc20ccc43f080d058e1228451045103ae0758fcc80bb431482d84db04fa0ccc02e83f10ab21dfc2b18b010489054e94080b082a307f404982fc81b70484184821c81b3036c06c8ddc829337a40a48de12b7e378c0a18169180a379407a87b88293046c08a8de51ec6378a09dc2f5023e0b5209bcced15ee311a094c1291dca3bd40a18c56825304a40ab816918b904a6629814d1dd1047603b853b029a05a40a940f39c6204cc76440eb9fa6123c73b40e193de2e1c499867f15450326a0c957101c2032c25840c1834a038c42b853d1a5a22ca054c8e301da1b32029c02100d217d423e86068043008402980f300aa0e1c0768447001e0ccc24e823900a9014e198802100a60f4c1ef83e1001e3b4415184b104ee0a8c24e912b1c9e4e4425e405d84fa413c1994053804203cc02a805301da07e2029c0cd00a64444240907500d210d421c8521017e140457081a3035604dc0648345041a38542d392ed0d2605e43a586b280a741d406680532256429c605405387be1232010c11d0042006c029805d015202fc066812d091a068c60540a9801a00841cb923300aa007c08e806908c642740068198814718e40518701082a0632010c06915c204740068001088e0decaad858b02760d0c0548055246659dc8ef8d6905be0cf4b55800f025202c4265800d02a200840cd40a9800204742c5955b0686489403484d3001e02a4aad8005250e07cc07580c12256120c60540a980020fac054869d06da2f3a09dc001023a556c9128069088e00140db8055071e134c29296151eae04ec1c68149000a0b1494381f301d6042c0b180c1181506de006837b09ce59dc8ef8d692d56003c05885e102a2000421141ab834a1b0c0648481183504761c8811d00d20034919805508ba0e2c0ccc44706f6003c20296ab01620546265819b0c7206343809566823b01a41c8805515c20aec13485b92662089c2b1826a8147178431c83950e020bd40f183f5039101a6051806901e6015405bc0f103f101a6000806901460892054c00103da003410585e3088e0dec5fb823d269a0a12034c0a304ee028c03480a9035203cc5fb8ae10c2612cc002837b023a0bf405b81fc823b06a4a67858b001a0e942f182b3010a4a1c1628bbb08721684ae981430a0e2de407a8bb4816f0e942f68447269a07c494382c50ac603ac66e90f68153028c1bd8391016e02a41d240b781460e4402a83a5099203c41bd8ae1011e066c0e5826c811f0a6415d82b7069101a605183a5088e0dec00680690722015491980f1099202a417e934b0336023c0e5834528ba0e1419984a121b102a602a84c901d2066a034c00d068a028c0d480f317ee02a416a82f505ee047c03440a9814600340d480f32ab60d148728ae117ee02dc1bd80a8816f178c0e4808503322ee2054c447225204d49a6894a8147028c05480f3016e29b2079c39108c102de05180a90136178c53180b7088e04041ef935b0fc22a0c50d8a4b0942067486c40a9815241d417f908e815302dc07980090002111c00680a9132628545388a470bda128466a872b0e5219f435b905b11a244740da82e5298e186c4a882cd038a29aa054c00d016e0dec0798009088e1784000811d141e26344658395023e18440e580a902a104768948a1f27ba2362079c009088e00141bd8a5f0bc2040422e83930716117c51c88cf14260004170934d063a08b408e894e816f028c5308a75000229e452484a1001229a422380f3142e1f4466a40a3835602dc2f0852926b61f845308a17147a29e452484a10146234a05bc1ab26b6168c0db839114d2297c53880b7001a0a4c2f194fb148d06de2d184608357168c2458460826f3bf4729813719d506a61d2810100a9069e1b68229093a08aa0c3c2f51a1a0bda0c1c3bb06b506061dd835882f70eec1d0417987760a72032c3bd00c905a61e1806482cb0f040324157878a01920aac3cb00c905361e7806482870f1c032411b8792019208ac3bf00c904161e6806481f7115403240f9873e0192076c53700c903ae2c5906281c3000439a406f800201ba069c0012c9503461c083d6818300243ae40af8a0e0e72051c1992a5d))) (q (q (ReplayFast.packedGroup 6 0x6ca025c24b009500ee010802500ba01ac188800d00760aca02ec055004a008412382e7004207c41448a0f0bc20c34a7d856300ba111c2288307001a0acc0e8949b04b5017601081f1051206dc010830d141e12842f090d9031e0d3c0cb94fb0bde44e414180930ed61c0c20b842b06de1b1c1c18695269a0df461286a908ee1ddc427832680af178486d90c12af61c440e8923f05c5011e34e80da806f436c3898488806700840128037004a01542f08021006607f40238a0f03e2091c18382e70f02416c00682b31a1a0744007825b0b4e4fba023c00d024201542f081930c221b5c34193b9036a100a019c05100420154025804705120c8c192800d0042178430886d721b6430415a82f70512168c03381e32dbe01740e780331a3a0bdc03385e100ae4d2c05184271141015e0338421010100ce01085e100ae0a5401980d121b101762f080210f0243140f38395001e51c414a840d00663892023c04b00a201542f08047026a0b5431c90db0f021a6c86090c5001a07240e8800f05c60164a3884a92b260b4c1688411037619d49fa404780aa0174023800d00bd011e025805100420b9c1928323074e01542f080210f02416c30886d705e60b9c1a6829f001a061c02393ef001d017602580510042019c02a85e10126017431c86110f021c0436b8683218a01a420b842100c605740b6800f28e206ac0ec8323069a0a7c062406980aa1784010804b00ba43343958781218a416c30886830dae024c028840d00c605740b6800f210a04fc186831f14020c8c1a6829f27de102c0238d0d0561018e010809c80bb012c2d1805100ce01542f0805d02ce18e49a687910e761084072836500720804113827b182a0d9c89987470e0a018c9a9938b032202c2031c42102d205ec0bc90ff0a0653ea02ec05100aa024c03385e1004218449a687910dae1a0c210836502ba057c0b6810300ba074c0e681d1055e018c1a681b680c709d4073866080bb178431c873b269a096412d819b09e2039c26791428097014401281ed050a08f4049804b0042091c18e80550bc208a430882590d06089c925813d060a0034117840102550146010802500aa1784028824703da434c114404b804a0a14025805480a3008402a85e100ba01542f0806300a204d2031c82b00a901760288a0e80970744025403780d600dc34e8025004201ac117832900aa1784028d46d001d00de010800d056200dc01dc2ab03e100de012802100d61a74006814505610086012800d056200dc007802104ee178c0d38e4901f607e201bc021007600dc652800f001a48cc0d382fd0f0201744018276806f003c00680b1034e0ac42f1878105fa43141fb904d0661008601b805100420034919803b058a2fec058822504ee0cc4074812105fa0774a7d863904b2158c380879a80bf0bd40c68394804300eca3084d3269e07cc94393350b02556c8848021091a44acaf54051806e0a14006803703c6178c14a81e729f6158c01b81e7001a078c2f18295058a16f422391288077017c01d8051058a00dc000945f01a64a1c99a948109ae03f4b5380c32baa128cae9845d244a33cc00781a703ba01b202fc00d0076014400083a5044a02c4919800100c615bc02f4051804a0e34112800d0562178c01d8375074a018ca7c403b804a0894028803b250e158c0068ca5074a0094031923300bf017c007405183f2014401d8ca500aa0034919806900e60e9404484bf029d014601d8ca500aa003403983a5012a07e4028808f011601d414b409583f2003401d8025049601cc65283a500c648cc2b594f9074a01cc01d8ca500aa03c4006923300d20d1425083570231023e01d8ca500aa03c4006923300e6221c1d2405180a20ff43b04073801a00ec652802500e608f40b18245043608ac10583a500aa1324031923324ba18e40be822f0b9e11b40074073804a086c10580551a1a0a12034c025074a0bcc18f8333045611440788886807701cc1da8069004a0e94246846104de40945eb812701f200ec1994069804a003401b82c5091a17e4047945f09aa13dc99a81590b765a5403491091bfd023e1d2800d00aa06a40f0818680e701cc1d2800d011e14cc1bd838f071601540d4818a811f00c409784e108de007c246838b004a0de42fc83d907ba1d7c05682a5014a044c17e4073874a00341f88369001e009403181a70bf24da41668533091a329402a923309924864236831b063e1eec09a406d8162358c0d08d8a80bf069ca7c4057852a12840f3403b8ad600ea028ca0108a2088a024c3f72ace49fcade4025866209dc012800d00920724087800e8093012400682770002178c02b8051050d015ea2d802480a338740074049801a0bd401282ab05a900ee137807d26350096007800d007600940e4403b80a2009401d821d0bc60ad416a813502ee18e438e873b0ea6017c058806d074a58bc02a80570bc618e432081f1057a01240dc406d8bc601cc03681f080bf11b42f183f7264654649a2849b03e20e9422592d280a3009400082b8804b0794012803b03fa017c14d402584ee087401d80511932009400682b1032a047c0a881708077023c10e81ad016200ec05b8095066102de00081f8812b003415885e30c221afc31c87530ed61c7417e800f07ee02dc99193450ac6126c9ab83a48077003415885e30ed6) (ReplayFast.packedGroup 6 0x271c4f6899108a217849ee406380da019c031406d802e01a40c98067034a01b401091c11322118405a8bc52ae501b6035809b004226442f980fb24e608d4397831d0c8218942b1806d00fa2652036c1c5132101aeac6802080d3005c4c440678042005c02e8001135a264400489ed0bc2274ca37800e80bb01640108017132206543098063001201740a084f30e5655ec4c94063802e26440ca81a508c202d42798bc521bd01764de875913810166010848b001501560a18dfb181256fc0828dee809f02ac06b811517fe36d2025c0210be60e24ab84045888212c201dc7450e96445c32791ad014e2fa200bc0210fc211f400b4035a66e0082016c02f0a960be2015c949028200a44bd401780420bfc00b835d0042005c17f933927da1f8424580b305860b14015966d042a584c27f8461095e052407980b5023e05cc4678fdf09763b3a015c021002e0bfc015912d1836008423f87e080570084aba8017804200ac87885d10baa0bfc9f687e1091602cc85383b7005a463c1a896c5058a59fc18a808d00422b9c85393390b3e1becb62800f231e59fc1db8e05041e007400f95f7080a156c00b804101d6038407d8452805b008457393ed05fe0d5442a402b80424fb417f82b7110a035492840198032009c015802d020a076c621402da022123c73f402b829a046c0ba4027804e053408d8cc8804f338c0829016803304dc67f815503bd005e7e18fd700ca3f2a005c0210fc2003c307860726b617942fa84af034a009c025800b088e00cc78b85532ab2005c00c802b005a12a424e8acf170609544bf402d9dfe3aec2d38f00805700843f081a5005601645c9402b89522f1c7128a628033283c5248a4b003215ac5a6897116362d1c2f08529030900667818ebf0a5207a200bc8e30d9a149c07194e5002e1784294856b0eca283a005c0210c0e1f840d285f5001600641f788750906015200bc6cd0a4e53942b5802c80170084303860f004e17d42e885d5001e003437c82110076002c00b802b006a17842f189cc806b00843f0935b0c0e009c2fa8a49141e291446f85630baa003c3c0863921a21cec18e8315062604f4038849306f62d342768b5a805700842b18607004e1f849ad800f095e17d42f285d5005a00ac4c8804f0bc60c7453087810626416c03893ef14be0dec6508b92805700843f081a500b1005e010935b0c0e002c2b1800f0ba2183c37c87e1001a069425785e5002e00ac0168058802f00843f0833b0089002e01086070c1e009c02587e1042e0864917935b0baa002c958912d0d4a04bc086912b018200bc06582411aad002e01086070c1e1f8400682110ba21be40d2800f26b612bc2fa800b0676005c5958559006a011628d8ed5148900d601087e126b6003c02e802b845a013a005c0210c0e174c00785d50bea009c2e8860f0df2084401d8e75001a012c0158591001604945958559021500ae01086070ba6003c2ea85f5004e174430786f9042200ec73a800d26b612bc1c58c81006a04f4022846d00c600ac04840639ede4c5c2f08a68808b00849ad84af149201147b78a35148a127c95440358042120c30385d51e161f840d2800f26b612bc2fa85d12c02352401a831d0d5a53fc0318a491ede3d642478a4500421f8446f8e6a80c700849ad87e1001e013c02ec0210c0e009c3f081a5001e4d6c25785f50bca01640ca889b0d9a18ec016404f9322178c308946d0dae53941a58ace807700849ad84af0fc2031cb36800b2cee1ee405d853f2b86052c18a8016804f008430780270b7e00ec10c80188077008401385bf0c1e0864031402d91c605fca72402780421f840d2802709060172013c021001a111c03386070bea1754307935b001e1f842c8853300761e0c0df86150432013c01685b9024a29240848021141e00240d280691692352418e8027032644c2013c4af028e009c59f896903a22642013c0270fbe2d32034c021141e002418c833b0a36009405c88df21a1019e010804b0c1d018e01086070bea16dc1f6844310e9017e32e8e43013d016624e8ef88097012c01087e1034a120c02c805da0ea014c6ff40598042181c2fa87e1034a014400c887500ab03341784051a45e50ea025c021001a011c299803b0c0e17d414581be808f183c010403b8042085c30385f5037d00ce01083a90012118200cc0210c0e17d400c40259402264448686d1168d00860198025218e0084246803b08c209bc04e81a51de100ee0128bf70065009600680210076283c0128247008e003a01dc00f0076014415880550096011e0288781218a416c02340558c221a0c0da8134808f00940d393ef008e4132028c0250066069c257803b0bc60c6c17a820b010a01445de9341269d014601281a7095e0e94028874f0161014601983a5194a0bec25b80f917a6361c0cf81ea80970094105822903da178ca37404787e200cc2b19281083602c201dc0250066079c0f182f7050a11b42f184a90bde53e4836906f0ac60fc40a94033801e01542f0804b00761e043878033091100ee01d804b00a20c8c192804700aa178430886bf001e00941a982f303ce04d4006831b03a25b7c02c825b05c60e0414f85cd05a2069c1f9906c808f079402a8021004a01ac2f086110d8a011c007404b804a08a40f6802100aa08ac2f0804b050a01ac1178781218a)) (q (ReplayFast.packedGroup 6 0x2c02e806d004a01c60ce8195010101b6044800d01ee004a02fc0270a750176005800d004a01c423f847d00be017407480e70b7e13fc05c876b0e6203540ea80c3023e02d202fc06d014e017c0ca811f02823722033c11d00ce01da012c0d3010601fc0068024810701640418071001a002c044847d001e12bc8aa8fe9200a04547f980f7886a1a42041c471095e002cae285e300e2020c533800f0bde11b48aa930f200a3ff430d816919361e52079c4af1dfe15a4028409180460372028c0912b1d00b6028802c80eb01d401640f1a87200b2075c21100590226044802c81d3086401640e7842e00b2051c2090059027e0438fd8813b0fa40b54091893e2c1a033c06702d205346034067981e055c6f9405d80ba019c08d81551979019e65b81051ffd01767f28cb1029a3faa023c0f901ad01062c98441012500f602e88b8806b027c048402f80fe0274285402d808e020c01780350012019c006966d225604bc01680cb05762152017c067025e0444018802f225603340658131225a1a9405892b101ce00f404382050b3e0ee418a80410146377a073c067008e020cb36407381f60504039406780c6011c041803501ce031c0338af120ea03a40758ec3022a3b3a075c035008e020c07380c700ce2bc4074907501d638b408a8e3681d7011c073806715e200d40418133029103a671780e91d89019e01a80470106039c063806701e23f2408d80ea81e3011c041816900ca38dc7678fc1026612040a440eb808e38bc7dc8ec5090203a60998de281cf1b2c02340e581ca03ec0148b1481cb00045a18141162d03260008460814b455486b406f814a0334037406d80da2672061c0ff028203ec482405f8186290200bc01700bd02a600b80a88043032401040e382b60082004c00900410386196802081bf005c222802081bb005c07140db8042005c3cb40d982de008206bc0170a4d01be037802081ab005c27940d3802e08b2068c0170a3502e600b80b8818b005c88c40c3802e0c82060d18d004102de00b8ac88167005c47140b199260082057c3a9004102b600b86cc814f005c46140a5802e1972051c01710b5027600b88de813755c40104097802e567a04ac0172535024ea51802081235064010408fa6b60082046d1c10041022e30380208113181401040878bea0082042c5f30041020e24580208103005c462407f802e283a03cc017156d01ce00b8aba80e3005c19d4061802e0ce202ac017068100f630480208077005c565403984622d6a003cb4d093e2cfa001cdfb00e237c4003800307ba37da003c01700e237c46048007020a020a003c021002e302403080711be200f46ee8073000e4d6c43a841d08864dc43568dfd1b9237ac2d38038800f0084039803d1bba30240388df100ce181400383d51bde48e4323864d2282445c3a4803b00f2375c104805509d6374a03cc021007a01c46f8966b001a07dc282821f1bfa110c62280310ebe0dcc03c9415015a165c2cd8335052206f201dc0711be200f46ee800d030605e427585a30b4e374c01d8dfd1bae110c62288bf0ebe01e46ed82332c5501ce01e8ddd181201c46f880670a0201cc1ea8def2472191c32691170e92060c2758dd30412375c13981fe80e746f40104071873601cc038814280e700f46ee80670422085c0018dd71ba609cc28389e50d2e1d2c0c184eb1bde0f8c6fb400380ce08446eb82171ba606bc01e8ddd04e637ec026800301b2094c8578dfd007e5b54453850125c237c201fc04304a61a3c89f86870d5e075c07688b0807b0084033820d1bae084c6e98dfb007a191c88b93a31bfa02040d78219007e44ac0978d95225a05840178df91bd601fc13f8df7085246b4302800709f637d4280855106ed00fe033820d1bae084c6e9803d0c8e445c0d7821927aa37ac03b80f700e500f600b808100ce086460482131ba600f46fd8be9007e050c041cdef23c203349b8912b00ed020600b80670432302406e81a51b9101c603880208077019c104803b1ba5015603382091ba637ec0c1850100770704828945b0892376a003c021002e002401d8ddd09ce37ec60480551be2050c0038183015e14042818dd71bfa025c2cb8c93034a01da003c0df00ce1d143a591170c9e2fa4003803d114e374c1048dd680ab0084604800900ce00ec6ee80df1bf6181402a8105212a37bc6fa95bf1eea585428c8083041242e46fe8dd31bb6169c96640558042005c004803b1bba139c6fd8c0907aa483c6f792390c9a1d240c181810a02169c6fe85970886324c2cd8f8b00ed00ee0108dfb00ce00ec2fa80550102086460481051eea37ba040c20d00cd015601d8067004217d410682132c2a4e0ca76808707aa0eac848403b89ce37ec03380550102302410682131bae374c933803d035e02140438a7f1bfa141401d8182810f005c1d7408580ce08346eb82131ba606bc01e824b055a075c345874b030602bc2828df1181a37f2040c21900cd0156033821900a901d60108217010d01ce00b922680db005c4c3898880cf01b4033828108fe3f42036c06d00e6019c65381391cba3f446f28481020e02348b19095256203ac00740738042122c7e8407189160fb2036c1311d91019e7e8806300ce03cc23f8de480cf00847e8848b2cd9018e00b81a480bb0084033805d00da27d403480630752) (q (ReplayFast.packedGroup 6 0xc04680cd002647841d8801f0142021caad866d082642540088063095e001c02f40018006021c0468005019a004c1d891e12ab619b416684d70022018c00080d9282a12bc007805d004e002405980b7251e0372007c0050176002c001808d019a004c8f083b1003e0284043955b0cda104c007909500220052006c00d00ed004e00880050006021c045808d2ab6011a008c005019a02ec0658003011a005c074807b003a007cae9802d01d60ec404f83991126095a006c00b0006023403180c30a7605343f84005802200140018087011602340318025002e11f49a78013001a027402680e701e200642ee84dd09be136c204858d003601ec05e8243005e00844a4802b022d0086001808d013a039c026806300b6008c08a81691db9006600180eb073100360018087011a009400b90950032013407380f10042052c01480350efe003454892fe801b003c00c80210296000c043808b011a039c008804d01e2011484a801308fa4d3c002800b001a018c01781c7018602d4015811f04b900be001808d01520242014c003010e022c046801901ce004402680f1008a42541cd847d269e0014031800700ba00bc059800900ae0372003c003010e022c23e934f001e02340319155005e00e400380ed01e50086001808d003600c46374019801e0114001808d212a021c045847d00220014005800d00c6006409e92b100ee030c05a8029023e178c3d340138006021c045847d001e0014005808d00c603a404e90950026011404980192562052c00d96e300be005608980508027000c0468005010e022c23e809d212a003ca7a8443006212c40a580188023001400180870116023400b800101b2003c23e85bf0b6e12bc0cc80e90b02006404e866d05ba052a002c003011a005c02080010b16004400293e501de118c8f295d30872097ca5d80c480230104001808d01ea03a4ae9400580060234043858b0116010400080d9083200cc23e8017001e111c002839b23ce10d41b8803100220b340a580550b722c8c2b1826d0396005400980b32b02144c5c18b3f167a2df200ac00d146a1224a5b803c802717840058003011a018c00a8049015600dc487400580060234043858b0116010400080d9083200cc23e80172912003c031801300da00bc05980b7000a132c04b8021027a052c052801b0e361c5c6d2875309ca089c98f8a388043000404a8b2307f635d2005c003010e11fc0454009801a0082001c00300b2002c01d80e9001100ee07a84628013002c02c80e7009a000c1db800900160164073804d00060edc031803f00863a4c75b8ee51a9603ac01d404380160164073804d00060edc0318017060605a46a38e8f1d6a31a402182530b5603ac74f81fb04e606bc2248a05215e3aa47718bb71dd500fe005805901ce013400183b700c63bd47748ebd1d2e35445e480651dc21ee407580bd1d4616fc16082791e0603e4072859e80773a8413981af007e2f8a004c02f01ae03e40048f331b123e84129803a801301f408080ad001202ca01dc26d01b9000e02c800b00c602fc06692d900f61ee4b09804d018e13fc00d80e9025a052cae9804f08c2030c0b980031c9a04cc77a400b802e003c02c800b011200ec2b88f63212a56fc8fa83b705ba0064066814a8077002c01d804788fa027201dc03b00830164230403b80b21f8c0238063256200ec020812900a6019caf54047801e00042578059008e3d8c84a95bf0031011e0078001095e0164031803b008204a483980531dfe3bbc2478e6c8083003c00084af0012016401780d70166455407c8101206100ee000800900b2003c031806d0026035c08080b2804b174c239808a804322ec0344017802e00ec0108017004a0034019808f00c602c40428061015e1a44033816a807700940478063016202140068061002e02bc34880752706028c03394ec8043039c9338020805301cc03c80290075005e012806b001a011c4c88017033a01a200bc00d008e01a4012800d0002011c05a801701d6039c02680df132626642f080ed0ed2354475180991d2d005e0128041010a462c00b80db009605ac04580678902019a030c0cf019a018404d4041804a0104060404b8002012c2344017804a021405d801680cf019c029853a808f0094023847d011d011e012800100e201bc023807f08c2098a03fc02500830104071406f808e0094031850100e2178c000808501d2013407380eb2d7e569c091807f00de012c3bd407f84ce008c06e8d511d463af413c8e9680df0094042804701d65afc03895a70246039c02680e900c61404000807f0152046c7508d4b1d6e3a4c0378eaa80ff00940428071008e03acb5f80e7009a03a403185010002048c0548e9d1d4e3a347598d4500df22fc13881b1007d011e012808f08fe01c4012800108c2018c02380b10182021400b80bb01c201bc3dc806680df0004230806302d6013405580c302e64062023c02500e20304000808506f601fc0b580df009a005c05d80e12c26013c06181731dea409c023802e80430094042806f002e0624010407f81920092038c06b004901b62578013005e4554818901d02ca33b202ecef31dfe046c76f402580c60164012805d088e01b403f80d1046901b602e806d01ea01ec00f91e720ea003c2578025093a01c47738eff022a3b7a036c00b08fa) (ReplayFast.packedGroup 1 0xc6000c043808d0016001405d80cd0022004c1d8866d003e104caad80a10002001c070800c800f000400280bb0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30982 : (runProg 6 (evenMask 217) (s30982,get4 s30982 0) p30982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h44 h46 h54 h61 h64 h76 h84 h91 h106 h107 h110 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u106 Z2380 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2386 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2391 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2393 106) 110) 126)
  have good : Claims4 f s30982 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4339 u27 27) u91 91) u109 109),(R Z7791 u44 44),(R u1 Z3 1)⟩,⟨(R u84 Z947 84),(R (R (R Z5424 u27 27) u91 91) u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1897,Z6732,Z1897,Z1897⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7170 u116 116),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4647 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5506 u27 27) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u106 Z2177 106),Z6818,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3456,(R Z7375 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5007 u78 78) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1443 u76 76) u91 91),Z5698,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2613,Z6893,Z2613,Z2613⟩,⟨Z3675,Z7487,Z3675,Z3675⟩⟩,⟨⟨(R u71 Z745 71),Z5301,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1731,(R Z5841 u112 112),Z1731,Z1731⟩,⟨Z2857,Z7011,Z2857,Z2857⟩,⟨Z3873,Z7659,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4380 u102 102),(R Z7821 u116 116),(R u65 Z24 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5443 u27 27) u91 91) u102 102),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1984 7),Z6757,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3257,Z7220,Z3257,Z3257⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4712,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1197,Z5575,Z1197,Z1197⟩,⟨Z2407,(R Z6839 u28 28),Z2407,Z2407⟩,⟨Z3524,Z7418,Z3524,Z3524⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z5039 u78 78) u112 112),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1557,(R (R Z5736 u102 102) u112 112),Z1557,Z1557⟩,⟨(R Z2662 u116 116),(R Z6913 u44 44),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3753,(R Z7535 u44 44),Z3753,Z3753⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z5340,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1787,Z5860,Z1787,Z1787⟩,⟨Z2877,Z7054,Z2877,Z2877⟩,⟨(R (R (R Z4063 u27 27) u78 78) u91 91),(R Z7716 u116 116),(R (R (R Z4063 u27 27) u78 78) u91 91),(R (R (R Z4063 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4452,(R (R Z7849 u44 44) u116 116),(R u1 Z40 1)⟩,⟨Z1070,(R (R (R Z5463 u27 27) u91 91) u102 102),Z1070,Z1070⟩,⟨(R u71 Z2021 71),Z6773,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3335,Z7267,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z324 71),(R Z4950 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1224,(R Z5623 u107 107),Z1224,Z1224⟩,⟨(R (R Z2478 u46 46) u64 64),Z6856,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3589,(R Z7444 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z620,Z5206,Z620,Z620⟩,⟨(R Z1604 u91 91),(R (R Z5797 u107 107) u112 112),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2690 u20 20),(R Z6936 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3784,(R Z7589 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u65 Z851 65),(R Z5367 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R Z6309 u28 28),Z1822,Z1822⟩,⟨(R u57 Z2935 57),Z7073,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R Z4119 u78 78),(R (R Z7746 u28 28) u116 116),(R Z4119 u78 78),(R Z4119 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4592 u107 107) u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R (R (R Z5489 u27 27) u91 91) u112 112),Z1108,Z1108⟩,⟨(R (R Z2077 u102 102) u112 112),Z6794,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z3385,Z7298,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4983 u78 78) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1288,(R (R Z5672 u107 107) u109 109),Z1288,Z1288⟩,⟨(R u121 Z2550 121),(R Z6874 u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3641,(R Z7466 u116 116),Z3641,Z3641⟩⟩,⟨⟨Z705,Z5245,Z705,Z705⟩,⟨(R u1 Z1663 1),(R (R Z5818 u109 109) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2771 u125 125),(R Z6978 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3826,(R Z7621 u116 116),Z3826,Z3826⟩⟩,⟨⟨Z897,(R Z5398 u112 112),Z897,Z897⟩,⟨Z1857,Z6714,Z1857,Z1857⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7129 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z4295,(R Z7767 u28 28),Z4295,Z4295⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4343 u27 27) u91 91) u112 112),Z7798,(R u1 Z7 1)⟩,⟨(R u84 Z998 84),(R (R Z5429 u27 27) u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1922 u102 102) u109 109),Z6743,(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7190,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4664 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5513 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2210 u44 44),Z6822,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3491,Z7398,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5011 u78 78) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5702,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2632,(R Z6897 u44 44),Z2632,Z2632⟩,⟨Z3691,Z7505,Z3691,Z3691⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5314 u27 27) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1738 u42 42),(R Z5845 u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2862,(R Z7020 u116 116),Z2862,Z2862⟩,⟨Z3877,(R Z7688 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4404,Z7826,(R u65 Z28 65)⟩,⟨Z1032,(R (R Z5448 u27 27) u91 91),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z6761,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7244 u44 44),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4732,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1207 u20 20),(R Z5589 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2413,(R (R Z6844 u28 28) u44 44),Z2413,Z2413⟩,⟨Z3534,Z7427,Z3534,Z3534⟩⟩,⟨⟨(R Z519 u27 27),(R Z5043 u78 78),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1579 u27 27),(R Z5741 u102 102),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2667,Z6920,Z2667,Z2667⟩,⟨Z3758,Z7541,Z3758,Z3758⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z5349,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1792,Z5866,Z1792,Z1792⟩,⟨Z2888,(R Z7058 u28 28),Z2888,Z2888⟩,⟨(R (R Z4087 u78 78) u107 107),(R (R Z7728 u44 44) u116 116),(R (R Z4087 u78 78) u107 107),(R (R Z4087 u78 78) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4467,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1075,(R (R (R Z5476 u27 27) u91 91) u107 107),Z1075,Z1075⟩,⟨Z2032,Z6780,Z2032,Z2032⟩,⟨Z3352,Z7277,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z4955 u27 27) u78 78) u91 91) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1228,(R Z5634 u112 112),Z1228,Z1228⟩,⟨(R u57 Z2509 57),Z6860,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,(R Z7448 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z637,(R (R (R Z5211 u27 27) u91 91) u102 102),Z637,Z637⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5804 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2735,Z6940,Z2735,Z2735⟩,⟨Z3799,(R (R Z7593 u28 28) u44 44),Z3799,Z3799⟩⟩,⟨⟨Z859,(R (R Z5382 u107 107) u109 109),Z859,Z859⟩,⟨Z1830,(R Z6341 u116 116),Z1830,Z1830⟩,⟨(R u57 Z2945 57),Z7077,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4224 u109 109),(R (R Z7752 u28 28) u116 116),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4613 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5494 u27 27) u91 91),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2081 u112 112),Z6800,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3425,Z7302,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z361 71),(R Z4988 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1316,(R Z5678 u107 107),Z1316,Z1316⟩,⟨Z2570,(R (R Z6879 u44 44) u116 116),Z2570,Z2570⟩,⟨Z3647,(R Z7472 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5278 u107 107) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R Z5826 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2828,(R Z6988 u44 44),Z2828,Z2828⟩,⟨Z3832,(R Z7627 u44 44),Z3832,Z3832⟩⟩,⟨⟨(R u84 Z904 84),Z5405,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1867 u116 116),Z6718,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z3020 57),(R (R Z7135 u28 28) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4308,Z7773,Z4308,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4352 u27 27) u91 91),Z7803,(R u1 Z14 1)⟩,⟨(R u84 Z1004 84),(R (R (R Z5435 u27 27) u91 91) u109 109),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1931,Z6748,Z1931,Z1931⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7196,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z261,Z4680,Z261,Z261⟩,⟨(R u71 Z1171 71),Z5529,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6826,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3501,Z7405,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5027 u78 78) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1487,Z5706,Z1487,Z1487⟩,⟨Z2652,Z6901,Z2652,Z2652⟩,⟨Z3718,Z7515,Z3718,Z3718⟩⟩,⟨⟨Z768,(R (R (R Z5320 u27 27) u91 91) u112 112),Z768,Z768⟩,⟨(R u106 Z1752 106),(R Z5850 u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2866,(R Z7031 u44 44),Z2866,Z2866⟩,⟨Z3881,(R Z7701 u44 44),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4420,(R Z7830 u116 116),(R u65 Z32 65)⟩,⟨Z1049,(R (R Z5452 u27 27) u91 91),Z1049,Z1049⟩,⟨(R u7 Z1997 7),Z6765,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3321,(R Z7252 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z315 7),(R Z4932 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1213 84),Z5593,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),Z6848,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,⟨Z3550,Z7435,Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5047 u78 78),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1588,(R Z5750 u102 102),Z1588,Z1588⟩,⟨Z2672,Z6925,Z2672,Z2672⟩,⟨Z3762,Z7549,Z3762,Z3762⟩⟩,⟨⟨(R u1 Z817 1),(R Z5355 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1813 u107 107),Z5871,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7062,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R (R Z4096 u78 78) u112 112),(R (R Z7737 u28 28) u44 44),(R (R Z4096 u78 78) u112 112),(R (R Z4096 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4505,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R (R (R (R Z5481 u27 27) u91 91) u109 109) u112 112),Z1082,Z1082⟩,⟨Z2044,Z6785,Z2044,Z2044⟩,⟨Z3372,(R (R Z7288 u44 44) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4960 u27 27) u78 78) u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1244 57),Z5640,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2518 57),(R Z6865 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,(R Z7452 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z5216 u27 27) u91 91),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1640,(R Z5809 u107 107),Z1640,Z1640⟩,⟨Z2757,(R Z6944 u116 116),Z2757,Z2757⟩,⟨Z3805,Z7598,Z3805,Z3805⟩⟩,⟨⟨Z882,(R Z5388 u107 107),Z882,Z882⟩,⟨(R Z1839 u44 44),Z6597,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u121 Z2955 121),Z7084,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4244,(R (R Z7759 u28 28) u44 44),Z4244,Z4244⟩⟩⟩,⟨⟨⟨Z141,(R Z4620 u107 107),Z141,Z141⟩,⟨(R u7 Z1132 7),(R (R Z5498 u27 27) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6807,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3443,(R Z7322 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4994 u78 78) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5686 u109 109),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R Z2585 u54 54),Z6885,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3661,(R Z7479 u44 44),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z722 7),(R Z5284 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R Z5831 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2848,(R Z6996 u28 28),Z2848,Z2848⟩,⟨Z3858,Z7636,Z3858,Z3858⟩⟩,⟨⟨Z908,Z5410,Z908,Z908⟩,⟨Z1871,Z6723,Z1871,Z1871⟩,⟨(R u57 Z3032 57),Z7153,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4322 u27 27) u91 91),(R Z7778 u44 44),(R (R Z4322 u27 27) u91 91),(R (R Z4322 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4362 u27 27) u91 91),(R Z7810 u116 116),(R u65 Z20 65)⟩,⟨(R u84 Z1013 84),(R (R Z5439 u27 27) u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6753,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7200 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z270,Z4696,Z270,Z270⟩,⟨Z1182,(R Z5557 u107 107),Z1182,Z1182⟩,⟨(R Z2321 u61 61),Z6833,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3517,Z7411,Z3517,Z3517⟩⟩,⟨⟨Z436,(R (R Z5035 u78 78) u109 109),Z436,Z436⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5723 u102 102) u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2658,Z6906,Z2658,Z2658⟩,⟨Z3737,(R Z7528 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z774,(R (R Z5324 u27 27) u91 91),Z774,Z774⟩,⟨(R Z1761 u102 102),Z5855,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2873,Z7048,Z2873,Z2873⟩,⟨Z3886,Z7712,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4439 u109 109),(R Z7842 u116 116),(R u1 Z36 1)⟩,⟨Z1056,(R (R (R (R Z5457 u27 27) u91 91) u102 102) u112 112),Z1056,Z1056⟩,⟨(R u71 Z2013 71),(R Z6769 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3327,(R Z7256 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4941 u78 78) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1220 84),(R Z5604 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z6852 u44 44),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3566,(R Z7440 u44 44),Z3566,Z3566⟩⟩,⟨⟨(R u12 Z557 12),(R Z5053 u78 78),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1600 u91 91),(R (R Z5793 u107 107) u109 109),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2680,Z6932,Z2680,Z2680⟩,⟨Z3778,(R Z7564 u116 116),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z843 65),Z5360,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),Z6041,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7069,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨(R Z4108 u78 78),(R Z7741 u28 28),(R Z4108 u78 78),(R Z4108 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4536 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5485 u27 27) u91 91) u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2053,(R Z6789 u44 44),Z2053,Z2053⟩,⟨Z3378,Z7294,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4965 u27 27) u78 78) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1271 121),Z5650,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2542 121),Z6869,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,Z7461,Z3620,Z3620⟩⟩,⟨⟨Z663,(R (R Z5221 u27 27) u91 91),Z663,Z663⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5814 u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6957 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3821,Z7612,Z3821,Z3821⟩⟩,⟨⟨(R Z888 u20 20),(R Z5392 u109 109),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1849,Z6677,Z1849,Z1849⟩,⟨(R u121 Z2962 121),Z7107,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4272 u102 102),(R (R Z7763 u28 28) u44 44),(R Z4272 u102 102),(R Z4272 u102 102)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4636 u109 109),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1141 7),(R (R Z5502 u27 27) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6811,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3449,(R Z7359 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z369 71),(R Z4999 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1431 84),Z5693,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6889,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3668,(R Z7483 u44 44),Z3668,Z3668⟩⟩,⟨⟨(R u71 Z736 71),(R Z5291 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,(R Z5836 u109 109),Z1706,Z1706⟩,⟨Z2853,(R Z7000 u28 28),Z2853,Z2853⟩,⟨Z3862,(R (R Z7648 u28 28) u44 44),Z3862,Z3862⟩⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R (R Z5419 u27 27) u91 91),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1885,(R Z6727 u44 44),Z1885,Z1885⟩,⟨(R (R Z3069 u91 91) u107 107),Z7164,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,⟨(R (R (R Z4335 u27 27) u91 91) u107 107),(R Z7783 u44 44),(R (R (R Z4335 u27 27) u91 91) u107 107),(R (R (R Z4335 u27 27) u91 91) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4340 u27 27) u91 91) u109 109),(R (R Z7792 u44 44) u116 116),(R u1 Z4 1)⟩,⟨(R u84 Z950 84),(R (R Z5425 u27 27) u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1909,Z6733,Z1909,Z1909⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7173,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4652 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5507 u27 27) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z6819 u28 28),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3458,(R Z7390 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5008 u78 78) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,Z5699,Z1447,Z1447⟩,⟨Z2619,Z6894,Z2619,Z2619⟩,⟨Z3677,(R Z7488 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z746 71),Z5310,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1734 u42 42),(R Z5842 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2858,(R Z7014 u116 116),Z2858,Z2858⟩,⟨Z3874,Z7660,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4392 u109 109),Z7822,(R u65 Z25 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5445 u27 27) u91 91) u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1986 7),Z6758,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7223 u44 44),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4716,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1202,Z5578,Z1202,Z1202⟩,⟨Z2408,(R Z6841 u28 28),Z2408,Z2408⟩,⟨Z3528,(R Z7421 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u106 Z486 106),(R (R Z5040 u78 78) u112 112),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1562,(R (R Z5737 u102 102) u112 112),Z1562,Z1562⟩,⟨(R Z2663 u116 116),Z6917,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3754,Z7536,Z3754,Z3754⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R Z5344 u109 109),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨Z1788,Z5861,Z1788,Z1788⟩,⟨Z2878,Z7055,Z2878,Z2878⟩,⟨(R (R (R Z4064 u27 27) u78 78) u91 91),Z7724,(R (R (R Z4064 u27 27) u78 78) u91 91),(R (R (R Z4064 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4456,(R Z7850 u44 44),(R u1 Z41 1)⟩,⟨Z1072,(R (R (R (R Z5473 u27 27) u91 91) u107 107) u109 109),Z1072,Z1072⟩,⟨(R u71 Z2022 71),Z6774,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3337,Z7273,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4952 u27 27) u78 78) u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1225 84),(R Z5630 u109 109),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6857,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3591,(R Z7445 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z621,(R (R Z5208 u27 27) u91 91),Z621,Z621⟩,⟨(R Z1605 u91 91),(R (R Z5799 u107 107) u112 112),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2691 u20 20),Z6937,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3787,(R Z7590 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u65 Z853 65),(R Z5370 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,Z6313,Z1824,Z1824⟩,⟨(R u57 Z2939 57),Z7074,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4196 u27 27) u91 91),(R Z7747 u28 28),(R (R Z4196 u27 27) u91 91),(R (R Z4196 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4595 u107 107) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R (R (R Z5491 u27 27) u91 91) u112 112),Z1114,Z1114⟩,⟨(R (R Z2078 u102 102) u112 112),Z6795,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3386,Z7299,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z342 7),(R Z4985 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5673 u107 107) u112 112),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2551 121),Z6875,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3642,Z7468,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z707 7),(R Z5251 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R (R Z5820 u109 109) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2825,Z6979,Z2825,Z2825⟩,⟨Z3827,Z7622,Z3827,Z3827⟩⟩,⟨⟨(R u84 Z901 84),(R Z5401 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1859,Z6715,Z1859,Z1859⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7130 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z4296,(R (R Z7768 u28 28) u116 116),Z4296,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4344 u27 27) u91 91) u112 112),(R Z7799 u44 44),(R u1 Z11 1)⟩,⟨(R u84 Z999 84),(R (R Z5431 u27 27) u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1923 u109 109),(R Z6744 u44 44),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7191,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4665 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),Z5519,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u106 Z2282 106),Z6823,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3496,Z7400,Z3496,Z3496⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5021 u78 78) u107 107) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5703,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2634,Z6898,Z2634,Z2634⟩,⟨Z3692,Z7506,Z3692,Z3692⟩⟩,⟨⟨Z754,(R (R Z5315 u27 27) u91 91),Z754,Z754⟩,⟨(R u106 Z1740 106),(R Z5846 u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2863,Z7024,Z2863,Z2863⟩,⟨Z3878,(R (R Z7693 u28 28) u44 44),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4408,(R Z7827 u44 44),(R u65 Z29 65)⟩,⟨Z1038,(R (R Z5449 u27 27) u91 91),Z1038,Z1038⟩,⟨(R u7 Z1993 7),(R Z6762 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3263 u125 125),(R Z7248 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4924 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1208 u20 20),(R Z5590 u109 109),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2425,(R Z6845 u28 28),Z2425,Z2425⟩,⟨Z3545,Z7429,Z3545,Z3545⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5044 u78 78),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1581,(R Z5744 u102 102),Z1581,Z1581⟩,⟨Z2668,(R Z6922 u28 28),Z2668,Z2668⟩,⟨Z3759,(R Z7544 u116 116),Z3759,Z3759⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),Z5350,(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨Z1794,Z5867,Z1794,Z1794⟩,⟨Z2897,Z7059,Z2897,Z2897⟩,⟨(R (R Z4088 u78 78) u107 107),(R Z7730 u116 116),(R (R Z4088 u78 78) u107 107),(R (R Z4088 u78 78) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4484 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R (R (R Z5478 u27 27) u91 91) u107 107),Z1076,Z1076⟩,⟨Z2038,Z6781,Z2038,Z2038⟩,⟨Z3353,Z7278,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z4957 u27 27) u78 78) u91 91) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1232,(R Z5635 u112 112),Z1232,Z1232⟩,⟨(R u57 Z2512 57),(R Z6861 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,(R (R Z7449 u28 28) u44 44),Z3613,Z3613⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z5213 u27 27) u91 91) u107 107),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5805 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6941,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3800,(R Z7594 u28 28),Z3800,Z3800⟩⟩,⟨⟨Z864,(R (R Z5383 u107 107) u112 112),Z864,Z864⟩,⟨Z1831,(R Z6409 u28 28),Z1831,Z1831⟩,⟨(R u57 Z2946 57),(R Z7078 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4235,(R Z7753 u28 28),Z4235,Z4235⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4615 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5495 u27 27) u91 91),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2082 u102 102) u112 112),Z6803,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z3427,(R Z7303 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z362 71),(R Z4989 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1317,(R Z5679 u107 107),Z1317,Z1317⟩,⟨Z2576,(R Z6880 u44 44),Z2576,Z2576⟩,⟨Z3649,Z7473,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z716 7),(R Z5279 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z5827 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2830,(R Z6990 u116 116),Z2830,Z2830⟩,⟨Z3833,(R (R Z7628 u44 44) u116 116),Z3833,Z3833⟩⟩,⟨⟨(R u84 Z905 84),Z5406,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1868 u116 116),Z6719,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z3021 57),Z7140,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4316 u27 27) u91 91),(R Z7774 u116 116),(R (R Z4316 u27 27) u91 91),(R (R Z4316 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4356 u27 27) u91 91),(R Z7806 u116 116),(R u1 Z15 1)⟩,⟨(R u84 Z1007 84),(R (R (R Z5436 u27 27) u91 91) u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1937,Z6750,Z1937,Z1937⟩,⟨Z3211,Z7197,Z3211,Z3211⟩⟩,⟨⟨Z267,Z4688,Z267,Z267⟩,⟨(R u71 Z1172 71),(R Z5539 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6828,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3503,Z7406,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5028 u78 78) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5707,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2655,Z6902,Z2655,Z2655⟩,⟨Z3719,Z7516,Z3719,Z3719⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5321 u27 27) u91 91),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u106 Z1753 106),(R Z5851 u112 112),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2868,(R (R Z7032 u44 44) u116 116),Z2868,Z2868⟩,⟨Z3882,Z7705,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4422,Z7831,(R u65 Z33 65)⟩,⟨Z1051,(R (R Z5453 u27 27) u91 91),Z1051,Z1051⟩,⟨(R u71 Z2007 71),Z6766,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3322,(R (R Z7253 u28 28) u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z316 7),(R Z4934 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1215 84),Z5595,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),Z6849,(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,⟨Z3551,Z7436,Z3551,Z3551⟩⟩,⟨⟨(R u12 Z547 12),(R Z5048 u78 78),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1589,(R Z5752 u102 102),Z1589,Z1589⟩,⟨Z2674,Z6926,Z2674,Z2674⟩,⟨Z3763,(R Z7550 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u1 Z823 1),(R Z5356 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,Z5872,Z1814,Z1814⟩,⟨(R (R Z2904 u54 54) u64 64),Z7063,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R Z4100 u78 78),(R Z7738 u28 28),(R Z4100 u78 78),(R Z4100 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4507,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R (R (R Z5482 u27 27) u91 91) u109 109),Z1088,Z1088⟩,⟨Z2045,Z6786,Z2045,Z2045⟩,⟨Z3373,(R Z7289 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z334,(R (R (R Z4961 u27 27) u78 78) u91 91),Z334,Z334⟩,⟨(R u57 Z1245 57),Z5641,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2535 121),Z6866,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3617,Z7456,Z3617,Z3617⟩⟩,⟨⟨Z653,(R (R Z5217 u27 27) u91 91),Z653,Z653⟩,⟨Z1649,(R Z5810 u107 107),Z1649,Z1649⟩,⟨Z2758,Z6952,Z2758,Z2758⟩,⟨Z3806,(R Z7601 u44 44),Z3806,Z3806⟩⟩,⟨⟨Z883,(R Z5389 u107 107),Z883,Z883⟩,⟨Z1845,Z6641,Z1845,Z1845⟩,⟨(R u121 Z2956 121),Z7090,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4248,(R Z7760 u28 28),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4623 u109 109) u112 112),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u7 Z1135 7),(R (R Z5499 u27 27) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z6808 u28 28),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨Z3445,(R Z7341 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4995 u78 78) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5690 u112 112),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R Z2586 u54 54),Z6886,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3663,Z7480,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z723 7),(R Z5286 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R Z5833 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2849,(R (R Z6997 u28 28) u44 44),Z2849,Z2849⟩,⟨Z3859,(R Z7639 u44 44),Z3859,Z3859⟩⟩,⟨⟨Z909,Z5415,Z909,Z909⟩,⟨Z1873,Z6724,Z1873,Z1873⟩,⟨(R u121 Z3045 121),(R Z7156 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R Z4323 u27 27) u91 91),Z7779,(R (R Z4323 u27 27) u91 91),(R (R Z4323 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4364 u27 27) u91 91),(R (R Z7813 u44 44) u116 116),(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),(R (R Z5440 u27 27) u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6754 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7203,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z271,Z4700,Z271,Z271⟩,⟨Z1184,(R Z5564 u109 109),Z1184,Z1184⟩,⟨Z2401,Z6834,Z2401,Z2401⟩,⟨Z3519,(R Z7413 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z440,(R (R Z5036 u78 78) u112 112),Z440,Z440⟩,⟨(R Z1499 u125 125),(R (R Z5724 u102 102) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2659,Z6909,Z2659,Z2659⟩,⟨Z3738,(R (R Z7529 u28 28) u116 116),Z3738,Z3738⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5325 u27 27) u91 91),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1765,Z5856,Z1765,Z1765⟩,⟨Z2874,(R Z7049 u44 44),Z2874,Z2874⟩,⟨(R Z4056 u78 78),Z7713,(R Z4056 u78 78),(R Z4056 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4440 u109 109),(R (R Z7844 u44 44) u116 116),(R u1 Z37 1)⟩,⟨Z1058,(R (R (R Z5458 u27 27) u91 91) u102 102),Z1058,Z1058⟩,⟨(R u71 Z2016 71),Z6770,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3328,(R Z7261 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4945 u78 78) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1221 84),(R Z5605 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2463,Z6853,Z2463,Z2463⟩,⟨Z3568,Z7441,Z3568,Z3568⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z5054 u78 78),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R Z1601 u91 91),(R (R Z5794 u107 107) u109 109),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2683,Z6933,Z2683,Z2683⟩,⟨Z3780,(R Z7568 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z845 65),Z5362,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z6073,Z1818,Z1818⟩,⟨(R (R Z2928 u118 118) u128 128),Z7070,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,⟨(R Z4112 u78 78),(R Z7742 u28 28),(R Z4112 u78 78),(R Z4112 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4540 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5486 u27 27) u91 91) u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2055,Z6790,Z2055,Z2055⟩,⟨Z3380,Z7295,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z338 7),(R Z4976 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),Z5652,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2544 121),(R Z6870 u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3632,Z7462,Z3632,Z3632⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5236 u102 102),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1657 u128 128),(R Z5815 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6961 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3823,Z7613,Z3823,Z3823⟩⟩,⟨⟨(R u84 Z891 84),(R Z5395 u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1851,Z6685,Z1851,Z1851⟩,⟨(R u121 Z2963 121),Z7113,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4283 u109 109),(R (R (R Z7764 u28 28) u44 44) u116 116),(R Z4283 u109 109),(R Z4283 u109 109)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4640 u109 109),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1143 7),(R (R Z5503 u27 27) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u106 Z2171 106),Z6812,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3451,(R (R Z7360 u28 28) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z370 71),(R Z5000 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1433,Z5694,Z1433,Z1433⟩,⟨(R (R Z2610 u116 116) u122 122),Z6890,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3670,(R (R Z7484 u44 44) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z739 71),(R Z5295 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,(R Z5837 u109 109),Z1712,Z1712⟩,⟨Z2854,(R Z7005 u44 44),Z2854,Z2854⟩,⟨Z3864,(R (R Z7650 u28 28) u116 116),Z3864,Z3864⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5420 u27 27) u91 91) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,Z6728,Z1893,Z1893⟩,⟨Z3071,(R Z7165 u116 116),Z3071,Z3071⟩,⟨(R (R (R Z4336 u27 27) u91 91) u107 107),(R Z7787 u44 44),(R (R (R Z4336 u27 27) u91 91) u107 107),(R (R (R Z4336 u27 27) u91 91) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4341 u27 27) u91 91) u112 112),(R Z7794 u116 116),(R u1 Z5 1)⟩,⟨(R Z969 u91 91),(R (R Z5426 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z6738 u28 28),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨Z3107,Z7179,Z3107,Z3107⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4655 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5508 u27 27) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6820,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3472,(R Z7392 u44 44),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5009 u78 78) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z5700,Z1461,Z1461⟩,⟨Z2620,Z6895,Z2620,Z2620⟩,⟨Z3689,(R Z7491 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z748 71),Z5312,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1735,(R Z5843 u112 112),Z1735,Z1735⟩,⟨Z2859,Z7017,Z2859,Z2859⟩,⟨Z3875,Z7670,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4396 u112 112),(R Z7823 u44 44),(R u65 Z26 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z5446 u27 27) u91 91) u109 109),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1987 7),Z6759,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7225 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4724,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1203 u20 20),Z5586,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2411,(R Z6842 u28 28),Z2411,Z2411⟩,⟨Z3531,Z7425,Z3531,Z3531⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z5041 u78 78) u112 112),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1563,(R Z5738 u102 102),Z1563,Z1563⟩,⟨(R Z2664 u116 116),Z6918,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3756,(R Z7537 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),Z5346,(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨Z1790,Z5862,Z1790,Z1790⟩,⟨Z2884,Z7056,Z2884,Z2884⟩,⟨(R Z4068 u78 78),(R Z7725 u116 116),(R Z4068 u78 78),(R Z4068 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4461,(R (R Z7851 u44 44) u116 116),(R u1 Z42 1)⟩,⟨Z1073,(R (R (R (R Z5474 u27 27) u91 91) u107 107) u112 112),Z1073,Z1073⟩,⟨(R u71 Z2023 71),Z6776,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3341,Z7275,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4953 u27 27) u78 78) u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1226 84),(R Z5631 u109 109),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6858,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3596,(R Z7446 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z623,(R (R Z5209 u27 27) u91 91),Z623,Z623⟩,⟨Z1606,(R (R Z5800 u107 107) u112 112),Z1606,Z1606⟩,⟨(R Z2692 u20 20),Z6938,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3793,(R Z7591 u28 28),Z3793,Z3793⟩⟩,⟨⟨(R u65 Z854 65),(R Z5371 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,Z6329,Z1825,Z1825⟩,⟨(R u57 Z2940 57),Z7075,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4200,(R Z7749 u28 28),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4596 u107 107) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5492 u27 27) u91 91) u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2079 u102 102),Z6797,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3388,Z7300,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z343 7),(R Z4986 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5675 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2556,(R Z6876 u116 116),Z2556,Z2556⟩,⟨Z3644,Z7469,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z710 7),(R Z5266 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R (R Z5821 u109 109) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2826,(R Z6980 u116 116),Z2826,Z2826⟩,⟨Z3829,(R Z7625 u116 116),Z3829,Z3829⟩⟩,⟨⟨(R u84 Z902 84),(R Z5402 u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1862,Z6716,Z1862,Z1862⟩,⟨Z3018,(R Z7132 u28 28),Z3018,Z3018⟩,⟨Z4300,Z7771,Z4300,Z4300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4348 u27 27) u91 91),Z7800,(R u1 Z12 1)⟩,⟨(R u84 Z1001 84),(R (R (R Z5432 u27 27) u91 91) u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1925,Z6745,Z1925,Z1925⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7192 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4668 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5521 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6824,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3498,Z7403,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5022 u78 78) u107 107) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5704,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2635,(R Z6899 u116 116),Z2635,Z2635⟩,⟨Z3696,(R Z7508 u44 44),Z3696,Z3696⟩⟩,⟨⟨Z758,(R (R (R Z5318 u27 27) u91 91) u107 107),Z758,Z758⟩,⟨Z1741,(R Z5848 u112 112),Z1741,Z1741⟩,⟨Z2864,(R Z7025 u116 116),Z2864,Z2864⟩,⟨Z3879,(R (R Z7695 u28 28) u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4412,(R (R Z7828 u44 44) u116 116),(R u65 Z30 65)⟩,⟨Z1044,(R (R Z5450 u27 27) u91 91),Z1044,Z1044⟩,⟨(R u7 Z1995 7),Z6763,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3318,(R Z7249 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4929 u78 78) u109 109),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1209 84),(R Z5591 u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2427,(R (R Z6846 u28 28) u116 116),Z2427,Z2427⟩,⟨Z3546,Z7431,Z3546,Z3546⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5045 u78 78),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1582,(R Z5745 u102 102),Z1582,Z1582⟩,⟨Z2669,Z6923,Z2669,Z2669⟩,⟨Z3760,Z7546,Z3760,Z3760⟩⟩,⟨⟨Z811,Z5351,Z811,Z811⟩,⟨Z1797,Z5868,Z1797,Z1797⟩,⟨(R (R Z2899 u54 54) u64 64),Z7060,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R (R Z4091 u78 78) u109 109),(R Z7734 u28 28),(R (R Z4091 u78 78) u109 109),(R (R Z4091 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4486 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,(R (R (R Z5479 u27 27) u91 91) u107 107),Z1077,Z1077⟩,⟨Z2041,Z6782,Z2041,Z2041⟩,⟨Z3357,(R Z7285 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z4958 u27 27) u78 78) u91 91) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R Z5636 u112 112),Z1235,Z1235⟩,⟨(R u57 Z2515 57),Z6863,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3614,(R Z7450 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z5214 u27 27) u91 91) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5806 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6942 u44 44),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3801,(R (R Z7595 u28 28) u116 116),Z3801,Z3801⟩⟩,⟨⟨Z871,(R Z5384 u107 107),Z871,Z871⟩,⟨Z1834,(R Z6549 u28 28),Z1834,Z1834⟩,⟨(R u57 Z2947 57),(R Z7080 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4236,(R Z7754 u28 28),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4616 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5496 u27 27) u91 91),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),Z6805,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3430,(R Z7305 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z363 71),(R Z4990 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1322,(R (R Z5680 u109 109) u112 112),Z1322,Z1322⟩,⟨(R Z2581 u54 54),(R Z6881 u116 116),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3651,Z7474,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z719 7),(R Z5282 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R Z5828 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2833,(R Z6993 u28 28),Z2833,Z2833⟩,⟨Z3837,(R Z7630 u116 116),Z3837,Z3837⟩⟩,⟨⟨(R u84 Z906 84),Z5407,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1869 u116 116),Z6720,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z3029 57),Z7146,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4318 u27 27) u91 91),Z7776,(R (R Z4318 u27 27) u91 91),(R (R Z4318 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4359 u27 27) u91 91),(R Z7808 u44 44),(R u1 Z17 1)⟩,⟨(R u84 Z1008 84),(R (R Z5437 u27 27) u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6751,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3231,(R Z7198 u44 44),Z3231,Z3231⟩⟩,⟨⟨Z268,Z4692,Z268,Z268⟩,⟨(R u71 Z1174 71),(R Z5540 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6830,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3505,Z7408,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5029 u78 78) u109 109) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5718 u102 102) u107 107) u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2656,Z6903,Z2656,Z2656⟩,⟨Z3733,(R Z7518 u44 44),Z3733,Z3733⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5322 u27 27) u91 91),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1754,(R Z5852 u112 112),Z1754,Z1754⟩,⟨Z2869,Z7037,Z2869,Z2869⟩,⟨Z3883,Z7707,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4428 u102 102),(R Z7835 u116 116),(R u65 Z34 65)⟩,⟨Z1053,(R (R (R (R Z5455 u27 27) u91 91) u102 102) u107 107),Z1053,Z1053⟩,⟨(R u71 Z2010 71),Z6767,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3325,(R Z7254 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z317 7),(R Z4935 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1217,Z5596,Z1217,Z1217⟩,⟨(R (R Z2451 u109 109) u112 112),Z6850,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3563,Z7437,Z3563,Z3563⟩⟩,⟨⟨(R u12 Z548 12),(R Z5050 u78 78),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1594,(R (R Z5790 u107 107) u109 109),Z1594,Z1594⟩,⟨Z2677,Z6927,Z2677,Z2677⟩,⟨Z3775,(R Z7559 u116 116),Z3775,Z3775⟩⟩,⟨⟨(R u1 Z828 1),Z5357,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1815 u107 107),Z5977,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2914,(R Z7066 u116 116),Z2914,Z2914⟩,⟨(R Z4103 u78 78),(R (R Z7739 u28 28) u116 116),(R Z4103 u78 78),(R Z4103 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4524 u102 102) u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5483 u27 27) u91 91) u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2047,Z6787,Z2047,Z2047⟩,⟨Z3375,(R Z7290 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4963 u27 27) u78 78) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1268 121),Z5645,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2538 121),(R Z6867 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3618,(R Z7457 u44 44),Z3618,Z3618⟩⟩,⟨⟨Z654,(R (R Z5219 u27 27) u91 91),Z654,Z654⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5812 u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2761,Z6953,Z2761,Z2761⟩,⟨Z3808,(R Z7603 u116 116),Z3808,Z3808⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5390 u109 109) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1846,Z6661,Z1846,Z1846⟩,⟨(R u121 Z2957 121),(R Z7097 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4255 u27 27) u91 91),(R (R Z7761 u28 28) u116 116),(R (R Z4255 u27 27) u91 91),(R (R Z4255 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4628 u109 109),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1137 7),(R (R Z5500 u27 27) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u106 Z2164 106),Z6809,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3446,(R Z7351 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z367 71),(R Z4996 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5691 u112 112),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2596,Z6887,Z2596,Z2596⟩,⟨Z3665,(R Z7481 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z725 7),(R Z5287 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R Z5834 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2850,(R Z6998 u28 28),Z2850,Z2850⟩,⟨Z3860,(R Z7641 u116 116),Z3860,Z3860⟩⟩,⟨⟨Z915,Z5416,Z915,Z915⟩,⟨Z1876,Z6725,Z1876,Z1876⟩,⟨(R u121 Z3046 121),Z7158,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4324 u27 27) u91 91),(R Z7780 u116 116),(R (R Z4324 u27 27) u91 91),(R (R Z4324 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4368 u27 27) u91 91),(R Z7815 u116 116),(R u65 Z22 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5441 u27 27) u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1977,Z6755,Z1977,Z1977⟩,⟨Z3254,Z7204,Z3254,Z3254⟩⟩,⟨⟨Z285,Z4704,Z285,Z285⟩,⟨Z1191,(R Z5570 u112 112),Z1191,Z1191⟩,⟨Z2402,(R Z6835 u44 44),Z2402,Z2402⟩,⟨Z3521,Z7415,Z3521,Z3521⟩⟩,⟨⟨Z446,(R (R Z5037 u78 78) u112 112),Z446,Z446⟩,⟨Z1553,(R (R Z5727 u102 102) u109 109),Z1553,Z1553⟩,⟨(R Z2660 u116 116),Z6911,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3739,Z7532,Z3739,Z3739⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5326 u27 27) u91 91),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1767,Z5857,Z1767,Z1767⟩,⟨Z2875,(R Z7051 u116 116),Z2875,Z2875⟩,⟨(R Z4059 u78 78),(R Z7714 u44 44),(R Z4059 u78 78),(R Z4059 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4443 u112 112),(R Z7846 u116 116),(R u1 Z38 1)⟩,⟨Z1060,(R (R (R Z5459 u27 27) u91 91) u102 102),Z1060,Z1060⟩,⟨(R u71 Z2018 71),Z6771,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3331,Z7262,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z321 71),(R Z4946 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,(R Z5606 u102 102),Z1222,Z1222⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6854 u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3569,(R Z7442 u116 116),Z3569,Z3569⟩⟩,⟨⟨Z599,(R Z5055 u78 78),Z599,Z599⟩,⟨(R Z1602 u91 91),(R (R Z5795 u107 107) u109 109),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2688 u20 20),Z6934,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3782,(R Z7578 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5364 u102 102) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,Z6089,Z1819,Z1819⟩,⟨(R (R Z2929 u116 116) u128 128),Z7071,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,⟨(R Z4115 u78 78),(R Z7743 u28 28),(R Z4115 u78 78),(R Z4115 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4544 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,(R (R (R Z5487 u27 27) u91 91) u109 109),Z1103,Z1103⟩,⟨Z2062,(R Z6791 u116 116),Z2062,Z2062⟩,⟨Z3382,Z7296,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z339 7),(R Z4979 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),(R Z5658 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2547 121),Z6871,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,Z7463,Z3633,Z3633⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5240 u112 112),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5816 u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6975,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3824,(R Z7614 u44 44),Z3824,Z3824⟩⟩,⟨⟨(R u84 Z892 84),(R Z5396 u109 109),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1853,Z6705,Z1853,Z1853⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7123,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨(R Z4284 u109 109),(R (R Z7765 u28 28) u44 44),(R Z4284 u109 109),(R Z4284 u109 109)⟩⟩⟩,⟨⟨⟨Z194,(R Z4643 u109 109),Z194,Z194⟩,⟨(R u7 Z1145 7),(R (R Z5504 u27 27) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6815,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3452,Z7367,Z3452,Z3452⟩⟩,⟨⟨Z386,(R Z5001 u78 78),Z386,Z386⟩,⟨(R u84 Z1435 84),Z5695,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6891 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3671,(R Z7485 u44 44),Z3671,Z3671⟩⟩,⟨⟨(R u71 Z740 71),(R Z5296 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1718,(R Z5839 u112 112),Z1718,Z1718⟩,⟨Z2855,Z7006,Z2855,Z2855⟩,⟨Z3866,(R Z7651 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R (R Z941 u20 20) u27 27),(R (R (R Z5422 u27 27) u91 91) u107 107),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1894,Z6730,Z1894,Z1894⟩,⟨(R (R Z3092 u44 44) u64 64),Z7166,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,⟨(R (R (R Z4337 u27 27) u91 91) u109 109),Z7788,(R (R (R Z4337 u27 27) u91 91) u109 109),(R (R (R Z4337 u27 27) u91 91) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4342 u27 27) u91 91) u112 112),(R Z7796 u116 116),(R u1 Z6 1)⟩,⟨(R u84 Z997 84),(R (R Z5428 u27 27) u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1921 u102 102) u109 109),Z6741,(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7185,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4656 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),Z5509,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,Z6821,Z2207,Z2207⟩,⟨Z3489,(R (R Z7393 u44 44) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5010 u78 78) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5701,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2623,Z6896,Z2623,Z2623⟩,⟨Z3690,Z7494,Z3690,Z3690⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5313 u27 27) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1736 u42 42),(R Z5844 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2860,Z7019,Z2860,Z2860⟩,⟨Z3876,(R (R Z7683 u44 44) u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4400,(R Z7825 u116 116),(R u65 Z27 65)⟩,⟨Z1023,(R (R (R Z5447 u27 27) u91 91) u112 112),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z6760 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7227,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4728,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1205 u20 20),(R Z5587 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2412,(R Z6843 u28 28),Z2412,Z2412⟩,⟨Z3533,Z7426,Z3533,Z3533⟩⟩,⟨⟨(R u12 Z497 12),(R Z5042 u78 78),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1574 u27 27),(R Z5740 u102 102),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2665,Z6919,Z2665,Z2665⟩,⟨Z3757,Z7539,Z3757,Z3757⟩⟩,⟨⟨(R (R Z808 u78 78) u112 112),Z5347,(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z1791,Z5864,Z1791,Z1791⟩,⟨Z2885,Z7057,Z2885,Z2885⟩,⟨(R (R Z4080 u78 78) u102 102),(R Z7727 u44 44),(R (R Z4080 u78 78) u102 102),(R (R Z4080 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4463,(R Z7852 u116 116),(R u1 Z43 1)⟩,⟨Z1074,(R (R (R Z5475 u27 27) u91 91) u107 107),Z1074,Z1074⟩,⟨Z2030,(R Z6777 u116 116),Z2030,Z2030⟩,⟨Z3351,(R Z7276 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4954 u27 27) u78 78) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1227 84),(R Z5632 u112 112),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2507,(R Z6859 u44 44),Z2507,Z2507⟩,⟨Z3610,(R Z7447 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z625,(R (R Z5210 u27 27) u91 91),Z625,Z625⟩,⟨Z1614,(R (R Z5801 u107 107) u112 112),Z1614,Z1614⟩,⟨Z2719,Z6939,Z2719,Z2719⟩,⟨Z3795,(R Z7592 u28 28),Z3795,Z3795⟩⟩,⟨⟨(R u65 Z856 65),(R Z5372 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,Z6337,Z1828,Z1828⟩,⟨(R u57 Z2941 57),Z7076,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4204,(R Z7751 u28 28),Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4600 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z5493 u27 27) u91 91) u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6799,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3390,Z7301,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z344 7),(R Z4987 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5677 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2560,(R Z6878 u44 44),Z2560,Z2560⟩,⟨Z3645,Z7471,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5277 u107 107) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R (R Z5822 u109 109) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2827,Z6985,Z2827,Z2827⟩,⟨Z3830,Z7626,Z3830,Z3830⟩⟩,⟨⟨(R u84 Z903 84),Z5403,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1865 u116 116),Z6717,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z3019 57),(R (R Z7133 u28 28) u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4307,(R Z7772 u44 44),Z4307,Z4307⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4350 u27 27) u91 91),(R Z7801 u116 116),(R u1 Z13 1)⟩,⟨(R u84 Z1002 84),(R (R (R Z5434 u27 27) u91 91) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1928,(R Z6746 u116 116),Z1928,Z1928⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7195,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z247,Z4675,Z247,Z247⟩,⟨(R u71 Z1169 71),(R Z5525 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2310,(R Z6825 u44 44),Z2310,Z2310⟩,⟨Z3500,Z7404,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5025 u78 78) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1484,Z5705,Z1484,Z1484⟩,⟨Z2651,Z6900,Z2651,Z2651⟩,⟨Z3716,(R Z7510 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z762,(R (R (R Z5319 u27 27) u91 91) u109 109),Z762,Z762⟩,⟨(R u106 Z1746 106),(R Z5849 u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2865,(R Z7029 u116 116),Z2865,Z2865⟩,⟨Z3880,(R Z7696 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4416,(R Z7829 u44 44),(R u65 Z31 65)⟩,⟨Z1046,(R (R Z5451 u27 27) u91 91),Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z6764,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3319,(R Z7250 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4930 u78 78) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1212,Z5592,Z1212,Z1212⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),(R Z6847 u28 28),(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,⟨Z3547,(R Z7432 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5046 u78 78),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1583,(R Z5748 u102 102),Z1583,Z1583⟩,⟨Z2671,Z6924,Z2671,Z2671⟩,⟨Z3761,Z7547,Z3761,Z3761⟩⟩,⟨⟨(R u1 Z814 1),(R Z5352 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1803,Z5869,Z1803,Z1803⟩,⟨(R (R Z2900 u54 54) u64 64),Z7061,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R (R Z4092 u78 78) u109 109),(R Z7736 u28 28),(R (R Z4092 u78 78) u109 109),(R (R Z4092 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4491,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R (R (R Z5480 u27 27) u91 91) u107 107),Z1079,Z1079⟩,⟨Z2042,(R Z6783 u28 28),Z2042,Z2042⟩,⟨Z3359,(R Z7287 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z4959 u27 27) u78 78) u91 91) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),(R Z5637 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2516 57),Z6864,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3615,(R (R Z7451 u28 28) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z5215 u27 27) u91 91) u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1638,(R Z5808 u107 107),Z1638,Z1638⟩,⟨(R (R Z2744 u54 54) u61 61),Z6943,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3803,(R Z7596 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z873,(R Z5387 u107 107),Z873,Z873⟩,⟨Z1837,Z6589,Z1837,Z1837⟩,⟨(R (R u57 Z2948 57) u61 61),Z7083,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z4240,(R (R Z7757 u28 28) u116 116),Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4619 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R (R Z5497 u27 27) u91 91),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6806,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3433,Z7313,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4991 u78 78) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1328,(R Z5685 u109 109),Z1328,Z1328⟩,⟨(R Z2582 u54 54),Z6884,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3658,(R Z7477 u116 116),Z3658,Z3658⟩⟩,⟨⟨(R u7 Z720 7),(R Z5283 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R Z5830 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2836,(R Z6995 u28 28),Z2836,Z2836⟩,⟨Z3854,Z7631,Z3854,Z3854⟩⟩,⟨⟨Z907,Z5409,Z907,Z907⟩,⟨(R Z1870 u116 116),Z6722,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z3030 57),Z7147,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4320 u27 27) u91 91),Z7777,(R (R Z4320 u27 27) u91 91),(R (R Z4320 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4360 u27 27) u91 91),Z7809,(R u1 Z18 1)⟩,⟨(R u84 Z1010 84),(R (R Z5438 u27 27) u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6752,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7199,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z269,Z4695,Z269,Z269⟩,⟨(R u71 Z1175 71),(R Z5556 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6832,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3506,(R Z7409 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5034 u78 78) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5722 u102 102) u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2657,Z6905,Z2657,Z2657⟩,⟨Z3735,(R Z7520 u116 116),Z3735,Z3735⟩⟩,⟨⟨Z773,(R (R Z5323 u27 27) u91 91),Z773,Z773⟩,⟨(R u106 Z1758 106),Z5854,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2872,(R Z7043 u28 28),Z2872,Z2872⟩,⟨Z3885,(R Z7710 u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z35,(R Z4435 u107 107),Z7841,Z35⟩,⟨Z1054,(R (R (R (R Z5456 u27 27) u91 91) u102 102) u109 109),Z1054,Z1054⟩,⟨(R u71 Z2012 71),Z6768,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3326,(R (R Z7255 u28 28) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4937 u27 27) u78 78) u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1219 84),(R (R Z5601 u102 102) u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2452 u107 107) u112 112),Z6851,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3564,Z7439,Z3564,Z3564⟩⟩,⟨⟨(R u12 Z551 12),(R Z5052 u78 78),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1595,(R (R Z5791 u107 107) u109 109),Z1595,Z1595⟩,⟨Z2678,(R Z6930 u116 116),Z2678,Z2678⟩,⟨Z3776,(R (R Z7562 u44 44) u116 116),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z840 65),Z5358,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u107 107),Z6029,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7068,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨(R Z4104 u78 78),(R Z7740 u28 28),(R Z4104 u78 78),(R Z4104 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4532 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5484 u27 27) u91 91) u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2052,Z6788,Z2052,Z2052⟩,⟨Z3376,Z7293,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4964 u27 27) u78 78) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1270 121),Z5648,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2541 121),Z6868,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,Z7458,Z3619,Z3619⟩⟩,⟨⟨Z657,(R (R Z5220 u27 27) u91 91),Z657,Z657⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5813 u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2764,(R Z6955 u44 44),Z2764,Z2764⟩,⟨Z3818,Z7604,Z3818,Z3818⟩⟩,⟨⟨(R Z887 u20 20),(R Z5391 u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1848,(R Z6673 u44 44),Z1848,Z1848⟩,⟨(R u121 Z2961 121),Z7102,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4263,(R Z7762 u28 28),Z4263,Z4263⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4632 u109 109),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1139 7),(R (R Z5501 u27 27) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u106 Z2166 106),Z6810,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3447,(R Z7357 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z368 71),(R Z4997 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5692 u112 112),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6888,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3666,Z7482,Z3666,Z3666⟩⟩,⟨⟨(R u71 Z733 71),(R Z5290 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R Z5835 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2852,(R (R Z6999 u28 28) u116 116),Z2852,Z2852⟩,⟨Z3861,(R Z7645 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z917,Z5417,Z917,Z917⟩,⟨Z1879,Z6726,Z1879,Z1879⟩,⟨(R u121 Z3055 121),(R Z7163 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R (R (R Z4334 u27 27) u91 91) u107 107),Z7781,(R (R (R Z4334 u27 27) u91 91) u107 107),(R (R (R Z4334 u27 27) u91 91) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4372,Z7820,(R u65 Z23 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5442 u27 27) u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1981 7),Z6756,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3255,(R Z7217 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R Z294 u78 78),Z4708,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1196,Z5574,Z1196,Z1196⟩,⟨Z2404,Z6838,Z2404,Z2404⟩,⟨Z3522,Z7416,Z3522,Z3522⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5038 u78 78) u112 112),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1556,(R (R Z5730 u102 102) u109 109),Z1556,Z1556⟩,⟨(R Z2661 u116 116),Z6912,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3741,Z7534,Z3741,Z3741⟩⟩,⟨⟨Z782,Z5338,Z782,Z782⟩,⟨Z1773,Z5858,Z1773,Z1773⟩,⟨Z2876,Z7053,Z2876,Z2876⟩,⟨(R Z4060 u78 78),Z7715,(R Z4060 u78 78),(R Z4060 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4448,(R Z7848 u116 116),(R u1 Z39 1)⟩,⟨Z1067,(R (R (R Z5462 u27 27) u91 91) u102 102),Z1067,Z1067⟩,⟨(R u71 Z2019 71),Z6772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3333,Z7266,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z322 71),(R Z4947 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1223,(R (R Z5617 u107 107) u109 109),Z1223,Z1223⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6855,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3570,Z7443,Z3570,Z3570⟩⟩,⟨⟨Z609,(R Z5056 u78 78),Z609,Z609⟩,⟨Z1603,(R (R Z5796 u107 107) u112 112),Z1603,Z1603⟩,⟨(R Z2689 u20 20),Z6935,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3783,(R Z7588 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5365 u102 102) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,Z6281,Z1821,Z1821⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7072 u28 28),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨(R Z4116 u78 78),(R (R Z7744 u28 28) u44 44),(R Z4116 u78 78),(R Z4116 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4548 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,(R (R (R Z5488 u27 27) u91 91) u112 112),Z1105,Z1105⟩,⟨Z2075,Z6793,Z2075,Z2075⟩,⟨Z3384,(R Z7297 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4982 u78 78) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1282 u91 91),(R Z5661 u102 102),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2548 121),(R Z6872 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,Z7465,Z3635,Z3635⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5241,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1659,(R (R Z5817 u109 109) u112 112),Z1659,Z1659⟩,⟨(R (R Z2770 u118 118) u125 125),Z6976,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3825,Z7615,Z3825,Z3825⟩⟩,⟨⟨(R u84 Z894 84),(R Z5397 u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1855,Z6713,Z1855,Z1855⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7128 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4292,(R (R Z7766 u28 28) u116 116),Z4292,Z4292⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4644 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5505 u27 27) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6817,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z3454,Z7372,Z3454,Z3454⟩⟩,⟨⟨Z387,(R (R (R Z5005 u78 78) u102 102) u112 112),Z387,Z387⟩,⟨(R u84 Z1438 84),Z5696,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6892,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3674,(R Z7486 u116 116),Z3674,Z3674⟩⟩,⟨⟨(R u71 Z742 71),(R Z5297 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,(R Z5840 u112 112),Z1724,Z1724⟩,⟨Z2856,Z7009,Z2856,Z2856⟩,⟨Z3868,(R Z7656 u44 44),Z3868,Z3868⟩⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R (R (R Z5423 u27 27) u91 91) u109 109),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1895,Z6731,Z1895,Z1895⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7168 u44 44) u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨(R (R (R Z4338 u27 27) u91 91) u109 109),(R Z7789 u116 116),(R (R (R Z4338 u27 27) u91 91) u109 109),(R (R (R Z4338 u27 27) u91 91) u109 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30982 ok30982)
