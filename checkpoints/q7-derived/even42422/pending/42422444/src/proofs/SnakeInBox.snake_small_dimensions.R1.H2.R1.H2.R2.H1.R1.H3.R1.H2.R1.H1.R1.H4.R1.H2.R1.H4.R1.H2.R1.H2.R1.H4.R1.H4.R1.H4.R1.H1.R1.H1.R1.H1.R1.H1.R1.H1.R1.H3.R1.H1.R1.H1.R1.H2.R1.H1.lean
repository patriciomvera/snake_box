import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s26937 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130500273425743892) (lf 155653) (lf 155653)) (node (lf 97318390292645) (lf 7969849206241004863510) (lf 97318390292645) (lf 97318390292645)) (lf 9003002018649834406036) (lf 3227925)) (node (node (lf 1140957193) (lf 138001058709546) (lf 1140957193) (lf 1140957193)) (node (lf 16644571321) (lf 1044936279626416164) (lf 16644571321) (lf 16644571321)) (lf 123710025195727) (lf 3391835)) (node (node (lf 50031738740763) (lf 936823494652723208) (lf 50031738740763) (lf 50031738740763)) (node (lf 5704851525) (lf 999917876880851032) (lf 5704851525) (lf 5704851525)) (lf 135805726957799) (lf 8043645201829859950636)) (node (node (lf 12013838499) (lf 8781316788803793485836) (lf 12013838499) (lf 12013838499)) (lf 13826089154) (lf 25233924200) (lf 8265123246295321624660))) (node (node (node (lf 1409359877) (lf 1130522263792844822) (lf 1409359877) (lf 1409359877)) (node (lf 8707655931444491223180) (lf 7969930273233320935450) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 136903762026697) (lf 3277089)) (node (node (lf 936845489248239752) (lf 138001461477438) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12685107357) (lf 936849888703545382) (lf 12685107357) (lf 12685107357)) (lf 123710025212113) (lf 3285391)) (node (node (lf 981886983952621714) (lf 8560036922513145774088) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1026937276696404100) (lf 8560289153779092930622) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 136904835916005) (lf 126455380754476)) (node (node (lf 125905692565637) (lf 8560036924712169029644) (lf 125905692565637) (lf 125905692565637)) (lf 647243) (lf 2105595) (lf 1867876))) (node (node (node (lf 11074183301) (lf 1130534358689366042) (lf 11074183301) (lf 11074183301)) (node (lf 11879702695) (lf 107764488110112) (lf 11879702695) (lf 11879702695)) (lf 12765570287955624935450) (lf 3424567)) (node (node (lf 1220629) (lf 1130522267282505802) (lf 1220629) (lf 1220629)) (node (lf 105565935583406) (lf 8560289140584953397286) (lf 105565935583406) (lf 105565935583406)) (lf 15369789635) (lf 3416479)) (node (node (lf 990895282651824268) (lf 7231979435594699227144) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 5973286921) (lf 8781695128555888640080) (lf 5973286921) (lf 5973286921)) (lf 909415) (lf 123157785346106)) (node (node (lf 3288653861) (lf 7674539170375017906196) (lf 3288653861) (lf 3288653861)) (lf 123709085573321) (lf 17249018049) (lf 137997836353544))) (node (node (node (lf 94568470151309) (lf 1130507971080994852) (lf 94568470151309) (lf 94568470151309)) (node (lf 106114751766673) (lf 1071975465952673824) (lf 106114751766673) (lf 106114751766673)) (lf 761947) (lf 3260743)) (node (node (lf 14563860629) (lf 7674476113383164837896) (lf 14563860629) (lf 14563860629)) (node (lf 1153027620231151792) (lf 8560172052492199690288) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 130307766132901) (lf 8043645193033766928412)) (node (node (lf 14966579351) (lf 8781695088973470040072) (lf 14966579351) (lf 14966579351)) (lf 119311039013001) (lf 2023651) (lf 123158724870216)) (node (node (lf 10994520702001000833058) (lf 7674755343157132083220) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 981901281160872082) (lf 3211529) (lf 1130485979237498892)))) (node (node (node (node (lf 548883) (lf 1130534358286712852) (lf 548883) (lf 548883)) (node (lf 103915460059301) (lf 8560172038198548529174) (lf 103915460059301) (lf 103915460059301)) (lf 1777753) (lf 3227927)) (node (node (lf 2214731785) (lf 1130517867088445482) (lf 2214731785) (lf 2214731785)) (node (lf 172627486793754) (lf 8191291207615796346916) (lf 172627486793754) (lf 172627486793754)) (lf 1008928926708908190) (lf 3318163)) (node (node (lf 10404369013426501156891) (lf 6272631650169745866760) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 117111478853827) (lf 1071984267011932264) (lf 117111478853827) (lf 117111478853827)) (lf 9076870068535266394278) (lf 116559775957036)) (node (node (lf 15235080355) (lf 7969687071156861091852) (lf 15235080355) (lf 15235080355)) (lf 5436432453) (lf 136905775456441) (lf 125358553464916))) (node (node (node (lf 2483134469) (lf 137999044313114) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 999889283538255904) (lf 1433647) (lf 1433647)) (lf 15101272265) (lf 3195179)) (node (node (lf 5570207763) (lf 138004682702958) (lf 5570207763) (lf 5570207763)) (node (lf 1564735) (lf 1071957877524906022) (lf 1564735) (lf 1564735)) (lf 141302345441489) (lf 3424627)) (node (node (lf 15944730714125) (lf 828759097586614280) (lf 15944730714125) (lf 15944730714125)) (node (lf 179227241021506) (lf 8560262135479863541828) (lf 179227241021506) (lf 179227241021506)) (lf 136355080093924) (lf 8043645209526441345082)) (node (node (lf 125355399856260) (lf 1044936278015803404) (lf 125355399856260) (lf 125355399856260)) (lf 909391) (lf 2105581) (lf 126458467762266))) (node (node (node (lf 1188989885118226436) (lf 138000520839200) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12819226795) (lf 936853181466918944) (lf 12819226795) (lf 12819226795)) (lf 121510733439131) (lf 3350935)) (node (node (lf 14295408787) (lf 1130531063778312272) (lf 14295408787) (lf 14295408787)) (node (lf 105015844126878) (lf 7969903260431649685546) (lf 105015844126878) (lf 105015844126878)) (lf 1035953273856082082) (lf 3539325)) (node (node (lf 4228128799) (lf 8560145008904202862600) (lf 4228128799) (lf 4228128799)) (lf 44535120437257) (lf 16040902830) (lf 116561118134336)) (node (node (lf 7046832167) (lf 7674584206371291693076) (lf 7046832167) (lf 7046832167)) (lf 114912791167120) (lf 3187075) (lf 1130500272620437512))) (node (node (node (lf 647185) (lf 1130534359360454692) (lf 647185) (lf 647185)) (node (lf 105564995960976) (lf 7674593222366639472676) (lf 105564995960976) (lf 105564995960976)) (lf 761941) (lf 3178833)) (node (node (lf 12416360585) (lf 7231799291609604079624) (lf 12416360585) (lf 12416360585)) (node (lf 565315) (lf 8781587024572645507120) (lf 565315) (lf 565315)) (lf 9003074085041039229092) (lf 116558702215196)) (node (node (lf 10625612834976808796176) (lf 6051198665889813790732) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 972891882211803272) (lf 2056403) (lf 119860189937736)) (node (node (lf 837765199746654370) (lf 8781587009179482718228) (lf 837765199746654370) (lf 837765199746654370)) (lf 48933972254741) (lf 3178765) (lf 1130494775330652172)))) (node (node (node (node (lf 1335429) (lf 1130494776001740822) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 8560262110191096102934) (lf 97318390243469) (lf 97318390243469)) (lf 66526963769417) (lf 3195163)) (node (node (lf 5436088337) (lf 1130534359763107882) (lf 5436088337) (lf 5436088337)) (node (lf 102816351084699) (lf 828759099599880230) (lf 102816351084699) (lf 102816351084699)) (lf 53332690018385) (lf 3391845)) (node (node (lf 120407060603027) (lf 7674584199774221926408) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111478853765) (lf 7969903271426765963326) (lf 117111478853765) (lf 117111478853765)) (lf 1108016365720846502) (lf 125355869110316)) (node (node (lf 1351717) (lf 972854491231813644) (lf 1351717) (lf 1351717)) (lf 5436383245) (lf 9445854497302812360920) (lf 125358956118106))) (node (node (node (lf 4630814725) (lf 1130500273828397082) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 936839987327189024) (lf 7449485359) (lf 7449485359)) (lf 52233044189259) (lf 3375413)) (node (node (lf 10403094675) (lf 1130522266477199422) (lf 10403094675) (lf 10403094675)) (node (lf 4362592303) (lf 8781505954281794551846) (lf 4362592303) (lf 4362592303)) (lf 1153045214564909264) (lf 3424633)) (node (node (lf 121506572230797) (lf 7969786148149640167432) (lf 121506572230797) (lf 121506572230797)) (node (lf 5436416069) (lf 8191327257303536304202) (lf 5436416069) (lf 5436416069)) (lf 7449894987) (lf 116560715481146)) (node (node (lf 385063) (lf 7674728317161321299980) (lf 385063) (lf 385063)) (lf 16040730831) (lf 1941693) (lf 136354475212896))) (node (node (node (lf 1155085) (lf 138002265882656) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 936856480001851424) (lf 16040583343) (lf 16040583343)) (lf 120410684874907) (lf 3506497)) (node (node (lf 14295408773) (lf 1130534363252768862) (lf 14295408773) (lf 14295408773)) (node (lf 175926223028256) (lf 936849889374634032) (lf 175926223028256) (lf 175926223028256)) (lf 1603338648727339076) (lf 3441023)) (node (node (lf 6375596059) (lf 8560172030501967134728) (lf 6375596059) (lf 6375596059)) (lf 57729796874249) (lf 131407076245678) (lf 119859653066816)) (node (node (lf 7046733833) (lf 7674611227969055965204) (lf 7046733833) (lf 7046733833)) (lf 1728595) (lf 3260675) (lf 1130514566271811592))) (node (node (node (lf 1302673) (lf 138001058676774) (lf 1302673) (lf 1302673)) (node (lf 102266595197074) (lf 7969759141945038684196) (lf 102266595197074) (lf 102266595197074)) (lf 14832853205) (lf 3277139)) (node (node (lf 101165137297544) (lf 7010456377123196321800) (lf 101165137297544) (lf 101165137297544)) (node (lf 680003) (lf 1071961177267748926) (lf 680003) (lf 680003)) (lf 1892455) (lf 8486484144393913319452)) (node (node (lf 10625756967207516225552) (lf 828743704692031500) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 8560262142083443753096) (lf 1728691) (lf 126457259802696)) (node (node (lf 102266259726498) (lf 828753600967917590) (lf 102266259726498) (lf 102266259726498)) (lf 119311307530437) (lf 3293453) (lf 1130514566540247052)))) (node (node (node (node (lf 1597603) (lf 1130507970141470742) (lf 1597603) (lf 1597603)) (node (lf 103915460010125) (lf 7231862351899992031258) (lf 103915460010125) (lf 103915460010125)) (lf 12691900407449987481672) (lf 3326235)) (node (node (lf 14026940557) (lf 1130522265537675312) (lf 14026940557) (lf 14026940557)) (node (lf 9224218816401005428890) (lf 8560081975002093977638) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 53332287299617) (lf 3539301)) (node (node (lf 837756402579759250) (lf 828753600028393480) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 954873085387358340) (lf 8781587032269226901566) (lf 954873085387358340) (lf 954873085387358340)) (lf 7047274569) (lf 9150566939844758159404)) (node (node (lf 6778363941) (lf 8560027917512914272268) (lf 6778363941) (lf 6778363941)) (lf 5436465227) (lf 9445854496202495295672) (lf 125359358771296))) (node (node (node (lf 13221568645) (lf 1130514567479771162) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 882802288551657504) (lf 4228243495) (lf 4228243495)) (lf 52232909905995) (lf 3506485)) (node (node (lf 12013723795) (lf 1130525565414785092) (lf 12013723795) (lf 12013723795)) (node (lf 4228341807) (lf 8191291208715307974694) (lf 4228341807) (lf 4228341807)) (lf 843875) (lf 3187075)) (node (node (lf 990878240020267148) (lf 936849886690279432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973352521) (lf 8560262142076933308496) (lf 5973352521) (lf 5973352521)) (lf 199018181902378) (lf 1523770)) (node (node (lf 126455515504802) (lf 8191327223218675843084) (lf 126455515504802) (lf 126455515504802)) (lf 1071978771065200842) (lf 25636487262) (lf 1130480481410842632))) (node (node (node (lf 95118293049477) (lf 1130494776941264932) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477613) (lf 999910174259494944) (lf 4362477613) (lf 4362477613)) (lf 9224362949183415074970) (lf 3227973)) (node (node (lf 152834129715218) (lf 630578716770140168) (lf 152834129715218) (lf 152834129715218)) (node (lf 141300197695665) (lf 7674701315354766327856) (lf 141300197695665) (lf 141300197695665)) (lf 1603338648727093284) (lf 8412490002516081475612)) (node (node (lf 10671579287) (lf 8560226073697495678984) (lf 10671579287) (lf 10671579287)) (lf 128107668906181) (lf 2056437) (lf 126456722931776)) (node (node (lf 25841543503907) (lf 7674701299961603538964) (lf 25841543503907) (lf 25841543503907)) (lf 14295916739) (lf 3449251) (lf 1130531058946473992))) (node (node (node (lf 1695903) (lf 1130517866820010022) (lf 1695903) (lf 1695903)) (node (lf 20669825044) (lf 8560081973902582349860) (lf 20669825044) (lf 20669825044)) (lf 14832803997) (lf 3227993)) (node (node (lf 118759605043336) (lf 747672307484590088) (lf 118759605043336) (lf 118759605043336)) (node (lf 14161633475) (lf 972891881070067792) (lf 14161633475) (lf 14161633475)) (lf 7449927719) (lf 125354795368476)) (node (node (lf 2885984291) (lf 7674512144379207122956) (lf 2885984291) (lf 2885984291)) (lf 745547) (lf 2007253) (lf 125358553464916)) (node (node (lf 24741897609229) (lf 7969786155846221561878) (lf 24741897609229) (lf 24741897609229)) (lf 117112149942421) (lf 3260687) (lf 1130488178797658132))))) (node (node (node (node (node (lf 286725) (lf 1130507970007253012) (lf 286725) (lf 286725)) (node (lf 103915728511147) (lf 8560145016600784257046) (lf 103915728511147) (lf 103915728511147)) (lf 9002984002601856041108) (lf 3277077)) (node (node (lf 2214731789) (lf 1130507971483648042) (lf 2214731789) (lf 2214731789)) (node (lf 1531963) (lf 7453367401470543560740) (lf 1531963) (lf 1531963)) (lf 123160269373646) (lf 3490139)) (node (node (lf 50031738707987) (lf 972852292208558088) (lf 50031738707987) (lf 50031738707987)) (node (lf 6778593349) (lf 1044953873154637912) (lf 6778593349) (lf 6778593349)) (lf 131407277777063) (lf 8412580083304722071596)) (node (node (lf 15235063971) (lf 7674521151578461880332) (lf 15235063971) (lf 15235063971)) (lf 14631420107) (lf 25233924184) (lf 8412697198885266473044))) (node (node (node (lf 2483101701) (lf 1130525562327777302) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486540) (lf 747687700647411744) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14564368585) (lf 3326241)) (node (node (lf 1204243) (lf 138002266783818) (lf 1204243) (lf 1204243)) (node (lf 12953559213) (lf 972878685722574886) (lf 12953559213) (lf 12953559213)) (lf 123710025179345) (lf 3482023)) (node (node (lf 1286173) (lf 8781397851398063046664) (lf 1286173) (lf 1286173)) (node (lf 5302198339) (lf 8781695118660283990078) (lf 5302198339) (lf 5302198339)) (lf 128108608659657) (lf 136350985551916)) (node (node (lf 94569074278532) (lf 7969759128750899150860) (lf 94569074278532) (lf 94569074278532)) (lf 6375989323) (lf 2056429) (lf 1884262))) (node (node (node (lf 13221666949) (lf 137999715434528) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 114361557975072) (lf 12819243183) (lf 12819243183)) (lf 12765561280206010400794) (lf 3522871)) (node (node (lf 5704491029) (lf 1130525565817438282) (lf 5704491029) (lf 5704491029)) (node (lf 105565935583390) (lf 8781650069469870669862) (lf 105565935583390) (lf 105565935583390)) (lf 15369789603) (lf 3441021)) (node (node (lf 1302559) (lf 7674701293364533772296) (lf 1302559) (lf 1302559)) (node (lf 7047028745) (lf 8560289168072744091736) (lf 7047028745) (lf 7047028745)) (lf 909391) (lf 125356808634426)) (node (node (lf 2617548809) (lf 7969687075554907602964) (lf 2617548809) (lf 2617548809)) (lf 123709085524113) (lf 17248821441) (lf 1130493675550572552))) (node (node (node (lf 94568470126724) (lf 1130514568150859812) (lf 94568470126724) (lf 94568470126724)) (node (lf 864788446912544912) (lf 1044957166320730144) (lf 864788446912544912) (lf 864788446912544912)) (lf 6510321749) (lf 3342663)) (node (node (lf 12416376969) (lf 5682263782215928414216) (lf 12416376969) (lf 12416376969)) (node (lf 1153027620231119024) (lf 7674755358550294872112) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 128108474179749) (lf 105563585773596)) (node (node (lf 14966841503) (lf 5534689831825006821388) (lf 14966841503) (lf 14966841503)) (lf 128107132035209) (lf 2023635) (lf 125357748158536)) (node (node (lf 102816082665643) (lf 7969930269934786052116) (lf 102816082665643) (lf 102816082665643)) (lf 1744981) (lf 3227913) (lf 1130488178260787212)))) (node (node (node (node (lf 548899) (lf 1130488178931875862) (lf 548899) (lf 548899)) (node (lf 95119232770189) (lf 7969903249436533407766) (lf 95119232770189) (lf 95119232770189)) (lf 53332287332425) (lf 3277079)) (node (node (lf 3288473609) (lf 1130522265135022122) (lf 3288473609) (lf 3288473609)) (node (lf 105016045559979) (lf 8560226089090658467876) (lf 105016045559979) (lf 105016045559979)) (lf 123160269275294) (lf 3408225)) (node (node (lf 10404369013426501148690) (lf 6493992579054663139336) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 125907571876035) (lf 7674728344649111994430) (lf 125907571876035) (lf 125907571876035)) (lf 1071984270166999206) (lf 116559775957036)) (node (node (lf 12013887651) (lf 101164465258508) (lf 12013887651) (lf 12013887651)) (lf 5436432397) (lf 141303956185273) (lf 9150611997831264501844))) (node (node (node (lf 4630618117) (lf 1130493676758532122) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 1044925280483049504) (lf 3288719403) (lf 3288719403)) (lf 16711950553) (lf 3309867)) (node (node (lf 1812127763) (lf 1130511271360757822) (lf 1812127763) (lf 1812127763)) (node (lf 4362592315) (lf 7674701309857208188966) (lf 4362592315) (lf 4362592315)) (lf 1013431976714764496) (lf 3252619)) (node (node (lf 18143888187405) (lf 7010555456314998652936) (lf 18143888187405) (lf 18143888187405)) (node (lf 179227241070664) (lf 7969930299621600002122) (lf 179227241070664) (lf 179227241070664)) (lf 128108541542600) (lf 8412580091001303466042)) (node (node (lf 125355869642884) (lf 7674701295563557027852) (lf 125355869642884) (lf 125355869642884)) (lf 7449862223) (lf 2105565) (lf 136354072559706))) (node (node (node (lf 13490004101) (lf 16845832224) (lf 13490004101) (lf 13490004101)) (node (lf 16040452267) (lf 972881979022753824) (lf 16040452267) (lf 16040452267)) (lf 122610245066955) (lf 3375425)) (node (node (lf 117108525670547) (lf 1130534362313244752) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581121) (lf 7969930282029413957674) (lf 1581121) (lf 1581121)) (lf 1876069) (lf 3359103)) (node (node (lf 6375612447) (lf 7453367386077380771848) (lf 6375612447) (lf 6375612447)) (lf 48933166948361) (lf 131407076245678) (lf 123158187999296)) (node (node (lf 7046750217) (lf 828753600833699860) (lf 7046750217) (lf 7046750217)) (lf 123159329751184) (lf 3195139) (lf 138001058430984))) (node (node (node (lf 647199) (lf 1130496976098770982) (lf 647199) (lf 647199)) (node (lf 105564995944592) (lf 7969741127546529169444) (lf 105564995944592) (lf 105564995944592)) (lf 6241820701) (lf 3244369)) (node (node (lf 14563844233) (lf 7674521149379438624776) (lf 14563844233) (lf 14563844233)) (node (lf 5033730115) (lf 882809992917844030) (lf 5033730115) (lf 5033730115)) (lf 9003056068993060733092) (lf 123155772080156)) (node (node (lf 10625756950164884652048) (lf 6124985642184786214924) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1044949476249731208) (lf 2056371) (lf 123158724870216)) (node (node (lf 95669055742114) (lf 7010456384819777716246) (lf 95669055742114) (lf 95669055742114)) (lf 12544200349672429731908) (lf 3195149) (lf 1130496974353940492)))) (node (node (node (node (lf 1597573) (lf 1130496975025029142) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 855768595756744730) (lf 130304007577765) (lf 130304007577765)) (lf 1549291054346960968) (lf 3244315)) (node (node (lf 5436219409) (lf 1130507971886301232) (lf 5436219409) (lf 5436219409)) (node (lf 9224227824150620029098) (lf 7010555472807673069606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 53332690018337) (lf 3424613)) (node (node (lf 120409073885339) (lf 7969732104954111623176) (lf 120409073885339) (lf 120409073885339)) (node (lf 125907571875973) (lf 8560199081786545356862) (lf 125907571875973) (lf 125907571875973)) (lf 1908841) (lf 1409068)) (node (node (lf 3020202019) (lf 1044912086343483404) (lf 3020202019) (lf 3020202019)) (lf 1495245659191197764) (lf 9445854497302812360888) (lf 126458467762266))) (node (node (node (lf 9463472261) (lf 138001058578458) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 972868784883023904) (lf 3154468903) (lf 3154468903)) (lf 51133398278219) (lf 3391797)) (node (node (lf 12013707411) (lf 1130525565012131902) (lf 12013707411) (lf 12013707411)) (node (lf 532543) (lf 8560199068592405823526) (lf 532543) (lf 532543)) (lf 1153045214430691536) (lf 3449251)) (node (node (lf 103914386137229) (lf 8560081958509419560968) (lf 103914386137229) (lf 103914386137229)) (node (lf 5973286981) (lf 8781623067663315697738) (lf 5973286981) (lf 5973286981)) (lf 7449698347) (lf 116560715481146)) (node (node (lf 843815) (lf 7969876222341210996748) (lf 843815) (lf 843815)) (lf 14966972619) (lf 1810621) (lf 126459138850916))) (node (node (node (lf 3020136461) (lf 138002668584992) (lf 3020136461) (lf 3020136461)) (node (lf 1450033) (lf 972885277557686304) (lf 1450033) (lf 1450033)) (lf 9224371956933029675210) (lf 3522881)) (node (node (lf 117108525670533) (lf 1130534363923857512) (lf 117108525670533) (lf 117108525670533)) (node (lf 175926222913568) (lf 972878686393663536) (lf 175926222913568) (lf 175926222913568)) (lf 1603338648727339044) (lf 3539327)) (node (node (lf 4228112407) (lf 8560199052099731406856) (lf 4228112407) (lf 4228112407)) (lf 119311039013061) (lf 811091) (lf 8486511185782886891584)) (node (node (lf 7046832137) (lf 7674638249566820237332) (lf 7046832137) (lf 7046832137)) (lf 6107603027) (lf 3293443) (lf 1130517864806744072))) (node (node (node (lf 1433745) (lf 1130507971215212582) (lf 1433745) (lf 1433745)) (node (lf 2523172) (lf 828759099465662500) (lf 2523172) (lf 2523172)) (lf 14832853149) (lf 3391829)) (node (node (lf 118757323341960) (lf 7231817306008113594376) (lf 118757323341960) (lf 118757323341960)) (node (lf 13624713411) (lf 936856486981271620) (lf 13624713411) (lf 13624713411)) (lf 7449944167) (lf 119857237147676)) (node (node (lf 10625756967207516209168) (lf 7010429357724455305228) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 1663051) (lf 9224480056518695862450) (lf 136352864600136)) (node (node (lf 1417261) (lf 7674593214670058078230) (lf 1417261) (lf 1417261)) (lf 119311307530389) (lf 3162383) (lf 1130517865075179532)))) (node (node (node (node (lf 106663500726404) (lf 1130511268676403222) (lf 106663500726404) (lf 106663500726404)) (node (lf 130303739076749) (lf 828753601236353050) (lf 130303739076749) (lf 130303739076749)) (lf 123709622493385) (lf 3178785)) (node (node (lf 11879456905) (lf 1130525564072607792) (lf 11879456905) (lf 11879456905)) (node (lf 9224227823600260169882) (lf 855785095410728998) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 12986944728738600517712) (lf 3457383)) (node (node (lf 981871590655615122) (lf 7010510420318724866056) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1026930679425286276) (lf 8191327250706466537534) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8121032805) (lf 8412724198492798189612)) (node (node (lf 827429) (lf 828753600296828940) (lf 827429) (lf 827429)) (lf 663631) (lf 2056411) (lf 126458870415456))) (node (node (node (lf 10000375941) (lf 1130517866014703642) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 936845484885409824) (lf 7449468967) (lf 7449468967)) (lf 52232909840411) (lf 3522869)) (node (node (lf 14161207443) (lf 1130531062973005892) (lf 14161207443) (lf 14161207443)) (node (lf 106115691405487) (lf 8560226090190170095654) (lf 106115691405487) (lf 106115691405487)) (lf 811075) (lf 3219847)) (node (node (lf 990895282651873428) (lf 972878683709308936) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7047094345) (lf 8781623070961850581072) (lf 7047094345) (lf 7047094345)) (lf 15906676909) (lf 8265123232001670463546)) (node (node (lf 15436406946) (lf 8781695091172493295628) (lf 15436406946) (lf 15436406946)) (lf 1712209) (lf 25636487230) (lf 1130484879457419272))) (node (node (node (lf 774704907479523460) (lf 1130496975964553252) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 35737416605713) (lf 972891874627551264) (lf 35737416605713) (lf 35737416605713)) (lf 1810525) (lf 3162439)) (node (node (lf 10604437650) (lf 6051162634893771505672) (lf 10604437650) (lf 10604437650)) (node (lf 869299194305118384) (lf 7969849220534656024624) (lf 869299194305118384) (lf 869299194305118384)) (lf 128108474425541) (lf 94568469331996)) (node (node (lf 12819095707) (lf 8781587002582412951560) (lf 12819095707) (lf 12819095707)) (lf 119310502109321) (lf 2007267) (lf 136352327729216)) (node (node (lf 32438747504683) (lf 7674728321559367811092) (lf 32438747504683) (lf 32438747504683)) (lf 14295916691) (lf 3547567) (lf 1130534357481406472))) (node (node (node (lf 1695919) (lf 1130525563401519142) (lf 1695919) (lf 1695919)) (node (lf 4228177943) (lf 855785095276511268) (lf 4228177943) (lf 4228177943)) (lf 1826911) (lf 3277145)) (node (node (lf 1269787) (lf 792708304429383688) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 999913478834339920) (lf 15235375299) (lf 15235375299)) (lf 13208364209916567371814) (lf 7084387488397454164012)) (node (node (lf 2886000675) (lf 7969660049559096819724) (lf 2886000675) (lf 2886000675)) (lf 6107553867) (lf 16712130791) (lf 126458065109076)) (node (node (lf 26941055082509) (lf 936849887629803542) (lf 26941055082509) (lf 26941055082509)) (lf 119311307415701) (lf 3293455) (lf 137998641659924))))) (node (node (node (node (node (lf 548869) (lf 1130514567077117972) (lf 548869) (lf 548869)) (node (lf 97318390292621) (lf 8781505945485701529622) (lf 97318390292621) (lf 97318390292621)) (lf 9003002017000365523092) (lf 3162391)) (node (node (lf 3288473613) (lf 1130511270018580522) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 8560172045895129923620) (lf 34638576050203) (lf 34638576050203)) (lf 1008928926708908190) (lf 3211615)) (node (node (lf 10404224882845128286226) (lf 1044909887320227848) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 6778691653) (lf 1071975470918910040) (lf 6778691653) (lf 6778691653)) (lf 135805324288167) (lf 105564659515436)) (node (node (lf 11476983971) (lf 7969669056758351577100) (lf 11476983971) (lf 11476983971)) (lf 14631395522) (lf 206716307046488) (lf 119860995244116))) (node (node (node (lf 4630585349) (lf 1130531059885998102) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 792723697592205344) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16711885013) (lf 3457321)) (node (node (lf 1543675923) (lf 138002669437008) (lf 1543675923) (lf 1543675923)) (node (lf 12953559197) (lf 999900283486847014) (lf 12953559197) (lf 12953559197)) (lf 141302345490641) (lf 3359091)) (node (node (lf 18143888236565) (lf 6494019600652427411464) (lf 18143888236565) (lf 18143888236565)) (node (lf 179225630408770) (lf 7969930296323065118788) (lf 179225630408770) (lf 179225630408770)) (lf 136904835915977) (lf 7822284280641524072506)) (node (node (lf 125355869642914) (lf 7969786150348663422988) (lf 125355869642914) (lf 125355869642914)) (lf 7449731147) (lf 2056413) (lf 2031736))) (node (node (node (lf 13221798021) (lf 137999849668640) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 118759604551712) (lf 16040468655) (lf 16040468655)) (lf 122610379350219) (lf 3359035)) (node (node (lf 10182981046450943836164) (lf 1130534361910591562) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 864796144299262110) (lf 7969786166841337839658) (lf 864796144299262110) (lf 864796144299262110)) (lf 15504007363) (lf 3473789)) (node (node (lf 2214846491) (lf 7969849198544423469064) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852101) (lf 8781695132953935151192) (lf 48933703852101) (lf 48933703852101)) (lf 909359) (lf 126456320278586)) (node (node (lf 7046750245) (lf 936830091722489876) (lf 7046750245) (lf 7046750245)) (lf 123159329751240) (lf 141303889002688) (lf 1130494775062216712))) (node (node (node (lf 253969) (lf 1130517866685792292) (lf 253969) (lf 253969)) (node (lf 105564995961004) (lf 6494001601647080685604) (lf 105564995961004) (lf 105564995961004)) (lf 794717) (lf 3457357)) (node (node (lf 14563860617) (lf 666607513789169672) (lf 14563860617) (lf 14563860617)) (node (lf 1153027620096901296) (lf 7969930285327948841008) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 130307497435301) (lf 7822320292945868685340)) (node (node (lf 999903581552459926) (lf 5682263784414951669772) (lf 999903581552459926) (lf 999903581552459926)) (lf 128107668906121) (lf 2023603) (lf 1638472)) (node (node (lf 102815948431523) (lf 8191291198819703324692) (lf 102815948431523) (lf 102815948431523)) (lf 51132995625029) (lf 3260681) (lf 137998104789004)))) (node (node (node (node (lf 1161964990027153412) (lf 137998775877654) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 130303739125925) (lf 7969930271034297679894) (lf 130303739125925) (lf 130303739125925)) (lf 66526963769429) (lf 3326231)) (node (node (lf 5435957257) (lf 1130525563669954602) (lf 5435957257) (lf 5435957257)) (node (lf 105015911276715) (lf 828755801064947750) (lf 105015911276715) (lf 105015911276715)) (lf 122610177917086) (lf 3490145)) (node (node (lf 120407194837147) (lf 828752500516749320) (lf 120407194837147) (lf 120407194837147)) (node (lf 125908377182403) (lf 7969876249829001691198) (lf 125908377182403) (lf 125908377182403)) (lf 1108013067185963174) (lf 119858310889516)) (node (node (lf 15235113123) (lf 882782497342226444) (lf 15235113123) (lf 15235113123)) (lf 5033730061) (lf 141303956054201) (lf 126458065109076))) (node (node (node (lf 2483200005) (lf 1130494776270176282) (lf 2483200005) (lf 2483200005)) (node (lf 3288719399) (lf 792724797103849504) (lf 3288719399) (lf 3288719399)) (lf 16711885001) (lf 3457325)) (node (node (lf 5570256915) (lf 1130514569895690302) (lf 5570256915) (lf 5570256915)) (node (lf 35738356244527) (lf 7969849215037097885734) (lf 35738356244527) (lf 35738356244527)) (lf 1153045214564942040) (lf 3375481)) (node (node (lf 86322065875085) (lf 7231916385199915925512) (lf 86322065875085) (lf 86322065875085)) (node (lf 179227241070658) (lf 8191291228506517274698) (lf 179227241070658) (lf 179227241070658)) (lf 136355080093896) (lf 8486367067296275890234)) (node (node (lf 1368103) (lf 8560145011103226118156) (lf 1368103) (lf 1368103)) (lf 14027448523) (lf 2105533) (lf 125359358771296))) (node (node (node (lf 13490069641) (lf 138001460477984) (lf 13490069641) (lf 13490069641)) (node (lf 12819226791) (lf 999903577189629984) (lf 12819226791) (lf 12819226791)) (lf 122610245066907) (lf 3408193)) (node (node (lf 10537312389) (lf 1130534362850115672) (lf 10537312389) (lf 10537312389)) (node (lf 35738356162593) (lf 855785096081817648) (lf 35738356162593) (lf 35738356162593)) (lf 55531981545509) (lf 3383707)) (node (node (lf 2080595991) (lf 7674728314962298044424) (lf 2080595991) (lf 2080595991)) (lf 57729259970569) (lf 16040706222) (lf 1572928)) (node (node (lf 3288637449) (lf 7674593213570546450452) (lf 3288637449) (lf 3288637449)) (lf 1008921229322158224) (lf 3227907) (lf 1130507969201946632))) (node (node (node (lf 647215) (lf 1130500274633703462) (lf 647215) (lf 647215)) (node (lf 12550824099) (lf 8560036937906308562980) (lf 12550824099) (lf 12550824099)) (lf 761885) (lf 3260753)) (node (node (lf 14564139157) (lf 8559964864919107715080) (lf 14564139157) (lf 14564139157)) (node (lf 5570601027) (lf 936853188446388286) (lf 5570601027) (lf 5570601027)) (lf 9003074083391570215076) (lf 125354795368476)) (node (node (lf 10625756967207516225564) (lf 6272559594774731063308) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1044953874296242312) (lf 1859795) (lf 125357748158536)) (node (node (lf 102266259734699) (lf 855766396733489174) (lf 102266259734699) (lf 102266259734699)) (lf 12544200349672429731860) (lf 3244301) (lf 1130500272888872972)))) (node (node (node (node (lf 1335443) (lf 1130500273559961622) (lf 1335443) (lf 1335443)) (node (lf 103915728511117) (lf 936833390257373210) (lf 103915728511117) (lf 103915728511117)) (lf 1549304248486494280) (lf 3277083)) (node (node (lf 9731940489) (lf 1130514568956166192) (lf 9731940489) (lf 9731940489)) (node (lf 9224227824150620029082) (lf 7674638259462424887334) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 53332689952801) (lf 3457381)) (node (node (lf 102815008776339) (lf 8560027915313891016712) (lf 102815008776339) (lf 102815008776339)) (node (lf 125908377182341) (lf 7969930293024530235454) (lf 125908377182341) (lf 125908377182341)) (lf 7047274597) (lf 136350985551916)) (node (node (lf 6778298403) (lf 7674584201973245181964) (lf 6778298403) (lf 6778298403)) (lf 1495245659191148556) (lf 9445854497302812229816) (lf 1785946))) (node (node (node (lf 10000343173) (lf 1130507970409906202) (lf 10000343173) (lf 10000343173)) (node (lf 4228243499) (lf 999890383049900064) (lf 4228243499) (lf 4228243499)) (lf 51133398278171) (lf 3424565)) (node (node (lf 14161191059) (lf 1130531062570352702) (lf 14161191059) (lf 14161191059)) (node (lf 4228341807) (lf 8781559997477323096102) (lf 4228341807) (lf 4228341807)) (lf 6913040483) (lf 3473785)) (node (node (lf 121506572181645) (lf 855785093397463048) (lf 121506572181645) (lf 121506572181645)) (node (lf 7047028805) (lf 8781695125257353756746) (lf 7047028805) (lf 7047028805)) (lf 6644391979) (lf 119859250413626)) (node (node (lf 127005338427555) (lf 8560172032700990390284) (lf 127005338427555) (lf 127005338427555)) (lf 16040714443) (lf 9445858999802391134396) (lf 136354743648356))) (node (node (node (lf 9887652997286160605188) (lf 138003608223776) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 35737416622125) (lf 1044942872669356064) (lf 35737416622125) (lf 35737416622125)) (lf 9224371956933029675162) (lf 3547567)) (node (node (lf 954848892909928580) (lf 5460866824533992112136) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691389105) (lf 1044936280431722544) (lf 106115691389105) (lf 106115691389105)) (lf 13134550210374361710628) (lf 8043555121041219354652)) (node (node (lf 6375596055) (lf 7969930263337716285448) (lf 6375596055) (lf 6375596055)) (lf 128107132035269) (lf 24831082578) (lf 123158187999296)) (node (node (lf 1333122667527847972) (lf 936849887495585812) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 12470404363979179180050) (lf 3318163) (lf 1130522262853320712))) (node (node (node (lf 1695889) (lf 1130511269750145062) (lf 1695889) (lf 1695889)) (node (lf 2523156) (lf 7674638258362913259556) (lf 2523156) (lf 2523156)) (lf 15101305045) (lf 3490133)) (node (node (lf 118759605059732) (lf 7674539163777948139528) (lf 118759605059732) (lf 118759605059732)) (node (lf 14161584323) (lf 972885284000301124) (lf 14161584323) (lf 14161584323)) (lf 61029942616103) (lf 8412724189696705167388)) (node (node (lf 1335331) (lf 7231790286609372577804) (lf 1335331) (lf 1335331)) (lf 6107521091) (lf 2040053) (lf 119860995244116)) (node (node (lf 26941055131685) (lf 7010555464011580047382) (lf 26941055131685) (lf 26941055131685)) (lf 121510330785989) (lf 3211535) (lf 1130525561656688652)))) (node (node (node (node (lf 1089541) (lf 1130514567211335702) (lf 1089541) (lf 1089541)) (node (lf 6936768500368374268044) (lf 7674593216869081333786) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 136904298930389) (lf 3211553)) (node (node (lf 14026940553) (lf 1130531061630828592) (lf 14026940553) (lf 14026940553)) (node (lf 12953559227) (lf 882806693175001126) (lf 12953559227) (lf 12953559227)) (lf 12986944727638820388896) (lf 3391851)) (node (node (lf 981886983952629915) (lf 7674593206973476683784) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8412670170696942895236) (lf 8560262132181328658494) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047258185) (lf 123156845821996)) (node (node (lf 6778363941) (lf 7674593209172499939340) (lf 6778363941) (lf 6778363941)) (lf 6376005711) (lf 2056379) (lf 1835104))) (node (node (node (lf 11074117765) (lf 1130525562596212762) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 972874282441244704) (lf 7449600047) (lf 7449600047)) (lf 50033349713947) (lf 3359031)) (node (node (lf 14161240211) (lf 1130534361507938372) (lf 14161240211) (lf 14161240211)) (node (lf 106115691405471) (lf 8781587019075087368230) (lf 106115691405471) (lf 106115691405471)) (lf 811043) (lf 3375485)) (node (node (lf 990895282651873420) (lf 1044936277747367944) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5436416009) (lf 8560289163674697580624) (lf 5436416009) (lf 5436416009)) (lf 15906668716) (lf 8486484160886587736122)) (node (node (lf 15436464295) (lf 7674521155976508391444) (lf 15436464295) (lf 15436464295)) (lf 6510223433) (lf 25636356158) (lf 1130485978969063432))) (node (node (node (lf 85771571798148) (lf 1130500274499485732) (lf 85771571798148) (lf 85771571798148)) (node (lf 11215908654132681342992) (lf 1044949469739221024) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6510321755) (lf 3211591)) (node (node (lf 10134659209) (lf 6272523563778688778248) (lf 10134659209) (lf 10134659209)) (node (lf 9445602264933595545776) (lf 7674728336952530599984) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 125909316706469) (lf 7084387479601361141788)) (node (node (lf 14966579355) (lf 8191327221019652587528) (lf 14966579355) (lf 14966579355)) (lf 128106595131529) (lf 2007219) (lf 116561655005256)) (node (node (lf 3959791659) (lf 7969876226739257507860) (lf 3959791659) (lf 3959791659)) (lf 14698569923) (lf 3383707) (lf 1103463281961631756))) (node (node (node (lf 113261375897744) (lf 1130534359494672422) (lf 113261375897744) (lf 113261375897744)) (node (lf 20804255782) (lf 936849888569327652) (lf 20804255782) (lf 20804255782)) (lf 6510338139) (lf 3342681)) (node (node (lf 32437539397651) (lf 101164196823048) (lf 32437539397651) (lf 32437539397651)) (node (lf 1613893) (lf 1044949475108126800) (lf 1613893) (lf 1613893)) (lf 131407277777123) (lf 8043618180232095678508)) (node (node (lf 11208532131) (lf 8191020978444014092300) (lf 11208532131) (lf 11208532131)) (lf 6107521091) (lf 2039929) (lf 1736788)) (node (node (lf 1351106279510458404) (lf 1044936278686892054) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 121510330671253) (lf 3326223) (lf 1130494775867523092))))) (node (node (node (node (node (lf 286739) (lf 1130517865612050452) (lf 286739) (lf 286739)) (node (lf 130304007577771) (lf 7674728322658879438870) (lf 130304007577771) (lf 130304007577771)) (lf 9003002018649834291348) (lf 3211543)) (node (node (lf 5435957261) (lf 1130514568553513002) (lf 5435957261) (lf 5435957261)) (node (lf 172627486793770) (lf 7969930278730879074340) (lf 172627486793770) (lf 172627486793770)) (lf 123160269373598) (lf 3277151)) (node (node (lf 10404368998033204142098) (lf 6125057697579801018376) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 97926681115941660810297348) (lf 1044957171689521246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1108016365787996386) (lf 109962706092076)) (node (node (lf 12013854883) (lf 7674539165976971395084) (lf 12013854883) (lf 12013854883)) (lf 119860593516738) (lf 136905775456473) (lf 123159530176596))) (node (node (node (lf 1409392645) (lf 1130534358420930582) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488437388) (lf 882795691481792544) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 136904298930377) (lf 3162411)) (node (node (lf 1812111379) (lf 138003608961118) (lf 1812111379) (lf 1812111379)) (node (lf 12684992669) (lf 1044936279760633894) (lf 12684992669) (lf 12684992669)) (lf 123709890961617) (lf 3391859)) (node (node (lf 18143888236557) (lf 7674611221371986198536) (lf 18143888236557) (lf 18143888236557)) (node (lf 1468229558850879554) (lf 8560226106682844512324) (lf 1468229558850879554) (lf 1468229558850879554)) (lf 136904835899593) (lf 105565599039546)) (node (node (lf 1026915284114751620) (lf 936849886958714892) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 778319) (lf 2056381) (lf 123159932829786))) (node (node (node (lf 1122313) (lf 138000118136864) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 127555697704992) (lf 11745452199) (lf 11745452199)) (lf 122610379350171) (lf 3391803)) (node (node (lf 10537312403) (lf 1130525566220091472) (lf 10537312403) (lf 10537312403)) (node (lf 105565935485086) (lf 7969849217236121141290) (lf 105565935485086) (lf 105565935485086)) (lf 15504007331) (lf 3506557)) (node (node (lf 2214846487) (lf 8191210127429340741640) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874309) (lf 8781695136252470034526) (lf 57729796874309) (lf 57729796874309)) (lf 16040902862) (lf 109964048269376)) (node (node (lf 3288653833) (lf 972858889278324756) (lf 3288653833) (lf 3288653833)) (lf 1008921229322158224) (lf 3162371) (lf 1130496974085505032))) (node (node (node (lf 385041) (lf 1130525563267301412) (lf 385041) (lf 385041)) (node (lf 97318457409680) (lf 828753601907441700) (lf 97318457409680) (lf 97318457409680)) (lf 6510321693) (lf 3490125)) (node (node (lf 14564139159) (lf 7674512142180183867400) (lf 14564139159) (lf 14564139159)) (node (lf 1597507) (lf 8191291214212866113584) (lf 1597507) (lf 1597507)) (lf 9003074085041039229124) (lf 8265096193911231774748)) (node (node (lf 53330676293661) (lf 666609712812425228) (lf 53330676293661) (lf 53330676293661)) (lf 1044953874766045380) (lf 2056419) (lf 136352864600136)) (node (node (lf 102816082649251) (lf 8560226080294565445652) (lf 102816082649251) (lf 102816082649251)) (lf 51133264076821) (lf 3326217) (lf 1130493675819008012)))) (node (node (node (node (lf 1204357) (lf 1130493676490096662) (lf 1204357) (lf 1204357)) (node (lf 103915728511141) (lf 8781587010278994346006) (lf 103915728511141) (lf 103915728511141)) (lf 66526426865737) (lf 3162395)) (node (node (lf 3288604689) (lf 1130531061228175402) (lf 3288604689) (lf 3288604689)) (node (lf 105015911211163) (lf 7674611237864660615206) (lf 105015911211163) (lf 105015911211163)) (lf 1843297) (lf 3514795)) (node (node (lf 102814874558611) (lf 7231862342004387381256) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377215173) (lf 8191237178713918963774) (lf 125908377215173) (lf 125908377215173)) (lf 1108016365787996326) (lf 123156845821996)) (node (node (lf 8338730055520019054755) (lf 936825693675978764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6241738765) (lf 136904835801273) (lf 136353669906516))) (node (node (node (lf 4630683653) (lf 1130496975293464602) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 101166210138144) (lf 4228259887) (lf 4228259887)) (lf 1794139) (lf 3309873)) (node (node (lf 10134659219) (lf 1130517868430622782) (lf 10134659219) (lf 10134659219)) (node (lf 4362592315) (lf 8560145025396877279270) (lf 4362592315) (lf 4362592315)) (lf 1153045214564942032) (lf 3408249)) (node (node (lf 103914386186389) (lf 7674638242969750470664) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646665) (lf 8781587038866296668234) (lf 1646665) (lf 1646665)) (lf 136355080077512) (lf 105565599039546)) (node (node (lf 319523) (lf 7453367388276404027404) (lf 319523) (lf 319523)) (lf 14966989007) (lf 1941725) (lf 126458870415456))) (node (node (node (lf 109960827576452) (lf 138001863180320) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040452263) (lf 1044939574134423584) (lf 16040452263) (lf 16040452263)) (lf 122610245001371) (lf 3440961)) (node (node (lf 14295474325) (lf 1130531064717836382) (lf 14295474325) (lf 14295474325)) (node (lf 175926223028272) (lf 882806693846089776) (lf 175926223028272) (lf 175926223028272)) (lf 57731139018789) (lf 3408255)) (node (node (lf 4228112411) (lf 7969876220142187741192) (lf 4228112411) (lf 4228112411)) (lf 48933703852041) (lf 131407076245678) (lf 8265123235300205346880)) (node (node (lf 7046832165) (lf 7969741118750436147220) (lf 7046832165) (lf 7046832165)) (lf 123159329702032) (lf 3252619) (lf 1130511267736879112))) (node (node (node (lf 1216014783430770704) (lf 134702523793446) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 12550824083) (lf 7674611236765148987428) (lf 12550824083) (lf 12550824083)) (lf 15101305051) (lf 3342673)) (node (node (lf 14564139145) (lf 693629111553441800) (lf 14564139145) (lf 14564139145)) (node (lf 614467) (lf 972881985465417790) (lf 614467) (lf 614467)) (lf 9003074085041038983332) (lf 1277980)) (node (node (lf 87046201075363972919820304) (lf 6493920523659648335884) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1044953874766045320) (lf 1859763) (lf 9150611991234194735176)) (node (node (lf 102266125508770) (lf 972859988789952534) (lf 102266125508770) (lf 102266125508770)) (lf 12544200348022960848916) (lf 3260685) (lf 1130507969470382092)))) (node (node (node (node (lf 1597587) (lf 138001058545686) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 972862187813208090) (lf 130304007577741) (lf 130304007577741)) (lf 1549304248956297288) (lf 3293467)) (node (node (lf 11879456909) (lf 1130517867491098672) (lf 11879456909) (lf 11879456909)) (node (lf 9224227824150619963546) (lf 7969786164642314584102) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 53332555735073) (lf 3506533)) (node (node (lf 120409073868947) (lf 6494001586253917896712) (lf 120409073868947) (lf 120409073868947)) (node (lf 1026937276696404162) (lf 8191291221909447508030) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 8121032807) (lf 119858310889516)) (node (node (lf 368677) (lf 7969732107153134878732) (lf 368677) (lf 368677)) (lf 1695823) (lf 9187586568371679461560) (lf 136354072559706))) (node (node (node (lf 11074084997) (lf 1130511268944838682) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 1071947978161569824) (lf 7449468971) (lf 7449468971)) (lf 51133398212635) (lf 3473717)) (node (node (lf 10403111059) (lf 1130534361105285182) (lf 10403111059) (lf 10403111059)) (node (lf 516155) (lf 7969930279830390702118) (lf 516155) (lf 516155)) (lf 827491) (lf 3539321)) (node (node (lf 846763051944411276) (lf 882806691161735176) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4899512329) (lf 8191327260602071187536) (lf 4899512329) (lf 4899512329)) (lf 199018987405386) (lf 123157785346106)) (node (node (lf 11678310562) (lf 7969930265536739541004) (lf 11678310562) (lf 11678310562)) (lf 16040845519) (lf 7449862207) (lf 136354877866086))) (node (node (node (lf 95118293082253) (lf 138004682096672) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362477615) (lf 972888576092618784) (lf 4362477615) (lf 4362477615)) (lf 9224371956933029609626) (lf 3178821)) (node (node (lf 1237015) (lf 5682227753418909384712) (lf 1237015) (lf 1237015)) (node (lf 106115557171377) (lf 1071957878195994672) (lf 106115557171377) (lf 106115557171377)) (lf 1603336999258325028) (lf 8264916049926136627228)) (node (node (lf 6375858207) (lf 8191291192222633558024) (lf 6375858207) (lf 6375858207)) (lf 114912455598217) (lf 2023669) (lf 125357211287616)) (node (node (lf 1400875) (lf 1044936278552674324) (lf 1400875) (lf 1400875)) (lf 14698586323) (lf 3350935) (lf 1130525561388253192))) (node (node (node (lf 1433759) (lf 1130514568285077542) (lf 1433759) (lf 1433759)) (node (lf 20669825044) (lf 7969786163542802956324) (lf 20669825044) (lf 20669825044)) (lf 15101304989) (lf 3178841)) (node (node (lf 118759605059720) (lf 738665108095631368) (lf 118759605059720) (lf 118759605059720)) (node (lf 15235326147) (lf 1044942878038360132) (lf 15235326147) (lf 15235326147)) (lf 7047274535) (lf 123155772080156)) (node (node (lf 2617548835) (lf 7453151215494289850380) (lf 2617548835) (lf 2617548835)) (lf 614467) (lf 2007269) (lf 123159530176596)) (node (node (lf 26941055131661) (lf 7674638250666331865110) (lf 26941055131661) (lf 26941055131661)) (lf 121510330785941) (lf 3244303) (lf 1130534357749841932)))) (node (node (node (node (lf 872488965) (lf 1130517865746268182) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486564) (lf 7231979445490303877146) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15101272277) (lf 3244321)) (node (node (lf 14027202705) (lf 1130534360165761072) (lf 14027202705) (lf 14027202705)) (node (lf 12685107373) (lf 909828290939273254) (lf 12685107373) (lf 12685107373)) (lf 123710025212121) (lf 3457387)) (node (node (lf 981886983818403986) (lf 7969741112153366380552) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1026937276495052932) (lf 8781623061066245931070) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8121032777) (lf 125355869110316)) (node (node (lf 125905692565667) (lf 7969741114352389636108) (lf 125905692565667) (lf 125905692565667)) (lf 7449747535) (lf 3113052) (lf 136354475212896))) (node (node (node (lf 13221601413) (lf 1130531060154433562) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 1044931877552914464) (lf 11879702699) (lf 11879702699)) (lf 12765570287955625001034) (lf 3408183)) (node (node (lf 7748434236364146507923) (lf 1130517869235929162) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864796144299262110) (lf 8560262118987189125158) (lf 864796144299262110) (lf 864796144299262110)) (lf 15504023779) (lf 3391869)) (node (node (lf 8117414155484147122316) (lf 1071957875511640072) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047159881) (lf 8781650092559614853200) (lf 7047159881) (lf 7047159881)) (lf 1957999) (lf 119859250413626)) (node (node (lf 126455515504802) (lf 7969669061156398088212) (lf 126455515504802) (lf 126455515504802)) (lf 12396644407632502259728) (lf 17249018081) (lf 1130488177992351752))) (node (node (node (lf 94567664820356) (lf 138001058660388) (lf 94567664820356) (lf 94567664820356)) (node (lf 106114751783085) (lf 1044953867785797664) (lf 106114751783085) (lf 106114751783085)) (lf 6241869909) (lf 3227975)) (node (node (lf 12416376981) (lf 6493884492663606050824) (lf 12416376981) (lf 12416376981)) (node (lf 1153027620231151800) (lf 7969876242132420296752) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 130307766132933) (lf 8043618171436002656284)) (node (node (lf 12819095703) (lf 8560262102494514708488) (lf 12819095703) (lf 12819095703)) (lf 128107668971721) (lf 2056439) (lf 9150539933640156676168)) (node (node (lf 3959808043) (lf 8560172037099036901396) (lf 3959808043) (lf 3959808043)) (lf 14698569875) (lf 3178761) (lf 1130484879725854732))) (node (node (node (lf 1187857) (lf 1130500274902138922) (lf 1187857) (lf 1187857)) (node (lf 16711688377) (lf 972878685588357156) (lf 16711688377) (lf 16711688377)) (lf 12913153249393756454942) (lf 3359067)) (node (node (lf 50029725442067) (lf 882780298318970888) (lf 50029725442067) (lf 50029725442067)) (node (lf 4899512387) (lf 1071971072872398928) (lf 4899512387) (lf 4899512387)) (lf 128108608643239) (lf 102266124582956)) (node (node (lf 11476967587) (lf 8559955859918876213260) (lf 11476967587) (lf 11476967587)) (lf 119860593516738) (lf 206716307046488) (lf 136353669906516)) (node (node (lf 1351104630041640972) (lf 7674701301061115166742) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 9003002018649834406084) (lf 3195157) (lf 1130496974890811412))))))
set_option maxRecDepth 524288 in
private def p26937 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x169406e813a9833169c2d28033006a04fa60bc3ad1819175e331806f0bae17f260ac5f700dd304e1748c1180de0c9c2fb8c0f8d56197a606c59b0705302e177832c9813166c2464c07802a07c22e4c24903e106ae16185c90355301601b8b7097f3024c1cf825c97e30eb403e41ab97e206ac12685a70b4a16742cd82c9036e01e40a1816302b600640be813d070e2fe4602884910621fb442e887f11362254093843b03f21b52602cc050a6608c442888391186023c1d58bd8980b169c2d2813d0b361fac42d882f108e221c44681fb024e10ec36a4bf982be06ac5fc88128b9309345d985c89807169c2d0859d05ca0b02317c6ab0c1117562a0875884bb01bc2fd825d0baa18ba600c6b90c092ffe0378bbb9776177a2e4c5c917fb09340db46158d4218525fdc24d17a12fe600c859b00f2057c1c38bcb8a6620722e4c0110b4e168c12685c9043e2ee402f45c98b3a2fe2161c5a70b46167416185c9094a09345e5821f17f306140f848cd859605a2454c65b0c351fde2ce82d5058112962e488690fee2ee42d285690ab221f40e181c50fb622a44698033009e0d741b280e906c6215c45e88cd07fe202446584a509320fa43bb4bf784920b225e5c59d17960b025f9c24317a117263fb82c304160844448889f045617240a1816302be056c46888271082215c1d3808f17b12fa616582c09783093416445c98fee1724091803d177201722e4c5c910ad2efe29181a88b932f4403d87f70586084444f808f1782082c448822b0b3a166c16082cb02d2186c2e485f300de0e9c5df47f78fee0b0c5f888570106090c5f9889117d22fdc0b1815f02b623444138841074e2f045ea806f046606dc43e4bf785862fc4121859d17ed2fa61618bf1048616745f48bf797960b125f4c7f70586215c00a8bcf1082049c5f988910b4e168c112817d10fa08cc00c80831782166c03c816302be0e1c4688827118a0e9c055843b17d12fd635d861097e71fdc1618bf110ae020c5e0824303e616742cd820103e221a400a801900522f3c420812700aa17a42e4860f17e60b1403c816302be0e1c4688827118a02ac21d810697e70b0c5e58bf18b4e168c2ce8223044e09245f64bef844e2fb60bf81f097d70ecc246465b8d72196a5f4c10700de2f9e30886bb0be90b0e16188a897cb17245f1c61b02d52f560558bd497c305a45efc06f1776186a5eec59d0b3604725edc2c904860b92161c59d05862f6c44f82d5058a01c41314bdb835622441618857011e2f041158bd102c6057c0ad88d1104e21041d38bd981562f5e0378bd58bee2f4e2e7860901b12f462ce82c8979f056c32142c3858606ac44885a70b4a01cc03b824d048621f444f81f503ee21a43fb803d00b6071c3ed81a301d20054321813a979b181435c85de978f1874386c6bb0bfd0b0e386859d05860b22386cbc70e190b0e161824d048621f444f81c1034a21a2386c59b0e192f2e16a88a8835716740d54bc98122232a5e3c59b00f2058c0ad88d110822f1621d8bc48d3b1b0434e4bc5870623125e1c59d0b362ef20d5c24903d906960d2801103552f060a1859d0b3605140a38841177a209a5dfc48d11a12ef605b812097771ae42f947198246049409388090fee1b5e01d805a85872ee415486d7049a090c43e889f0392071c46987db11522ec402780ef05861c6236bc59d05820b240b1815b0dae1f6c45482d5113e071c0e6887d176621a236bc8a910ae210446885a70b4a168407780e9119a12b4404813b0926049436b4bb98b3a2ede038807305912ed61268bb382fa06da5d8c5a30ace156401b803909d92ebe01c8b5e8e331c642938722975b16ec2eec6cb0bba1af635e859e8e33168c2d0859b0ace157c2ac84e70b220c2c38c838506f22312321c59d0b360482161c51316a90b0616180770581176e2ed86429757061c0c48572975315d421085250b212e7e5cf86448c9f1abc319c6c10c65176635885d90c9e0b3a5d3c07b0915192e2ee864a8c7b1b3431e4ba5819e04ea5d1c6cb0d9a18c25bec2750c6b167c5be8634974306cc13e46a98d52155233fc6cd0cfd2e7e36686ac973b167414a829704da07aa5cdc6b30c69132600a801709912e6615285b48ab709240f443cf8ac2156c20e85bf0b210f161e28075079d2e5e2bb84e70b5e0ffa5cac2b304f92e4e007801706312e460c0817f17112e3e14a8b8902fe2e3612481ea97172e2c19d89548b3316fc2cc4b8b86720cfc4ac42998b3a0a7c14c4b898b3a0a625c3c07100ea12125c2c2a30b692e0e3308b818d42182a5bfc16101b51a4e2cf869316fb1acc36141838302060c2b94b7b87660e1a5bcc3b700f92dde05a83e096eb17042cc4b738af6165a5b8c363009d2dbe2ba859896db0ebc1e64b6b8a5e14ac2bd85950b4215ca5b4c09b009d2d9e1ae804e96cb1ae43344b63848a153a252c5a10b4a12ca250c4a5094216d25b0c7d108761f5a243c2f306fd120e243807909052d7e04e8357009d0dfe1d6837e96bb167c16786bf0d8219325adc46106f210fc2cf867f16b31b3435e4b578b02134c348c6af0d821a420fec1fd0b3e18b435186c4888711841bc844296ab16042dd86ad16a71b343654b51817a046a5a7c56d0ac614342838b4d849e06da5a5c79d081a1df25a4c3d907b6006a143c2ab050d06fe0c28247037d) (q (ReplayFast.packedGroup 6 0x336600f805499af050c03c8077196230844358859046a0a140bc8cd3024a1ff436b81f303c21534314887d0d760ea46564cd38156335c08245e3856202240a1827b106a02ac2f18bd382462f4c0b445e384f6178a302c59d05960b04669827b19b2178e30282b101ae05942cd8cdb0906123c2f14cdb80e2007400f805d0fdd178e15888350112050c02485e30d56187c66d816a8c9701dc2ce817502f6192a302c32f067a22bc1588835015602240a1807900e2036430286b90c36336c0b5848f078d336e0388125024e200c66687ee99b30ac42ce82c104f620d405580890286048c66c816b17a72f4c30f4cd98562167416080d702ca166c6424cd78b36184435d861d19ab32140b54cd38596167416082b310e5333601d805c98db007c6364cab89e21542636c12700a931764488ca710d1216e2a8889e86ef08d4115889285630ac40ae837710f6333c4338c87111a01e403b859b03a206dc4678019198a0e1c46885eb8a66230a158c37702b6050c03b859b0b3a216c6558873108a0e9c6668c6d10d631740f881f3002a05fc08f885902460ac435d85eb00aa1fa465881cd10d90ac62fa861d00de0ac40b44c6d86ee0e9c0ad88731956050c03c8077046a01bc2fb86ab0cbe31b443b85330a9a21f2666c01f00421fa462c87fc992700941a6804898db0ddc1d380790b360e1c17382f3064a0cdc43a485b874e321c0ad8ccd0cbe1aac2fb885b1926220c6368237116e074466288b49927216c666865f0d5617dc64381431926211c04481d1111e33140378cd1847a2242649cccd0cbe1aac2fb814300f201dc11a806f011233442998c9290b7333432f86ab0bee056c0a18ccf10b621844218235011201ba42dcc87199e216a666cccd19a3321c0ad814300f201dc2cd859d036e005400c811f070e048c42888ad110e022411a806f0be61ae430d82b302d1333e03b8bb2999b01dc0de84f11815332e19b8326999313c40dc4cc7892a0efa662c07900ee140c2a84cc3908e329c421437782ba056c0a1807900ee166c1bb827b109a22cc0e381c3036206cc044889310c2329c441854d116e0eac299806f115a17dc1c386ab05ce197c196437782b62f0c1bb88cd838e2fb21bbcbc3119a1f8400f815d10460e9c0ad881904722034044814300ee01bc2fa86bb0b9617cc35c861b0bd201c42cd859d035e0ddc08f812302d2015416581f304c50dde5e180790b36005c0518387001a0ddc40e48cd9786057441183a702b6206411c880d0112050c03785f30d72186c62c81c3101e23346104cc1900632fe05280d8997b0e8c0374c6d82b62134044815d1166050c03c806f0746318a5f6c89304f62052466c1231786050c407880d119a31b2344c59d0486317a315c6890c5521762ce885d17da21fa65cccb91081329e0bf8ca6997712541ce8b6499730a144484cb7870e225232cc6ab0cb132d60bf82228cc719243314cb385aa09a2658c59d040a07b2657c2450a9932b62fa806e97cf0a140378be702092d9603783bf16ca17ca655c089108932a643f82851125329e2ce820103dd32962b3855f0a19328e04080550092328661885ec993f0a140f04c9d84860b1264dc54d113d326603b8c8e992f169c2d2859b0b3a09041318071012e047464ac64301620502643c59d190d324e2a688568c8f1b043234c918c5e187a647c07104d132362d2859b0b42120c24683c10965320e04b8c828be318ac34485f0991709041344c8981c61efa610c09704223082643c185048e07c2642c48f0905320e1088266990309040db4c7f8b0231f62cf86af0d821afa312c6370d4618925ddc06f177601225efc00f0066050408f416f97be05ba63dc5a70b4203a416f4c79848a315a63bc54d104d31d613f82de98e709045d94c7183822182636c5a70b4a01dc0388c6d04c531be2cd859d024204742d385a5002a003c05881a318db08440a04c6b8b9e21b2340c6c10d0131a62c0827d03920b3a358c6b30d6117ee2fd806e98cf20d45e188188ce71b043394c65870e22b2325c1f111051916167864b0c89318e60688ac98c322b41d288b698bb167462e4c5f82b60b2262ec1ef03da005403b8642978705645e14c598b36167462c4c5b8b36167400f80210fde200c62cc0b1025a047a62bc3b10a991b2e36686cb0b7917fe2ff86bb0bc13156417853310712d865b087be98a70edc2a64c51876201f2627c22b045a21aa626c2ef0019312e128854c989305f40d146d780e21b5a3fccc490ff21f7c09287e28ff304ac09387f898931fec41481290fc9311e2ce827f058131161648251188701e42a64c4190a2051c40e4c3f8286211c0a28147105e2f0c4094c3b8a662142313c6b90c4d30ae61d8c2b0fd530f60b1848c8f8707040e387c2987707ec0fb885a9873187c618c6ab0bc5173e1618231035616741d48c310b9e057c5e1882d05822114165814501be1ff40928be08b9f06ac61888110b9e051c4224c31811e21122e7c1ab10220b0c1d4823100de17dc2e786091862036261bc53310ed30c605180ab186130d6049806e98671b343224c31979e20b2617c079059130b6047808b0f8130ae0fa87e6985313e443b4c278d7617aa612c4f910592d662aa859f16b21a922eec5dd0b79308e04c8c21807a016a60dcc1b1839307e35d8628983b00cc02d4c1b8b4e) (ReplayFast.packedGroup 6 0x1cfc07e8cfb19d2050c2a2816502c61a9c669881882cb33ec65c8ce5056206c4643814302ca0b0c36b806f046e221405588128daf2fa42a2ccfb1972339407f8c6502c6221440b40fd81fa33ec6748cb919ca0ac40d88c870286335436b806f19fe05942a282c28daf33ec67486d7028617d435d8611020e02ac44e881899ab03f467d8ce9197233940d88c870286040c66a806f110a33fe0b18cfd910608dc45b48858362321c158814300f2166c0b282c3046e204c446843b01b2221c30583870d420b9c1798661064a0cdc4424cd599d2050c2cd85f30d72186c5f48cd50d4d2fa62f986b90c3633ec36b82b1028616740b287f710962fa40b44cfb99d233940d88c8702be220c45b8bd50362321c65c814319d2339445b8883046e01bc03c80770b3633ae1c38ceb05e622aa07ec0fd19ca31941618545102f31940af86d70fee32e40a1806f0bee1aac30480d9102d31960918ce91972339436b81b1190e050c44188b7109a08dc093806f0fde17d461086bb10c2172c6324cf3997233940d882b100f201dc2cd8cf3070e33ac179883699f3211c09287fe99df0cf40244ced815e0352674c1b1190e32e40a18ce519a201bc2f986b90c3633a46798cf91122211c6778cfb19da16dc4464cfb8362321c0388123024a33343ff4cf999ca33a467981b1190e32e40a18cd100de17d435d8629050a33ec0f081f319f133ee0d8807702ea06da67cc6d700e201dc1334cf780de17dc355865f066e0ba41938cf589e206f2679c1b1190e0ac4678cc55108133b615881b1190e20bc0a18cec99df06c46438847056220bc0a187eb024e16dc4468ced82c2204c66982ab02d1334611a8cd099d301e42cd8387003233a2675c5f70d56197c1738019066e33241934ce98362333e03b81b6998b20dc0128337009132e66728cb787520e6c6708c9b982e232a642cc85077d300e3fb88a6913b1fdc40b46d783620ac40a1807900ee300c41886d71126057c0b181ab102a226c2a88cc5015613c444e8343074e03645c1cb8306551b5e601807900ee1b5c1d48c9a90b70a14004837d02151b5e0d88c87180621fc11a814300de17dc355865f00f2166c36b889d0686216c19382e705de32da42dc07900ee13c4279885a8daf0ac460188310362321c43f82850286169c2d18cc5113e21242db889b02c220546698123024a049c40087ed199e087c36b4c0380f201dc2a68c0310ae06c460181ab190e2f2c0a188470a660ea403785f70d56197c1d480790b361504428838705ce0bcc1938337109d31960d88c87110601e42cd802302f20034173853318c9300e2d085a7036201e403b854d03560b84643859d1806096439781dd056e220a601c1b1190e01e403b854d03562f2c2d085a705c20ac40a18c030b3a09743978543197222da601c2cd036207346014ce187520e844624cdf9166058440c4cdb8be601ba665cc17115931de16682850df5300e667886097970ddc1178882836301e403b854d03611ff6142873a836306c40af87fd178b2f1411d823d10e52f1643e8239116d1ff65e581b102be1ff403b859d180621f442b88b711a22f1444881f102fe070c4344bc5856221040a183a700de17d435d86290c2201e4038859b050a05ec0f081f30e322f140844c0397961ff4601887b075231dc446814300f2166c03785f70d56197c29988c3070e0b9c17984f9199622e263bc0770b3a07c4612c17f0386219a601c1b102be30946018c7700ee071c66bc1c310b931b641681c7106130961d58bcb0562050c03c859b18da20b466b8c5500de0e1c2fb8c2505ce0bcc35588370cbe332a66bc2b11987329c0e1882a98db300c63688450386330a636cbcb180606c40af8c6d18ef16dc4394c6d8756050c03785f30d7217a403b859d187607b46588ca703e6070c63687e6987716dc4414c038362057c03c859b070616dc5eac53311592f2e03b808901160204046885710921f944298cb1182e30ec42341b1836201dc2ce88111796204c0f8817f0386203a5e5c1b100f201dc63b81b1102208cc3fe8823074e2f2c0a180790b360e1c17382f309f2206c19b83270cbe1aac2fb806f011220323fec1b102c220440d98161036220440e3881519ca0ac440581631032070c4078ca710260a142ce87450bc7159c2af85108363178c13d81b1109a06c42f1807100ee071c4258cb310911a9e0b1884c8c0b1b0435385548bc706c442245cf8b36167415b8728836318142f181b10b9e1fdc43845cf8bc618140d8807900ee21b4601854d0b9d06c60b180890562050c03c859b0ffa2f5430f86210d561a842e686090bf2335c0e381b1035e20c444d80ab00de00341d182e7196d335e0a18c0d800203625eac143011205a40b885a10b3a0b042d387fd05ca058c15881c71062226c0928493100203b444c47fd82c61fdc45387fd0386217a3fec2b1106602240a18079194e22045ea823300de0e8c60688a28bc7035c15881650c0a022403b85e3105a21cc66d87e919c2048c09287fd0dae337c66b887310d608d40f9814310da339443e8ce787520972672c07919c701dc2a64cdf9962082c66f4ce199b61fa4158882d0112050c03b859d19a60a1443581f1196205fc66fc86d19bb073442c4cdb856220b43028089028601dc2ce812702d2334c31082850d4221ac2f781ed03e6))) (q (q (ReplayFast.packedGroup 6 0xbc408183b7116e0ecc1cb888710ee03fe11d80fe85e30bc4044808101162124691859b1a3a0e0c6974d33848201f268ec10307663472697ccaf110a2142695c8bf0a66232a691c84718ca1f92690c7f318ca222268ec2f1011a02040458103075e233c45f88970fe6319466ec53311110bc62cd810301fa2fac08180fd0b360bc41cb848c90cf09042a642f1820603f42cd848d10ce08d40a7806f19ba14cc2fb86ab0cbe040c23d83af117e0cf42a0832705e22d6a68dc07b04cd345e614874499bb040c66e8379118a344e1db8d09849e153266eccdd06f233fa66ec10306f22314601c3b7195d233e1d783b71195219e08188670b3603f45f548678206219c67088cf047a053c081806f0be61ae43348c031937321c2cd8c9b196303f46044c9b875e222419e8c849807233c11e814f0206300c07f823d029e1f9e67f80fd0b361f9c4368c2518bb01ec2464c258b3a07c40bf8cdc8fcf01bc2fb86ab0cbe03f42cd84f91a1a12341d78375838e225a07fc59d047e329c63281ed03e207cc0ba806f0bea1aec2e585f30d7217a41ba8023038621dc07f87e886eb17d435d85cb0be61ae42f4886306ea1f9a601c23d029e01bc2fb86ab0cbe221c4358bf781fa166c27c8d0d11120ebc24648cf8206219c4488c8710fa345c45cc891190e21f40e18c5c913b08bc11c886c90cf166c07e81b1876e1232081c10303622fdc612800b1166300c6848c9a8017219c0a782850015219e046889c8017234411b8cb1075201bc2f985f70d721aac2ef865f1a36344c44d854100de17dc355865f0bea1aec314832703a6073400582e9119e219c0f088b902fa138c02281f3034d344e65888d1075208dc03785f30d72177c2fb86ab0cbe346c07e82411a52231c6898cf599ea342a689c59b1a25346e46883a910f613e4688c817064d30960d8888d190e21ec6128c9a9963166c19b833d1172121c4634c25847e30925fbc1b117ee022442a4c65847e32c25fbc103036223444618c6511662fdc6694c0390f6300c0d54d0981fa16741218d0905892fde07e859d17ed319608181b111a231946438cd298cb040c0d888d118ca334e299888c98cb06c443d810311a20e940a7823d00de319464dc1c7113514c62988b5898cb17d435d85cb0be61ae42f481b10b3a08fc65881ed03e21fd40f9817506eb007c07fc05506ea03fc00641b1820603f46698d1118ca326c68d8089011a06c41268d2b0355346e688810319a6319464d88b7046e0e9c0a8859b00de17dc355865f1a3606ac6918d37115d346e08183a702a234446698c65193622dc11b806f0bee1aac32f80fd048234ca64dc1511a36090468e8c9a9a3703f468d8c9b8b6e0e9c11a806f0bee1aac32f8d23193531966698d2119a603f46328d1b8112022c0468d1b1a5734a44294c659a22040c695859b19a634d46328d2f1a6f0eb41c14c65874e054445b823700de17dc355865f1a6e13e46324d3790e631ae63588709a6b040c1d381511a2234ac45b823700de17dc355865f19a603f4699cd291a4634ba698ccc7108934be07e859d059222ba695c10319a634440a885b71a56023464d4d2b846a0e9c03785f70d56197c6958d189a5b0bcc1c24d2b874e03f469188cb1a530eb404f807c9a470cf42cd83251a270b9c1c24d1181fa16746898d11190e2f044414d119a26348c6888249047e349e4398d25838e224a688cd2319a6166c2ce8d10916f0b0c45b4d239a26220c6838cd31a43166c68f4d1399a6166c6898d1f80f60e0a68ec08b011a346e60b88969a3321f468bc1c7113d34562db88909a27040c66985b70b3616744488d1183e200641c24d0f80ea09a2669c1030876334c68788ad049a090c67f4cd38876040c07e859d1a0a334a687c43b1a0b16dc4624103820634146878cfa9a0b040c6878c5702063414687c245049e226c0e3887a9a1b0e641778d0b867a0c9a682c1031186231c6828d071165342616a88a69a0f03f45e84d0582060cf41778399011a053c612888d046a340e03785f70d56197c1938d0189e21522612c59d190e07c4612887a8207040c03d843b0b360e0c127824519ff225467ec1c710ed33561c188ac82071534081843b01fa16741da8cd3859222b2081cc57020531360fb8c768207040c669823519f631342a64c65873a0cf41954c4d887622fc0468151073a01bc2fb86ab0cbe17d435d86290c2217cc35c85df00ea0cf463281e1189a0414664c001009131960ba800b02f60c9c6648876989b048c0f9806100a61fc2081c1010206319466a8251189a22ca66ac0fd0b3a313416488b298cb166c6328cd5087603f42ce88ad04a20b22626c59d050a2234643824b19e607c443d88c302ea05fc11c88670046313462b88c6989b02341cc806f0bea1aec2e58c4c99f70ed42a64cf38b3a092c0f880190b3633a61da838699ab0a14669c43b0b3631945f4c59d110e321c1258be899970ec465cc24b0a9931961da838297d307c443b817f0386218a44ecc17118d06c645988af0876332a07ec0fd011202344298c1710a206c4643884719ca22162998856902f001402446d78fee2202353c857116e1c6414281f30216001c0f045fd8bfa01ba2a2c82308762072158c6ab0b9905966688cfc81fb0ac40d88c870286339465c80fd108220bc679823700dd03f62cd80fd0b3a) (ReplayFast.packedGroup 6 0x2c15c83b50202321c03d800b110621fc11780ac820303fc2b3855f11721444080814f116e1ea62cd85410f51040603d80fd0b3a0b2400588b917ee1f9c0eb806f01fe318c64d81c7020221ea64dc55f0ace14442cd859d10da32a444f84f90e79318e0058c63038e352c4394c63912616dc44f4bf7978a2fdc25247e7801601ec2ce83bb117222040f8801918c6326c1dc87e719af071c43e4c9b8b360e12631ccd710d922e603d80fd0b3a0edc45c8bf38592351245cc07b01fa167416488b897a3205444c80e1100122e61da807b0016349c353c00b113a02b215cc377015b2fcc037400b8d4e090400583970a9a32da005c6a7048203f45e886a7048203f42ce82c905721a9c1208c8701fa002c2a688b919d61a9c12082b90016153407e85b700fa027c465400b85721a9c64380ad117a0594037800b115e0ebc459400b857222f43538c871936002c1d783b3119e14cc45f48bd876e0ec446340ad85721a9c1208c8701fe03f46318165015a22e644188af116e34a45ea40ad80de17d435d861105721a9c12080ff0b3622e41428cf7021604242db88bd015a232c2438d050a6a3522631c3b5076222fc4578889046a0a1403785f50a6a1aec308810b1a8e042215cc6a7048203f415c8bd1829e345a3fec48d1a890ae615c86a701fa09045e842b985721a9c64387fd19f233ac44188b70a66318a675c6a7190e03f42cd848d00172344446800b0bd51ff615c86a70482321c2cd8d3102ca01bc3fe8883116e14cc67588ac8ffb11ec2db87fc9a630ae467cc8670d4d0ae6353824101fa167416482b899eb166c2ce873485731a9c07e82b9029e05346a9881885731a9c64382b902ca34c467a8cf9116533d63538c870572059403785f70d56197c2fa86bb0c2234c412080ff19360a14085800919e9326e643888d0be61ae43348c9a9a630cf415c806f0bee1aac32f8d311aab22dc2a0832a9a6301bc2fa86bb0c2217cc35c85df067a03fc69888b98b6e22e26a9cc811a9b005406d42b9876e0ae46a2c14f02a222ca0efc3bb0b4a168424a84af03bd0ae61da83b70d4e321c15c8d4500de213411a884685730eec3538c8701fe16942d084af1a8a01bc0ef8495116608d444641df8b36167439d81df0572220a6a2c6a704822fce68081038bee1aac32f85f50d7618446868d0b020622b2425c4950f4d0b1607e82430b3a0b1416a884a8d4f1a9c5f4c0fd17e51a9e35380ff17d232bc6a24d4988da2d626a2c8b710e6166c2b3855f1a892fa65f486a7115e21cc07f859b0ace157c1d885111a9222da353c0fd0b361a9c1cb848d1a9a0e9c1d488d09a9b0e5c65746a78d4e2fa465880ff0b36159c2af83af076e233c43c8d458a223522353cd45195e35340a78d45195e2f14353806e9aa3027c6a14d4f891e0f2a353cbc517d203fc2cd85670abe14443538d4989f21ea2353c5f50d7618a4308814f01fe232c45c809f050a1a9c0844d4597d235145e285670abe14446a48d4d90f6352e2db887c9a9303fc2cd859d1a9213e415b873c9a93053c03785f50d76184407f88d1119622e41d68d05050a042408585351a8f11b40568b589a8b01ec0a78be9076a0ec445f8879047230a603785f70d56197c6808c0a97d32fa461480fd0b3612341db8cf9876622dc67c88ac97d30e6c61480fd0b362fa42464d43847e01f2698c285199333240854cf98a661fbe441838b18ca1fba614c39b067a33e46578bc51a6222cc0a8806f0bee1aac32f8c289a6333e46578bc50736053c698806e9a7f21ac63287e89a6332bc2fb86ab0cbe17cc35c86690bbe1ff419e839b102e342c27c8d3110f51ff61dd85a10b4a12bc07f859b0b3a234442b88b9092a1ff2614c32506560b9c17788a51852231267cc33d073633e4459887302a234fc45b8bc509f201bc2fb8d418d56197c1954d3f80f60e6c1da88ad1a7a34046864d3d8cbe1aac2fb806f071608cc69dc7ef18ca220a67cc39b17d3053c5f48bc500de17dc355865f0be61ae42ef833d073634725f4c3b5029e0e6c67c806f046a08e45f4886b18ca34e61c587e899f30ed403d839b0bea17dc35d86ab0c22197c0818d011a150bc606d814f00f6167400a80a3015e07c40858107050a33e2081c14f01fe0024177810b050a2fa207fc0fd02060bc407f807f0112022c046884d1092090c4298d35875e01f2697cc4b116d03fe081859b01fa03fc2464d1d809200141924d178b3a0514164884c990b025c69948a58b360e1a07fc2f102060edc1d780ff115e229444b81ab187f071c43c48a581fa01ec2ce82f102060ebc07f88af058a0b5445240ff85e2040c1db88b7076603fc61f8c8503562f52642c103076e30fc17888b701fe0ecc2998cfe987f0bc408183b3187e22b43fb88a2987f0bc408183b7116e14cc07f41018be61ae4334833d0b36321207fc103076e0bc407f8101190e06ac441410182060edc07f82f1116e0ecc1cb85670abe144444087e7020215042ce87448fcf1f9c5fbc231047621b2440c87f0daf071c43540ff85e203fc64386d7110503fe1788103076e22dc1d983970ace157c28888811a2e0e2c07f8c6510d608ec5fb8c3f0bad03fe07f81450fc9345e2ce8d1691030bc403d80fd0b3a040468e838b01fe319444182c505aa220207fc2f102060edc45b83b3072e1fac07f87e89a3b)) (q (ReplayFast.packedGroup 6 0xae42ce807b0b3603f41be8121002a07c41bb80b100160edc2f583b1058a06e4278850306e90dde1bb8bcb10fd0dd660b88c903a6225a162c2b907620dd41628cfe86eb0dd443c42c5872e0ae444e800b076e17ac1d8885d00f60b121bec00b076e17ac1d8885d072e01ec4188839107608bc16242b9801603f42cd859d06fa0ae441a8c67116e048462d80170dae08dc29988ad070e0e5c1d683b310ba22bc459833d02aa2eea36bc2b90dae08fc44142b986fa03f42cd87ff0572321c1208bd107062fca15cc7ff01fa166c246837d0ffe002c07e859b05720e1c00b864310790ae61be87ff01fa22e45e8823f19360ae462a4c6b8b6e230a62acbc3187d2f462d385a50b3616745e84bf3801633c23ffc7ff18d601ec1be8c8717e6002c07e883b108234a462a4c6b8ffe31ac467c07b001603f42cd859d075e233c1d9883b117e0484299801503e22222635c37d0ffe01ec07e8c6b1a52232c2db88c698d70df403d80fd0b3616746358bc3024200540f88c62993734544464c6b801621044168cc318a9318e4098c3f0a66308a61fc827186f09ec43e481390d609ec4094c17867a02341cb80ff100a00845dd47ff86fa1ffc2528bf38b36167407e8bf2894b167403d859b01fa048400a81f11786305c1d984a51853054c413881d184b14cc40944a599a230945fb84a509f209ec4134c25811a0e5c07f8c238fe621da60bc59d0b3603f4090801707760e141dc4bf7912213e443547ff801621045fb8c8718aa0ecc3ff4bf7801621044168bf718aa301e1d988b897ef002c66148b9801620f642087ff8b6e20f21bec00b01fa169c2d2859b0b3a091463c885d06fa20d44578bdd024202c43ff800b106a316c1cb83b5115a0bbc45c437d86fa1cd62cd859d056e1cd23f3c23910d50df663c885d048a002c07e85a70b4a166c2ce87e7106a22bc5ee812101621ffc005883518b60e5c1da837d11592f465ee812101621ffe3ff807c8fcf091463c885d0fce153242ec089011a214a3f3c00b076e17ac1da83970fce08d463c824501fa166c2ce806f0bee1aac3048bd110762f0c090885d103d2fce0908bd5802a32025e8c00b01fa166c2ce82c510722f0c090881d10bb028c06c47f384f620723f3cc79048a002c07e85a70b4a166c2ce885d0fe6321c444882f07362f7409080b10fce34cc3ffc09702811f9e005882f0b36167407e812101621ffc01083b50fce0df61be88b9867a223e02483250ffb196c2ef46d7801603f42cd859d106a1b5c44147f3995e2174122800b076a0edc3f987e70bd608e43fe485d8102023469047fd872e091461447f3801603f42cd859d105a1b5c43547e7801603f42cd859d1072221c36bcc07024117ae0a9815710462f0c41e42c59a0203fe2eb8d0c801703f4005807f0116023407f82c5112e1ff42e7c25118a10b1607f800b01120b1207fc00b01fe022442640ff8fce03fa15cc5b70bd503fe005808b0112212400580810112348a056c08b01122122005c0ad01fe002c1cb8c4a83570b3439440ff80160e5c07e859b01fe0e9c24688b282070acc2e74101859a173a056ccb70015016e1d4889e8017002c081805b015a06ac08040ad80b60944683405b8572016c056859b0dae22bc45b85331a6e22b236bc7e705730ae4643888301ff002c07f86a78b4e168415982e10b9d016e05686d70206002c15c8c87179601bc2fa86bb0c52184412786a700b622bc1d885510a06074c45a405b849e02b407f82850216042400380a7024607840f981f703ea315c40387f310ca3424020807500b51a9e1278c8711120ec42a8850303a6223a252cc3710f90ae6252810305721a9c2af85670a22002c07f859b0b3a1cf42a08d188573040c15c84a50206217443e886b117232c42db887a917301ec612485d838e040a3f4c3550791129625286d7829e051442644a58dae12940058377020603fc03785f50d76184431481c710e60a140858109000e048c0f081f303ee07d43f48c2310b11b5e08184a519961b5a252c103015a30fa081c0ad0016225c08184a50ffb06ac436889f03861ff42998c1711291ff643f824910b9129608182a9015a002c44b853f076234ba081c00b020602b444b88b9075e32c2081c00b015a225c1d88d090016224c0a7889d00de17d435d86110016224c0a780ad112e03fc665887f1952040c0858341014e02ac5e840ad873602b2080c1c718d502b600580ff0ace157c08080ad0356129428887a8815b02b407e859b0ffa04045ea8c87015a166c5f988b7110614cc66a4bf382022f54643816500de17cc35c8669015a0cf407e8bf30fcf0a143f34bf38b3622441df85b7091e12244464bd58016040405680ff0abe159c28880fd0b36123445c87a919ad22e6449889f0b6e226a080c0ad189602b468480fd0b361ff419e810102061f9c353c2850573071c439410380160ddc03785f50d7618442f986b90bbe075c07f8ca919910406005810102062274116887282070404056806f0dae33cc1258cab02050406005889310fe33cc12586a6815b002c0808c87015a06ac15c814f1a8a22dc44183b317a90ae60058101190e02b40d58165067a01bc2fb86ab0cbe0ae43f382851aa91f9e07f8cf48573220c44885b70a82223468683b3110d02b603d80fd0b3a0edc5f9807b01fa167416483b500f6) (ReplayFast.packedGroup 6 0x1cd6166843b092a1d3a38cc5a10b4e0ac417085a50b3604f40d885a70b46088c2d2859b0b4216742578719050a202421d86df0e761ca437e805302ce1f9238cc7eb0716222215cc00b0f8e0a142cd81b105890ac62ce82b900ee0ac441c8ce519e231940f887e30022002c3df838d071620dc5af883a8de310ec2db87188c9703bc2f5c4b3090514c621484b2858b16842d284af0016166c2ce8b610fae1f4c3e084950e750ac615c8079195e338415888ad10e622dc32582ef09f20b1440c80ab0a66220c69d8ca710c200a400685cb0d76197460542c590e601e465788b709f2157c2b385110b4e16942cd80d719be213421d8533110634ec6328127027a1bc2158c2b9056221dc3f98079195e17ac46242b1858a0ae403c8caf0abe159c288807100ee167439a8c3f0a62075c65381ed03e207cc0ba873d1022211469f885905de02ac09380290106003415880548e7b002c13d87bd101e20f40e288248a6314c4299886a8e6b0ae403c8caf0b4e16840b087ef01c60b7c2528102858b0ae403c8caf058a180e43b88c50fe617ae0b08c6a858b0ae403c8caf058a17ac0288c65187e14c42998d3e8bd717ac69c8878858b0ae403c8caf0b4e16840b087ef0e7a180c07182df020610ec4638c650fc10ae615c882d106a204c40542b98572075c39a8d3b194e218401482c518c222b45e2859d047e07c40ba82ef10262064055814d001a172c35d85f500de020c4264735857208fc4098735104e308c63281d70bd634fc1c588788bd709ec2f54735858a222c40982f10e69209e04f8d349027167415c823f1a9a07c23f7c00b0fb616dc3eb42c5857231e40eb82c5115a1fbc45742c598f20ae411f859d03e231941628d4d1846157c657807518ca31e42ce823f03e200440eb85670bd61524027850d06ba09ec43a8d3f072221e2404c8c70fc30e2c3fa42b1856217b22f5c81f07161f82162c00b0fa2002c3e9838b0f710ae615c82c519e2053c1dcc8ad1082220a162c2c5106a300c2f542c59806351215cc2c50772202415c8c23058a0ee415c88128dbb0acc36e48138a6214cc43e453184f61ffa21ec00b0f8a09ec3de42c585720b1221bc43d086e14c21dcc2b9077220d4416880b84f6202a1dcc2b9058a31e46578397077222b443988af05de06cc19686d71a790ee6601828519ea1514178827b10ed0bc621d854504f621ea162c81311050ae615c82f119e20ee4162471991a216942d08718858b209c1628809908222b2162c59b101223142db82c49013166c246873d8a66157c2b38511013616942d088d108761cf441e8719895e217446543b985720bc441383b901c6228a1dcc2f10572209c1dc83af06ea210469582850a660e5c03a887d10ae05ec048806f0bea1aec308862903c207cc38c8105014e0374404485d8b36167414285b70e76125442b43b980ea159c2af8511077220f442e88ad11173414461485d90ba220629988d090bb157c2b3851108761cf4420c533116d1cf62cd859d050a16dc39e887d09ee234a41ec3630a562ec4027482780161f443f3c5330fb50bc663c83750fce20ec414809105e232ba3f3ccaf18f20ae41ba83b705e21b5c41387e710aa024445e4827917e024442847e7850a10ec67a46d7915e0244426443180161f0404887d2857310c441782b90b361234301c60311210ae6423888711220e941ba82b900de024444483af0c0730ec44642b991220e9400587c70bee1aac32f82b9111a0ebc1778bf711120c9c19c80e511150ae62fa86bb0c220ae4441443198f22224122800b0f8e026c1ba884701220bc403e437586ea08d4119887286eb1f9c44142f1876e0e5c03782f106ea10c2252c43b114d10c603a824504d10dd62d083b70016169c16f8c8900160dd407187cc86eb002c14280e316c233d2178c5f50d7618444418887105e223415cc43b05e103f635086028017002c15c80fd17f50ae615c80fd0b3616741ba8121002e0e1c03d84308573002c07e859d17820ae400584310492094421c82c3110214cc67e44318b3a03f4164800a86eb0dd415ccbe9001502b612182c88017002c07e859b0b3a02b441a8121002e0ae41c288ac8573002c05688350b36167407e8121002a0ae44398c87110614cc5a688b685730ae469280ad8572002c07e859b015a10c464383770dae12942cd80fd0b3a209c09080170709209e00588311082022c1d4806f0be61ae42ef8c07114a0bcc66246d7876a3422252cbeb0bd510c615c80ad0862166c07e859d06ea2f0c0908017070e12941d6881f04f621e2218c00b01fa0ed445280170c8631b2162c48d118502b616282b90862321c5f98bc3015a30a466886d690030b340b446d797e6166c2ce80fd0242028c5e18ce10dae01bc2fb86ab0c1203643ffcc25104d1b5e5eb881c8873225443f8533113d10c616282b900160dd421885eb100212944674431858a2f1415c8375178602b42cd859d01fa04840518ce100de17dc35586090ffe0ae41ba8bc311990df621c843116b10b161628d09058a0df440082b9015a153412586d719fd200600580fd0b3612342f546d785de0e8444e859b0b3a03f409080a3178601bc2fa85f70d761aac2e5860911021b5c3ffc0d910211b5e2cd859d01fa048405880a302f6003401081c710010df61628d0905720dd60058c6c858b)))) (q (q (q (ReplayFast.packedGroup 6 0x20a40a480911a0507b60be8b4c836309040d5c5030a9105be0b788ad00b6321c44181b11082093c62b83a1109a0514449808f190e0ddc03785f90d421a1c4578d09076e22cc21d81ec82df16842d381b105c2016c643859d02de22544288887059a17520b7c05b036216842d382e1035609740b782f1050a0ae421881ab050a0ae404e8c870b4e15642b385a316be013c1b184e7086e087c02f443782fa06a2218c5a7190e168c111809d0ab2159c5af804f06c6139c21885330b4e168c111859d113e215c6158c76886305f40d342f1990e0ddc4488c8710fe211c16685b7111a023c1d2814f0b3601bc2f986b90c361f8424142c587320e94465416f80b606c42d085a705c206ac643825d058a0a1415c816f05e2166c1dcc07100ea1232178cc870b42169c170816f0b4a166c02785eb0b3610a424142c58b3621fc4488847059a10dc3a8416f8e7a1bc4142889b10aa0b340b7425d80b6093c62b825c8573166c2ce8035006630643fc83790dbd097602d824f036216842d382e10356053c64383771a1201d41db82b90e7a00cc3f985f50bee1aec35586110cbe216c2a484f103de0cbc02741ef87420c9a0d5cc870356344c38c41b183de016c00582c50fa209740d882c500161f44178805a858b07bc0d8805b058a0bc412ec09b0482321c2d385a304ce31cc12e822486f72f2442b42f1813609042d385a50b361684134864b05bd0b1600587db0016321c17841ef8362016c1208c5283bf002c3e384310fa61f6411a839905de0cec60841b180b6321c6a281b1115a220c459843b108222cc1d1884d190e31e445786d703be125403785f90d421a1c23f41b180b6321c0d888c3110e0a1468288c310a216942d0859d18f212bc45f84950e6d06c602d81b10fde026c1208c870b4e168c63981ef04ba0ac6112826684bb026c12085670abe00cc02783630a0e06f20f7c1ef19a623420f7c6f11a2906c602d8241190e31e40d8809b04d2169c639809b0482321c2d285a304ce08940198c7b027601720d8c00b0f8e0a14162405b80b60ac441a88310b4e16841708829059a06c441a405b80b60ac4456825d03de224c43988b70b3a1a9c1bd81f102fe31c21bdc07700f630220f7c8ad00161f34459843b06f60ee40f788b70ace157c28487a883df02742d385a30b3a0d8c602804f002200cc11381ee8d4f14cc441437b916621342d2859b0b4222bc257884a84bb21cc1bd825c8c07092c2a84543806e013a1bdc3b719c6302212ec8b308760974665888300161f3404e88930b4e166c2d1859d0e7e077438b821f0392301445a425d909a0514449808f045a22cc1d1806f0bf21a84343843b115e07b624a847e83631674080c2b70e5d016e0d8805b0c06016c03b85a10b4e0ac417081b10b3a04040b0854303da1a9c0f98103113a053c37082cd011e0dec12e46e197da21b2353c84504f620322a1c7ff186e14cc13d886a820316842d382b105c20404370416f8b361674394843b1101016e15881b1113a053c2cd805b10ee22544628851059a1a9c68288c30fca2254428808f0b361fc439a812700f612242a1848f02dd18a630d81688bab0a14397405b8b42169c15882e10362166c393805b02021d3c2ea8845091a167403d81ed0416070442145d5913a0b34314887d0ace157c28885d48c530b340a7859b0c521f96246859d00f60ebc0f681f304162fe40e088648c53166c314848c8fc3123c0b846298b3a01ec0f6820b038221a2080c5a10b4e0ac417081b10fc20404314887a8fc316842d382e10c522152080c5a10b4e0b84080814f011e22741d287c380de17dc355865f074a0bbc27c832c8203234421d810080b716842d382e1113a053c005859b0f9221b402d889f0c52226c3a78033012a123400587c9075e225c3f182ef09f217dc355865f009e0cbc193474f8b36317439ac5a70b4616745f781ec8e4f16842d382b105c206c42b3855f0872144439382850b3a14cc42b82cd0e5d1c9e4488847059a175238cc00b0fb60bc629987c6836306c42ce824b03e205fc15882f110ee22540e0886285e30ac40d8824b1886168c2d3824b0b3a07b40f8817f044e002c17883b700fa025439387c885e316842d382e10b4a166c38c8727012a01f41d884af05e221e4422873510f50bc62d085a705c21d3c17881028e9f0704071885e8e4f002c3e187c48e33002c2d2859b0b4216743e488491136025421d807d076212bc44b84950e9e0abc39d41b199ca0ac40d886a7910e0a1444a85a70b420b8442882cd0b3a1c9a0d8c1b10762166c24686a68dfb17e403746a78b42169c15882e103561a9c21d82f101c6229a370c89b0c5310ec08142b98b4e16942d1859d044604f415c82850c521b8421d8855189a1fd2370c59b0b3a1ca437e82cd03ee1f92314c59b0b3a21243f6889b024e10ec36f42b98b3621fc3f58847111a049c166843b0dc106ae005859b0b3a1f1c3e487c116c20a140d541b1857221ac14282b110da169c2cd85a10b3a0b8442282cd0e5210ec0d8887a8a8b0e6461a42b985620ae444e85a70b3616841708719036202540a7873d050a05ec3f985f50d76184431481e103e630743f081230212041405585448fe71f8c44b8853118e023c65e47e3873201bc049809110911f8604a8c1a8e7b16842d284af0b3621fc423888d1112) (ReplayFast.packedGroup 6 0x2745b846f1803206a2370c2730dbf18cc32682ce8daf12640b546cd81b22e042e84219843608642da46c9865e0f22363c01906351b1632a8be28d8709442a746c187d2031235fc163090903f607e85d0844300cc02e421d844216c410e46bb807a017a35cc03d0d67026402e46ab815605142f485ef02061884082816905060b2c15f46a98132017a17bc2f705ea15ca353c251058d1a96091805c8d47163c29640ff874203fa350c39d198d1a7e2898b8a8d3716745c74695828e0362347c39b1a151a360058b608d131acc35446418d661902316c6c10c59173635585cc8cf31aac33c46018d56180232ac6b919b5171e35c85c68ca71954329463b8caa18ea343c68f0d191a0e34786828ceb1a3c33a46678d1e199a33ec6a30d3d19ee351869a8ccb1a8c33246718d461a522aac6cd0aa91926324867c8cdf192433743d58d420f5232fc6a10cf5188635086208b971aec2e5459f8d92167a325c6c70b3d18b635f859e8c231b142cf45d38d86167a2aac6a50aa90f5633883d4801b174c00645d18ba200322e6c5cd0019172e2e5800c8b8f171c006460f88f22e9215cc1450571182e2bd8ba88b3315d42cc46098aea2dca2fcc57516e913a62bb84e8852b167414a45918aea1642200c579080111562cd845488af166c22b44598b361162229c59b08a5139e2bb84e689df15dc27744eb8aee13aa276c57709d9101e2bc8406880715e420143ff8af20ffa202c5790809164e2ba85928b2f15d42cb45958aea165214dc59d05350a5e2ce829685271674149416586e605922fbc03716d117d604e8c048be7002c3ed45eb80161f5a2f1c00b0fa9175600587d28a8b002c3e8453580161f3a252c00b0f9110f600587c686fb002c3e2437b80161f021bbc00b0f790dd600587b885c7002c3df42dd80161f3216dc00b0fb10ae60538125020904e6351862c826f04e42d9813682df0b8c2d682da82cb016c344805b0486167416480790a9a178c16187a900b6090c2ce82c902c61fdc252883282071ae4307405b80b6228c0b2805b0b42169c16e8103114101be04281fb0052015202dc16500b603ec005837b190e0ddc0378c670f9a22b44268893028e03a40478803014a0e845eb406f8b42169c0b282e100b6002c2d2806f0fa2225442880e9011e0b3407788c102de057446184ad09261d2a0b7cbc3103a2014052885118822f4c5ee406f82ca0dec64383770b42169c170805b00de0ae407480ef02de054c1be807700e20574027832f074210f43fd80a506e910f62d085a5095a054c21e808f059a166c2ce8439023e048c5f0443d8b3a226444d84930e960abc39b4439802a06da1bec05b02ca16842d382e1190e0ddc037816f02a60ae42d2859b0b3a2f74090814101460254027832f08720df41bac0d90c161a842fc866106ea2d7c42782eb064910e61cb807d049e33821bec05b17ba048c0b28c8706ee05bc0a9837d011e10c61668be086fb016c2cd859d024200540b28c87169a10e20b7c165190e0ddc02d83a102dd01be5e1800b0f9230b43de87c102a60b341be87bb014a01bc0ae87d707462f5a037c00b0b362f7409181690c421a842fc806f072e0e8c24687d686fb002c3e387c90b4e166c2d18c5901621ee4111864303ee1c040ae853506fa1f5a1bdc16500b603ec005837b18ce1f344568873109a224c0a382b901d2023c1168803014a03bc2188bdd02ba22cc1d38bd6886315642d28569080222c4426880310e608b400587cd028e169c2b3855f0246050404a804f086222bc5af8363115622d428683e909ee1dea218c08f0a8a12645f285f286f7016c5e18c2302ca16842d382e102050dd63f1806f112e023c429416f9786203440a8149011e0b3403785f30d72186c0b881691042124c091882302ba2f720b2c16f00b605944568c87110632042998015116e190c03c8d0882cb05bc1208c8700b6169c2d085a302ca0b7c64b8c73058b08940efc09704d105960b7824100b6159c2af8c81037a004400a864300e2077c027816518f20d8c283416580b605bc64080150c8605740ef807101de050c03c859d0b36047c2d285a1095e059442888c11186124c15b873682cb048c1208c8710ce059413482cb06f60b141ba8be083bf05bc643805b00161f443e381df0fcd0dee442884686eb0dec0488cdc8563005c18f41df80161f040a48241190e166c2ce8c790362077c2788551037201e400a812084bb002c3e5416f80b605bc456800b0f9a169c2d2859b0b3a0974632823f03e2005408f814101d2228212ec84d01f6319c0a38375110614cc45b8c79115e1b5c1cc806f0bee1aac30488a1028e002c3e680e91981040e1bc810282df016c0b7809b0b4e16942cd859d04ba319411f81f1002a047c0a08c7b04d1097602d825d05610ae601a85a70b4a166c2ce8bde85632f0c631425d848a016c0b785a70b4a166c2ce825d18ca07c400a811f028231ec074810306f2228a12ec05b04ba2f0c611816f0562026c019804f18f209145e18549194a0d7415c827b10f20e2443a42f183362d5a15cc81f0712206a158c16f013609142d385a30561097602d8c6f00f232ba0b7cbc30879016e02d8c8702de33c412e824f176620c4127882b0a92073c281883e84bb05bc41c805b190e33c417783a1049e20d4417823518f206c441d883f0676)) (q (ReplayFast.packedGroup 6 0x17c604285f097cf02240b54875875e21d207fc08d01fd22de0a888b690d70ea443547f7804e1fda220c45d08812f9611a8c9e8d4302443504be3803e328a448c47511212f2e2388bca891305742444be182ba262244bc27f112d2f7e15985bc8d4f058c3534877813221da3e5c0990f9504762cd859d023e005c08e8079070e056c02d40bd82ba02f2458c03311611fbe0ae87ee97a72f4c02f8011002607ac03d838097bb044c5ecc4550ae22e225e9c07300ea07ac00c838097a30edc125807c9797044c5bc4bc98ac6164225ac515033212d25e2c24103792f0600a800f03512eee0be81ba976300dc6244ba985d20ca25d2c72f01f1018604c80608c070ed43014a178082035243dc30510ad127624e887b142d2d3623a84008d3f2d3434f4b97813609a25c7cb8904021a6a226cb4d12b20ce44af40bd817a11325c5c34f09320efa5c2c03306c622c2110c09504412de61eb84548db3131c00d420d85920b1c14e8b888413138c02281a70412083434383c488a302f4228812089130ecc22784888a93065c0cd86d88a8f151c03d854896cb08bc0498b6496e704ac5b94989889e046a343c4a70d0d1ca60a3808f17ad1a1e25485b48ca304ac0418728893b04ac092898885a70b4c24e86870ca12dd60aa80d896cf2d9c2434b7383f601525b8c3e306312da60bd85ca96cf209418c4b618c02184a16cc56d08090b5e16c82d696bf07741434b578c7609e25aac33706860d045944b4d86820cf41a18b388d971b2c2c04b4786662542561c14702e121f643e827482cb05942a243ed88be0fb2560c1c314f923be25180f291cb12fc27448cf919e2482296c52f0a5a12fc276450f89c61fe2285c50f0ac2142a471c33715e523660a68bd891af235c47288d5024e238a46bc8d711b204a447748d78256049446b48cd8542233252cc53b0b691fce17487f2926307040e189309323223413948d391a62b042798ac291a713dc27c8b4691a30acc2de82cf0da7194c36948cf838224ca466c473022604ea465c1c7038629ca464c4bf0a19231e2f28661067a3472462c56d0ae2063a461c29f052923062398140917f0ba41998324917b11e41ff455180ea01cc2a848b985e60e1a30bc231010a3052226c44d0241001e5d581b680070a140fb8003020a000400385f08007185c30a862b0bde327c0018054916f10ec08545f1845617c245ac2f30086006a459c0bb01b522c604a804e915f0c5402084ec915b167414e85b49157170c5c244d1896e1342257c477095d1ef62d885af027a1ef409d4893897e224a416c4e909ce011441648a780a618443328394887f117423e843e91470c2c189801a8563003c15842d185660b42450c41f1049227e48c8337153922765468a9f0a662aa244dc57b113317042c948978b8210942ca489588561652449c52309cd13660cc84d89123106c1ff488d8ce218da445c2b716a9222631a8272910f1abc319827289a712dc269488586f210fa1f6c3d307d9220e23285d289fb13f42b9487d8c7621f2440c5db0d6d21fe2fb82e4905304ac092898687d720a41f5487d8d6e160243dc129132121e61208878831b00fc02f418b831606342b9487982fa06e243bc6a9054e017243ac48b10e701c41e5486d813e0f2a435c4f9065521a61d1865490cf074c55341578472055c60a486590ca2cc424a8a5690cb124424c8a5890c7025c102805e90c3056c147811890bf08fc133485d82fe07a242dc9a9004e275a365c6cb0d592166348858090af12dc26b485587160e244ba46498c92179a2f8c1f700aa17c40f04853829a02ac082485199420152360c02f0d81213e124807c8bff0d2c1f485ff0091213605280ab12c917fe2ff80c49097011427181a89093011400d484780ea01cc2a64845875213cc193484382b202dc06d455b851e156a135c217012e017a132c26b00e6099241fc83f05c921062158598907f1cfc25944b5896a134a41ec42b107711dc256483988ea0ffa41bc0b1023120d61ff88338ada139a418c249058d20be1eb83fe864310744124317862e004c190482d85e60c62415c5910ac213a2414c6750c95209623883d70801208e1eb840490430c3c203481f8ada13a4273804505ea0c6240ec4730226115240dc30f172d110623e844090331abc2c148158986130400d481387ae114a408c0cf0801203e076813a901b31f42bf480b82fe07aa404cc7d0b05201625b8538900709241478c5e8fff0e9432a472982d21ca402a47fb807e01723fcc04103511fde09580548feb11dc0a047f3804a0cdc19387fd00911fc6122854b8762152a3f7c44d16a112c621484ab896216ac25547ed8486099a3f5c0550e5205aa3f3c09b0fcb00e45b347e384ce1f8603d83c88fb701c413346a386be1a8a3ecc09f04cd121621784848faf0ebc24547d588f216d23e9c23517cd1f4612182d50f911f3e17b83188f9b01ec1e547cb842e017a35dc0970d751f2604f82688f8f049c0b447c5873a19523e0c15f00f90b5e16b85b48f7f19bc1df46bb84221aea3dec03b00bd1eee6008be28f73057c12182d5057d1ea612282628ef708dc60a474f885e042a3a5c24304d10af615e807c8e7f090c0b188268e4f058c393473d85d20c92397c0af01b5173e0af85ce8e53309c30e46c3876e1b0a393c25116f11c6638680c48e03) (ReplayFast.packedGroup 6 0x71c551482d88e620b243dcaef160216dc582482d87be04444168831903e1162416c47308aa044400d47bd8ac614323c6c78d121a232c53341d5832e07523d8c03f0d511e363d8878c821b120c086848a8f6307340e08918821b043409d47ab927a2b540e38aa68f3303ac09b479195de2b4c1668a448f1b2a4446589288e4b09c417b46d1856e1c92320c6410da11e0e23b8c10816702cc05a85728f0310b42c8476b8ed62a440e589288eff0bcc674477187be11523b5c1c903a624623b4c163058d0af615d82bc8ea3044c22c47158ac60ffa384c07300e20b1a36cc02b0be114de25b85368d270ed403e469188f62f7a345c243058d183e2308784884f15ec2df8427033b14942c84105833a1d4423281050d1611e43498691033a1e44307867e8d170674082868b020a067434888090d071e643bc467f8d062022307c60f07a203ec33f4691820a0674348468388121a0c200467f88c219fa341c0c116f906760ce879c8bf3131436c419d833a0bc625b82f0887f1034384419d887e17e4341819d0e2917e62fc843f0f561a4e1eb86928e470b1c128824d0a1517e621f81050f6a10fc3d8843f0e461da4231819d0bf11da621f878e8ea304143d64691887e1ed2341c45d1111134e2bf869109a510fe3ce8105087e1dc43b4875118de0a8434185c10ed51dc621f876908ca1d442e984b70ee21df41e98b588ee32e6c3de475188f21d423b5c5dd055231d23b4c43f020a15d42e084730a7a22b23a8c8970ac61c8221fc43f020a1d445ce87908ea32e7421f8751194a1c5c0ce875d97be2e8c1394721819e109420044578a821c8221fc11305421a4c2b88b8908ae10fc25d445788e6044c61d84568d2711cc08982a1192e2072345c4630f111a0e231845d0f0513ee4c884d2872706cc27d437986f20e4a2fcc69310f512f61278006893701e41e3429787660e0a12dc70d0cb904165e582a10efe041412d876b02260a5c2058682852f159414b440b885a09fc2fc429784fe226212dc77f04b62f2c2938521052e12f423d84650c5a1b3c205826f105a0ef46268770881731343c6429797961e0429382a10d16102c14b87688817102c24d468b852e1e1224dc3bd0b3e18ec316868b09361d7418083eb0f7b31e438b4747877a1d1a137c40b0ec904fe01f813e820b2f2c15081050ed611cc08984bd0f7a09ba3b5c25b17961e045ce87170d37065c44446838ed62e3434d801100320c6427545bb9146139a082c2a1020a11cc08984bd087e12ec2b88ca308b104163bf85211796048c14187810c5a1b3c2dd859f0c762df463c871707a604122ddc7750b761d2225dcb8910620a5212dcbcb0d06167c31d8c790e39095612d82550df909be3b5826f09752d6e12c88d08f7b0a8421f87bd00ea122a3bfc77f0f4920b6316868b022611cc150849b08f604f45ec8bd308ad207e1d983808eff2f2c3bf8b4b18f91dfe5e58ca908d21a265a588088d0711a43c344bd822611cc63b8456897720b440f8458888303ec09d426f8efe1104136826f1145110e2d484ee820b174c5cd8273005a192c3418b59097a2d6c344844302a212ec053810499532f2c3c3478188d21e02082c1050c2a1742653c46910112d0e1e9844294bf004400c83188f03119423087808eff1dac34d84e88ed715bc2618b8c8ecf22c4078469f8ed61d9c34f877e8f3f2ce452f849516851dde64d829283cf063c0f3807c8ed71ddc3b5879e994b11f43ca4ca38766122a650cc9b05292c5e6508b1709322932650c4930922292264fca4b162a125458d4c9b84da09bc00d4c4382820254079460f8542183a35ec0c5178e05aa33fc6bd0cfe110a5e5c4790542310c1eb8bcb0226325e22c83b3087e122a644c2f30701321e212827f16dd31c623c8c7098fb11944044c438f2a1e745cec2a1052f0de414b467d8a42165a308c479019e108c203453987a231f2220c4e7188613ba21fc07702c62e7214bc45d0d7a19fc308867d08fa110421f80fb0aa614e42ee81d7052d31f660c840498e310946384c7b885a182263cc19704e531de2398c3b17b9221e443858098e3033c2034c6f88fa1e42636c19d111131ae23e879e971b2e245c68294852f0aa414b4c678d2215fa632c2f318c7010c18d4c618846100262ec16705a1316e1598b5c8bb317642c046e185661b8242cc85909a131562d9847702362e22629c131044931362a085b887d70f4c1f548198c0a2062624c0111901310e2b7869a9883221c2c14c3f833a09ca5eec47305422f725abcb570b3d1e66206879898772f4c150811302791b9e234846d08ca1b9a61bc03d00b91a665ab8698986b094c10f464f8c9e15fa615c19104e530a61d68380984b15ec2884c2380f20b1a296c52d09dd307611f81f0983702740274c19818209d260bc2a904f930462ba85bf0b6916ee15985ba8ed7103c3b54c0b82b202dc08d4c098a4212fc60448fd8b1e23f2604c57b0a0d301e2a08770980b10b41b34c038a821eba3bac5410f191d7623e87748d3f10443ae444d8d3e11325fdc2a90d952fe623e86ca85e3146c1784bf7802606a22abc5570b692fce5d280f697df09841134739855e1ce25f6c1a109d92fa605880d48ecf102c2068766800708bc00148a788da229a3f5c0830fd51f4e0a787d2971702345c54b73811e2dca463c08d118d))) (q (q (ReplayFast.packedGroup 6 0x36364b481cf12dd362e04983be9b1305244b34d8789e206ea624cc49009d36165d9896885f30ecc17c4d83839207040e3897f12d223546c185f512f1360e27c83a90126071c46a897101de25ec4b38bdf067235066a0866a9b0325ec6bfc0ef12e135f604789668897052c4b343e188960f826bdc093073635ec1938c0f0cd60efc24784891af135ee173881e9af325940a68d7512c52d961cd833b0392073c4b58969176a259c4b981491af6211417382ef16ca25dc24a8d789af7073c4b48967039225ac5da89730292024c118839b0bad35e640f897c9aef038c07388d5068225ea6bac967028a210c4b24d7381c625c26b8c4f905d20ea4196450184221ec227ec50109f935be2008811106d253e6b7894f067a2c926b7c331066e2552514c499092228a2395c2b3056e1caa396c2b30e591bee15982b70df51eae14f87aa9adb35b44f0838d12f135b61c8838912ed35ae174884497bf0e6c24c8339077d2e7e60f8be4902f205c3474a818076035248bc04301a91efe046834f0f7d0b4e23382d2921b2f5c2eb890b80120c92483c90715022a9c0e1893c920f241c0e581c51219241e53381d112311eae14c815b05251dae3b587aa919f233c48b88db120e233c48b88db1215245e46781cf03a2071448b49078392241a5abc09b14cb00e40274445888a34224e1c01100320c7246fc19116ad11ae061846a850f160c5cf8286893b12744e14833861e20cc44842d185a22f7a46ec5650ade141a46dc1cb03a6074453241f591ba35ac46d81f511bd35ae0fb81f9121535a62458d6788de11626b2c12702d5249660783269213198c69748dd91ba24240fd892498cf11b431644d198ce134208bc29f022e07943bb41178036045c6504bed8a760c545f64d63844a358604b805c85230a442b94d5f9a6614226aec1e305251efe02487bf0bcd1bc602286f10639356e5fd82e08e37066c0cb871a9ab3012461c81729aaf196c33b47fd8ffa3342680c0991a0135560a98cbe9aa702344634d4b8a361e82312c099012a0dba0eac62503a930d60588be097430aac14382cf03ae30d2235c46b16f91f562bc82a70fa90be617c844b070d2a660f282988d8f00443634a79849a001a4d1c53b09d1220615b8517174222042c0491582ba268a467ca6d119e2452536ca6d038e070c53c4a6d94da073454c4d498116023c0498900947702340448a3a9a8f022c11586fc9a8b16bc2d8813c9a7f006400882a10eed34f60be87f88d7b02940a386bc823711bc23b811a9a7716bc2d9822288bf00cc22f4d39807a1aa269ac8a505e6016a698c04307fd312e1db8c4a8e5b0adc3964d2f829202442fe4b35849607c2322c28705561912369c6d315022b540e08aa68da71b4c0e781c515211b4e53981c914cd0b4636982d0956b11ac3164ab38b7e10742c847398e721d324e3c9c7156613e459a49c789ee13cc55a49c392f6270c09389c69a5705841c0801701b51b9619983e90dc934a669485170a361eca694c7b50a2a1eda693c51d0f69349601180489a4712cc04f8d21895a34761d783c89a3302ac06c4d1783061fe268ac0ab020d344e152813c9a170ecc22788b89a130ecc45c4ca9828e32a2683c1850a0606e2682c42f0235340e07b8161174934061d683c889ff13fc2b947c18f8203da0f7c2ef03dd33fe00f804899fb01c403c83c899f3170c23a841f095a03cc2008cf782c222ca67ac3ad191133ce2e18cf188ea33c2675c00f19d533c620f84b299d7005c18d47258032005c3924ce9806e06a40d1853b09cd327e2df84b28daf024436b4b17962e327a671c4bf0a4213a2670c185048e06da645c09b1915337e1228d0f16c5337612781bc857b0a7422a845907660bcc15e8ca08d0b03045a642fb8ada115422c82fb103d11fe23f810717ea1a12086c5ad0b56033c0864cdb87460e741d58b2e99af2eac0dd4c3b8042029c0928089020e30ec0244cd5874e22fa669c39b117d33461d082ef0649332e0538145020d3326249814b17cd331e05b8be08bff00842ff4cc586c20274661c4a316d9330604c83ad00ba004c1c34b7988e22de265ec30f0a76224a407c47302260a844074cb789f22bc2658c2a10529204623c8810995f030c13a4c6188f2033c6304c199832100a655c4f10fe532a604481691872012216cc53b05b213b2652c30f105d2dce0138b728ea311cc3a8472188f21c82643c5c1190d20f62df883c8fef020c3fb477188e61dc25e7c53b179d20be238882e932316744c8420986aa082264bc147197d231e1a480250091223e463833d17021a540048001111d325623085d298ef22c410e4c7580860c62637c41f169931ae20f84ac97df015c5f7495f96aa253c19a895e989b158c2b280be88bf025402f4003810a000a1f5c45f07d530ee5fa85e097b30a943fa4bd387ae0f6c0904bcf8986067c2744bcb8ace139a5d1c079173b0e0c02d410f8036043c6504ac5819e107c2568137017a1002538c04f01e5269606788a08e771194230873a9347058c14a4997932e2b144d281f914ed265e4cb81f503f6268a4cbc99703ee29c25c6c2af05111dc6088877096b316d464a813c893701c424d4aef82b60482522c2f300350e161c284c105e613b24c8c019002a166c0908bcf00f22296452805a9197107c203479798d61e5a44bc93b15a6) (ReplayFast.packedGroup 6 0x50c0e481cb12de366c46a4cbb885e1232655c54f05152e7e14583f1016e25940a7806d0dfa0e6c14580b712ca053c036843912d60fc437e8143072e01f41d3897d12f2209c04e896f1187071c46a43f1828601fc0c3807d076225e2145c14313020a2c03f818700fa25e41d783f08b9b07ac4b6428b93020ea44b8843912d613e405b896500da053c60a8c31181e038c6bb8d1111a907c600b8397070107ae0f888c303d508ce14181f080db08a400a81b700d905de19e8c1f11a901b6114896b047626042a6896b047225cc1148143059208ec4c083b512ee0bbc1db897d175225e4119896d045a25bc11c897300da028c00b800f0506326c147828b12ca22dc3098c0f071225d45c7896902ee173401188d50fce307c5cf4ba9847626040a183b11aa12da60a58cba917f061c67747d98bbe1954361cd8912e505ee2ef865b0bc20cbc3e8835512e625d411c82e90d8625b40bd8b6901461f641228981075213e419347d98d8625b43e889730bca18842ef862702861f243ec82cb03e6259c0f08be502920a0c4b28d9902d11b0e11f8db486cb0cbc36184f312fe0d944bd88bf0d411b0e174839b065e0c9c607866b0d4106264ba82e907360cbc0c38143076606244c089670d86026c6cd8d331a86090c4b5896d12e613e40a489251b291b0e0c4898112ea235436184f117511b0e1cd81870fe506264ba896702860ecc1228d9b11aa0e6c0c38cab0736061c30186c312da25cc0a48235031132ce04d8cb298930d8c6cf809f06c63122628c24518a136fe0e081c912d217d44bf4dbd85d20ea419984f1064e198c2f380251b77259c40bc0890091112e22583a9046e36ec40b8ba989f22ea240bc2370752061c2fe86630caa177c19e88169b77061c2fe86630caa177c19e84f1102d304e1988c1297532f144b5484d9b022ea4426896f12fe02742a181cf12d121361d7809d028625fc699884d12d52ea604e83af02862ea44b78d331b3f25ac6b98d9f12c52ea65d785f5013a0ebc0a1897505d20ccc03e89711a0e259c047896901c6258c0a388c70752260412781c112d5231e2eb832490d7050c11482311b3625ba426c1c5039225a42fb896e865719bc3504189982a30c446341878122259a0a1c18712d606244b1815f12e608e40a1884d12f2259c048886b11aa0cf41cd8c15181e01e403b832a90d706244b1886b01ca2ea26d4c3310e792ea642689790312258c4b3816112fa12544bd84ab06721d82435c84d12f20e6c0c489630286061c4b589670122057c4b98239182a303c03c8077065e0cae195886b09e2153c4c04189909a25e44b3839b0122223c46a8d8112ce21344bc80911b520622426cba90c1a21344b18189830e25ac0c48d9c909b21346dccd7311a92ea63318cfd1b7225fc42688d5030e25ac197835712ea13dc5d44db9909a23541b18cfc909b21344b9815b12ca259c044816312fa057c4b1818712d601dc1d381c711b225bc119896d038636d44b4484d909a25fc0c3896b028601e40388077047236e44b1816112fa259c0448dbd12de37046dd861b1b7d36ee0a18dba9b830b2c3e44dbd9b72258c4b3808902c225f4426897f028601e403882cd1b7a36fe0b8848f09260f341af897a9b7b36e44b18967011205844be818712d608e40a1861b1b770e9c32a4db9830e36de13d896a9b6b08043ec4db18112259a667c18b03e121360c381cb12d51d3e1c382830e9d06260a1815f02b6258c42680d8830f06244b18d73030d06266728077036e00440388187009e0cbc0de84f1028626046d883a912e60cac3308b8101b2062442643f18b6e25f20c3c8d500e201dc0db817d12d207344b7826911aa25c40e6896f05aa061c4b341898b6e36d20c3cccf12fe23540448973028601dc3ef87dd176606dc67081bd12d2004400c8189030e25b427885050a0615cc4c083a91b2a1fcc61889751a4a0cbc1a0897b07e20c62667cccf11a936d60ae897c9b6708041334ccf999e07440be89689b630044027832f030a25b44c08237002a13c41d4832b1b6236bc4b14db192ce093406b81470bae023c048896f12f20d843e482d501e936861158da112dd36be0af80da9b5b33844b64dab876625f26d4cbdf0cde183245fc39b0cd6303c45f4da785de0c9a6d2c24112de093c4c082290caa186c03d80770b6e25f4245848f12ce0b340b84da38482090c6ce896a9b43027c4bc839b12ce026c46a809f12f201fc4474d699ad212326cfc09d0a8625a40e0897112de1f446cec27b12e5366e04d807c9b33048c08c4d97829208bc32a4d95846a30526a8c22d046625bc6a8896c9b1f0ec4251848a90930bdc424485582a6175a1ccc855073225ba42ac7e710a935fe33486a087330e640a38d7312c50e666838399012219543348d7f01222f7c4bd4d07845208ac116823112da25ac6838980983f0ce46c04b9f864e13dc4bf41b1830a05f410e896d036a00640d88979013e30a403e8977076214cc4c041b1830a00544b381f312da0a0c0ba83bb073602440d88981046e307a0d8c18502fa08744b481b112fe2e7c0e888d4973f06140be821d12f20e6c0f989670122363c15182250b5e05045cf8d9385aa25c260fc1e1183e32b40a38d9181b6258a5cfc18512da061c0ba801512e60a4c6c48235023232b45cf89649b1f06140be8c8b0439)) (q (ReplayFast.packedGroup 6 0x25ac0ab8981048a01f20abc39b02ee235419e8187035608ec0e1896912e20b544b3897302920e644b687d91b2a303c68840ff80f605ec1348d1b072e06ac0c4817711aa0b5c4b5896701120d144bc80ff13020edc196897d181e055c6c9897281ff05dc46a823b038625a44b8820105aa25b4361844b01fe08ca1a2c17711aa259c044839700f6050c06b8827075a2ea44c0897d12ee052c3e1432d82ee235406b83b509fe25e216bcd1b0b6616bc0d8cce118e608920bdc07b04ce0e5c03d817711aa01b40a181f305ae16c41348207042625b44b48179038625ac4b882d512ce05044b98089029208d42fd8bc5190218ac0d88be502f50b5e03d82690fbe1f7416b8970835706ac4b584f109f2151c4c041ab89e22f120c4c17711aa072c0e8896b18e625a20bbc1ab09e20d140bb83f112dd05de1a2832d130206244bf814302ee25e41d8807d049e07244b54177868a06ac278832d130206244bf814307360cec21c824f00fa0ed40bb89770cd614161778924868b06244bf8073013625bc1a2896b039e36121a2c1890a0a25fa0d5c18912fe0d144b581ab0a0b01cc03a8d50835706244bf834512d613dc196898112ce050c21c81ab12dd10e64b58189039225fa1f8c32d130206244bf8967028606ae05f8245035609a44bc807d12ee0b2c0c3839b06760edc177897d064e052c24a86610c4205c2196c18912fe13cc196896b1b0625bc6b9897112c609ec4b9824319650e6611f8db2865b0cb41a2c18912fe2f145dd8d8c865b0ea40c4897f065a25e45d78975066a0ba41938c0f0a7e259c03681430a160d1406d896318e633845da814712de25b44b98d7d1b290d1629f81890a1633841a24365846230521a2c18912fe0cb44bc809d028625b46c68d33075a14cc4bb432d9b0206244bf833b030e0ea44b38d4117bd08ce6d58976831306244b78d071ae6258c119897912ce061c6c082c98736051c19c890c83130b244c0818912e10b26119897912ce050c0d5839912ed062616487e712ea08cc4bc896706ca0e644be818912ed0b263f3897501de08cc4bc897b068a259c24c839f030e35cc4b181470ec212ac1cc82e9118e25dc1d9886a846708cc624896e8467341c6be851301ae26041b18d7312c6259c426897d0756051c38080110072175c4ba8d7105d225ac6c3832c83570ed41228d9a82f704644b2417792ce0e6c1db897d183e12546c5415587520ccc17488c681af055404e88d501ae25bc4bf8177038e25aa0bbc0730355055606b896f0762050c0aa896b038e36fc46a4155849e01f206bc97f0762027c3f883c90a0625ac62488d5065e0d544ba802512e2259c044881702f6070c4b440bf813e314205dc3970286122c06b88ee80db005c05f896500da0e5c1d383a112fa25dc227838680db05544be823302ee02ec4b1806d0146259c0a38bd6846708cc4b580bb12c60b244c0827b12e6090c28242c98b9a08ce21c824112de35f405d8963049a25cc0a98da482ef050c03f818700fa0ebc4bc4155802a05dc4b58bfd12e605dc4b58bd512de35f405d896302aa00546d281b682ef02ec4b1827b12e6259c0bb896f046602ec4b1806d014625c416a82c901122e5c46a42c982aa2f5a119c0bb12c6090c6ce41778176258c0aa806d014635f45eb40bf817e25cc1f8896f0d4e050c6be81770466260407d8017001e32e416440bf817e25ac05d827b12c50fc611989810176258c0368143048a0fc40bb807d013e25e41cd88d882ef08cc4c080bb12c605340368397076a0ec42fe897712f2198c177817706490b261648c9b04191a9e1198981017e17364b580bb12c609446ce4233817e25ac28282330176368c4b14233817e25ac11985059b0625ba119c0bb12c602fc4b5897104f625cc0a1823289ff34344bb40bf817e0a2e00a81ba817f00545fe80be82170b2c35340bf92e602fc4bf850313020ea405d8963029a01b40518017002a050c5ea896f1afa06dc6708cad00f625b45fa8285021610bc1c38977116e12344be40bf817603ec28980bf049e10e205fcc4d11ba141c2b680be84670b5416341f1891e122a05dc1f101762604122896f049e25ac0e38db8817702ec119806d075232b46b987d0817702dc4b281f1017625bc1218973047e25b4142823300f6028c00b8bf5021614cc6bb40bb9b0625ac6b988d5002a02e405d87df0fba074c4bf81bb0a0a13fa119c0b71af107c64b385cd12ee07c405b8965028a02dc4b2806d028608cc03e807f0dfa18542e68977051625cc05180170e9e0b222e7c42f070d17362e78981074a0dcc0a1823300fa01fc1458973016e259405d806d014617346b4897c8b9f08cc2a645cd82a21bf430a82c9050622da131c2d50e1108ce1458973087225ac05b8965017201b403a83970b9a08cc13189810b9e0edc1da897912fa25dc0a88177182a1ee66078cd084c7360c4b789710f720b5414c82628b9b0a2c4b9843912d6061c1f889790b9a26023e8cdb111a917366c1896f0fa225c2119cd75072e01d41458973087225ac05b896500da1bf430a82331302360c4b78d9304d108ce0518015076e0ed44be8977046622da145c0b712ca02e4051801505520a2c5cf861519560edc1da897d12ee22dc14285cc99570a2c21c896b017602e43ef87dd195613f46a8897e9aef10bc1c389769aa3) (ReplayFast.packedGroup 6 0x2efa049cbbb02fa260421b835b02fa0d745a781b7049e08a403d8077176a31cc67084f1065e13744518c890a0e031c0498c8918120c3c272830b175e0d6c4bd84b113fe11ec24680b1105a111c11086c30b5a170c111874d16b61c4a049c1ed14c2295c5258a3d13de0e7c6d3809310a907b60f6839f03e2282c4848a0083e30e7c0a3809103e22b6c5888ac70a0a25b20f8c1f112122b220f8c147012236545b48d2f181e19bc6d383bf03e22cc20f6c091163e2ccc0a4839b0bae369a063c437009a0d740be803703da03a406381a3199a13020f6c35d03da313221bc35d06b62ebc0be8037176a038c4ca890d18e606dc5dd8b4f02de01dc03d8437061e32243a6879112f627fe2588d67091924363048bba83db0cbc5d781ed132a26f40be8c73036e2ed44e98229049e27644f481530752243404789c483db05f401b81a9061e13944ff8bb1132a0d6c5d781ec898305f401b81a909ca2ebc6708c73176a130411182a30e722bb20f6ca5b176a31cc5dd81ed12ca0a8c17085c312f527fe5d88995175e0cbc0be8c73036e2ed45dd8229049e13c45088a0f144a27fc0528a22941f283c0528729074e0e8459f8d0b165d28961668149011e07cc6734a1193ee2ba45088c968eb71d5c28d875a944727fc56c8b19028e023c1d48bd6932b05f401b80b7132924264848da694230ea45c14995914606a24c0c037035113060be8037053e1ddc0d48017098214ec2dd815692d71f2403d896a92ff0fe45bb497d807a06a24bdcb4b0f4925e603a807109150ed61da838092ef29bc4ca81f714e925d614e829292e725cc52e84910f3d055e0ab804e92e7124c3cf4971961213e455348c1918204da4b7c137028211cc57748c1918222b24b6c22b182925ae04f83cc92d316bc4b3c5a909651f0e21187c291cb03cc027809b013a2b92291c52311c9259614080f48d2309d431884ad16a61a422ddcbcf0b75258e4b1861e8dbb0adc36e49638c5e21aa4a7cb93122d2496232846d0ded233e0cd84fa847308740df88ce846b08e411a8a8c91f715942ae856b0ae2333a47bc0b91b5d034608c845881930324068801a90e7051443947c388e21f0a477c1451875112e012844a91b7058c6c742c981220b2246cc09117bd235646d8a6c905b0054416414f854a2fba001c14f0005219e0e388668bff027c2ff48c78b861d4241dc5c31075230e1cd8da88f53027c3d448bf811628ea45bc08119fd22ce0928cca915b05645de488f81321fea104c17f0411079e13681e6821f0a84087482d801e20b2446c477158921e62378c5490e7020c6b2486b829a346242fc1f719b1213601f82f3063521260ad884e907f113c5bd424b8496202a413c3351ad5204e4a7834106720ccc4a6480d81a6032c2fc424d849a06f23f8c42310410b4e0b382d28fd310945e487208fbf06e443c84c309d107b62bd8c09119207b447247dd88ea1074397c8b30e5e100211dc5c308ee0a9441f823a8fb30c241ff47d1883e20423e2c4770965110606084408f8720bc67a88128ec315dc52c475188ea31aa3a7c52518f51b0e2598baf01e51a9e2a087b68bff0ec41e64285951a0a1454d45fd833622222fdc479028204dc1508bd28b9b0d7c1e2453f8736223a281c14702d5047e2818cdc8233046408f815d08a513fe2e188ac80d3104c33b86790cb6187c192806b00d205aa26ac3a709260c946ab841288970d2c6648c39102d10e636b8bc70d810fc605385fe873301e44394397827a00ec09d436580761aca134c19b04d209e21a2c40d10190cb6196834511f6070c5164345839a070447c432d944a23dc0e38a2285af0a9c09d4269911a1352131c47d0f39091e23e87ae8477170c15282de846714ec27641ab854206aa0dacabf04f628420d5c81d0ea224546514189811e0d920c3c2a505c105ee04887c4828700fc52240d78112223a05dc097040a217a036c14312d601b44b180bb01ae36846d64143828625c20bbc2810b1e03ca0a1c0d7017608b44b7823904c625ca05dc14300da258c0bb839b074e02ec4bc4143828605ec4b5806d12c6035c03f817711aa2ed44b481cd12de027c4bc888f12cd05ee036896301ae01fc0bb88d5038e25bc04f897912ce051c32a8c150bbe303c0bd800503661a3a0bdc0d700fe05dc67788d4828701b44b189731b6e050c4b7897302ee235463989690046035c0368963013e25e40a9807f19c225b46ca8c31117d050e0bb88d5039a071c0a1896902fa25aa0abc073036d050e06b807302ee23540e381b712d503fe0be884880db01b40a180da81cf0eb43f440bb817625f206bc0d701ce25ac0bb88c281cf035c6be817711aa055c114824f048e09344c0896d12e6039c4bc839f067a2d940e6897f12d205f407f84f10b6e14cc4be8977109635ec609897481ff05dc07f88d481cf035c0bb88d502f605dc46a80e701ff035c5dd80fe81cf055c1278981049a25cc114807b01ae06d43f4897505d213c41d48d7d02ee23540e6896912e2212c4ba83371b7a0c9c4bd8c0f01ce30540a9896282f7074c4bf415781ae05dc46a81cd1b0903fe0e6896881af25bc0d5818912fe03fc0ab80d713020f241aa897505d205dc46a835512ea009419783a9064e198c2f38dba82af25e407f806d028634cc4b5815704d2090c4b9827b1b21055e07f81431a66))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4a219c225183a089a065c0d3019620521f2c1c715990f562c186ad07ca2022006cc3f006212dc13a819510320bb4054800d0ba218ac1ea8433086a14dc4028b8d046e0782266cc7f08b6133229ccb4903ca2312266cc4105fa133429c44eb883e13aa368c08110bd14fe044853e8d13170c3e2467f88ee2802333c5270dd1193617a897e88c7005c416428d851a1dca1a2c463068911fe0a8847e8c9709043ef463f811e365a0bdc14b02f518c65e98d6e8aab0ecc69540d181a20e0403c883714790bde17b8043063d0f9625b885907ca1552308c789156a1be20eec7490e16077439945d388ee2f640588d128a3f204440687bc8a37033c23c82d6881f329c3c440c79a96103c28f80c70c221b2c31686af0b06103c28f80c70c222d2a28bc5a90b5a087a284c66717b201441ca44eb819e170c3e28baf19f1103e6a580c70a3e18442be84eb018e11dc28f84290502142406082750c6218ec319863d0d6e193420785170e9114264b280f91086012c02682d7123d13ae063851f0b8613ac06080cf04ea18ec207877c89d70a942148477095a2f6409d884302ba03cc646876108bd11ae232879c86f3058c05642b188520de2063c0c708d60ac428f841b0de6329428440c78afa031c158851f08d6106c23a83790a2613ac3ad862d0c7e19343578517856631a2275c4750836259c419446b8a2e10dc6a584bf0a2613ac23586ee89d7167c31d827318f206444d1870a86f3170c25942b1924a352c28f83790d11031e063851f056213ac28d86f289d710dc158c0c709d60ac228dc30f07ae1f0c448887489d7147c1bcc30f0a260de2273c0c111bd0de62cf88090c761024275827285630ac42cf863b0dde32bc63c870a818f147c063867f06f224941e084e686f30ac42cf863b0c96199c33f83bb10122df41398409018220941bc84cf0f410de628d8c6d06f21c5a28dc6d10df1031e06385098a36174a063c67f05620eec2cf8b7d0ca618ec06082730a92031c34d8508818f147c063851b05fa1b46453871e8cff146c33f45098db61c1462e871c8563352c284853b0562170c15186d108b61bcc2cd87608da3147c2cf85170c7630ac291467f8f1211ac37c44e78afa34a423a85130a36139c23d88c689cf1be423685dd0cfe0aa415b857109ce25d43a145d388da1be22ddc437101114266a585130f9a315c4c5851685630ac428b42af8e660abc36842b18a3e0ac465e8d4a89cf15b42b18cb90a110ac628f86890afa0a042898429056212fc29d85bb09ce2ebc07c80af01ed0ac6344851f0852174c1588917175e1b9a2e9c437101215f428f868907820f0c140872305822ac444485d315d62e6c267878907d209d2391c513097a1c8c67287aa8e470a7c28987231aba01f2373c57d050203e2344c6e70d11262e5e781b70a1523764928808910b290c4c5839114811f665a4855d8846100421187d90191045614f8017001e1ddc65081e3022a01f225ec55d09791eae46e850b19c21eaa3c9c2470f250f4e1e98884957f33d41b64ab18a361caa111c223043d29be2be869e94db0644444451f8a3e1d92379c46d08c21bca3bcc33b068624e2207c4690b3d0a1e207877883bb07741434a63854e1d820dcc1bf037110de234843694c300f4020814089d706442754a5d88ee170c5cc4a598a7622aa365c46908ca1e1a275c4eb09de15b436545178a2e1e8a0dcc1b90482087a3e6c0730f99295e0648c6e8c230c3c3084a4b81262322111cc370445018e03180a0949311bc2da41a78032004c0d34a3d96f20ecc06841e9803207a251dc40106a61012512c0f501ee288e01a8c1a81a30f5c23880d101621162508c03f0281131e2bc85730b4a1002262c4c70989203623c856d101a1002262c56d098a03242004a0f843e25f4111496f801e01644b74a0b9a621002365c5af07fd0a2615b8b53186616f423d828901f62de2168c47d05a11a162e181868a133384284423b847620ea0b6c16d0d950f461e88684911b2d2420047ed8fda0b7a090c1211a2514e629c8818858b0b1410f47d188f222343e880cf083e1c3c25984ad007e02f447d44af99fa12ba500c42b193d22be04c83c88edf0c5445784048ebf1d7c182876e903b2f7440e81e503d921f6060887c93ff2a8c27c8b0482e7170c15282e482db11ec41d406582e601940b6482388e2208a4f7cab3083a158c5a6499587360c924bdc42f020d247e02f8136921b14ec3ea4909964613dc55848fb827621dc09b4855979a21aa41ac14b02d5206e2bd85948f23073448f456f819e03ca09fc043027d15ae1eb8b50897b15bc2b2856b0ae2143425e88dc8ee7092447d476d8a4e0c3c21085910b5216ac41a44438a4e110c29385910ac213aa387c479080d1ba62b085630842206a21fc43f0e1d035e58383a7148e2bf44fe80d712791b0e01a804e8baf175c09481271389175e0368125131d000e09380028a0b141428d851f0ed914166938772874b298c24c8b3c873f0e7c1d583a5165913065948331167112c633583be812705f401b809302ad054e0a381531491111e14f8292886f11b437440c7883611d420340939776031c04943df87d21352063c0c717750c1e1f4802f060d0f760488b68818f00dc06341ed87be07b20f8c47705ad07b61ee801a8127024c0be8037035212fc67440c782fa) (q (ReplayFast.packedGroup 6 0x645fb42f182ba12ba16cc35506be0ffa16ac4f913410af627c8aae857700340c88886856f0c4420342ab84421fec1b4429d8cce1db2144c5a10b4a166c24184b31a6e016c1e08c3c8503108c28f426b86ba292a106c2a712dd07b623d8972835b05040588aee82e706cc3d7400d85e200343d0416d922a122a0a7cbaf027f03a4203413784a20b82090c2a707a1045e0668a1081fb12dc25940d389da0d7427440d180b60b5412e40cb870a016a054c4770ba60482016c3590da90036016800d01fa02a406980c7022e032c18785810d620ee40684117881211e408b887d1041045e398870681a702a407e80c70afe1ac463e80d0819711e411980cb05b1034664a87a68153003406380a9081221f441240a9801a00b40698463102a03f423c80c701a208cc05481130afe1ab463e828881a315fc35880d111061c7207ec02d01fa00360068393050100360b6853b005a031c2be85810d6a19ec0b9800d022e04fc0638a6f0a461c3c09b840d11021eba09fc16d02e60aaa08bc4730a76053c1538113022e14b452f813f03da0af20b9c02d08e6166c29d8577115600320b6c0c702da05cc5a580d082e705b4063870b068a1c720b6c0c70e6200b40068173018e1bfc0d68409056e05b20d6cca70e1505ce0638731005a041400681ad081216742bb8a5d02e620ec23d80c70b021abc340870b0e2e0e4c1e941ad8aee00b400681050b3a29740b98477054a031c2bf80d10d5e19cc340870b035a1c5a0b9c10508ee0a940898d45072e09ac3548173101e1a2208bc47308c6044c17d823306260c2c451881d022e326c0f28163057608320d6cb4308820fb2016c02d03590a060638c7e805b00b41878351081220bc06385810d5e18cc14e85810d5e18cc63c828118fd0a76119856d183100b606385810d5e0d44016829d077310443b2435198fa00b406385850d5e0a7663386f681a3193c63c402d818e0344187841b105e00b2068c475001a170c2bb80d1054614ec3b086470ad2159c1c2876f046613a402d869d050e2ee467082490ff6059439a40d1801a03441a88cf281a3107c0068cf3118e0ebc1e480d1105e0ee2068c0c7001a170c67988c7075e0f2404e8cf919fa11ec186848d01a20a746ad428985121d0239bc8b10fce0872399c5b3044d1cc60cb88868e0f1c7420887068e47079434e4137826e1d12323c5c30c8d1c3e3ba888b0e651be62b9818f16911bce03c83808dd31f343e4406180c212ca0c3cbc5030d0c0e181875e8dcf0d94259429385260b1c36dc29302b62e2236ac355096518f636a83330c791b564a0834116191ade03d8c228983130419f833306722c9a260c4c1066a0cec592469d9ac6087a181c30306021e2a341cb11158e14cc58f46478b36292231ec337128918ae182878e8c23166c5ce460f93f62bb413d8aa086ef05140a382e317860dda302c241000d12e64af833f097106d60da8b1c8b07160c48c45d98b82206a2e2c4f709e62aa22ddc4f709e6248a2c1c33d1541154e6408bfd05c114de29b89311226071c53b4537952e1e4453544d380860c720fcca67133607e454644d184a23112266c021003e01b20b8c08902e112e65aa8b46896f0ebc2564351813e1f8a1a6c5d5066214d21a3c34d096e0d441a38936896f24f41a48af6887f1de421f440f881e238c49c443f927a0cf457e44378a42226a207c33d066224da1f7c07b185d0d3657e8939069a2bca1f3c2e505be02b412187da87ab241447e890287a3166c2398760872711a430740d3862a034c411428188da118436a40a987ae02a4179845883e3154c1f741dd9162246209bc4b90a820e4a006c00d026e06b6063843718fd04de0638137001a1604357863304ea03042048825005b1bcc63f400d8e9a031c2c086af0c6609d409b800d005a03f463f83e70ef900b620480c70b021abc32381ad020a31fc234802d087e2d7c398402d8b021abc319827501821ab431e8825005a1cea0d6c0c708122d2c2c086af0c8e221c0c8853b0d6e194c1538ba10c6609d406086ad0c7a20443878825062a06b439d8c7e826f04dc14085ba826f0f4414080c70b021abc3198275018204dc404846903ba11844668784826f15f42c086af0c6609d4060813703e10f4614082ab8d962022143c8b10fce089a140c00d018e1604357863304ea030414080fd11421bcc404428191ba1d34063800d0afa0a0440482870b3a041429d85c50fa90a1e23287368503160435786330d5a18f4016c2ab0a6d003606383d1001a160435786330afa00b413a868301820a0409b85810c221aba140c2870ec507c615381f10fea210c140400d87a21d34063840f09a613442c086af0d3a191c319880907aa00321e8c3d1018e160c20480c7019e11e420382fd10b21e821e8c7a1099a107c06385810d5e18cc25b83d0899b031c266880908ca1eb2266c5810d5e18cc26684d087a309d41e888188b071604357802d18ce1bb2176c44f02ba2faa140c2810ecd03f607e81958b5a0a843e8413788ee10a44b28843027604dc2d684ad0966058443b800f01b503f623b80cf083e1fc409d870f10860c546218a7081530f5c4188b78805b1604357863304ea221c633802d0b021abc25b8859032a181405482ed01fa1b020d6cb490ae214e40f281ad182e111a29bc2730bb2070413e443584b2) (ReplayFast.packedGroup 6 0x286c1b5cd0b153d04260378aa1073601fc2478497170e10bc1c58a9f089e286c093814502d2042432a82ad16b9082619d809504122a7404b876b02160d643b24209812a2464085807f004a0dac02485df0bce30c4337806f154228bc04b8a910736042c03f886f10e20e241df8a9f091e122450d81450c7e06244b68a9b15520824546436b812a0bf4037810b06d61d9219dcaa506760ed44cd43d187162a7a1dac3d100de2a841c58391153e2a7417983b4887b042c21e43d195520f44548809b123228bc085806f15421a84335843d986222da1eec42f11710f460378aa1021608c41ee8a2e86772a945178097152201bc550810b06762a3411583dc8677025c04a80730f1a082c405417b82f619a2085c06f1542042c125c3391545069e09587bb192d042e197806f154201fc2c1809b012a0e6c198833b1522266c5178a9d154e069c613810b155208c4125410b81362a440378aa1073628bc04a899b034e17a431f8a9b0216312c552424b995a051c07289f0821728bc0a5810a84130a3417c84fd0aa1069e01c838b153e0bcc104831907f6272a085c039012a266c517809b152201bc550839b00fe069c54f82f301d603944e589f10256029410485ed0bd217bc317863f0c422dd454d816902162a92104c31b16e6138c53341a7812a266c037838b154101be03f886f10e2027c04c809d1522266c5178919003e0f44554806f039a0124533832f087a0d044338897113e069c2718209184e14bc54682e304562a7c1d08cac80df0f44554809d123228bc04c899b013e2a442ef85e11862309c125843d06822a8c2e489cb09ae0cbc48c889f08360d0c1fd863f0a5a2a9c54d8a8d03fa299c0378123024e2e4c4308a1a89af24641a08aa309460d0c2e68aa6887b14241a08aa2849728bc26b843d0bca18842f08c270bbe040c04e8919145e02644cd809f152201fc039824b139604ac5b987f702d21b4453381f3059a2a3442e817f15360a0c2ad82b91435092e26b8aa30bc2309c2ef865b07a22aa404e89190132266c00f8a2f013e2a4403f80710bc61d9455f8355153a3354552861700aa01bc12546178246049c50d80b1131117ce5f08a1a8bc71ff454f44d7945e0f445548509013e2a4404c899b013a24642e484d7139517262f08c2702562dcc3fb824b8da2299c0f9824b151914260a58149154a236c54d44d78bca18841e88aa9145e02644cd809f152201fc26b83a108362a7c25188db09122a6c50d82cd0f8d135e2ef863f1536236c55284d18a3e03844f843d189a22a8c1e88aa5094625e21e8ca2f029602644cd809d0756027c54883d10c2e30c444f88b7123113461e88a9d013e2a44118809d123202644cd801f145e01fc1a588170bbe134455283ab02961952268c07f013e027404c899b145e0f4454e8919003e0d2c40b878d0bc2309c548807309a2286c09386d100aa2a340f9880a89a3178461385df07a22a7404f8a910462027448c8099133628bc03f83a90c7e195454d814713e20e3454f844f198e22b409186d1051e2a321e8c09f152208c404e89190132266c00f8a2f00fe0ea41e88aa30682205c2ef8655087b051c4f8809d00e22e921e8c3a9013e2a44118809d123202644cd8a2f00fe0d4c1e88cad184e1e340d3c04510ce138c18d81a703e61fdc4e583fb03f90f465178145028e286c1c7c84313e10df63348b8a86ef151c584437587a22f3c2938a5e866b15ec2c8432186ee0dea13bc2770d3218e426b81f18cea07c2171c487078a1b1c18b8ceb116a0c8216ec0890d890b6e0448d5884ab1a5c060850883fb138c18b41d986663354330865f082d064e2f7838f0746020c3fb86fd02d2064c0ec825503f9068e217848282cb29840d1401790261d92001c0130c2209743b280130c22167400b801902ca134459a8ce5108e0b7402d843d0c861a4c52282e3048a0d342528d0106ea000c1bd41658c821d9400986110ace157c00b801906fa05945228511069a14d419a82da86fb004c30886410be61d942ce8019094a0df402d85450b9214cc21e437d86fa159c2af8013002e00645228511069a14d40e482db86660b6c35185e28c83166c00c8bfd036e347c02d46118b3a013c03a8bb70c2116f62df88948af315ec33e450d84fe10ac11d44118af6104213ec27d0c8216f20eacc7904b20752266c7090e95107e19e84cc881b10343ab40ff8ac615b4290850d07b615c42b485790b22107c2d480ff19c506860d0819f0035133626680488537326c14d46338c66074c0e58a928c6724ac0e4891a8baf0e8460a45d38336065c38145938b6616bc2c2c225044e08fc5cb458195b62ab40e3894484d709ac449457f8b5a16a41328c991a860892246c9150919155e160805a8a63033c465421b807a21dc69c821b094114b6042896c8a3f300432d83a712162dd2274cc9d0486323a261c21304c910d621a874c896f1f2404f87e0895f01ec687446399c22f1410e44418a3214743d9441f8806101c2b185ab0b210fce1f9864d06d1106e1d38aa4882314842c9440d84b21c7a1f6c5d7142a175c41489c087a70ffc18680c887a314ec261819f09d90ee62b68bed16910e4e0c18392872f16a42d882e48727062c34e438594522a221a8c1e51a7d0d1623b8530863b00e418e42bb818e0aea189cbdb05bd0c2e2af855685f7))) (q (q (ReplayFast.packedGroup 6 0x2a741fd894e8217036451784a3154a03ac48c8089066e009402484d10bbd038621480d88063042c015c0d90056266c0708a9d00622a84517812d143605142478123012205ac097c61f181e230a018c0e1153a00ac4cd8a2f025a286c0a280d90246123c0188919004a02240b5861f1862017e44f80488063038454e82e901d62a8c015899b145e04b450d8145026600ec09180d900de21bc438805f025e1f2c10888630942299c5468aa5006205e466a865d09fa172a097c48f00de21bc4388a91011e05ac30f8c0f19aa2a9410d83af07920d8c36940e18056266c517812d14360514099803b02460364070812f02f72ebc48c412f891e21bc438808902d6187c3108c31025e299c69281cd06822a4455187cb0d0d04be3d8886f10e21404105821b15222a3420d8d4681c300ac4cd8a2f025a286c0a2812301b2123c550809102d6188c337839b01c2160c1df40e195420e6c51780d9091e048c04880eb15460ce4104402b81b2048c247802b153a05ec48c8a2f01c22a842c180fb810222dc19585e5154a188441a40e181c2286c0978a2f02f624640158a9d01b221bc43880fb15460fec1a98687062e137c272890681f70204091848f00de0d0445b85e10bca309c310816b199205245528a9b075e212439f8a8d0da22a42070ca2f02f6246402880d908ee123c03780fb10e604f430f85ad186218bc45b832f0b06348406c84a3154a03844f880ab16e905ee51781d9154203640bd80eb1546048c24783390736082624b81470a06002430d41d980562a7403780eb06ae03742e4402b805605ee0418a2e805703640158aa302f627c407582fd0246123c48c8a2f0a06187c618889f116d05ee0ec802b805627c40bd84b103ef286c06c848f069622dc2f2862110e628ba0bdc38f00570364204823b024605ec330802a82f7048c06c848f0c42140c517402b85d20ccc015848f19a60ca41928cd1154213c403583a9153e2aa451787eb03e61ea454881f70c062a3206cc0d909ae08240bd81d981c22a8a0bdc17b153a2a7c2968a9f03b203641d0817b153a01bc10480dd1232009419782c9024604b45178a1b0112205c22581450bbe2a9432a83af02c208a403e42c9807610f46768209953e03640ec832f00de27c41da836312320b24104837c876b0ed401a8041120d0ab61d7802500de02240a38ca919261fcc2ef85c50206195446d8229153601f4156815d10a6286a1dac9f1153e05ec54e81d9065e0ed46688661170221ac50d84d5025a14b226ac17b153a0e34110899a876b27c454f81d9065e10f448c82c9076a177c600886b0bcd0ed648c88b70ed6241c610899a859305ec54e802503b20cbc1c6899b025a28bc50d8855102d05ee06c806f09aa2a7c0ec80d906ae2464197817b111e08244cd417b83b203645178a9f06ae24641a98aa3065e048c0bd8d03154905ee2f18cc881b32a8429f8aa30b9a14fc5518aa103b20cbc517809102f603744f8839b0592051c11480090c3619a45618d8b05962e5c54840098cb63004192800901b105ee29f817b01ed0cae45b85e50c420ed20bdc0af02f62dfc552417b8a7e2a8c55081d902f6048c2be89f101ba2464517832f19920cac311457d82f6048c55081d9065e15f4517417b945e2a840ec817b13e20cbc28f8d7e82f72a8429f8aa30922076419780dd123205c6350814b012219ac336817b1862188445b8d2502e2266c12b8a6718422a4229fca2f01c227c407589190a7e2a8230bc06f031208bc5548727153517b65538919181e30c445b8049133600143b589070d1e17141228c828afb024424a851f0c36140a085c06f02150df6666899a83b317b4551843d0d3e01bc0ec86c31a050766552857d154628bc1be8a9d092607621bec06f008617b41be8aa28bdf0ce43b245ed81d60f142c187648bcf2fa450d45e3915233421bec76506820df22e4ca6501ed12c606e8918887b1724551843d15420ce43b284b1153a0cbc2e48aa3087a2a841f188c30bc61982258c4b1065e1724551843d15420f8c03783f906ba24642f3899b18c233322f3c8b70bca178e32f85cd082512c6067832f0b922a8c21e8aa107c601bc1b3839b0ff6266c51780870932104c33c84b0873b0e7424887be8b9b126451745c987f62a7421e8aa100de033c085cccd0215156e1998764887b10f454e84d7153e01bc0678ccd0a5b0e344cd44d780de135221ec06f087a13561d683ca887b0f14197806f07f62a8c1f18a9f087a2a941d783ca887b0bbc26a8a2e8723355c20a437d809e24621b5c86b14350cee1a082098ffa22da085c391133502861c582f3153d01be0508aa3087a042c4cd8a2f00de2a8404b8a9100e20824554823105922e944f8420980de2a841cd810b13360284551843d123228bc04b8a91067608246258a9a841318fc1be410b945e10f448c801f01422a8c19d810b00de2a8424c88170bca18844398a1b04122a741c5836a887b02544cd8a2f01422a8c19d806f154210f454e838b153e0bcc684883f085e286c093814509ae22cc08389cb09fb02ac24b44d78c3219bc46c449781ba27c221ec095133608260378391154102860378aa10412266c050810987222a72050c0a106b6042c3b240a186760824517899b123201bc550810b087a0284309861f04a622dc2ef8391153a04241dac8730716) (ReplayFast.packedGroup 6 0x354c2ef865b11850376517808b154202440348a9d01b32a940a5849501b205ac091822112320d240b840d980d204bc54e40c584360142046cb750c1a198c39e40698012272c034899b0116021c0958a2e81170a14028406985e6014401f80690116108c18f408b80a201a41ac803f00de01740c68bcf0286023445c84730115023601f806f00ba0ecc3b88d2c81170144034835900de06345e78143007e017445c8111041101a601f806f00ba0634179805110e20c64426890d00d22a841d684a9078d01a6037803f00ba0bcc18c83e30012272c03489190042048c19e808d0092178438680fb018901a601f806f00a20d6c027405180a2266c045803300de01740948aa51546106c0458009139601a450d80a70246036454e81f715420ce4248876508fe0d742178aa70efe171428584ab0f35022e0948aa500d2286c028899b15460dcc037891901ce042c0458aa115220eb435d834103b2048c6a780dc83b300244e5888f001a2a741f4839119a904a600489cb03d22a741d98069143601444cd8aa30252004c0198387123210bc1a588ef145d04a60f48a9d00a2266c037805d024628bc00489cb154601a450d80a70d8218040a28439154204a40b081d88413002416b41e980d201444cd800900de063422282d70ff501a603482ed154901a60348aa1154612440f48a2f029602440b586230cde0ce435041e980a2266c1b980691542042c09182208217246404680e680d301444cd837302162a940348123044224640738089145d01a60858aa5075a2a8c5178381092600244e582e705e62a741f4833300d1042e2278d3680a32a8c00489cb00de01440138a2f010604ac0858087154a07a450d844f02ba121c5f88a9d07d208244f886bd091e1222104c44f198e22b415087f50f9907a6517810b154a00244e5812b010e2a8c053814503b2058409486010d8207a454e861d090e2fd44bd41298c3e0822085c373021600244e58aa30106052c0958493010e05ac0fb861f153a303c66a410b92320204073caa3153e00244e589190042039c1ce8aa081cf01bc1d683cb123201bc12d80e70ed6241c35d899b0252042c50d425b954600244e58021153a0d2c02485df0cb633520fcc7fd009104260f98a6703f62a4402881f9047e01bc13340878012272c04380fb814a27c40538030810f2a840848087154603ec17982c9145d03ee1e88aa0810f2a841e883291232102455080870012272c01380510b06107c2ef85e102061c340628a2f154200244e5810905fa096c07d8aa5091e12241f588b314350ca60848aa1010e00244e5803906b628bc07289f107162a7c1798329004e2dc435e432995420c961de87648213042455042c987162a7c043849911b219b4310816b10e6052c50d883f15490a1610d8a2e84b700244e5812b092a03ea0c9c1470012272c052812b0106009c0378c97034e181c3178b81091e1c3430f80c5071a0f8c54e803906ae0c645b682e7154a064c2e84251992e27c210dc3ad00de086c48c83610791086e10d80091396011c04482510bbe1794310825b024604ac4cd8cc1111e113c44f8aa50a3e0e3a12dc3ad00de0f2c24784a302d6052c5524251811200244e58021075a01bc3648048843700244e58a1b014e04940a2821b1232008404482510c3e18746188bf50092041c0ed889e84a3086c48c80890012272c0108a1b028a04941d6806f02d6123c1e3832f06a6012454e85df1862196c600820910d61cf44f881610835086e50d83ad001201bc1b08cc5078e2a94253810b133600cc47d805c83d300244e58125014e2a8c0f486c1123207dc54e420980de2fc41d680091396184c15c82091522350c1218284841305140378bf104122aa40c4c14507520622104c24504a22a440a88a9a83ef0bcc01c835716cd07a600489cb028a1b5c550808907e22a74243842f068223ba0edc42f090d0766004840901e9054604788008253123c51783a70012272c037814b010604ac362816b0452187c5f8862f02b232fc4f8410b8012272c01383a7091e029c0a88129145e020c43987eb0d8a18740f9822917ea041c15c842f0506076c1bf81e91519037600489cb014e0e9c23f842f090e2a7406cccd504b61b02057c9f1014a2dd2050c009139605840ae89f1145e286c09285028063210c50d402b804a205a004c009153a00c4551802b01b2123c19980a107c611d41ff80b5015e27c420986770cb6300428f8cd110d62a942f98a9e815f03640508009006220bc54e8aa3066600ac247806f181628bc50d80dd1232009404480490bca1884439837c8143002454e802b00de33344cd80a1071a2a7a050c06f005633344cd80d9091e02bc4f880a1083628bc0708c35143503864b18872815f00c45518009153a0ccc01580dd123222dc2ef865b19aa2a9466381f6814300ac0188aa300122a7419980d9091e1cf43308b810cbe21ac20b8a1b001a02c450b400980122a840188aa3175e24641a0800915422ebc48c802b111e266c02188b70bbe1794600865f01420f8c06a80af01620dac4f840a180622a8c06c848f082500260188aa3005601bc1cd8339014219ac3348c31199a266c45b891901ba27c45178147001102860188aa311b228ba018c0e102162a840188a9d07f600c454e802b00de1fec63a80a11335042e070802b0216)) (q (ReplayFast.packedGroup 6 0x7c431c415b88ca17f20acc73902a318f43b2414f88ee298a0a6c14902a10516135852282872eec231402b869600aa097c14d1a2904762ac811d0b46169c2d285a1132205941088b5902b6166c5d1412986ba0a1a092c0e910fd0446077814e82170d7439b41098b7e03ea081c47709d614c207dc8410856327c2568d0306c61c04512800f16fd039e180876481bb0acc3a940d98fde0a42062c53b044902fe4ea858f13c502ee16a89ba816f103c3b240af8e4a318a053c521066902865898949135a0cec58e409187ca24d2046c5c512e1022e2a4871b02ce174a043c8af027902160418085147d01f62bb8a5880df06cc0044069927e071c56b40678b6216a43f6839680bf07b41d2879e80a32aec27c8b40806313dc55e402180e609146af4009945e00244e5806f0062052c0108aa1010e024424a899b00be2a743fd812302d6187c31780af00422a840288583067201f2028c051153e0bbc6078021132a2a8202fc051153e01a4010c0310296014454f80091396008454e802f00be019c045832f06c2246404480491862175a045c06700be0084018814b00a22a7c00489cb01b2175c046862f0115023602f80310296014454f80d90f72175a045c89f01ca0942033caa30012272c0288a9f0062008454e80671436210c0454067814e049421d86c116c222ca02fc0670012272c0108a9d005e014454f805f1232227c0fc405f80a22a7c0108a9d05d600c400489cb00be0cbc1b083df1545017e02f89f100422a743b2833300fb0394551405f80a22a7c0108a9d0012272c0188c9700be24640c9899b116200244e580a500a22a7c1d1832f0119017e5c085e500ce00244e58021153a00bc023805e804300c40a580091396028403e89f1192e18bc30f80210452019c05f407d975e031450d807d0043014454f8021175e246419780a100620e8c0a582dd091e0f1203ec0b702b20024037822900fa0ec45548231047a08dc5488a9b151a1f241478861054a02ec46040c59232022400489cb0142014454f80310746052c21d88b30c2a040c37e861b045202fe0b482cb04ae1f24548402180422a8c1a9876480430284018814b0012272c249817b0042205c61c8be6814300244e581230256223c4cd403180a22a7c1d080308117002407a40318062022c050824b154102860188aa301160d0448c80a1175e2a72050c03115460ccc045c0c51552022c54d814900622a8c5528009139601bc05f89190042022440b80fb0bc217941178235184e18845488bd101ba02840ae899b0932286c1028aa1024a0fc43d88a9c817f0314554808b153600c4552800900de02fc073823502122f4205fcaa500620024048808f15422a4405f810982c203d2073c0c51552022c54d814900622a8c0378cad0caa309c30d80dd133600cc3528149195a309c32a861b01ba266c60a86590d8a054436b848f15222a842ff8b8506ae2a9c0738a9c81bb052400489cb0256021c3fb815102d207cc54882cb0f5103160458a9b029200244e5823d018a2a7406e899b004e020c043810901f605ea084c031154604241a08918821303744cd80870012272c041808b153608f40a4803115460cfc6568aa7184e17d408487f681bb00c4552806f01ba0cbc1258d1d154103760458a9b047a052400489cb01ba2464010808901f72ffc40b40dd818a2a740458a9b047a00c45518aa500de037455083af06ae0f2206ec14900de024424c86c502461fea062c051153e00c4551808b1536052411e80c512320374296832f116103760188aa301162a6c0a4823d018a246406e80910106023c550899b15222e1455380e70cae196c41340e780a22a7c175800913960c1c26786bb14cd03760288a9f029208f406289190ffe186c1c6899b0066088409181511522218c2998a8c818b0d2c0448bff0055022e552808b02c601bc1d7884f00a21c9c44e408b80622a8c00489cb15421264045891900421efa045caa100a22a7c04583891539022e0188aa3154201bc55287271552092c0288a9f05de0314553835d0115031606288448117021c04540c5981e19ac46c4031954a031401880dd010e022c2c140dd954a03140378cc2811722c44cd4031954a03140378cc30012272c55280dd1232008404480490bbe040c618808b00a22a7c1d08087133600fc01889f1028e1954073815d02c6286c54d82b5057100c6552808b010e266c01f80091396037448c8021011201242ef8c3102c2039c0a2803081cf014454f83a100de1954114861700fa2a441db8aa90ef6218c54640dd811603140378a64810f00244e5812b010d0366041808903ba266a045c06f01160ebc06283cd153a014454f84a300d10316062832f00a22a7c17783a10012272c037835306b60d645508919154e024401080490bda177c309865b064e17143938a9b029218fc6ca8a8d17a205740b08a1b13e2049415c8645195103161978051153e0e8400489cb00de2a7404583af06c20d7c48c8aa701121fcc64985c50bbe142432a822900fa05740b08a1b13e20494156408b953a014454f806987122a82028c051133628bc00489cb025603140434051945e01a454e808b1542024402883b301b1014606e80510012039c48c822108be03ec24f82ed05ad03ee073891908be088406e800909120b5c239838281cf022c5508069153a) (ReplayFast.packedGroup 6 0x14743b24137869e1d92097c4550f29049622c8794824311243ca411d89021e52089c1130f29045e2388794820f11bc3ca40878b62021a010c0770041020e04181a682070f5c1f940d9934a065206bc2f50691021e2d7808681a7167406c40d191a61e8a063c36709821d92054ca3f145a13dc3d1407d85761eda035c2bb0829019615d841880b70aec3d240598a821eca02bc3d70f29014667081bb049a34fa025c08f045d00b645885f701ad00a60dc8008803b114c3ca400d96f21e52002c8651655000e00082a50b3a168c2d0859b0b4a1e540028003043e0b8417283ef10061afc1c1813b01d21a32001c2a50b4a000c09d851b018200043658b7c80070a94002800d04be159c2d18001000622c406989910b36159c2af85a10b3a06dc62f82df00b603bc67d827705b9000e5e18c590b36000c07885eb04fe0b5c3cb400d8b4a168c2ce8433132204f2002c5a5054a00142d085a50b36167400082a502460b2c17083ef176a06b435f820b070600341bd8321094a17ac2a28c2d189e21a4314400d8b4a166c2ce82a50b420b840d6820b00020b9462382a914c21e542af85a30c2203a409d899118be283c09b814505861a9c60180c717f10016108811d0279000e2cd829701a1000628681030002000c00282bb06050016001800102060c5c2e1850d08ee123c0f982a502460b2c282852f14aa22ec03282f30c3a309c0028bd9136a020c02a8029003e2a140928950800b22ec4588219042e254454281cd15c1000e00087650b86040c23b853b00fa048419980a900a2015c02c88b100060fbc18c83c90699000623b84291076003428684770562040c00080c7000a0eec3c787b508d2066c0ec825510ad001628982fd046a0012000c429107611dc000800d851201f2000c001085220ec23d847705620f04081850d000a003417d801d17f6229200ec47708f60bcc1098bfb0d09001631587b48003170c214883b08ee0ac41978103091e07cc15281230596045c032861f0c3a303c5fa804b008e002c5f182db05e601f400e80050002008c035802d063e006417d85531332085c46a406b865e0b2c1a8829109e207bc193806b020e2a0c10c89ae820f34dc614842f089e0bec0838a188097048c24782cb022e019430e8bf50c3e303c214883b047611dc158832f0b86061c1a5804b06a201f414884f103de252c69b8555085e113c474812f11e5061e19785c308ee2ebc67a802d12a607bc27881870a8e09aa08bc429047611dc15885c3091e048c165811706b22ebc016890486b3012c47f41178b860cbc081847703e60a94091800b17c60bcc03e8117131a086410b8a27039a28e208bc12303e60cbc5f18477022e00b418f899305f6085c51581cd147d0d460f98a5512a22f8c16d89b500460864542404b81d2012c071870113be282452a8c97192201921a5c5351176012c380434987f2134a1a3c5bf19e10d062d787328677109c3d142a185420e4a06cc2a101b102be15080ae86730a8437c42f785420bda19ac2a10c090cce15084fe86630a8468b432b85421c92194c2a114f10c1e1508cd686030a843e740b3854202ca179c2a111550bc61508baa800f0a84003418b8542062a10cc2a10431060e150818285df0a845b542ed854216d2175c2a10ae50b9e1608739059d06563908571084a11e42df81950fa220f407e848c85bb34dc696836685430aec2ba87a484ef144414840cb88ee032a139c2730b3d053e2ce82770209032e2ce82a080a3170c090814f0d0a1aec06540318062014216bc211001906b615281ad1a2504de122813684d716ec13542cf8f460af615e8908806313cc01842738566194c31d85db059e09cc0e08b94857b13cc15e42a18542304216acb210926293a117c149045e10c2164c5f716ae13ba15ac3410ec90ab657984e314f907765dd81dc85470ee41e98400852314a413c852a819714ec0654287884a0632142c4110b52338a13ec41d0319043e10d810e84f310b40c6427785421e0a12bc07701b5035e1258980815b0a8c2e088991136158405682e504c2035c2058543134606ae220876481af170415182e511362f1405680090396151c49f84f50f4502b644c8565031a226c2e082a3015a210c07282e505be2f140af8313171e241a056c40b190e210444c85650ac6063444d85c1054607cc16589fd05ca291c16f814704ee03c405680d704ae0ddc0d58c07078a253c1a34277916203ac4d4885b0ca2275a06bc2a30b820b9444d8bc504ed02b605683790936035a13bc547011909ae49084f912c1092612487c084d3204c1b48764818b0a8c06240a988ee170c68982f1015108d629d8bcb00f9021611a80851325099e198876484b710ac0c6425789061e4c58342518b3a155a125ccb5044d08f600d8c9b153108d6044808f126508c648e849911f1086e1a881048413011401b836883f3101c01c888c831b09fc0c641f782fa25f20f8c44d0ec9005e1e2801683db136c26341e989721d920eecce1178a087a0ecc46903360c1413b416b833605aa0c3c24d030d067659d84f9156d064e22d83ff0d9506360c685d90f4506362ec81b3001205be1268bc502dd05ee21f876482e315a469a883882d7065c3884169958224e20b3c75d056623440e0827c82cb0a9c2d78c5282c715ec0ce4161818605760cd827904d2)))) (q (q (q (ReplayFast.packedGroup 6 0x16a42d680cd116200b42c2800104ca10d4568402d805a0692066caf9056a24e2064caf9056a24e44588af9030e0ad449c855b15e6269c5328afd15e61f9c56885510a562bfc15684e303f6070400481bf0216115a05dc05b084a001429d82a30022067c05d403f800a0a7c20084070ae20f641ed86c7063607e401f814101e6097c4218daf03c607aa062c0190187326c0f28446814f01e403a807b075e029a05dc29f0e4502b6212805a80df03242ae406780b611d420e85bf04fa03ec074820a809f016c2128005107209f402b4003868e016a000c05b04fe000c000800f80de1e8a001c16f0003016c00080bb086e226c289800304b61b2c3c386f70f5a0c140b0400380b6000c44d8513086e003c05d848f0d961e84182815c801f016c05d848f0d9610dc00740038002000a007c5fd0f11000e05d86ef01861df2000c12900060f14000400384b6016a000c05b000204a405d8003062e138c05680cc8007016c15285c105ca000409485f7016d000602d804f019a0a942e082e500060b7c000820500ce04c409a80f102be23dc14c831280030334027812900020f1405d800f018a0c5c05b400f80b6033405d818d054a170416f804f001e04a400083c50006338414689070b0e0c0405b404f80b60a942e082e5019a098409482df031a03ac458804f02760504106828f02c9033602d825b020a016c15285c107cd003e02d800f0b820a9416f80cd1b5e03c209dc8b10f3104a613c805a81bb04ec26c40cb88fa1baa05dc28700b5029e5f8801c8117016c5d981b7050a270a018c93514f60734566401380b6032c1e2400580b616ac0098b6f0b22158c23c818d000a116c3a6843518b5004e02d808b053a004c0c68479022e11d4018401380b6022c23c847508b60634009800507b60fd41fb80a7044229b42c940a781e6036c1cc83688027016c2d5808b0b2a158c00983fd06ba03e2045c05b011611e423a85b30b5e06341e280dd000a0fd405380ba81bb016c2d585950ac615942b080a705dd02ee1348221005a164a053c5af0b66022c23c80a7002600141fe84e3025203e2053c5af0ada0f6c1ec83f5034213b2045c5130116029c02d818d0e99029e02d811708ea068c0c680a7078a0994192847d086a2b9a053c4750b56016c3d6871d014e05cc0ea408b80b6045c23a84cb08f20634018c45b01162222002c0050026045c01880bb00b616cc2d2818d0352060c363817d02fe08bc2bd858901ba34ec66f82e681bb1ae4110836e8177016c002801307fa16ac01880bb027a1fec110888f00e20374079413d80b6001400985ab0b5e16cc23a83fd006202ec0c68593044e03cc3748c9901bb036c675816306de162426484c68177016c2d985a50b5616bc0c68565054216440d4812901e602e406d8071193201741a0403180b616ac2d785b3000a004c1fe85a5061a00c42b28c9b0542164413884e3017204a4079403180b616ac2d785b30026029c0ee829d08ea084c0c683fd022e07b441581f10a86088403a85510e120f74167828901ba04f401880bb0716271a144c1a300be04f43d141ed80b616240f6401380b60ffc2d985af1072100c45e818d00260d9411f86e904961fe4113423f80b60a741e240139072064c20184e70025087e02d818d0e722c5a022c0e903e100ee0748268802722f4009822104d1004e02d83ff0b5e22f400285b30d3a06341a0823f172e09a2002c05b031a282c2d785b3000a0c442018035008200ec1a08225047e1f241344005941611d40028403006a0a22002ca0b08ea0f1402d8a0b008a00fc1a0803907fa0c5408b847908ea116c0078013031a32642578d05090a173c10f80050bfa1bd2002c47d000a0e140cd86ec800b001459b838b13710a4659b82b512ad0a26021801684fb016c2df8c9f19fa047213bcc0f12d909ae12581f884bf15c436d856b1711032621183d91692032415b41ad927606b457a401d80ae007212ac22f00ae060a11dc077174d046602b81170846082c1ff83090232049211ac3d50bde2402097ca0f02fa145a092c125103e04ba0cac8e7032a279a08cc0b102321bcc41b422f802a09b45c8817f0db63412045c5d30e36022c16841f5932e0ad40fa4137932e07d409b8976843f127446b813707d907be57981ad1271047625680fd1975003602b800d024a20e408e8c88835711845be40978162341203ec5c70bd1019e17282ed012e085c03340078a2601f402d857b1566084c289805b00fa15ec55987cd000e15b462b8506800f07bc03e805b03560d4c28981630b5615ec55987cd1476058c2d585a10a2615ec3ec84c5097a0cc4003818b031d07be289805b00fa15ec55983c48357144c02d807d0af62acc18883c4803b045c00e407d835601f409e81ab061e34a20d5c1ef042606ac0f782130a260d5c1a983990f9a06342a582c7043e1ecc3ab82b3037a0af210fc18d07321f3416387c9037a145431982b30eb1084e18783c48417015c08b840083df07bc1a9830f0a2634a44f780c104fa16fc23a820b0d221d5a105c27d041614543ac420b8a2627bc06085bf08ea1a420f7c1ef0b7e09f43a8847b027a059c3ac41ef827a01f2024c32f009101ae197806a80cb0cbc03241d986461d920dcc2ff0ec906b619b8764834f0cf43b2419586861d920c3c33f0ec904f628c87648277) (ReplayFast.packedGroup 6 0x40e2c4805a81e315ec02d40ef8842016a075c0010dc5039600082c081c700043ab40e180020afa066c0010eb102fe290805a816b149402d40b380020992055c52700b5028e2c7805a8127165c02d407d8b2a016a03dc0010e0901b6000875480ab163402d4051883a016a024c05b007a34f4488892f039e256429280810516016c000800f0a4a06fc10e81bb0032249c4978a8101be19fc6a48123025a047c02882c1037a23ac47a895b128601dc03d838101561f4c245839e808f03a4007404392b224740e4892e807b016c007852701d200f2005c05b008e002c01ec42d06dd008e00084cc801700f4010806d00b600042928527001e162c2c4858f0016037c0498a9513e628c41328089028e02cc198804300fa008c02485df0bc23004613805501461a5202ac05b0112003c2c5800b008e01545408133026a085c176405580b607cc007858f133a0154091891704d102ce0008a9504ca07cc044800b016a02cc2618211041e0bb44ce8005003e285c024812310a102ce0008a9504ca07cc04484af1932002c03e80230092177c2f08c310c4e309c05f8a8f016605e4274828303c22d8c11b8abc817f07cc10282070406267417680550246049c50e8d05024102ce555857103e62a3c22381791b2a2f9450e80bd08a22d8c66d8ab88127016c2928527001e16240058bc51a7a047c183824d037a29d44fb88bf15d208a401181530092177c32a87ff07562b8c17c8ae6811f040c183407d94d22f1453a406d80b60004292806d03661d62036c03d03861b8201ec1c7004200f4036805b053a003c69e800b008e074c55d858902060cc2036c03d0042074c0e68a8b14d2016c292800f0b12002c18380470205010e02d800f0a4a162421083e300160c1c5348ab7004601aa01ec021007a01b4021807d00b600640e981cd1516149c18f407d80b600f40e981cd151601f4534406d80b6011c2168268807b00f401040298052016a01ec05b001e002c0e9803d00da2aec014c5890a1e0604014406d80b605f469e84dd177615ec05988a2807b003c023803d01da0dc201ec05b001e011c2c782688043016c00780c90042163c29380cd007a08240d4403d80b600f44f0809313a603340648021001e02fc2c4806d100e005400c818302fe274407088e706ba0f844ed89c513ca3354047814b074e09da070c0cd02fa03844e6403d8126274c06680e311ce00f40be81c7139900f602d80c90042149c06683730352212c01e8d6d13b5038e02d80cd0192008429380370352016c0648021019a14940bf89d10a66151c4f440e181ca024e000805b0192008429380cd05f6149466f89e9012608044e884af0a660e044f040cd939203344e9805b0002032401085250a4e337c0cd805913d1033602d89c901920084292800f017e07340e088e7139a0d740df89db13a208ac07189c5137a023c66e814702aa27a2049c00100b60324010852704ca274c20681a503362722040c00103361032010c0010042059c3a6402180b6279c064809313a6008404089c5092610b44f140818f421454040879c812707240e981cf139a239c04989c881030cec02d406d80b60324210820b00da27bc0d1826313c901b602d8001100e032421080050802158c2b68571080e0c44292808100da003c06689d306ba239c2c58435039a08644e440cd90c62f1435d83388103016c0648421000a101c1ae88e70102007c4f183e300d5032602d800f0192279c2c7858b017e033415a88e711621f9407189c500da01c403a89bd01d60014105840119e217ec1ed84851a0a27944e0849301c103ae02d80c913ce02fc15a88e7019a1f9c4e98039139a07f40e089c88073016c3f280730072055c0de8521138503960e389d2819b016c06489e7017e156c4ed40c98a26003c0ca818701de278a010c05b019215ec46480010042322c0ca40218002016c06484bf0af6279c13284af0a76268c010814511ce072c5d989cc8193000406488e713ce099429d864b03962732064c0010192279c5cb8c8b013609942578245048627345e789e913b213d406688a3022a1cb2066cc0500b503260008195059214ec13240b78cfe016a045c0010e9900a627182f6801f003c53e819b005101f629281ba8053016c014807d0a4e1494045805915fd022e02d8001005201f4292800f14fa337c56881c119ba002203ecafd0002003c53e81cf03a20714568893919160022007c05b00521d3c007406b80921924035400f9776003a017c1b30f4500a6014802f00fa07bc271817a80fb0324045800901ca03ac45880cd13f627544d38a4315a202940138147045a01f436681d90e5101f604581af001100be02d80290192109437881a515e607cc05b82e901ca03ac458803713f627544d38a430352029401787f702ea01f2045c05b005203240be842b036e2ff403b807b049e2bb42458aff0b6e2bea014ca7d032e1c4c014805b01160a1453e8253038207340048939037e31da014c00100b6022c0648a7d032e1c4c29d842b0f3a0a143d1874d084a102456882d3095e2d8c3778aff054e13e41ba8028811729f40b58a7d01162b44078821d19c2070400440f19162073449c408b80b629f40648425019a24e40e8816915fa00242958241011607ba066c001019203945cb8c8b0486183a064c05b000203242bd85790b2a)) (q (ReplayFast.packedGroup 6 0x5742d9811b029500ee03189bf130a00ec4fc406384f62a5c4e7803b133d016e0008095013a012c4ce827b1305012e000809d0192009c09581490002026c04e817514be01246aa80a50d9a18bc0dc861f029a2b72024ca0d0ab6281a010c07100e6038400b80130002027400c8021017e0c740af802880832c944ee8adf14a626cc01dc39b0256012a014c029162a099c58640298bde156c58540218002004401d8017002a004c074807100e6038404a809d00ea00642a7852b102a00a40ae8969016e297c08d810709da00842e7817f030e1a0c2f780c90dca2c2a014c07300ea01c4070848b005100ee00080110026027403a8071002a036c07a80d5016e122c01d40178026000404e8a5f018d004e0388001002601d404e800502ba122c00e805719120ffa009c013002d00ee5db8029843e1e7200bc001000a005c04e8095080201c42fd856b0042057423080ff0022055c0658029018a057c2ee40298b3e18b431d86cf0b7231e422b4021893a17bc1f640178d8e00142038013818206aa000c021003200440ab80c30026001464d80710002053c10d8cb10b520102000c011002a00a440a800102ae008400c80c30026001401d8c9b0b3a01c400b8105023a015c1758103021100a6014852b0001011e00c8011018614f40a74043820a12b200bc3c500c5004e00080290a56008403880150022205452f8269013200f400984ed0b5e0f1400b8d4500830474089401794be004400a8815002613b42d78021000209a401e83c5095a16c401d80110032055c3bb8ca1030a034c081878c802700840008a5f04d200f42708013002e055c00c80110042326c0bf801500e221e425680010b3a0a6c3f780410305005e52f80168083040c5f9403d820a0f1201dc021002202cc0ab80c4800300a4039801903d201c452f800503e202641e28105095a07c41e2800103d2001c0c081bd185206d405082b511da09ec49040218052008403a80730a9e2edc0de802f82be0b3a010c03b00e201d400a803d0086036c24580f30f3a0084060802f092a0102021c03b078a00f60388019020a00f4002811d00ae18c4092403d807a01c403980e1013e077c52f815102ca05e4073804304b2040201eca5f04d100ee295802982ae00f401d80bf0032004401480c30a7900a601d80bf0032004418d80f1007a16a403e85af00ea09a41e284ad005202f40438015002233dc0bb804f01a900a601d80bf0032004418d82690132027c0ab8151007a16bc2d180f105e2062c0c183ff00520874021832d00b60b340b4403d807a00ec05f8071008e270c06b80050e5e03ca023c07100e609a404f8099008e092c14f80e102b1011e1348099013e00f401d80bf00e6055c0a8804702fa05e40cc8049034a016e29b82b50ab6243a024cce1176607d2023c1570ae2005400885f900e60064423813d19c2068414d8d3f0b5a16cc3f784ad0789010e49682b515bd010628981a700b500f600a80110bf203c403a80730032055c45282f10a9a04f201dc0f1002a00442fc807500e6153428340218522069c2f7895c8017003c010800b01d203b401d8105016e33c44a7826880771e74017c03d0efa00ec005800f004203a407681f1005e003c0818021001603a42ea83f90086010415a8910808300841fc800b0116003c08180e900820ad42ea8901125e0704166891d0652250a020c02107f2002c045800f0206037c07485d504a60cd415a88eb046209d413d86de8077003c005802101d203b40f881030baa25540208b2500760fe40218a87039a070c5728335156d010e27183308083003c01080ed05fa00ba01ec00b001e008407480ed03e20f8c137895504d200ee0fe8a87039a070c5728ab719022f1405f89c2805f00ec007402982ca0c140be400b80160124014804701de24741b780b5005d00a6010800f01d2055402480210016023c48e859d050600f40078043125e070448880410ff20bec5e081a50052285c11e817502fe2534091812d124e1b64470408f80160714024891d0042003c06f81e1011e23aa0aac0490042002c0078047123a037c47580e5011f09ec4a14047808e0082024c021001e03a4010800b007a003c69e85d5122201240aa892f039e256408180b5011d074e155821c82ab012401e8d3d04822f1467081d30269012601e8049178a02d407882411a7a33840aa81d38b5216b405981d304490006000876883db0004162405b846a016a06cc0d900b5053e0a7805a83d71fa402d4101800204020f1c00104a10426084805a81f703ec02d4159800205620bbc00102ed0786000868a83bf0dd402d40ff81fe016a0eec0010afd0766171805a83ab16f402d41d38002077a0e8c001096d072e00084ae838f000421a41c5800232620dfc57900b506de000896a835f000435b41a180020a4a0cfc9ef00b5065614e805a831b110c02d418780021b720c0c7dd00b505f6000872a82f70004396417980021bea0b7c001172d05a600085d282cb000415741638002337a0b0cab300b5057e000873882bb327c02d415780021c220aac78100b5054e390805a8297000425d414580021d1a0a0cc7100b504f6612805a827720f402d41358c16016a099c3cf00b504c62cc805a8253182402d4127885a016a090c42b00b5047e5b7805a822b164402d410b8b16016a082c5bf00b5) (ReplayFast.packedGroup 6 0x14423a8043033e101c5a68cf7175e012a01bc0030f3900ae00781350f4600ac001854108d62eb2015c00f026a039401b879d078603bc0028355080e010416c805706c60f8c3a880d90052047405e8ccd028601dc0e2854b0b020194015867913d627b44fa8189140900ae03286770cbe30042f2886b11e2010c05e8a130056287a01bc0ef000a003c1f181150ac628ec1ff8041000e0d5c58e8a031292293c0328089028e19dc0358c01181900c624d87d680330144072800f08ea03f40b8803506aa0cac007802e802f288c0a8400f805216ac01c806f003200440ca800f006e0414018803d009a008c43680c306de05bc122850b002d013601e85ab007216a42d6806f002206540078037020a00c4125862500ba0f2c0a9810d00ae0a042a3804d006e04143ce80d1020a00c4123849509260672026c037020a00c4054804d02e6072402f404d8a8e04140188a37146628c451a8491180500f62d580390b5216b40378019002200c403a8079035e072c061824b0c62146c02e4039807a16a42d680290b5600dc01881f1001200e4458826a808b13ec3d94009808a0022025c1770011012608880088083037c004403b81d2002201bc10b001100d608180088067028c004403180aa0022017c0ad000a057407e827d0792015c0008a56805b0024056800506ba04fa014c0ad005a204402b80d9005201ec017806c805300b406c81c7006200a438e40318e2600b4056881100ae00be22e869a805b1c4c017802d01d631e42338634805f1c4c017806d18f2041431b8671006204d40ca80cd096a038a018c713005e31e431b8665027219c4036810501d6065c056800501660184033804f08da014c17e81ff072a03740eb83bb01c607c42718136805f1c4c016c2590053065c3704021853e052a007c5ad0b523384097824118e607b2004c00900421e72004c00900420f14192800e8013049c0044021824200260168029005e012c01087a3038e2b54017804b09ee13cc0048cdd15ad00be01080b2805b0084059802d0042071a016c04915a500a60558021034a02cc0b581c714e5009e0028400804300c40138021005a00a403c81cb01b61e343b580ab178100a60148033005e00b401080270062012c3c6876b015600d45e082570a9d00d60048091008205ea019c02f005a210c010825d004e00c414f82950ae2159405c809301b603e405581c506621e32017c02d108600840d7815711ee03941248298805b008407b4029804207145f94021804e012c0188021038a072c0b1809b03c2350c014802d088e1594136807d012607740558980805b002401d8cb70f4500a601081c50396026c6a181e10096058c01880290fce024c00b8565088d00a601380210422063404d8033038a072c0b78215042e00a4016804d1ac100b609d805c805308ec65d810503aa041c185402180420414013803706c600a40168341096500b6082809500660d1402e4021804e00dc055802f004e00dc1ae83630052012c018800507fe101c01a853901ca00b42a38020806f00a401886d2805300a402580310a8e02343d14029806e009c055835d035200a42d485ad020a092c04a802701560174026c141005f1b2c02c4029806e009c05581a902fe0d741b18029005e0d1402685af0b66088a026c02706c60d74259802e807706cc0bd402f80fa158c0c9802701560162016c02d001e221424c879c80530134013c04b004e22c4014802f020a04c407d81070682150c2fa807100ea32ec2554029807217dc5ab807d023e1584119852a804f00a400781d10096009c01d852b09c600c43c6403b826200ba018c05b19c2018c01880f1037e01f40fb85168063016c0318ce1037609345dd8cdd0022145c062811f004300840af8a7b0062066c01d88b080c707140e58c8480b733840a180f1037e01f42d485ad036204ba02cc5fd04e6038a013c027035900e60e58038809703c409480b500fa041401740498bde156c15a800f159e2ebc4944041801213e4034402f805a17bc024402d805e04a405a8041005a01261e2800e805b03c403e85ad0b5204a405a81bf00522b4c458802d14fe089c0404041805e04a405a80f100fa072c0db800f005200e604d85f711620772017c03902ce00ba01dc0ab00b100be01c8b0110ea003c066806d005e2c0c0a280ab02b6038a01cc7a30a8e11ec4ff824d10f500be2a384f3160900a62f781a71275009e2ad82b5126d00860af8af0802f03940174013802e17bc009401792860ad458a4013834e2512000c01300020274014801714b6156c52f8a50802f000404e8013004200ec01480c9002e009c008807300e23534141807f02ea012c0958039162a239450685f1159605fc4018a8714421aac5b94039802e000404e8013004200ec01480c90256009c0388d4d14be01240a380a5192e020c303826f0e31005e000809d005202544c780210506004c01d80c9002a01c400c8011193626dc6a68983192e181c5fa82b9130e005c2ad89b1063a138c01c8815031e016c40189aa805301c46a68028807700540388001013a00640088c9b00c603540ab821a805300ec000809d0082055c01440418026297a01dc03b0bde004c1338a5f14a500ee00a80130022000401082a900e2027400c8c9b00c6086c06a80170bde026c04a8267013a010401c803a80c7))) (q (q (ReplayFast.packedGroup 4 0x29c00b800101de0dba008c0150021005e05681f0802b002414f80288023003c004800102da1594005400d8002003c2b1800b815a0452000c00b005a0002005c033000a00d4004859d001600a414f806f0022005406281e51b5e15bc12a825f05b2055c01181d2801700cc0028013001e002c01782fb0019002e0198005002600a4004803f01820f1400b8325001500360198005002614ac0148009001e00fc06784c5006a09f43a88d230dce0034069821c802f00cc00280130a26233c3d6401380121674007802914c602ea000c0ad000a00ec0fc840700022992004c0170012004c24781a300ae054c08c4013801203bc002801701ca004c0af8b1700320b6423e80568027002400b80e502be03bc1f18b17163629340098947011200641aa8b0f004a01aa00ccb17000a003c08a80190ac6001c1ff401381de0014007836306ae1c5408a4009815a003c0028013022a158c2008009001e004c08a80050ac60ffc00b848f01ca00c4003815f00330b5458e4013800a005c24780e502be004c0d18b1700320124079849b0e5d006600c8017091e057c072801303462c5c0ed81e3006a08fc0574013802e123c072820b00760f140094019800a0394203803b02b1005e0af802b01ca00dc3ce80510072005c51180070032252415a8b1c8073) (ReplayFast.packedGroup 3 0x144006883900221b1c3fc4011800a00440028475001a014450580030002003c0f586b3033e00ec11c8028802307440014005801a0014056803b004d00160028001015a0f140f84005800203bc1b7800d01de00141ff83090802282c0088009002a01e40d7810f012e0004077800f022a01e42b280170011005600a80ef001e000408a856500120e6400bc0210051005600680ef000a0ffc18484011416065400880090162006c1cc83cb1a0a055c02340118002004400e801501de0db41848c2906dd0056008801d022e003400a8017003202b41ff4019847e319200bc00d080a08fc0ec40158002005a008c0010022)) (q (ReplayFast.packedGroup 2 0x60078001000603c40054003800200140cf800300a2003441c800702c2159423a8a0b0266003c07e8043001207ac01d80130d6600441e1830900520a7c0a187d9122a151c06181e70046064404280150a82011200ac001000601440068839000e0f8c4b089bb168a007c0354011800a11d40098001033e) (ReplayFast.packedGroup 0 0x116059c23d82730002116c36581210085))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26937 : (runProg 6 (evenMask 217) (s26937,get4 s26937 0) p26937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h35 h43 h56 h64 h76 h80 h84 h90 h91 h99 h102 h107 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4609 u43 43) u56 56) u107 107) u120 120)
  have u67 := (R (R (R (R Z4610 u43 43) u56 56) u107 107) u120 120)
  have u5 := (R (R (R (R Z4611 u43 43) u56 56) u107 107) u120 120)
  have u69 := (R (R (R (R Z4612 u43 43) u56 56) u107 107) u120 120)
  have u20 := (R (R (R (R (R Z5162 u43 43) u56 56) u84 84) u107 107) u120 120)
  have u26 := (R (R (R (R (R Z5387 u43 43) u56 56) u90 90) u107 107) u120 120)
  have u27 := (R (R (R (R (R Z5478 u43 43) u56 56) u91 91) u107 107) u120 120)
  have u38 := (R (R (R (R (R Z5722 u43 43) u56 56) u102 102) u107 107) u120 120)
  have u53 := (R (R (R (R (R Z5811 u43 43) u56 56) u107 107) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5815 u43 43) u56 56) u107 107) u120 120) u127 127)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26937 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6128,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1103,Z7261,Z1103,Z1103⟩,Z2185,Z3415⟩,⟨⟨(R u7 Z335 7),(R Z6456 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z7529 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z2429,Z3735⟩,⟨⟨Z615,(R Z6788 u80 80),Z615,Z615⟩,⟨(R u38 Z1723 38),(R Z7763 u28 28),(R u38 Z1723 38),(R u38 Z1723 38)⟩,Z2644,Z5239⟩,⟨⟨(R u65 Z845 65),Z6900,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z5761⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6220,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1125,Z7388,Z1125,Z1125⟩,Z2282,Z3472⟩,⟨⟨(R Z386 u80 80),(R Z6536 u28 28),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u126 Z1536 126),(R Z7592 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2482,Z3823⟩,⟨⟨(R Z651 u69 69),Z6816,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1764 u102 102),Z7794,(R Z1764 u102 102),(R Z1764 u102 102)⟩,Z2694,(R (R Z5304 u56 56) u120 120)⟩,⟨⟨Z909,Z6969,Z909,Z909⟩,(R u35 (R u7 Z1990 7) 35),(R u126 Z3195 126),(R (R (R (R Z5804 u43 43) u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6292,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),(R (R Z7445 u28 28) u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2319 u61 61),Z3575⟩,⟨⟨Z440,Z6660,Z440,Z440⟩,⟨(R (R Z1601 u91 91) u127 127),Z7630,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,(R u121 Z2541 121),Z3875⟩,⟨⟨(R Z704 u80 80),Z6848,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u35 Z1827 35),Z7848,(R u35 Z1827 35),(R u35 Z1827 35)⟩,(R u63 (R u53 Z2836 53) 63),(R (R Z5569 u56 56) u120 120)⟩,⟨⟨(R u20 Z971 20),Z7063,(R u20 Z971 20),(R u20 Z971 20)⟩,Z2061,(R u126 Z3303 126),(R Z5972 u80 80)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z6368,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1222,(R Z7485 u80 80),Z1222,Z1222⟩,(R u62 (R u38 Z2356 38) 62),Z3647⟩,⟨⟨(R u76 Z576 76),Z6726,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1656 u80 80),Z7710,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2599,Z4983⟩,⟨⟨(R u71 Z749 71),Z6883,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1862,(R u121 Z2955 121),(R (R Z5673 u43 43) u107 107)⟩,⟨⟨(R Z1044 u5 5),Z7158,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R Z2131 u107 107),Z3352,Z6036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6168,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1107,Z7270,Z1107,Z1107⟩,Z2242,Z3425⟩,⟨⟨(R u7 Z339 7),Z6476,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z7558,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,(R Z2451 u127 127),Z3756⟩,⟨⟨(R Z623 u5 5),Z6794,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1740,(R Z7768 u28 28),Z1740,Z1740⟩,Z2661,(R (R Z5268 u43 43) u107 107)⟩,⟨⟨(R u65 Z853 65),Z6928,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u38 Z1925 38),Z3106,(R (R Z5776 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6236 u80 80),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,(R Z7408 u80 80),Z1129,Z1129⟩,(R u76 Z2286 76),Z3519⟩,⟨⟨(R u1 Z396 1),(R Z6568 u28 28),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1553,(R Z7596 u28 28),Z1553,Z1553⟩,Z2497,Z3837⟩,⟨⟨Z657,(R Z6829 u28 28),Z657,Z657⟩,⟨(R (R u35 (R Z1789 u3 3) 35) u43 43),Z7813,(R (R u35 (R Z1789 u3 3) 35) u43 43),(R (R u35 (R Z1789 u3 3) 35) u43 43)⟩,(R (R Z2714 u84 84) u120 120),Z5513⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6999 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u35 (R u7 Z1996 7) 35),(R u126 Z3201 126),(R (R Z5829 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z6308 u80 80),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u71 Z1169 71),(R Z7456 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2328,Z3613⟩,⟨⟨(R u76 Z470 76),Z6684,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1605 u91 91) u127 127),Z7674,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R Z2556 u117 117),Z3879⟩,⟨⟨(R u7 Z713 7),Z6854,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1831,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z5614 u56 56) u120 120)⟩,⟨⟨(R u20 Z977 20),Z7090,(R u20 Z977 20),(R u20 Z977 20)⟩,(R (R Z2079 u102 102) u120 120),Z3318,Z5988⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6400,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z7496,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u62 (R u38 Z2365 38) 62),Z3689⟩,⟨⟨(R u76 Z586 76),Z6756,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u35 (R u1 Z1663 1) 35),Z7726,(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,Z2608,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R Z779 u12 12),Z6887,(R Z779 u12 12),(R Z779 u12 12)⟩,(R Z1866 u99 99),(R u121 Z2959 121),(R (R Z5684 u56 56) u120 120)⟩,⟨⟨(R Z1070 u69 69),Z7166,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2151,Z3372,Z6052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6184,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,Z7288,Z1114,Z1114⟩,Z2259,Z3443⟩,⟨⟨(R u7 Z343 7),Z6492,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1490,(R Z7578 u28 28),Z1490,Z1490⟩,Z2459,Z3776⟩,⟨⟨Z632,Z6801,Z632,Z632⟩,⟨Z1753,Z7783,Z1753,Z1753⟩,(R Z2665 u99 99),(R (R Z5279 u43 43) u107 107)⟩,⟨⟨Z864,(R Z6942 u80 80),Z864,Z864⟩,(R u38 Z1937 38),Z3118,(R (R Z5790 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6252,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),(R Z7418 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2297,Z3563⟩,⟨⟨(R u65 Z418 65),Z6588,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u27 Z1558 27),Z7604,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2505 u80 80),Z3860⟩,⟨⟨Z687,Z6835,Z687,Z687⟩,⟨(R u35 Z1819 35),Z7837,(R u35 Z1819 35),(R u35 Z1819 35)⟩,(R u53 Z2731 53),(R (R Z5542 u43 43) u107 107)⟩,⟨⟨(R u27 (R u20 Z922 20) 27),Z7011,(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,(R u71 Z2013 71),(R u126 Z3208 126),(R (R Z5850 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R Z6328 u80 80),Z247,Z247⟩,⟨(R u71 Z1175 71),(R Z7463 u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2339,Z3618⟩,⟨⟨(R u76 Z481 76),Z6708,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7692 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R Z2581 u54 54) u58 58),Z3883⟩,⟨⟨(R u7 Z720 7),Z6861,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1837,(R (R Z2877 u117 117) u127 127),(R (R Z5629 u56 56) u120 120)⟩,⟨⟨(R u20 Z986 20),Z7113,(R u20 Z986 20),(R u20 Z986 20)⟩,Z2083,Z3323,Z6008⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6412 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z7508,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R u126 Z2380 126),Z3703⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z6770,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u35 (R u1 Z1674 1) 35),(R Z7740 u28 28),(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,Z2613,Z5031⟩,⟨⟨(R Z783 u12 12),(R Z6891 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,Z1870,(R u121 Z2963 121),(R (R Z5699 u56 56) u120 120)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),(R Z7217 u28 28),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,Z2164,Z3378,Z6080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6200,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1119,Z7312,Z1119,Z1119⟩,(R Z2268 u12 12),Z3449⟩,⟨⟨(R u71 Z364 71),Z6520,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1498,Z7586,Z1498,Z1498⟩,Z2472,Z3783⟩,⟨⟨(R Z646 u69 69),(R Z6808 u28 28),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1760 u102 102),Z7790,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u20 Z2676 20),Z5290⟩,⟨⟨(R u20 Z877 20),Z6957,(R u20 Z877 20),(R u20 Z877 20)⟩,(R u7 Z1981 7),Z3123,(R (R Z5796 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6272,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),(R Z7436 u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2306,Z3569⟩,⟨⟨(R u65 Z427 65),Z6620,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 Z1568 63),Z7624,(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u57 (R u53 Z2518 53) 57),Z3866⟩,⟨⟨(R Z700 u80 80),(R Z6843 u28 28),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u35 Z1823 35),Z7844,(R u35 Z1823 35),(R u35 Z1823 35)⟩,(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R (R (R Z5556 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7031,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R Z2024 u99 99),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z5956⟩⟩,⟨⟨⟨Z290,Z6352,Z290,Z290⟩,⟨(R u20 Z1193 20),(R Z7476 u80 80),(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2346,Z3635⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),(R Z6716 u80 80),(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨Z1650,Z7700,Z1650,Z1650⟩,(R (R Z2586 u54 54) u58 58),Z4931⟩,⟨⟨(R u71 Z742 71),Z6876,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1858,(R u121 Z2950 121),(R (R Z5644 u56 56) u120 120)⟩,⟨⟨Z1024,Z7140,Z1024,Z1024⟩,(R u121 Z2117 121),Z3333,Z6024⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6432,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z7520,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u126 Z2393 126),Z3727⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z6780 u80 80),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u65 Z1703 65),(R Z7759 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u35 Z2632 35),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R u1 Z817 1),Z6896,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u53 (R u38 Z1879 38) 53),(R u126 (R u121 Z2997 121) 126),(R (R Z5755 u43 43) u107 107)⟩,⟨⟨Z1082,Z7244,Z1082,Z1082⟩,Z2171,Z3386,Z6108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6136,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1104,Z7263,Z1104,Z1104⟩,Z2186,Z3417⟩,⟨⟨(R u7 Z336 7),Z6460,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1447,Z7540,Z1447,Z1447⟩,(R (R Z2448 u107 107) u127 127),Z3739⟩,⟨⟨Z618,(R Z6789 u80 80),Z618,Z618⟩,⟨(R u38 Z1724 38),(R Z7764 u28 28),(R u38 Z1724 38),(R u38 Z1724 38)⟩,Z2646,Z5241⟩,⟨⟨(R u65 Z847 65),Z6912,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z5762⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6224,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1126,(R Z7398 u80 80),Z1126,Z1126⟩,(R u76 Z2283 76),Z3475⟩,⟨⟨Z387,(R Z6548 u28 28),Z387,Z387⟩,⟨(R u126 Z1541 126),(R Z7593 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2485,Z3830⟩,⟨⟨Z652,Z6817,Z652,Z652⟩,⟨(R u35 Z1766 35),Z7796,(R u35 Z1766 35),(R u35 Z1766 35)⟩,Z2695,(R (R Z5310 u56 56) u120 120)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6978,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u7 Z1992 7),(R u126 Z3197 126),(R (R (R (R Z5808 u43 43) u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6296 u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),(R (R Z7448 u28 28) u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2320 u61 61),Z3579⟩,⟨⟨(R u26 Z459 26),Z6664,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1602 u91 91) u127 127),Z7631,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,(R u121 Z2542 121),Z3876⟩,⟨⟨Z705,Z6851,Z705,Z705⟩,⟨(R u35 Z1828 35),Z7849,(R u35 Z1828 35),(R u35 Z1828 35)⟩,(R u63 (R u53 Z2839 53) 63),(R (R Z5574 u56 56) u120 120)⟩,⟨⟨(R u20 Z973 20),Z7064,(R u20 Z973 20),(R u20 Z973 20)⟩,Z2074,(R u126 Z3306 126),Z5976⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z6380,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1229 u84 84),(R Z7486 u80 80),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u62 Z2360 62),Z3651⟩,⟨⟨(R u76 Z580 76),Z6732,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1657 u80 80),Z7718,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2602,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R u71 Z751 71),Z6884,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1863,(R u121 Z2956 121),(R (R Z5674 u43 43) u107 107)⟩,⟨⟨Z1051,Z7163,Z1051,Z1051⟩,Z2136,Z3353,Z6040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6172,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1108,Z7279,Z1108,Z1108⟩,Z2253,Z3427⟩,⟨⟨(R u7 Z340 7),Z6480,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1475,Z7559,Z1475,Z1475⟩,(R (R Z2452 u107 107) u127 127),Z3759⟩,⟨⟨(R Z625 u5 5),Z6795,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1741,Z7771,Z1741,Z1741⟩,(R Z2662 u99 99),(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R u65 Z854 65),(R (R Z6936 u28 28) u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u38 Z1928 38),Z3115,Z5777⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6240,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),(R Z7409 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u76 Z2287 76),Z3524⟩,⟨⟨(R u1 Z398 1),Z6572,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u27 Z1554 27),Z7600,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2502 u80 80),Z3854⟩,⟨⟨Z663,Z6830,Z663,Z663⟩,⟨(R (R u35 (R Z1790 u3 3) 35) u43 43),Z7833,(R (R u35 (R Z1790 u3 3) 35) u43 43),(R (R u35 (R Z1790 u3 3) 35) u43 43)⟩,(R (R Z2715 u84 84) u120 120),Z5515⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z7004,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u7 Z1997 7),(R u126 Z3202 126),(R (R Z5835 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z6312 u28 28) u80 80),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u71 Z1171 71),(R Z7457 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2332,Z3614⟩,⟨⟨Z473,Z6688,Z473,Z473⟩,⟨Z1606,Z7678,Z1606,Z1606⟩,Z2560,Z3880⟩,⟨⟨(R u7 Z714 7),Z6857,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1833,(R (R Z2874 u117 117) u120 120),(R (R Z5618 u43 43) u107 107)⟩,⟨⟨(R u20 Z980 20),(R Z7097 u28 28),(R u20 Z980 20),(R u20 Z980 20)⟩,(R (R Z2080 u102 102) u120 120),Z3319,(R Z5992 u28 28)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6404,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7497,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u62 Z2367 62),Z3691⟩,⟨⟨(R u76 Z587 76),Z6759,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1666 1),(R Z7733 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2610,(R (R Z5022 u43 43) u107 107)⟩,⟨⟨(R Z780 u12 12),Z6888,(R Z780 u12 12),(R Z780 u12 12)⟩,(R Z1867 u99 99),(R u121 Z2960 121),(R (R Z5690 u56 56) u120 120)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z7179,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R Z2157 u58 58),Z3373,Z6056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6188,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1115,(R Z7298 u80 80),Z1115,Z1115⟩,(R (R Z2264 u12 12) u43 43),Z3445⟩,⟨⟨(R u7 Z344 7),Z6500,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1495,Z7579,Z1495,Z1495⟩,Z2461,Z3778⟩,⟨⟨Z635,Z6802,Z635,Z635⟩,⟨Z1754,Z7785,Z1754,Z1754⟩,Z2666,(R (R (R (R Z5282 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u26 Z869 26),(R Z6944 u80 80),(R u26 Z869 26),(R u26 Z869 26)⟩,(R (R u38 Z1945 38) u54 54),Z3119,(R (R Z5791 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6256 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),(R Z7419 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2300,Z3564⟩,⟨⟨(R u65 Z421 65),Z6592,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z7621,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,(R Z2506 u80 80),Z3861⟩,⟨⟨Z695,Z6837,Z695,Z695⟩,⟨(R u35 Z1820 35),Z7839,(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R u53 Z2735 53),(R (R Z5548 u56 56) u120 120)⟩,⟨⟨(R u27 (R u20 Z926 20) 27),Z7012,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,(R u71 Z2018 71),(R u126 Z3209 126),(R (R Z5854 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z6332 u80 80),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1182,(R Z7464 u80 80),Z1182,Z1182⟩,Z2342,Z3619⟩,⟨⟨Z484,Z6712,Z484,Z484⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7693 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R Z2582 u54 54) u58 58),Z3886⟩,⟨⟨(R u7 Z722 7),Z6872,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1855,(R u57 Z2945 57),Z5633⟩,⟨⟨(R u20 Z989 20),Z7123,(R u20 Z989 20),(R u20 Z989 20)⟩,(R u57 Z2089 57),Z3325,Z6012⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6416,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z7512 u28 28),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R u126 Z2384 126),Z3708⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z6771,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u65 Z1692 65),(R Z7743 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u35 Z2619 35),(R (R Z5033 u56 56) u120 120)⟩,⟨⟨(R Z784 u12 12),Z6892,(R Z784 u12 12),(R Z784 u12 12)⟩,Z1871,(R u121 Z2964 121),(R (R Z5705 u56 56) u120 120)⟩,⟨⟨Z1076,Z7222,Z1076,Z1076⟩,Z2166,Z3382,Z6084⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6204,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1121,(R Z7322 u28 28),Z1121,Z1121⟩,Z2279,Z3469⟩,⟨⟨(R u71 Z366 71),Z6524,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1499,(R Z7588 u28 28),Z1499,Z1499⟩,(R Z2475 u64 64),Z3789⟩,⟨⟨(R Z647 u69 69),Z6809,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1761 u102 102),Z7791,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u20 Z2681 20),Z5292⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z6961 u28 28),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,(R u35 (R u7 Z1984 7) 35),(R u126 (R u121 Z3156 121) 126),(R (R Z5797 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6276,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R Z7439 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2310,Z3570⟩,⟨⟨(R u65 Z428 65),Z6624,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1581,Z7625,Z1581,Z1581⟩,(R u57 (R u53 Z2524 53) 57),Z3868⟩,⟨⟨(R Z701 u80 80),(R Z6844 u28 28),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u35 Z1824 35),Z7845,(R u35 Z1824 35),(R u35 Z1824 35)⟩,(R u126 Z2816 126),Z5559⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z7036,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,Z2030,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z5960⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6356,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1196,(R Z7479 u80 80),Z1196,Z1196⟩,Z2348,Z3642⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z6717,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R Z1653 u80 80),Z7701,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2589,(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R u71 Z745 71),Z6877,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1859,(R u121 Z2951 121),(R (R Z5650 u56 56) u120 120)⟩,⟨⟨Z1025,Z7147,Z1025,Z1025⟩,(R u121 Z2119 121),Z3339,Z6028⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6440,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u27 Z1358 27),(R Z7522 u28 28),(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2401,Z3729⟩,⟨⟨Z599,(R Z6782 u80 80),Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z7760 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2635 u59 59),Z5222⟩,⟨⟨(R u1 Z823 1),Z6897,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u53 Z1885 53),(R u121 Z3046 121),(R (R Z5756 u43 43) u107 107)⟩,⟨⟨Z1088,(R Z7252 u28 28),Z1088,Z1088⟩,Z2177,Z3388,(R Z6112 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6148,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1105,Z7264,Z1105,Z1105⟩,Z2187,Z3422⟩,⟨⟨(R u7 Z337 7),Z6464,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,Z7544,Z1461,Z1461⟩,(R Z2449 u107 107),Z3752⟩,⟨⟨(R Z620 u5 5),(R Z6791 u80 80),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u38 Z1729 38),(R Z7765 u28 28),(R u38 Z1729 38),(R u38 Z1729 38)⟩,Z2648,(R (R Z5244 u56 56) u120 120)⟩,⟨⟨(R u65 Z849 65),Z6913,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5765 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6228,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1127,(R Z7400 u80 80),Z1127,Z1127⟩,(R u76 Z2284 76),Z3512⟩,⟨⟨(R u1 Z389 1),(R Z6552 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1542 126),(R Z7594 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2488,Z3833⟩,⟨⟨Z653,Z6818,Z653,Z653⟩,⟨(R (R u35 (R Z1787 u3 3) 35) u43 43),Z7808,(R (R u35 (R Z1787 u3 3) 35) u43 43),(R (R u35 (R Z1787 u3 3) 35) u43 43)⟩,Z2700,Z5511⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6988,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u7 Z1993 7),(R u126 Z3198 126),(R (R (R (R Z5814 u43 43) u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6300 u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),(R (R Z7449 u28 28) u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2323,Z3589⟩,⟨⟨(R Z462 u12 12),Z6672,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1603 u127 127),Z7639,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u121 Z2547 121),Z3877⟩,⟨⟨(R u7 Z707 7),Z6852,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1829,Z7851,Z1829,Z1829⟩,(R u63 (R u53 Z2840 53) 63),(R (R Z5578 u56 56) u120 120)⟩,⟨⟨(R u20 Z974 20),(R Z7077 u80 80),(R u20 Z974 20),(R u20 Z974 20)⟩,(R (R Z2077 u102 102) u120 120),(R (R Z3315 u120 120) u127 127),Z5980⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6384,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7490,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u62 (R u38 Z2362 38) 62),Z3675⟩,⟨⟨(R u76 Z581 76),(R Z6733 u80 80),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1658 u80 80),Z7723,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2605,Z4992⟩,⟨⟨(R Z754 u80 80),Z6885,(R Z754 u80 80),(R Z754 u80 80)⟩,Z1864,(R u121 Z2957 121),(R (R (R (R Z5677 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨Z1054,Z7164,Z1054,Z1054⟩,Z2141,Z3355,(R Z6044 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6176 u80 80),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1109,Z7283,Z1109,Z1109⟩,Z2254,Z3430⟩,⟨⟨(R u7 Z341 7),Z6484,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1484,(R Z7568 u28 28),Z1484,Z1484⟩,(R (R Z2453 u107 107) u127 127),Z3762⟩,⟨⟨Z629,(R Z6796 u28 28),Z629,Z629⟩,⟨Z1746,Z7772,Z1746,Z1746⟩,(R Z2663 u99 99),(R (R Z5277 u43 43) u107 107)⟩,⟨⟨(R u65 Z856 65),(R Z6938 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u38 Z1931 38),Z3116,(R (R Z5780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6244,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),(R Z7412 u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u76 Z2288 76),Z3531⟩,⟨⟨(R u1 Z405 1),Z6580,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1555,Z7601,Z1555,Z1555⟩,(R Z2503 u80 80),Z3858⟩,⟨⟨Z683,Z6831,Z683,Z683⟩,⟨(R (R u35 (R Z1791 u3 3) 35) u43 43),Z7834,(R (R u35 (R Z1791 u3 3) 35) u43 43),(R (R u35 (R Z1791 u3 3) 35) u43 43)⟩,(R (R Z2717 u84 84) u120 120),Z5516⟩,⟨⟨Z917,Z7007,Z917,Z917⟩,(R u71 Z2007 71),(R u126 Z3203 126),(R (R Z5840 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z6316 u80 80),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u71 Z1172 71),(R Z7458 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2334,Z3615⟩,⟨⟨(R u76 Z477 76),Z6700,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1614,(R Z7688 u28 28),Z1614,Z1614⟩,Z2570,Z3881⟩,⟨⟨(R u7 Z716 7),Z6858,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1834,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R (R Z5622 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u20 Z982 20),Z7102,(R u20 Z982 20),(R u20 Z982 20)⟩,(R Z2081 u120 120),Z3321,Z5996⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6408,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1279 121),Z7499,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u62 (R u38 Z2368 38) 62),Z3692⟩,⟨⟨(R u76 Z588 76),Z6762,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1668 1),(R Z7736 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2611,(R (R Z5023 u43 43) u107 107)⟩,⟨⟨(R Z781 u12 12),Z6889,(R Z781 u12 12),(R Z781 u12 12)⟩,(R Z1868 u99 99),(R u121 Z2961 121),(R (R Z5695 u56 56) u120 120)⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R Z7193 u80 80),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R Z2159 u58 58),Z3375,Z6060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6192,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1116,(R Z7302 u80 80),Z1116,Z1116⟩,(R (R Z2266 u12 12) u43 43),Z3446⟩,⟨⟨(R u71 Z361 71),Z6512,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1496,Z7583,Z1496,Z1496⟩,Z2463,Z3780⟩,⟨⟨Z637,Z6804,Z637,Z637⟩,⟨Z1758,Z7787,Z1758,Z1758⟩,(R u20 Z2670 20),(R (R Z5283 u43 43) u107 107)⟩,⟨⟨(R u26 Z873 26),Z6954,(R u26 Z873 26),(R u26 Z873 26)⟩,(R (R u38 Z1950 38) u54 54),Z3120,(R (R (R (R Z5793 u43 43) u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6260,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),(R Z7420 u80 80),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2302,Z3566⟩,⟨⟨(R u65 Z422 65),Z6596,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u27 Z1564 27),Z7622,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u57 Z2509 57),Z3862⟩,⟨⟨Z696,(R Z6839 u28 28),Z696,Z696⟩,⟨(R u35 Z1821 35),Z7842,(R u35 Z1821 35),(R u35 Z1821 35)⟩,(R u53 Z2738 53),(R (R Z5551 u43 43) u107 107)⟩,⟨⟨Z956,Z7014,Z956,Z956⟩,(R u71 Z2019 71),(R u126 Z3210 126),(R (R Z5860 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6340 u80 80),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1184,(R Z7466 u80 80),Z1184,Z1184⟩,Z2344,Z3620⟩,⟨⟨(R Z491 u90 90),Z6713,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1637,(R Z7695 u28 28),Z1637,Z1637⟩,(R Z2584 u58 58),Z4929⟩,⟨⟨(R u7 Z723 7),Z6874,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1856,(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),(R (R Z5635 u56 56) u120 120)⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z7132 u28 28),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R Z2105 u43 43),Z3326,Z6016⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6420,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z7517,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R u126 Z2386 126),Z3713⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z6774,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u65 Z1694 65),(R Z7744 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2620,Z5036⟩,⟨⟨Z811,Z6893,Z811,Z811⟩,(R u38 Z1876 38),(R u126 (R u121 Z2992 121) 126),(R (R Z5753 u43 43) u107 107)⟩,⟨⟨Z1077,Z7239,Z1077,Z1077⟩,Z2167,Z3384,Z6092⟩⟩⟩,⟨⟨⟨⟨Z35,Z6212,Z35,Z35⟩,⟨Z1123,Z7327,Z1123,Z1123⟩,Z2280,Z3470⟩,⟨⟨(R u71 Z367 71),Z6528,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1530 126),(R Z7589 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2480 u64 64),Z3803⟩,⟨⟨(R Z649 u69 69),Z6813,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1762,Z7792,Z1762,Z1762⟩,(R u20 Z2682 20),(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R u26 Z882 26),Z6966,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u7 Z1986 7),(R u126 (R u121 Z3157 121) 126),(R (R (R (R Z5799 u43 43) u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6284,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R Z7440 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2313,Z3572⟩,⟨⟨(R u65 Z431 65),Z6628,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1582,Z7626,Z1582,Z1582⟩,(R u57 (R u53 Z2525 53) 57),Z3873⟩,⟨⟨(R Z702 u80 80),(R Z6846 u28 28),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u35 Z1825 35),Z7846,(R u35 Z1825 35),(R u35 Z1825 35)⟩,(R (R (R Z2821 u102 102) u117 117) u120 120),Z5561⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z7048,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,(R u38 Z2041 38),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z5964⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z6360,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R Z1206 u56 56),(R Z7481 u80 80),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u62 Z2351 62),Z3644⟩,⟨⟨(R u76 Z574 76),Z6719,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1654,Z7707,Z1654,Z1654⟩,Z2596,Z4966⟩,⟨⟨(R u71 Z746 71),Z6878,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1860,(R u121 Z2953 121),(R (R Z5663 u43 43) u107 107)⟩,⟨⟨(R u53 Z1032 53),Z7148,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u121 Z2126 121),Z3341,Z6030⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6448,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R Z7526 u28 28),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩,(R u63 Z2404 63),Z3732⟩,⟨⟨Z605,(R (R Z6783 u28 28) u80 80),Z605,Z605⟩,⟨Z1712,(R Z7761 u28 28),Z1712,Z1712⟩,Z2640,Z5227⟩,⟨⟨(R u65 Z840 65),Z6898,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u53 Z1888 53),Z3071,(R (R (R (R Z5758 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z7255 u28 28),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2180,Z3390,Z6120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6152,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1106,Z7267,Z1106,Z1106⟩,Z2188,Z3424⟩,⟨⟨(R u7 Z338 7),Z6472,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z7557,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,(R (R Z2450 u107 107) u127 127),Z3754⟩,⟨⟨(R Z621 u5 5),Z6793,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1736,(R Z7766 u28 28),Z1736,Z1736⟩,(R Z2660 u99 99),(R (R Z5255 u56 56) u120 120)⟩,⟨⟨(R u65 Z851 65),Z6927,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z1923 u69 69) u117 117),Z3105,(R (R Z5771 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6232,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1128,(R Z7403 u80 80),Z1128,Z1128⟩,Z2285,Z3517⟩,⟨⟨(R u1 Z392 1),(R Z6560 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1546 126),(R Z7595 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2491,Z3835⟩,⟨⟨Z654,Z6824,Z654,Z654⟩,⟨(R u35 (R Z1788 u3 3) 35),Z7810,(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,Z2706,(R (R Z5512 u43 43) u107 107)⟩,⟨⟨(R Z913 u84 84),(R Z6996 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u35 (R u7 Z1995 7) 35),(R u126 Z3199 126),(R (R Z5820 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z6304 u80 80),Z141,Z141⟩,⟨(R u71 Z1167 71),(R (R Z7451 u28 28) u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2325,Z3591⟩,⟨⟨(R u76 Z467 76),Z6680,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1604 u91 91) u127 127),Z7656,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R u121 Z2548 121),Z3878⟩,⟨⟨(R u7 Z710 7),Z6853,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1830,Z7852,Z1830,Z1830⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z5595 u56 56) u120 120)⟩,⟨⟨(R u20 Z976 20),(R Z7078 u80 80),(R u20 Z976 20),(R u20 Z976 20)⟩,(R Z2078 u102 102),Z3317,Z5984⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6392,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7491 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u62 Z2364 62),Z3677⟩,⟨⟨(R u76 Z582 76),Z6743,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1659,Z7724,Z1659,Z1659⟩,Z2607,Z5014⟩,⟨⟨Z774,(R Z6886 u80 80),Z774,Z774⟩,(R Z1865 u99 99),(R u121 Z2958 121),(R (R Z5678 u43 43) u107 107)⟩,⟨⟨Z1060,Z7165,Z1060,Z1060⟩,Z2149,Z3359,Z6048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6180,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1113,Z7286,Z1113,Z1113⟩,Z2256,Z3441⟩,⟨⟨(R u7 Z342 7),Z6488,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1487,Z7573,Z1487,Z1487⟩,Z2454,Z3763⟩,⟨⟨Z631,Z6798,Z631,Z631⟩,⟨Z1752,Z7773,Z1752,Z1752⟩,(R Z2664 u99 99),(R (R Z5278 u43 43) u107 107)⟩,⟨⟨Z859,(R Z6941 u80 80),Z859,Z859⟩,(R u38 Z1933 38),Z3117,(R (R Z5786 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6248,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R (R Z7413 u28 28) u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2295,Z3550⟩,⟨⟨(R u65 Z415 65),Z6584,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u63 Z1557 63),Z7603,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R Z2504 u80 80),Z3859⟩,⟨⟨Z684,Z6834,Z684,Z684⟩,⟨Z1818,Z7836,Z1818,Z1818⟩,(R (R Z2718 u84 84) u120 120),(R (R Z5518 u56 56) u120 120)⟩,⟨⟨(R u27 (R u20 Z919 20) 27),Z7010,(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,(R u71 Z2012 71),(R u126 Z3207 126),(R (R Z5844 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z6320 u80 80),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1174 71),(R Z7459 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2336,Z3616⟩,⟨⟨(R u76 Z479 76),Z6704,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7689 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2576,Z3882⟩,⟨⟨(R u7 Z719 7),Z6859,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1836,(R (R Z2876 u120 120) u127 127),Z5625⟩,⟨⟨(R u20 Z983 20),Z7103,(R u20 Z983 20),(R u20 Z983 20)⟩,(R (R Z2082 u102 102) u120 120),Z3322,Z6000⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6410 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u121 Z1280 121),Z7507,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 Z2377 126),Z3696⟩,⟨⟨(R u76 Z592 76),(R Z6764 u80 80),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u35 (R u1 Z1672 1) 35),(R Z7737 u28 28),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,Z2612,(R (R (R (R Z5026 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨Z782,Z6890,Z782,Z782⟩,(R Z1869 u99 99),(R u121 Z2962 121),Z5696⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z7198 u80 80),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R Z2161 u58 58),Z3376,Z6068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6196 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,(R Z7303 u80 80),Z1118,Z1118⟩,(R (R Z2267 u12 12) u43 43),Z3447⟩,⟨⟨(R u71 Z363 71),Z6516,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1497,Z7584,Z1497,Z1497⟩,Z2469,Z3782⟩,⟨⟨Z644,Z6807,Z644,Z644⟩,⟨(R Z1759 u102 102),Z7788,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u20 Z2675 20),(R (R Z5289 u56 56) u120 120)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z6955,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,Z1977,Z3121,(R (R Z5794 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6264,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),(R Z7422 u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2304,Z3568⟩,⟨⟨(R u65 Z424 65),Z6600,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z7623,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,(R u57 (R u53 Z2512 53) 57),Z3864⟩,⟨⟨(R Z699 u80 80),(R Z6840 u28 28),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u35 Z1822 35),Z7843,(R u35 Z1822 35),(R u35 Z1822 35)⟩,(R (R (R u53 Z2740 53) u54 54) u61 61),(R (R Z5552 u43 43) u107 107)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z7027,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,(R u71 Z2023 71),(R u63 Z3231 63),(R (R Z5866 u56 56) u120 120)⟩⟩,⟨⟨⟨Z287,(R Z6348 u80 80),Z287,Z287⟩,⟨(R u20 Z1187 20),(R Z7475 u80 80),(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2345,Z3632⟩,⟨⟨Z493,Z6715,Z493,Z493⟩,⟨Z1643,(R Z7696 u28 28),Z1643,Z1643⟩,(R (R Z2585 u54 54) u58 58),Z4930⟩,⟨⟨(R u7 Z725 7),Z6875,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1857,(R u121 Z2949 121),(R (R Z5640 u56 56) u120 120)⟩,⟨⟨Z1023,(R Z7135 u28 28),Z1023,Z1023⟩,(R u121 Z2115 121),Z3328,Z6020⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6428,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z7518,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,(R u126 Z2390 126),Z3725⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z6779 u80 80),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u65 Z1695 65),(R Z7746 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u35 Z2623 35),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R u1 Z814 1),Z6895,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u53 (R u38 Z1877 38) 53),(R u126 (R u121 Z2996 121) 126),(R (R Z5754 u43 43) u107 107)⟩,⟨⟨Z1079,Z7243,Z1079,Z1079⟩,Z2169,Z3385,Z6100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6216,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1124,Z7362,Z1124,Z1124⟩,(R u76 Z2281 76),Z3471⟩,⟨⟨(R u71 Z370 71),Z6532,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1535 126),(R Z7591 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2481,Z3806⟩,⟨⟨(R Z650 u69 69),Z6814,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1763 u102 102),Z7793,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u20 Z2686 20),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨Z897,Z6967,Z897,Z897⟩,(R u7 Z1987 7),(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64),(R (R Z5800 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6288,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),(R Z7442 u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2316 u61 61),Z3574⟩,⟨⟨Z436,Z6656,Z436,Z436⟩,⟨(R Z1600 u91 91),Z7628,(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u121 Z2535 121),Z3874⟩,⟨⟨Z703,(R Z6847 u28 28),Z703,Z703⟩,⟨(R u35 Z1826 35),Z7847,(R u35 Z1826 35),(R u35 Z1826 35)⟩,Z2825,(R (R Z5563 u56 56) u120 120)⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z7049,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R Z2055 u56 56),(R u126 Z3302 126),Z5968⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z6364 u28 28),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1210,(R Z7484 u80 80),Z1210,Z1210⟩,(R u62 Z2354 62),Z3645⟩,⟨⟨(R u76 Z575 76),Z6720,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1655 u80 80),Z7708,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2598,Z4971⟩,⟨⟨(R u71 Z748 71),Z6879,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1861,(R u121 Z2954 121),Z5670⟩,⟨⟨(R u53 Z1038 53),Z7150,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u121 Z2128 121),Z3351,Z6032⟩⟩,⟨⟨⟨Z334,Z6452,Z334,Z334⟩,⟨(R u76 Z1439 76),(R Z7527 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2423 u43 43),Z3733⟩,⟨⟨Z606,(R Z6785 u80 80),Z606,Z606⟩,⟨(R u38 Z1713 38),(R Z7762 u28 28),(R u38 Z1713 38),(R u38 Z1713 38)⟩,Z2643,(R (R Z5232 u56 56) u120 120)⟩,⟨⟨(R u65 Z843 65),Z6899,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1919 u69 69) u102 102),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R Z5759 u43 43) u107 107)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z7260,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2183,Z3413,Z6124⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26937 ok26937)
