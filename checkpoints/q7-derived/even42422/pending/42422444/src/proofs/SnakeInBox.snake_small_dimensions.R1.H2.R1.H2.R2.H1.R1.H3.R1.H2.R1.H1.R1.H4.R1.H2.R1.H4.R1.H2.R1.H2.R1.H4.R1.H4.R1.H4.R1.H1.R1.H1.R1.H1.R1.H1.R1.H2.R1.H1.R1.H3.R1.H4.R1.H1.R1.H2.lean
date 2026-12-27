import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s29487 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981868287690473483) (lf 90117) (lf 90117)) (node (lf 6375612447) (lf 864776895194464284) (lf 6375612447) (lf 6375612447)) (node (lf 56630151028807) (lf 9371981940512506298464) (lf 56630151028807) (lf 56630151028807)) (node (lf 958549) (lf 999917874464931860) (lf 958549) (lf 958549))) (node (node (lf 79791760605869319544422404) (lf 136347495268363) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1351717) (lf 1144019866924613672) (lf 1351717) (lf 1351717)) (node (lf 16040714443) (lf 8191029983444245594120) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 972868789312208922) (lf 3187075) (lf 3187075))) (node (node (lf 14026940553) (lf 9060401236) (lf 14026940553) (lf 14026940553)) (node (lf 4362444817) (lf 139646433034284) (lf 4362444817) (lf 4362444817)) (node (lf 1826911) (lf 8191020978444014092300) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 828755800930730020) (lf 3244331) (lf 3244331))) (node (node (lf 119307280490633) (lf 83567715975192) (lf 119307280490633) (lf 119307280490633)) (node (lf 105565801365660) (lf 1144016568389795898) (lf 105565801365660) (lf 105565801365660)) (node (lf 108203214782563847118798918) (lf 8560199054298754662412) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342687) (lf 14497218744) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597573) (lf 85767544340491) (lf 1597573) (lf 1597573)) (node (lf 14966841503) (lf 1116978477548617756) (lf 14966841503) (lf 14966841503)) (node (lf 57729259986953) (lf 118757994176544) (lf 57729259986953) (lf 57729259986953)) (node (lf 1693419988264583272) (lf 7305631311597431685142) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1155085) (lf 136348502523956) (lf 1155085) (lf 1155085)) (node (lf 1035923583015338118) (lf 139646433132584) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569923) (lf 6272631650169745866760) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 8191264180520473935898) (lf 3178765) (lf 3178765))) (node (node (lf 14161240211) (lf 136347495612427) (lf 14161240211) (lf 14161240211)) (node (lf 11363716796102272647188) (lf 1008926169741606956) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 140202833862815) (lf 972862191302819852) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522875) (lf 909828290939273254) (lf 3522875) (lf 3522875))) (node (node (lf 85232590831888008332066826) (lf 1143997876692123672) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117039) (lf 981890277923422272) (lf 140200686117039) (lf 140200686117039)) (node (lf 7047274569) (lf 7305604288900155785236) (lf 7047274569) (lf 7047274569)) (node (lf 3506547) (lf 999917877686157380) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630585349) (lf 105562176487464) (lf 4630585349) (lf 4630585349)) (node (lf 106113677910169) (lf 119852807585832) (lf 106113677910169) (lf 106113677910169)) (node (lf 1679437) (lf 5534653800828964536328) (lf 1679437) (lf 1679437)) (node (lf 1040507) (lf 909828289865531414) (lf 1040507) (lf 1040507))) (node (node (lf 253963) (lf 1008908580172857402) (lf 253963) (lf 253963)) (node (lf 12550758563) (lf 112155286732844) (lf 12550758563) (lf 12550758563)) (node (lf 15034163352) (lf 114361558433800) (lf 15034163352) (lf 15034163352)) (node (lf 3227927) (lf 8560036935707285307424) (lf 3227927) (lf 3227927))) (node (node (lf 702645114753925252) (lf 1144050653854679160) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16577257623) (lf 5637734452) (lf 16577257623) (lf 16577257623)) (node (lf 123710025179345) (lf 828753600296828940) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227975) (lf 118761215803430) (lf 3227975) (lf 3227975))) (node (node (lf 18143888236565) (lf 85767544438812) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115557171361) (lf 1144026463994478664) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449927727) (lf 8191093040436098662420) (lf 7449927727) (lf 7449927727)) (node (lf 3506557) (lf 1071984268622545000) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1105927) (lf 139647037456424) (lf 1105927) (lf 1105927)) (node (lf 8265006124671490523280) (lf 864793387331960872) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 990906280989769868) (lf 7305577260705321746440) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140204310388959) (lf 1044949472826425366) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1695879) (lf 1116998268757737483) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 105557948629036) (lf 7449468971) (lf 7449468971)) (node (lf 122610245066955) (lf 999917873659625480) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490077) (lf 8191237162221244547104) (lf 3490077) (lf 3490077))) (node (node (lf 18143619768341) (lf 83567715876888) (lf 18143619768341) (lf 18143619768341)) (node (lf 11585104751532957843482) (lf 126450683002932) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9445746397716005126304) (lf 891813890684928012) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375445) (lf 114361961480254) (lf 3375445) (lf 3375445))) (node (node (lf 88521223348365) (lf 1116978477548273692) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 8265123241897275113548) (lf 14161600707) (lf 14161600707)) (node (lf 958515) (lf 7305766418486741418004) (lf 958515) (lf 958515)) (lf 83571943735320)))) (node (node (node (node (lf 548871) (lf 1143997877296545816) (lf 548871) (lf 548871)) (node (lf 4228112407) (lf 981870486714122268) (lf 4228112407) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 666609718516678668) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121147495) (lf 5903651740395191353366) (lf 8121147495) (lf 8121147495))) (node (node (lf 79174032212100) (lf 102263909990452) (lf 79174032212100) (lf 79174032212100)) (node (lf 11074289796) (lf 123151745351720) (lf 11074289796) (lf 11074289796)) (node (lf 123709085573325) (lf 7453178234893030866952) (lf 123709085573325) (lf 123709085573325)) (node (lf 3252619) (lf 7453250302382673575962) (lf 3252619) (lf 3252619))) (node (node (lf 1543675923) (lf 126450682986507) (lf 1543675923) (lf 1543675923)) (node (lf 532497) (lf 1008918473160097836) (lf 532497) (lf 532497)) (node (lf 69825498701911) (lf 6124994649384040972300) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178801) (lf 1044936279626416164) (lf 3178801) (lf 3178801))) (node (node (lf 119309428072601) (lf 981868287690702872) (lf 119309428072601) (lf 119309428072601)) (node (lf 69823350956079) (lf 981886979388637242) (lf 69823350956079) (lf 69823350956079)) (node (lf 135805324288199) (lf 999917873928060940) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473761) (lf 127557845844072) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1597575) (lf 981870486713761803) (lf 1597575) (lf 1597575)) (node (lf 53328528777241) (lf 9371927859933582409756) (lf 53328528777241) (lf 53328528777241)) (node (lf 1477237857281671176) (lf 108864000188486) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 141303956300009) (lf 8560009908611962896406) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 81000833945388945089052676) (lf 864793392096739386) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7046766631) (lf 136347495612456) (lf 7046766631) (lf 7046766631)) (node (lf 1531287650685304852) (lf 6272640657369000624136) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3293453) (lf 1071971070859132954) (lf 3293453) (lf 3293453))) (node (node (lf 46732801122323) (lf 1035947770123173978) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819308711) (lf 1117019159478976556) (lf 12819308711) (lf 12819308711)) (node (lf 1144037465621479582) (lf 828750301761896460) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3277119) (lf 1044936279760633894) (lf 3277119) (lf 3277119))) (node (node (lf 120407194837147) (lf 1143997876692221976) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200551866527) (lf 1144019866924679232) (lf 140200551866527) (lf 140200551866527)) (node (lf 7047028777) (lf 8191048004439824875540) (lf 7047028777) (lf 7047028777)) (node (lf 3424633) (lf 999913479773864006) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483200005) (lf 9060384808) (lf 2483200005) (lf 2483200005)) (node (lf 123705863938201) (lf 139646432804904) (lf 123705863938201) (lf 123705863938201)) (node (lf 1495254455082893324) (lf 6124949611188743929864) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 208915397509228) (lf 1044936278686892054) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 647215) (lf 1144016568994218042) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 123151745187884) (lf 24741897609229) (lf 24741897609229)) (node (lf 136354476007576) (lf 1071957875511640072) (lf 136354476007576) (lf 136354476007576)) (node (lf 3424537) (lf 882806692772347936) (lf 3424537) (lf 3424537))) (node (node (lf 85772108734596) (lf 702645108243398680) (lf 85772108734596) (lf 85772108734596)) (node (lf 1107986675349635222) (lf 139646433034292) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123710025113761) (lf 936839991353720844) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408201) (lf 999917875672891430) (lf 3408201) (lf 3408201))) (node (node (lf 1279039888305635348) (lf 1116978477548240924) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9445602264933595545760) (lf 139646433132616) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911055) (lf 8191102047635353419796) (lf 16040911055) (lf 16040911055)) (lf 3408255))) (node (node (node (lf 581639) (lf 105562176487468) (lf 581639) (lf 581639)) (node (lf 3422855203) (lf 981886979388424232) (lf 3422855203) (lf 3422855203)) (node (lf 5302214727) (lf 8191020976244990836744) (lf 5302214727) (lf 5302214727)) (node (lf 1153061708850118846) (lf 6051252716781923729434) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 7600842271574581133446) (lf 9060401224) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 981890277923356716) (lf 11745452199) (lf 11745452199)) (node (lf 999920078253867210) (lf 5682263784414951669772) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244321) (lf 8191246169420499304480) (lf 3244321) (lf 3244321))) (node (node (lf 1261025489527685140) (lf 981868287690604568) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 103916399648939) (lf 1144034160575987764) (lf 103916399648939) (lf 103916399648939)) (node (lf 1900740) (lf 1044936278015803404) (lf 1900740) (lf 1900740)) (node (lf 3490133) (lf 118760410644548) (lf 3490133) (lf 3490133))) (node (node (lf 121506840682637) (lf 981870486713958428) (lf 121506840682637) (lf 121506840682637)) (node (lf 46734143692867) (lf 136347495612500) (lf 46734143692867) (lf 46734143692867)) (node (lf 974899) (lf 8560172037099036901396) (lf 974899) (lf 974899)) (lf 83571943833624)))) (node (node (node (node (lf 286739) (lf 85770967089180) (lf 286739) (lf 286739)) (node (lf 10805829783) (lf 8486421093999130017820) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 114358605537292) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798679) (lf 7305604289999667413014) (lf 7986798679) (lf 7986798679))) (node (node (lf 106507) (lf 112155286732811) (lf 106507) (lf 106507)) (node (lf 10846892702916925472774) (lf 112155823800360) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 114912791199888) (lf 828750301493461000) (lf 114912791199888) (lf 114912791199888)) (node (lf 3482023) (lf 909828290133966874) (lf 3482023) (lf 3482023))) (node (node (lf 10134659219) (lf 139646433132555) (lf 10134659219) (lf 10134659219)) (node (lf 3557187619) (lf 123151745450028) (lf 3557187619) (lf 3557187619)) (node (lf 69825364451415) (lf 7453160222693544607756) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424565) (lf 118761215787044) (lf 3424565) (lf 3424565))) (node (node (lf 7969822190145161576596) (lf 1143997876691959832) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11732417495893935505438) (lf 1144016568389894202) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 131407143297191) (lf 6124994653782087483412) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457383) (lf 972886383914434622) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335443) (lf 1144000076319801372) (lf 1335443) (lf 1335443)) (node (lf 53330676293649) (lf 9372062967922403770396) (lf 53330676293649) (lf 53330676293649)) (node (lf 12175256455500821782538) (lf 114362363633732) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 141303956185305) (lf 8191093041535610290198) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 702640716170477700) (lf 102263910105146) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 57727112224777) (lf 1117015860944044072) (lf 57727112224777) (lf 57727112224777)) (node (lf 47834326425623) (lf 936839991085285384) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244303) (lf 7305649331493499338784) (lf 3244303) (lf 3244303))) (node (node (lf 46732801155093) (lf 1144034160575987723) (lf 46732801155093) (lf 46732801155093)) (node (lf 16577405095) (lf 918836583665713204) (lf 16577405095) (lf 16577405095)) (node (lf 1843297) (lf 972865489837752332) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 936856485773213734) (lf 3408193) (lf 3408193))) (node (node (lf 120409073901723) (lf 8265123213309972791320) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581121) (lf 1008911876090396736) (lf 1581121) (lf 1581121)) (node (lf 1949898) (lf 7305631310497920057364) (lf 1949898) (lf 1949898)) (node (lf 3539321) (lf 1044953874094161990) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074084997) (lf 119855827861544) (lf 11074084997) (lf 11074084997)) (node (lf 106113677861009) (lf 112155286732840) (lf 106113677861009) (lf 106113677861009)) (node (lf 121509793849541) (lf 7453115184498247565320) (lf 121509793849541) (lf 121509793849541)) (node (lf 17181671612) (lf 972885281718435862) (lf 17181671612) (lf 17181671612))) (node (node (lf 1302673) (lf 105562176651328) (lf 1302673) (lf 1302673)) (node (lf 11068532857727317475340) (lf 102259413696556) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12765696389844703002698) (lf 972886380290555912) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244315) (lf 118759605141536) (lf 3244315) (lf 3244315))) (node (node (lf 84023517438318590189256710) (lf 8043483061248158040088) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711688377) (lf 1144026463994478644) (lf 16711688377) (lf 16711688377)) (node (lf 123709890896033) (lf 8781397853597086302220) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244363) (lf 882806693443436586) (lf 3244363) (lf 3244363))) (node (node (lf 88521223397525) (lf 864776894657429532) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 1144037459110920264) (lf 1597507) (lf 1597507)) (node (lf 140203773452495) (lf 882806691967041556) (lf 140203773452495) (lf 140203773452495)) (lf 9060024331))) (node (node (node (lf 1630343) (lf 5637505035) (lf 1630343) (lf 1630343)) (node (lf 6644097059) (lf 1144016568389681192) (lf 6644097059) (lf 6644097059)) (node (lf 7449731143) (lf 6051207670890045292552) (lf 7449731143) (lf 7449731143)) (node (lf 17249067257) (lf 7453205266386399789082) (lf 17249067257) (lf 17249067257))) (node (node (lf 139277) (lf 136348502523976) (lf 139277) (lf 139277)) (node (lf 16040452263) (lf 1144019866924613676) (lf 16040452263) (lf 16040452263)) (node (lf 999919527894007962) (lf 6272559594774731063308) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162407) (lf 999917875270238240) (lf 3162407) (lf 3162407))) (node (node (lf 101715631349911) (lf 1143997876691861528) (lf 101715631349911) (lf 101715631349911)) (node (lf 855787295844221098) (lf 864793388674187322) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15570862244) (lf 936853185493450764) (lf 15570862244) (lf 15570862244)) (node (lf 3490135) (lf 909835988728627270) (lf 3490135) (lf 3490135))) (node (node (lf 8117414157133615939732) (lf 1144000075715215388) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13758931139) (lf 1117015860944044116) (lf 13758931139) (lf 13758931139)) (node (lf 811059) (lf 8191246162823429537812) (lf 811059) (lf 811059)) (lf 864774700399067160)))) (node (node (node (node (lf 1106053) (lf 864776894657298443) (lf 1106053) (lf 1106053)) (node (lf 12819095707) (lf 1116978477548601372) (lf 12819095707) (lf 12819095707)) (node (lf 126457663250566) (lf 909811794976522266) (lf 126457663250566) (lf 126457663250566)) (node (lf 17114783975) (lf 6125039690877872898070) (lf 17114783975) (lf 17114783975))) (node (node (lf 1155211) (lf 5771788299) (lf 1155211) (lf 1155211)) (node (lf 10847144907794593103878) (lf 119852807913512) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728595) (lf 972865489569316872) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 936856484967907354) (lf 3211529) (lf 3211529))) (node (node (lf 10403111059) (lf 123151745466379) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 119852807929900) (lf 12550824099) (lf 12550824099)) (node (lf 105785658228184424395685918) (lf 6272586616372495335436) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391803) (lf 828755801064947750) (lf 3391803) (lf 3391803))) (node (node (lf 1269787) (lf 864774696976515096) (lf 1269787) (lf 1269787)) (node (lf 140200686117051) (lf 8486484160886587736122) (lf 140200686117051) (lf 140200686117051)) (node (lf 1108013067185733798) (lf 972859992816402452) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3506545) (lf 936859786321412164) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1089541) (lf 9060122664) (lf 1089541) (lf 1089541)) (node (lf 87046201075363972919787536) (lf 4832198696) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14698520779) (lf 14497218683) (lf 14698520779) (lf 14698520779)) (node (lf 1153058410315186392) (lf 972868789043773462) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 139275) (lf 102263910203450) (lf 139275) (lf 139275)) (node (lf 10994466657705893576714) (lf 1144050653250650152) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12618104422856248672326) (lf 855785093397463048) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195157) (lf 7305658338692754096160) (lf 3195157) (lf 3195157))) (node (node (lf 83418980732527781374738436) (lf 1117019160485757030) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12013854871) (lf 105557948629044) (lf 12013854871) (lf 12013854871)) (node (lf 23623114784) (lf 828752500785184780) (lf 23623114784) (lf 23623114784)) (node (lf 3195205) (lf 972886382303821862) (lf 3195205) (lf 3195205))) (node (node (lf 8043618172539944263818) (lf 85765396955164) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691421857) (lf 1035933474257289280) (lf 106115691421857) (lf 106115691421857)) (node (lf 892973) (lf 8560009907512451268628) (lf 892973) (lf 892973)) (node (lf 3391869) (lf 999917878088810570) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221601413) (lf 126452897726504) (lf 13221601413) (lf 13221601413)) (node (lf 8264866511433774596240) (lf 123151745187880) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 121510062301325) (lf 5534689829625983565832) (lf 121510062301325) (lf 121510062301325)) (node (lf 14093884496544902398014) (lf 8191246163922941165590) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1433739) (lf 981890277923356683) (lf 1433739) (lf 1433739)) (node (lf 516143) (lf 981886979388424236) (lf 516143) (lf 516143)) (node (lf 122610379350219) (lf 972888579313844232) (lf 122610379350219) (lf 122610379350219)) (node (lf 3375389) (lf 8560145022098342395936) (lf 3375389) (lf 3375389))) (node (node (lf 10671562903) (lf 83565836828696) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 126450682986548) (lf 1531963) (lf 1531963)) (node (lf 141302345375905) (lf 972870987395973132) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440973) (lf 999900283755282474) (lf 3440973) (lf 3440973))) (node (node (lf 86322065875085) (lf 85767678689308) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 1144026463994544204) (lf 13356277955) (lf 13356277955)) (node (lf 909417) (lf 118759605043220) (lf 909417) (lf 909417)) (lf 126452897726475))) (node (node (node (lf 40134926082057) (lf 119852807585803) (lf 40134926082057) (lf 40134926082057)) (node (lf 11476983971) (lf 981890277923356712) (lf 11476983971) (lf 11476983971)) (node (lf 14966989007) (lf 7305586267904576503816) (lf 14966989007) (lf 14966989007)) (node (lf 17249018049) (lf 6272640667264605274138) (lf 17249018049) (lf 17249018049))) (node (node (lf 9731940489) (lf 112155823800331) (lf 9731940489) (lf 9731940489)) (node (lf 4362461225) (lf 119852807815212) (lf 4362461225) (lf 4362461225)) (node (lf 15101305037) (lf 7305577262904345001996) (lf 15101305037) (lf 15101305037)) (node (lf 3309863) (lf 7305658340891777351716) (lf 3309863) (lf 3309863))) (node (node (lf 88520954912905) (lf 83567715909656) (lf 88520954912905) (lf 88520954912905)) (node (lf 855786745484361882) (lf 981886979388538938) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 61029942616103) (lf 8560181039900245147660) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473755) (lf 1044943977549987910) (lf 3473755) (lf 3473755))) (node (node (lf 1302559) (lf 837755298369716252) (lf 1302559) (lf 1302559)) (node (lf 43435608825923) (lf 1117015860944044118) (lf 43435608825923) (lf 43435608825923)) (node (lf 2023603) (lf 118761215655956) (lf 2023603) (lf 2023603)) (lf 918817891967762443))))) (node (node (node (node (node (lf 155653) (lf 1035911486239457304) (lf 155653) (lf 155653)) (node (lf 2080595991) (lf 864776895999770652) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 9372063005305799114848) (lf 56630687899719) (lf 56630687899719)) (node (lf 958517) (lf 1044953870738718740) (lf 958517) (lf 958517))) (node (node (lf 79791760605869320014209030) (lf 139647037456428) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 29140078370853) (lf 5637734440) (lf 29140078370853) (lf 29140078370853)) (node (lf 14966972615) (lf 8559964864919107715080) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 8560036932408750424090) (lf 3195139) (lf 3195139))) (node (node (lf 14027071633) (lf 5772050443) (lf 14027071633) (lf 14027071633)) (node (lf 532525) (lf 112155823800364) (lf 532525) (lf 532525)) (node (lf 53332690034775) (lf 8559955859918876213260) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 972870989006585892) (lf 3309867) (lf 3309867))) (node (node (lf 119309428007061) (lf 918817891967991832) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564735) (lf 918836584202731578) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 118761215590412) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375457) (lf 122059750834270) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1138823) (lf 85770967367708) (lf 1138823) (lf 1138823)) (node (lf 1318945) (lf 1144000075715493916) (lf 1318945) (lf 1318945)) (node (lf 57729259970569) (lf 101166210785318) (lf 57729259970569) (lf 57729259970569)) (node (lf 1693419988264583272) (lf 936836693489877014) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 42333143965709) (lf 136347495333899) (lf 42333143965709) (lf 42333143965709)) (node (lf 2751782949) (lf 119852807929896) (lf 2751782949) (lf 2751782949)) (node (lf 14698569875) (lf 828752500516749320) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 8560199061995336056858) (lf 3195149) (lf 3195149))) (node (node (lf 7748434236364146507923) (lf 139647037456470) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461588500) (lf 1117012562409111596) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 140202699612319) (lf 8559982881516640485388) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162431) (lf 114361558679590) (lf 3162431) (lf 3162431))) (node (node (lf 85232590957989897477251082) (lf 981868287690965016) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819325103) (lf 1008911876090298432) (lf 12819325103) (lf 12819325103)) (node (lf 7047274537) (lf 7453178241490100633620) (lf 7047274537) (lf 7047274537)) (node (lf 3252619) (lf 1044953873959944260) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 105557411561483) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454623) (lf 123151745122344) (lf 123708011454623) (lf 123708011454623)) (node (lf 59928551710789) (lf 5682227753418909384712) (lf 59928551710789) (lf 59928551710789)) (node (lf 1007707) (lf 114361558548502) (lf 1007707) (lf 1007707))) (node (node (lf 385035) (lf 1035930175722176523) (lf 385035) (lf 385035)) (node (lf 837765199679471754) (lf 5637570604) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 136354476007576) (lf 118759604944904) (lf 136354476007576) (lf 136354476007576)) (node (lf 3277079) (lf 7305676353091263610912) (lf 3277079) (lf 3277079))) (node (node (lf 85772108734610) (lf 1144050653250650123) (lf 85772108734610) (lf 85772108734610)) (node (lf 855785096216887446) (lf 119852807815220) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 141302345490649) (lf 7231871351402665394188) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260743) (lf 999913477626380326) (lf 3260743) (lf 3260743))) (node (node (lf 18143888236557) (lf 85767678656540) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695649) (lf 119852807913544) (lf 141300197695649) (lf 141300197695649)) (node (lf 8523735119) (lf 828753600833699860) (lf 8523735119) (lf 8523735119)) (node (lf 3539325) (lf 1044957173837004894) (lf 3539325) (lf 3539325)))) (node (node (node (lf 73735) (lf 139646432772107) (lf 73735) (lf 73735)) (node (lf 1335331) (lf 102259413696552) (lf 1335331) (lf 1335331)) (node (lf 990904631520952460) (lf 7453151213295266594824) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140204310257855) (lf 999917874599149590) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1433759) (lf 1144019867529101376) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 918839882200645676) (lf 4228243495) (lf 4228243495)) (node (lf 122610245066907) (lf 1044953869933412360) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522845) (lf 7453376406470775062560) (lf 3522845) (lf 3522845))) (node (node (lf 13745439023113) (lf 918817891967893528) (lf 13745439023113) (lf 13745439023113)) (node (lf 11585104749883086422042) (lf 139646433148980) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9445746397715736690848) (lf 909828289194442764) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3391829) (lf 891820490707484740) (lf 3391829) (lf 3391829))) (node (node (lf 103914654638229) (lf 1144000075715149852) (lf 103914654638229) (lf 103914654638229)) (node (lf 14161633475) (lf 8486484170782192386124) (lf 14161633475) (lf 14161633475)) (node (lf 1007735) (lf 936856484565254164) (lf 1007735) (lf 1007735)) (lf 83565568262155)))) (node (node (node (node (lf 155659) (lf 85764591550475) (lf 155659) (lf 155659)) (node (lf 6375596055) (lf 1008892084880998428) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 666609718919331852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121147479) (lf 6272586621870053474326) (lf 8121147479) (lf 8121147479))) (node (node (lf 83572078723204) (lf 105557411659787) (lf 83572078723204) (lf 83572078723204)) (node (lf 1368103) (lf 126450682888232) (lf 1368103) (lf 1368103)) (node (lf 123709085556881) (lf 972862191034384392) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260675) (lf 936842191316533274) (lf 3260675) (lf 3260675))) (node (node (lf 1812111379) (lf 136348502523988) (lf 1812111379) (lf 1812111379)) (node (lf 11215908652483279650832) (lf 1117004865827602476) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 69825498701903) (lf 6272568601973985820684) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309873) (lf 1071957877390688292) (lf 3309873) (lf 3309873))) (node (node (lf 119309428007049) (lf 1008889885857579032) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823350956063) (lf 1008908577555513402) (lf 69823350956063) (lf 69823350956063)) (node (lf 135805324288167) (lf 8781695091172493295628) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490145) (lf 130856380727406) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1204363) (lf 1008892084880637963) (lf 1204363) (lf 1204363)) (node (lf 53328528777233) (lf 8486511165991677591580) (lf 53328528777233) (lf 53328528777233)) (node (lf 1663051) (lf 13960151157) (lf 1663051) (lf 1663051)) (node (lf 136905775456473) (lf 828752501456273430) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 81000834017446539126980612) (lf 864793387331960843) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57727112241161) (lf 1117012562409111592) (lf 57727112241161) (lf 57727112241161)) (node (lf 12544308434414017740820) (lf 828753600028393480) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3326221) (lf 6125057710773940551712) (lf 3326221) (lf 3326221))) (node (node (lf 29139004497941) (lf 1035947767908483083) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819308695) (lf 1144050653250650156) (lf 12819308695) (lf 12819308695)) (node (lf 9371954918371161129118) (lf 7305631306099873546252) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309887) (lf 1071957877524906022) (lf 3309887) (lf 3309887))) (node (node (lf 102814874558611) (lf 981868287690981400) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325167) (lf 9150503900445091135552) (lf 17114325167) (lf 17114325167)) (node (lf 16712016103) (lf 6051252713483388846100) (lf 16712016103) (lf 16712016103)) (node (lf 3449251) (lf 1044949476047650886) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 5637472267) (lf 4630683653) (lf 4630683653)) (node (lf 106113677893777) (lf 102258474123304) (lf 106113677893777) (lf 106113677893777)) (node (lf 1495254455082844172) (lf 6272523563778688778248) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 2105565) (lf 7305766419586253045782) (lf 2105565) (lf 2105565))) (node (node (lf 81605370723245044590002182) (lf 1144016568389681163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 59926403964965) (lf 126450682724396) (lf 59926403964965) (lf 59926403964965)) (node (lf 1794139) (lf 936856483759947784) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 891813892027105312) (lf 3522841) (lf 3522841))) (node (node (lf 47830433718291) (lf 6862891440528599253016) (lf 47830433718291) (lf 47830433718291)) (node (lf 1107989974287171734) (lf 112155958018100) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 141302345490593) (lf 972868788372684812) (lf 141302345490593) (lf 141302345490593)) (node (lf 3457353) (lf 1044953871946678310) (lf 3457353) (lf 3457353))) (node (node (lf 1279039888305635340) (lf 1144000075715117084) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1153027620231151776) (lf 139646433149000) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911023) (lf 8560036929110215540756) (lf 16040911023) (lf 16040911023)) (lf 3441023))) (node (node (node (lf 1122439) (lf 105557411594251) (lf 1122439) (lf 1122439)) (node (lf 6644080675) (lf 1008908577555300392) (lf 6644080675) (lf 6644080675)) (node (lf 6375989323) (lf 8559955857719852957704) (lf 6375989323) (lf 6375989323)) (node (lf 1153061708849987774) (lf 6272613645666841002010) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1187857) (lf 119852807815179) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 1008911876090232876) (lf 12819226795) (lf 12819226795)) (node (lf 999920078253867162) (lf 5903624713299868942348) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277089) (lf 936859783905493024) (lf 3277089) (lf 3277089))) (node (node (lf 1261025489527668744) (lf 1008889885857480728) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 103916399583387) (lf 1144040757645852724) (lf 103916399583387) (lf 103916399583387)) (node (lf 1900708) (lf 1071957875780075532) (lf 1900708) (lf 1900708)) (node (lf 3539285) (lf 999906881764573252) (lf 3539285) (lf 3539285))) (node (node (lf 103914386137229) (lf 1008892084880834588) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 1035947767908483156) (lf 46734412161093) (lf 46734412161093)) (node (lf 1007699) (lf 7453376399873705295892) (lf 1007699) (lf 1007699)) (lf 83572212269080)))) (node (node (node (node (lf 548883) (lf 85765396856843) (lf 548883) (lf 548883)) (node (lf 12819112095) (lf 9150503880653881835548) (lf 12819112095) (lf 12819112095)) (node (lf 113263053914246) (lf 720658412006014998) (lf 113263053914246) (lf 113263053914246)) (node (lf 17114800375) (lf 7453178242589612261398) (lf 17114800375) (lf 17114800375))) (node (node (lf 221195) (lf 9060384820) (lf 221195) (lf 221195)) (node (lf 88859811084653856798556166) (lf 1008918473160097832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1008921229322190992) (lf 7305631303900850290696) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3514795) (lf 114361558581274) (lf 3514795) (lf 3514795))) (node (node (lf 10403094675) (lf 119855827861590) (lf 10403094675) (lf 10403094675)) (node (lf 1532083) (lf 126450682986540) (lf 1532083) (lf 1532083)) (node (lf 69825364451407) (lf 936831195260567564) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506485) (lf 999913477492162596) (lf 3506485) (lf 3506485))) (node (node (lf 7969822186296669536392) (lf 837753098406936600) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11732696719620923834398) (lf 981886979388653626) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1108016365787996358) (lf 828744804740546580) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3285391) (lf 999917877283504190) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 9060057128) (lf 1597587) (lf 1597587)) (node (lf 87045020344130017658339344) (lf 3490021416) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12175256455500754599946) (lf 114362497802310) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 141303956185273) (lf 828753600967917590) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7526974222789667537028) (lf 918836583665713163) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7046766601) (lf 1144037459110920232) (lf 7046766601) (lf 7046766601)) (node (lf 65427317907527) (lf 972868788104249352) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260687) (lf 936838893184253984) (lf 3260687) (lf 3260687))) (node (node (lf 46732801187861) (lf 1035951066443415563) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577405079) (lf 102260219002932) (lf 16577405079) (lf 16577405079)) (node (lf 23623114846) (lf 8191075021639542636556) (lf 23623114846) (lf 23623114846)) (node (lf 3440961) (lf 972885282792177702) (lf 3440961) (lf 3440961))) (node (node (lf 120409073868947) (lf 9371927857734559154200) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362592289) (lf 1116998268757901376) (lf 4362592289) (lf 4362592289)) (node (lf 1949866) (lf 936836693355659284) (lf 1949866) (lf 1949866)) (node (lf 3187075) (lf 8560289158177139441734) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 123154362794024) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454617) (lf 5637570600) (lf 123708011454617) (lf 123708011454617)) (node (lf 112713566560397) (lf 936825697433911304) (lf 112713566560397) (lf 112713566560397)) (node (lf 2089087) (lf 8191237156723686408214) (lf 2089087) (lf 2089087))) (node (node (lf 1433745) (lf 105558753935371) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 918836583665713196) (lf 1433647) (lf 1433647)) (node (lf 12765696389844703002650) (lf 8191246156226359771144) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277083) (lf 999900283084193824) (lf 3277083) (lf 3277083))) (node (node (lf 10256777031044749778950) (lf 8486204919017992585240) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16711622809) (lf 5772050484) (lf 16711622809) (lf 16711622809)) (node (lf 141302345441489) (lf 828755799320117260) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260747) (lf 891813892698193962) (lf 3260747) (lf 3260747))) (node (node (lf 88521223397517) (lf 85766739165212) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 1144050653250650184) (lf 4765294659) (lf 4765294659)) (node (lf 140203773452463) (lf 891813891221798932) (lf 140203773452463) (lf 140203773452463)) (lf 9060057099))) (node (node (node (lf 1122313) (lf 9328820268) (lf 1122313) (lf 1122313)) (node (lf 11208532131) (lf 105557948629032) (lf 11208532131) (lf 11208532131)) (node (lf 7449862223) (lf 6124994647185017716744) (lf 7449862223) (lf 7449862223)) (node (lf 17249067233) (lf 972865490777276442) (lf 17249067233) (lf 17249067233))) (node (node (lf 2214731785) (lf 139647037456456) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 112155286896684) (lf 16040583343) (lf 16040583343)) (node (lf 15101305051) (lf 828743704692031500) (lf 15101305051) (lf 15101305051)) (node (lf 3211559) (lf 1044953871544025120) (lf 3211559) (lf 3211559))) (node (node (lf 119307817394327) (lf 83566373732376) (lf 119307817394327) (lf 119307817394327)) (node (lf 855787295844221082) (lf 918836583665827898) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1892455) (lf 7453376395475658784780) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 114362498351174) (lf 3359067) (lf 3359067))) (node (node (lf 8117414157133615939724) (lf 837755297430192156) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13758931077) (lf 1144050653250650196) (lf 13758931077) (lf 13758931077)) (node (lf 679987) (lf 936859783100186644) (lf 679987) (lf 679987)) (lf 864774695634010123)))) (node (node (node (node (lf 1138821) (lf 85770967253020) (lf 1138821) (lf 1138821)) (node (lf 14966579355) (lf 1144000075715477532) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 909811795379175450) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2089207) (lf 828750302432985110) (lf 2089207) (lf 2089207))) (node (node (lf 1269899) (lf 119852807651339) (lf 1269899) (lf 1269899)) (node (lf 11745419427) (lf 123151745450024) (lf 11745419427) (lf 11745419427)) (node (lf 5839167571) (lf 8191075019440519381000) (lf 5839167571) (lf 5839167571)) (node (lf 3227913) (lf 7453376403172240179226) (lf 3227913) (lf 3227913))) (node (node (lf 12013723795) (lf 126452897726550) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 123151745466412) (lf 12550824083) (lf 12550824083)) (node (lf 123710025195727) (lf 828747003226963980) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440955) (lf 855785095410728998) (lf 3440955) (lf 3440955))) (node (node (lf 50031738724379) (lf 83568521445400) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575599) (lf 9371927876426256826426) (lf 12953575599) (lf 12953575599)) (node (lf 1108016365720617126) (lf 8191029990041315360788) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359091) (lf 118761216049220) (lf 3359091) (lf 3359091)))) (node (node (node (lf 872488965) (lf 3489988619) (lf 872488965) (lf 872488965)) (node (lf 88521357631641) (lf 112155286667304) (lf 88521357631641) (lf 88521357631641)) (node (lf 14698537163) (lf 122059750285406) (lf 14698537163) (lf 14698537163)) (node (lf 1153058410315186360) (lf 8191102048734865047574) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 253969) (lf 102263641784378) (lf 253969) (lf 253969)) (node (lf 10994520702000933650442) (lf 102258474123308) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12618104422856248672278) (lf 882806691161735176) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227925) (lf 936839992695898144) (lf 3227925) (lf 3227925))) (node (node (lf 86321931657363) (lf 1117019159478976523) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819161239) (lf 105558888153140) (lf 12819161239) (lf 12819161239)) (node (lf 123710025212121) (lf 936838891842076684) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227973) (lf 8191246172719034187814) (lf 3227973) (lf 3227973))) (node (node (lf 8043618171440365453450) (lf 837755296490520604) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691389089) (lf 8486484164185122619456) (lf 106115691389089) (lf 106115691389089)) (node (lf 7315497005) (lf 6125057704176870785044) (lf 7315497005) (lf 7315497005)) (node (lf 3416479) (lf 122060287901790) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074183301) (lf 126450682626059) (lf 11074183301) (lf 11074183301)) (node (lf 8265006124671624773784) (lf 126450682724392) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 121509793800333) (lf 5903624711100845686792) (lf 121509793800333) (lf 121509793800333)) (node (lf 141304358953199) (lf 936859783234404374) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1695883) (lf 1008911876090232843) (lf 1695883) (lf 1695883)) (node (lf 909359) (lf 1008908577555300396) (lf 909359) (lf 909359)) (node (lf 122610379350171) (lf 118761215557640) (lf 122610379350171) (lf 122610379350171)) (node (lf 3391773) (lf 7305793446681575456800) (lf 3391773) (lf 3391773))) (node (node (lf 10671546515) (lf 83566373699608) (lf 10671546515) (lf 10671546515)) (node (lf 34638576050203) (lf 136347495596084) (lf 34638576050203) (lf 34638576050203)) (node (lf 9445746397716005191888) (lf 8191120057635816423436) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457357) (lf 882809992917844030) (lf 3457357) (lf 3457357))) (node (node (lf 103914386186389) (lf 981870486713892892) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624713411) (lf 981896874993303628) (lf 13624713411) (lf 13624713411)) (node (lf 893033) (lf 999900282278887444) (lf 893033) (lf 893033)) (lf 136348502523915))) (node (node (node (lf 79790579942186610048679940) (lf 119856096297004) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12013854883) (lf 1008911876090232872) (lf 12013854883) (lf 12013854883)) (node (lf 16040730831) (lf 7453160220494521352200) (lf 16040730831) (lf 16040730831)) (node (lf 17248821441) (lf 828753601236353050) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805715085) (lf 112155958018059) (lf 10805715085) (lf 10805715085)) (node (lf 532527) (lf 123151745351724) (lf 532527) (lf 532527)) (node (lf 15101304989) (lf 7453151215494289850380) (lf 15101304989) (lf 15101304989)) (node (lf 3326247) (lf 936839992964333604) (lf 3326247) (lf 3326247))) (node (node (lf 101715631349909) (lf 83568521216024) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953559227) (lf 1008908577555415098) (lf 12953559227) (lf 12953559227)) (node (lf 57731273252903) (lf 8781541968785162420236) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490139) (lf 1071965575314260038) (lf 3490139) (lf 3490139))) (node (node (lf 2214846491) (lf 8043618171436002656284) (lf 2214846491) (lf 2214846491)) (node (lf 47833655337027) (lf 1144040757645852758) (lf 47833655337027) (lf 47833655337027)) (node (lf 1728691) (lf 999913476418420756) (lf 1728691) (lf 1728691)) (lf 83571944095768))))) (node (node (node (node (node (lf 286725) (lf 1116976279532273688) (lf 286725) (lf 286725)) (node (lf 4228112411) (lf 9150449837458353291292) (lf 4228112411) (lf 4228112411)) (node (lf 56630687883331) (lf 9372063008604333998182) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023543) (lf 1071975468502990868) (lf 2023543) (lf 2023543))) (node (node (lf 684626317392527492) (lf 139646432804875) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88253503491431971867082756) (lf 5771952168) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040714439) (lf 6272586614173472079880) (lf 16040714439) (lf 16040714439)) (node (lf 3219847) (lf 828755800259641370) (lf 3219847) (lf 3219847))) (node (node (lf 936836693155217544) (lf 119852807913483) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 532521) (lf 112155958018092) (lf 532521) (lf 532521)) (node (lf 69825498701915) (lf 8781316788803793485836) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391789) (lf 891813892295540772) (lf 3391789) (lf 3391789))) (node (node (lf 101715631349897) (lf 83568521281560) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356244527) (lf 9150503897146556252218) (lf 35738356244527) (lf 35738356244527)) (node (lf 131407277777095) (lf 999913475881549836) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408225) (lf 127557308973160) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1204359) (lf 85767678558219) (lf 1204359) (lf 1204359)) (node (lf 53328528793629) (lf 8265123215508996046876) (lf 53328528793629) (lf 53328528793629)) (node (lf 1477237857281687620) (lf 101166210834470) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 206716307161204) (lf 972865490508840982) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 42334217805837) (lf 139647037456436) (lf 42334217805837) (lf 42334217805837)) (node (lf 22542605918217) (lf 123151745466408) (lf 22542605918217) (lf 22542605918217)) (node (lf 119860928987282) (lf 972867688592605192) (lf 119860928987282) (lf 119860928987282)) (node (lf 3244301) (lf 118761215705114) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 139646433148939) (lf 1220629) (lf 1220629)) (node (lf 12819308723) (lf 1144034160575987756) (lf 12819308723) (lf 12819308723)) (node (lf 1144037465621479630) (lf 8781343810401557757964) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211583) (lf 118759605190694) (lf 3211583) (lf 3211583))) (node (node (lf 85232590957989897410068490) (lf 1035911484024717336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325087) (lf 1035933474257174592) (lf 12819325087) (lf 12819325087)) (node (lf 8121032777) (lf 936833394820726804) (lf 8121032777) (lf 8121032777)) (node (lf 3375481) (lf 972888583474593862) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483134469) (lf 9060286504) (lf 2483134469) (lf 2483134469)) (node (lf 88521223381137) (lf 126450682658856) (lf 88521223381137) (lf 88521223381137)) (node (lf 42336231399437) (lf 5903588682303826657288) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007675) (lf 118759605059606) (lf 1007675) (lf 1007675))) (node (node (lf 385055) (lf 1116994971229945914) (lf 385055) (lf 385055)) (node (lf 3020251173) (lf 5771788332) (lf 3020251173) (lf 3020251173)) (node (lf 16644776088) (lf 999900281473581064) (lf 16644776088) (lf 16644776088)) (node (lf 3293463) (lf 8191120068630932701216) (lf 3293463) (lf 3293463))) (node (node (lf 83572884127876) (lf 702645107438092312) (lf 83572884127876) (lf 83572884127876)) (node (lf 1107989974287270054) (lf 126450682888244) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123710025179297) (lf 7305658327697637818380) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293511) (lf 1044949473900167206) (lf 3293511) (lf 3293511))) (node (node (lf 15944730714125) (lf 1008892084880736284) (lf 15944730714125) (lf 15944730714125)) (node (lf 869299194305118368) (lf 123151745450056) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8523735087) (lf 936839991890591764) (lf 8523735087) (lf 8523735087)) (node (lf 3359103) (lf 8781695136252470034526) (lf 3359103) (lf 3359103)))) (node (node (node (lf 188423) (lf 3490021387) (lf 188423) (lf 188423)) (node (lf 2617548835) (lf 102260219002920) (lf 2617548835) (lf 2617548835)) (node (lf 990906280989720716) (lf 936830095480487944) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140203773386943) (lf 1044953870872936470) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1695903) (lf 1144019866924613643) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 105558753935404) (lf 7449468967) (lf 7449468967)) (node (lf 122610245001371) (lf 1071975467697684488) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178785) (lf 936857584882204704) (lf 3178785) (lf 3178785))) (node (node (lf 18143619768329) (lf 83568521183256) (lf 18143619768329) (lf 18143619768329)) (node (lf 105016045559979) (lf 1035947767908483124) (lf 105016045559979) (lf 105016045559979)) (node (lf 9445746396616225063072) (lf 114361558466572) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3424597) (lf 909834889216999492) (lf 3424597) (lf 3424597))) (node (node (lf 121506840682645) (lf 864776894657495068) (lf 121506840682645) (lf 121506840682645)) (node (lf 945866985711370435) (lf 9150593979034708475980) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 974947) (lf 972885281584218132) (lf 974947) (lf 974947)) (lf 83571943768088)))) (node (node (node (node (lf 286731) (lf 85764859985931) (lf 286731) (lf 286731)) (node (lf 6375858207) (lf 1035913683047874588) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821732469624815622) (lf 747674511809495052) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523800679) (lf 828747003898052630) (lf 8523800679) (lf 8523800679))) (node (node (lf 83572548509830) (lf 9060286516) (lf 83572548509830) (lf 83572548509830)) (node (lf 56627600613411) (lf 136347495497768) (lf 56627600613411) (lf 56627600613411)) (node (lf 123159329751244) (lf 8559982879317617229832) (lf 123159329751244) (lf 123159329751244)) (node (lf 3285391) (lf 882806692369694746) (lf 3285391) (lf 3285391))) (node (node (lf 1812127763) (lf 136347495596043) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 5772050476) (lf 1466419) (lf 1466419)) (node (lf 69825498701855) (lf 828744804203675660) (lf 69825498701855) (lf 69825498701855)) (node (lf 3375413) (lf 936856485638996004) (lf 3375413) (lf 3375413))) (node (node (lf 6789122479188201341064) (lf 1035911484024455192) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823216705583) (lf 1035930175722389562) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108608413863) (lf 5903633724897170210836) (lf 128108608413863) (lf 128108608413863)) (node (lf 3514795) (lf 1044957171689521246) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 1035913683047514123) (lf 1335435) (lf 1335435)) (node (lf 53330676293661) (lf 9150593952646429409308) (lf 53330676293661) (lf 53330676293661)) (node (lf 99739700883462732043010058) (lf 13960151163) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905775456441) (lf 936838892513165334) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 112710479126669) (lf 102263641669690) (lf 112710479126669) (lf 112710479126669)) (node (lf 2751766537) (lf 1144034160575987752) (lf 2751766537) (lf 2751766537)) (node (lf 1531287650685190164) (lf 7305658325498614562824) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3162383) (lf 6272631663363885400096) (lf 3162383) (lf 3162383))) (node (node (lf 46731190542357) (lf 1117012562409111563) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577454265) (lf 864793387331960884) (lf 16577454265) (lf 16577454265)) (node (lf 1144037465621381278) (lf 7453205258689818394636) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3350935) (lf 972881984257245222) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 1008889885857857560) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325151) (lf 105558888316992) (lf 17114325151) (lf 17114325151)) (node (lf 16644907238) (lf 6125039689778361270292) (lf 16644907238) (lf 16644907238)) (node (lf 3473785) (lf 1071971073811923014) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9463472261) (lf 9060401192) (lf 9463472261) (lf 9463472261)) (node (lf 123705863938193) (lf 105557411659816) (lf 123705863938193) (lf 123705863938193)) (node (lf 114912724082885) (lf 828739306377019400) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105533) (lf 936853186164539414) (lf 2105533) (lf 2105533))) (node (node (lf 1187979) (lf 105562176553024) (lf 1187979) (lf 1187979)) (node (lf 3020201997) (lf 136347495333932) (lf 3020201997) (lf 3020201997)) (node (lf 52232909905995) (lf 972885280778911752) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162395) (lf 909828290536620064) (lf 3162395) (lf 3162395))) (node (node (lf 47830836387863) (lf 7084252369413516525592) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989973884518550) (lf 1035940071326974004) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123709890961617) (lf 8191102043237306908684) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162443) (lf 8560289140584953397286) (lf 3162443) (lf 3162443))) (node (node (lf 1279038238836817932) (lf 85765396987932) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1153027620231119008) (lf 1117012562409111624) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 17114718415) (lf 828755799856988180) (lf 17114718415) (lf 17114718415)) (lf 3506559))) (node (node (node (lf 1237127) (lf 9060286508) (lf 1237127) (lf 1237127)) (node (lf 2886000675) (lf 1035930175722176552) (lf 2886000675) (lf 2886000675)) (node (lf 7449731147) (lf 5682272789415183171592) (lf 7449731147) (lf 7449731147)) (node (lf 1153061708313116862) (lf 828750302701420570) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1140957193) (lf 123154362794056) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 1035933474257109036) (lf 16040452267) (lf 16040452267)) (node (lf 999920078253801626) (lf 6051198665889813790732) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195173) (lf 118761215754272) (lf 3195173) (lf 3195173))) (node (node (lf 84122774184073) (lf 1035911484024356888) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911211163) (lf 1144050653250650164) (lf 105015911211163) (lf 105015911211163)) (node (lf 15570862244) (lf 7305766414088694906892) (lf 15570862244) (lf 15570862244)) (node (lf 3359063) (lf 1044942878038360132) (lf 3359063) (lf 3359063))) (node (node (lf 6936696433977169445004) (lf 1035913683047710748) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97926090784102505085681668) (lf 1117012562409111636) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1007667) (lf 936857584076898324) (lf 1007667) (lf 1007667)) (lf 837753102634795032)))) (node (node (node (node (lf 548899) (lf 837755296490422283) (lf 548899) (lf 548899)) (node (lf 14966595743) (lf 981870486714220572) (lf 14966595743) (lf 14966595743)) (node (lf 1035941177349128326) (lf 114359276576790) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712130791) (lf 936833394954944534) (lf 16712130791) (lf 16712130791))) (node (node (lf 352267) (lf 5637570571) (lf 352267) (lf 352267)) (node (lf 10847144904496058220550) (lf 1117004865827602472) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 123159329751184) (lf 7453205256490795139080) (lf 123159329751184) (lf 123159329751184)) (node (lf 3383707) (lf 999900282681540634) (lf 3383707) (lf 3383707))) (node (node (lf 12013707411) (lf 119852807929867) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 136347495596076) (lf 1466531) (lf 1466531)) (node (lf 69825364418639) (lf 972859992279531532) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522869) (lf 1044949473765949476) (lf 3522869) (lf 3522869))) (node (node (lf 7969822190145161576584) (lf 837753099212242968) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11732696719070832476190) (lf 1035930175722405946) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1108016365787996326) (lf 7305586274501646270484) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3457393) (lf 936857587298123844) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597603) (lf 2953117707) (lf 1597603) (lf 1597603)) (node (lf 87046200935750735069642768) (lf 102258474057768) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13893214411) (lf 114362766237770) (lf 13893214411) (lf 13893214411)) (node (lf 141303956054201) (lf 7231871356900223533078) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 918813498284261508) (lf 102263641767994) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1400875) (lf 1117019159478976552) (lf 1400875) (lf 1400875)) (node (lf 52232641372183) (lf 8560036922513145774088) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 828753601639006240) (lf 3293455) (lf 3293455))) (node (node (lf 46732801122309) (lf 1117015860944044043) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819259559) (lf 981886979388424244) (lf 12819259559) (lf 12819259559)) (node (lf 193520556818464) (lf 6125057699778824273932) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522881) (lf 8191237165519779430438) (lf 3522881) (lf 3522881))) (node (node (lf 6862900449933387776138) (lf 9371954879332323426328) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028256) (lf 1144019866924777536) (lf 175926223028256) (lf 175926223028256)) (node (lf 1654954) (lf 972865490374623252) (lf 1654954) (lf 1654954)) (node (lf 3219847) (lf 8781650087062056714310) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 123151745089547) (lf 10000375941) (lf 10000375941)) (node (lf 123708011454609) (lf 5771788328) (lf 123708011454609) (lf 123708011454609)) (node (lf 121510062301381) (lf 972854494452875272) (lf 121510062301381) (lf 121510062301381)) (node (lf 14093884496544902529118) (lf 936857584211116054) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1695889) (lf 105562176667712) (lf 1695889) (lf 1695889)) (node (lf 385067) (lf 102260219002924) (lf 385067) (lf 385067)) (node (lf 12765696389844702937114) (lf 8560181037701221892104) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293467) (lf 1044936279357980704) (lf 3293467) (lf 3293467))) (node (node (lf 10256777031044682629126) (lf 9150287705672744402968) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136902151184537) (lf 119852807913524) (lf 136902151184537) (lf 136902151184537)) (node (lf 123709622460577) (lf 7305676342096147333132) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342667) (lf 909828291207708714) (lf 3342667) (lf 3342667))) (node (node (lf 103914654638235) (lf 918820090991181852) (lf 103914654638235) (lf 103914654638235)) (node (lf 5033730115) (lf 1035940071327039564) (lf 5033730115) (lf 5033730115)) (node (lf 1144045712428351662) (lf 909828289731313684) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 112159246352395))) (node (node (node (lf 22541666164741) (lf 9060401196) (lf 22541666164741) (lf 22541666164741)) (node (lf 11476967587) (lf 105558753935400) (lf 11476967587) (lf 11476967587)) (node (lf 14027448523) (lf 828744803935240200) (lf 14027448523) (lf 14027448523)) (node (lf 17249067201) (lf 8560009910810986151962) (lf 17249067201) (lf 17249067201))) (node (node (lf 139273) (lf 139646433034251) (lf 139273) (lf 139273)) (node (lf 3154485289) (lf 5637734444) (lf 3154485289) (lf 3154485289)) (node (lf 14832853197) (lf 7010429357724455305228) (lf 14832853197) (lf 14832853197)) (node (lf 3227943) (lf 8560289137286418513952) (lf 3227943) (lf 3227943))) (node (node (lf 119307280507017) (lf 837753097467297816) (lf 119307280507017) (lf 119307280507017)) (node (lf 855787295844155546) (lf 102260219117626) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 57731273482311) (lf 936857583540027404) (lf 57731273482311) (lf 57731273482311)) (node (lf 3391835) (lf 118760544862278) (lf 3391835) (lf 3391835))) (node (node (lf 8117414155484147122316) (lf 7527109337371195686940) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 112163408068740) (lf 1008926169741606998) (lf 112163408068740) (lf 112163408068740)) (node (lf 111830139851395718072385586) (lf 8191264177221939052564) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 83571943997464)))) (node (node (node (node (lf 1204357) (lf 85766739034123) (lf 1204357) (lf 1204357)) (node (lf 12819095703) (lf 981870486714236956) (lf 12819095703) (lf 12819095703)) (node (lf 57729259987013) (lf 114359545012250) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023655) (lf 7010483406417541988374) (lf 2023655) (lf 2023655))) (node (node (lf 1400971) (lf 126452897726516) (lf 1400971) (lf 1400971)) (node (lf 15503515811) (lf 126450682986536) (lf 15503515811) (lf 15503515811)) (node (lf 6107603027) (lf 8560009900915381501960) (lf 6107603027) (lf 6107603027)) (node (lf 3260681) (lf 972886381498515482) (lf 3260681) (lf 3260681))) (node (node (lf 14161207443) (lf 126450683002891) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461703204) (lf 126450683002924) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 140202833862875) (lf 7305604284502109274124) (lf 140202833862875) (lf 140202833862875)) (node (lf 3473723) (lf 882806693175001126) (lf 3473723) (lf 3473723))) (node (node (lf 50031738740763) (lf 1008889885857742872) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575583) (lf 9372062984415078187066) (lf 12953575583) (lf 12953575583)) (node (lf 1908841) (lf 8559964871516177481748) (lf 1908841) (lf 1908841)) (node (lf 3391859) (lf 999913479639646276) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409359877) (lf 102258474024971) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910173) (lf 5637505064) (lf 106113677910173) (lf 106113677910173)) (node (lf 14698504387) (lf 122060287156318) (lf 14698504387) (lf 14698504387)) (node (lf 1153058410315055288) (lf 882806692101259286) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 385041) (lf 102260353220619) (lf 385041) (lf 385041)) (node (lf 11745452195) (lf 105557411659820) (lf 11745452195) (lf 11745452195)) (node (lf 136904298930329) (lf 891813890416492552) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162391) (lf 972868789714862112) (lf 3162391) (lf 3162391))) (node (node (lf 86321931657349) (lf 1144040758250029158) (lf 86321931657349) (lf 86321931657349)) (node (lf 16577454247) (lf 981890277923356724) (lf 16577454247) (lf 16577454247)) (node (lf 123710025212113) (lf 972867688861040652) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162439) (lf 8560181054193896308774) (lf 3162439) (lf 3162439))) (node (node (lf 8043618172539877081226) (lf 864776894657396764) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197744825) (lf 9150566950839874437184) (lf 141300197744825) (lf 141300197744825)) (node (lf 1957999) (lf 936838892378947604) (lf 1957999) (lf 1957999)) (node (lf 3441021) (lf 127557846040680) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221666949) (lf 136348502523944) (lf 13221666949) (lf 13221666949)) (node (lf 8265006124671624773776) (lf 136347495333928) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 990906280989769924) (lf 6124985639985762959368) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 141304358887647) (lf 118761215672342) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1302663) (lf 1035933474257109003) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 1035930175722176556) (lf 3154468903) (lf 3154468903)) (node (lf 121510733439179) (lf 999913475613114376) (lf 121510733439179) (lf 121510733439179)) (node (lf 3440925) (lf 936856485370560544) (lf 3440925) (lf 3440925))) (node (node (lf 711652314142883974) (lf 837753097467265048) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11585104751532957909034) (lf 139646433132596) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8302034753247350751392) (lf 8560054939110678544396) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3490125) (lf 891817192172601406) (lf 3490125) (lf 3490125))) (node (node (lf 103914386186381) (lf 1008892084880769052) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161584323) (lf 1008918473160179788) (lf 14161584323) (lf 14161584323)) (node (lf 202317522370664) (lf 1044936278552674324) (lf 202317522370664) (lf 202317522370664)) (lf 702645113813434392))) (node (node (node (lf 79791760533807327459983364) (lf 123151745122315) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12013887651) (lf 1035933474257109032) (lf 12013887651) (lf 12013887651)) (node (lf 13893198023) (lf 936831194992132104) (lf 13893198023) (lf 13893198023)) (node (lf 1157564758855778496) (lf 7453232287984164061210) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 14026940557) (lf 981896874993221643) (lf 14026940557) (lf 14026940557)) (node (lf 4362444841) (lf 126450682888236) (lf 4362444841) (lf 4362444841)) (node (lf 14832738461) (lf 936830095748923404) (lf 14832738461) (lf 14832738461)) (node (lf 3162411) (lf 972868789983297572) (lf 3162411) (lf 3162411))) (node (node (lf 119307817394325) (lf 981868287690637336) (lf 119307817394325) (lf 119307817394325)) (node (lf 12685107357) (lf 1035930175722291258) (lf 12685107357) (lf 12685107357)) (node (lf 56631493189671) (lf 972888579582279692) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539291) (lf 114362766786634) (lf 3539291) (lf 3539291))) (node (node (lf 2214846487) (lf 9150422815860589019164) (lf 2214846487) (lf 2214846487)) (node (lf 56629748359235) (lf 1144050653250650198) (lf 56629748359235) (lf 56629748359235)) (node (lf 16510501042) (lf 1044949472692207636) (lf 16510501042) (lf 16510501042)) (lf 83568521052171))))) (node (node (node (node (node (lf 548869) (lf 1116976278524854283) (lf 548869) (lf 548869)) (node (lf 6375596059) (lf 85767544700956) (lf 6375596059) (lf 6375596059)) (node (lf 56630687948871) (lf 101164197568520) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523817079) (lf 8560289130689348747284) (lf 8523817079) (lf 8523817079))) (node (node (lf 684626317392527492) (lf 102258474123275) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10773096719422698307588) (lf 119852807815208) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 16040845519) (lf 828747002958528520) (lf 16040845519) (lf 16040845519)) (node (lf 3227907) (lf 7010528444612839030810) (lf 3227907) (lf 3227907))) (node (node (lf 1204243) (lf 126452897726548) (lf 1204243) (lf 1204243)) (node (lf 335889) (lf 981896874993221676) (lf 335889) (lf 335889)) (node (lf 53332690001999) (lf 5903633720499123699724) (lf 53332690001999) (lf 53332690001999)) (node (lf 3457325) (lf 114361558663204) (lf 3457325) (lf 3457325))) (node (node (lf 119307817394313) (lf 83568655499288) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823350956091) (lf 102260353433658) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407277777063) (lf 1071971069919608844) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440993) (lf 122060287705182) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335431) (lf 85771235803164) (lf 1335431) (lf 1335431)) (node (lf 35736342732825) (lf 8486484144393913319452) (lf 35736342732825) (lf 35736342732825)) (node (lf 1477237857281687560) (lf 108864000139334) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 206716307144808) (lf 8191075027137100775446) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 80999653353768227677749252) (lf 139646432870411) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2751782921) (lf 126450683002920) (lf 2751782921) (lf 2751782921)) (node (lf 1531287650685304900) (lf 8560027915313891016712) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3260685) (lf 1044949473094860826) (lf 3260685) (lf 3260685))) (node (node (lf 29138736029715) (lf 1008926169741606923) (lf 29138736029715) (lf 29138736029715)) (node (lf 12416606375) (lf 1117015860944044076) (lf 12416606375) (lf 12416606375)) (node (lf 1008928926708908190) (lf 6125039685380314759180) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244351) (lf 999900283486847014) (lf 3244351) (lf 3244351))) (node (node (lf 102815008792731) (lf 1116976278525345816) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325179) (lf 1116998268757803072) (lf 17114325179) (lf 17114325179)) (node (lf 8121032745) (lf 972862191839690772) (lf 8121032745) (lf 8121032745)) (node (lf 3408249) (lf 118761216065606) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630618117) (lf 112155286634507) (lf 4630618117) (lf 4630618117)) (node (lf 106113677893785) (lf 136347495268392) (lf 106113677893785) (lf 106113677893785)) (node (lf 1495254455082893380) (lf 6051162634893771505672) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1007725) (lf 999900282413105174) (lf 1007725) (lf 1007725))) (node (node (lf 647199) (lf 1116994970222805003) (lf 647199) (lf 647199)) (node (lf 3020251149) (lf 119852807651372) (lf 3020251149) (lf 3020251149)) (node (lf 136354476007576) (lf 1044936277747367944) (lf 136354476007576) (lf 136354476007576)) (node (lf 3326231) (lf 8560054950105794822176) (lf 3326231) (lf 3326231))) (node (node (lf 85771907383428) (lf 702645107706527768) (lf 85771907383428) (lf 85771907383428)) (node (lf 1107989974287270038) (lf 136347495497780) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 141302345490641) (lf 7453232280287582666764) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342663) (lf 1071971071664439334) (lf 3342663) (lf 3342663))) (node (node (lf 18143888187405) (lf 1035913683047612444) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620231151800) (lf 126450682986568) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114718439) (lf 972868788909555732) (lf 17114718439) (lf 17114718439)) (lf 3383707))) (node (node (node (lf 319495) (lf 102258474057739) (lf 319495) (lf 319495)) (node (lf 2885984291) (lf 102260353220648) (lf 2885984291) (lf 2885984291)) (node (lf 1695823) (lf 972858892499451912) (lf 1695823) (lf 1695823)) (node (lf 1153061708850118878) (lf 8560289131788860375062) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1695919) (lf 9060384840) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 105558888153132) (lf 7449600047) (lf 7449600047)) (node (lf 120410684874907) (lf 5534689831825006821388) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211553) (lf 972886381901168672) (lf 3211553) (lf 3211553))) (node (node (lf 18143619751945) (lf 83568655400984) (lf 18143619751945) (lf 18143619751945)) (node (lf 105016045559963) (lf 1117012562409111604) (lf 105016045559963) (lf 105016045559963)) (node (lf 15637979301) (lf 999900281742016524) (lf 15637979301) (lf 15637979301)) (node (lf 3473749) (lf 114362364133444) (lf 3473749) (lf 3473749))) (node (node (lf 103914654638221) (lf 85766739230748) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 119852807929940) (lf 1613893) (lf 1613893)) (node (lf 974931) (lf 8191237155624174780436) (lf 974931) (lf 974931)) (lf 83565836697611)))) (node (node (node (node (lf 548875) (lf 85771235459100) (lf 548875) (lf 548875)) (node (lf 10805829787) (lf 1144000075715379228) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768226848774) (lf 747674512212148236) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523800663) (lf 7231817313704694988822) (lf 8523800663) (lf 8523800663))) (node (node (lf 1138699) (lf 4832264203) (lf 1138699) (lf 1138699)) (node (lf 56628003282983) (lf 139646433034280) (lf 56628003282983) (lf 56628003282983)) (node (lf 1008921229322190992) (lf 6125039683181291503624) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3318163) (lf 891813891624452122) (lf 3318163) (lf 3318163))) (node (node (lf 5570224147) (lf 139647037456468) (lf 5570224147) (lf 5570224147)) (node (lf 3959857203) (lf 119852807913516) (lf 3959857203) (lf 3959857203)) (node (lf 52232909938767) (lf 7231799293808627335180) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391797) (lf 972886382169604132) (lf 3391797) (lf 3391797))) (node (node (lf 7969714099905612644488) (lf 1116976278525083672) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823216705567) (lf 1116994970223018042) (lf 69823216705567) (lf 69823216705567)) (node (lf 135805726941351) (lf 6051207677487115059220) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359079) (lf 1071984267011932264) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597579) (lf 1116978477548142603) (lf 1597579) (lf 1597579)) (node (lf 53330676293657) (lf 9371954881531346681884) (lf 53330676293657) (lf 53330676293657)) (node (lf 12175202411205714526218) (lf 14497022075) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136905775325369) (lf 972867689532129302) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 112710479093893) (lf 102259413696523) (lf 112710479093893) (lf 112710479093893)) (node (lf 7046766629) (lf 1035951066443415592) (lf 7046766629) (lf 7046766629)) (node (lf 52232641470535) (lf 7453232278088559411208) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211535) (lf 7010501426313609642016) (lf 3211535) (lf 3211535))) (node (node (lf 29138736029701) (lf 1144034161180262490) (lf 29138736029701) (lf 29138736029701)) (node (lf 12416508055) (lf 102259413696564) (lf 12416508055) (lf 12416508055)) (node (lf 1144036915530023070) (lf 936836692818788364) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3375425) (lf 8191210143922015158310) (lf 3375425) (lf 3375425))) (node (node (lf 120409073885339) (lf 1143997876692238360) (lf 120409073885339) (lf 120409073885339)) (node (lf 9371810785588751483038) (lf 981890277923520576) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16040681643) (lf 828750302298767380) (lf 16040681643) (lf 16040681643)) (node (lf 3506553) (lf 999917877820375110) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000343173) (lf 5771689995) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454621) (lf 4832264232) (lf 123708011454621) (lf 123708011454621)) (node (lf 114912724082829) (lf 7305541231908302716936) (lf 114912724082829) (lf 114912724082829)) (node (lf 1810621) (lf 936856484699471894) (lf 1810621) (lf 1810621))) (node (node (lf 1187975) (lf 918839882200645643) (lf 1187975) (lf 1187975)) (node (lf 7315234829) (lf 139646432870444) (lf 7315234829) (lf 7315234829)) (node (lf 52232909840411) (lf 936857583271591944) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 114361558630432) (lf 3195163) (lf 3195163))) (node (node (lf 10256524826167014998022) (lf 702645109585575960) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953526425) (lf 1117004865827602484) (lf 12953526425) (lf 12953526425)) (node (lf 123709890961569) (lf 8560036924712169029644) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195211) (lf 8781650069469870669862) (lf 3195211) (lf 3195211))) (node (node (lf 1279039888305586188) (lf 837755296490553372) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1153027620096901280) (lf 1144034160575987784) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 17114718383) (lf 936842190913880084) (lf 17114718383) (lf 17114718383)) (lf 83571943604235))) (node (node (node (lf 1368199) (lf 112155286667275) (lf 1368199) (lf 1368199)) (node (lf 3422871587) (lf 1116994970222805032) (lf 3422871587) (lf 3422871587)) (node (lf 6375989319) (lf 5903633718300100444168) (lf 6375989319) (lf 6375989319)) (node (lf 1148553160883421374) (lf 7305631313796454940698) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214731789) (lf 126450682888203) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 1116998268757737516) (lf 12819226791) (lf 12819226791)) (node (lf 990912328639266970) (lf 6124985642184786214924) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227941) (lf 1044949473497514016) (lf 3227941) (lf 3227941))) (node (node (lf 119307280507029) (lf 1116976278524985368) (lf 119307280507029) (lf 119307280507029)) (node (lf 102816351084699) (lf 864793387868880954) (lf 102816351084699) (lf 102816351084699)) (node (lf 1605796) (lf 7453340366678639755276) (lf 1605796) (lf 1605796)) (node (lf 3424599) (lf 1071964475802632260) (lf 3424599) (lf 3424599))) (node (node (lf 8117288054694580748428) (lf 1116978477548339228) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953832472922519257092) (lf 1144034160575987796) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 811091) (lf 972886381095862292) (lf 811091) (lf 811091)) (lf 837753097467133963)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755301926486044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10671579287) (lf 1035913683047972892) (lf 10671579287) (lf 10671579287)) (node (lf 126457193447558) (lf 765696607303057434) (lf 126457193447558) (lf 126457193447558)) (node (lf 2040055) (lf 6051252714582900473878) (lf 2040055) (lf 2040055))) (node (node (lf 614411) (lf 9060401204) (lf 614411) (lf 614411)) (node (lf 10847144907794660253702) (lf 5772050472) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 123159329734800) (lf 936836692550352904) (lf 123159329734800) (lf 123159329734800)) (node (lf 3178761) (lf 7453340374375221149722) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 123154362794070) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 139646433132588) (lf 1466515) (lf 1466515)) (node (lf 105784551419033653416149022) (lf 8191029985643268849676) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359035) (lf 999917875538673700) (lf 3359035) (lf 3359035))) (node (node (lf 7969822190145161560200) (lf 864774696171208728) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953575611) (lf 1116994970223034426) (lf 12953575611) (lf 12953575611)) (node (lf 1071984270166769830) (lf 936831195797438484) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3482023) (lf 972886384317087812) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 9328492584) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 87046201075363972919820304) (lf 105557411594280) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13758980291) (lf 114362766286922) (lf 13758980291) (lf 13758980291)) (node (lf 136904835801273) (lf 936839992024809494) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 918820095354028164) (lf 102260219002891) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 90067113590792198824411146) (lf 1144040757645852712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 65426780905495) (lf 828755799051681800) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326223) (lf 7231871362397781671968) (lf 3326223) (lf 3326223))) (node (node (lf 83417800140907063963435012) (lf 1144037459715145824) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819259543) (lf 1144016568389681204) (lf 12819259543) (lf 12819259543)) (node (lf 193520556818464) (lf 6272631652368769122316) (lf 193520556818464) (lf 193520556818464)) (node (lf 3547567) (lf 936857585284857894) (lf 3547567) (lf 3547567))) (node (node (lf 8043492070650799079562) (lf 85764860084252) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691421881) (lf 981890277923536960) (lf 106115691421881) (lf 106115691421881)) (node (lf 893005) (lf 8191075026037589147668) (lf 893005) (lf 893005)) (node (lf 3375485) (lf 118761216098378) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11074117765) (lf 123154631229480) (lf 11074117765) (lf 11074117765)) (node (lf 7084274890716363292816) (lf 119852807651368) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 114912724033677) (lf 8190984947447971807240) (lf 114912724033677) (lf 114912724033677)) (node (lf 14093884496544902529086) (lf 972886381230080022) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302667) (lf 105558888153099) (lf 1302667) (lf 1302667)) (node (lf 385063) (lf 102260353220652) (lf 385063) (lf 385063)) (node (lf 12765696388194831515674) (lf 936859782294880264) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326235) (lf 7305766425083811184672) (lf 3326235) (lf 3326235))) (node (node (lf 10268893331) (lf 9371648634557661675544) (lf 10268893331) (lf 10268893331)) (node (lf 136352328261784) (lf 123151745450036) (lf 136352328261784) (lf 136352328261784)) (node (lf 141302345441441) (lf 7453250294686092181516) (lf 141302345441441) (lf 141302345441441)) (node (lf 3391821) (lf 114361558712362) (lf 3391821) (lf 3391821))) (node (node (lf 121506840682651) (lf 85767544471580) (lf 121506840682651) (lf 121506840682651)) (node (lf 5033746499) (lf 1117004865827668044) (lf 5033746499) (lf 5033746499)) (node (lf 909421) (lf 114361558532116) (lf 909421) (lf 909421)) (lf 9060401163))) (node (node (node (lf 40134926016521) (lf 5771722763) (lf 40134926016521) (lf 40134926016521)) (node (lf 12013838499) (lf 105558888153128) (lf 12013838499) (lf 12013838499)) (node (lf 14027448519) (lf 7231799291609604079624) (lf 14027448519) (lf 14027448519)) (node (lf 17249018081) (lf 7453223280784909303834) (lf 17249018081) (lf 17249018081))) (node (node (lf 270353) (lf 139647305891912) (lf 270353) (lf 270353)) (node (lf 4362461229) (lf 5771952172) (lf 4362461229) (lf 4362461229)) (node (lf 14832853149) (lf 7231790286609372577804) (lf 14832853149) (lf 14832853149)) (node (lf 3260711) (lf 828753601907441700) (lf 3260711) (lf 3260711))) (node (node (lf 119309428007063) (lf 864774695634173976) (lf 119309428007063) (lf 119309428007063)) (node (lf 846779546229620890) (lf 102260353335354) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 61029942616135) (lf 972886380558991372) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440987) (lf 999907981276201030) (lf 3440987) (lf 3440987))) (node (node (lf 8117414157133615890572) (lf 837755298235498524) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 1035951066443415638) (lf 1630279) (lf 1630279)) (node (lf 2023635) (lf 8560199058696801173524) (lf 2023635) (lf 2023635)) (lf 83567715745803)))) (node (node (node (node (lf 1335429) (lf 85770967351324) (lf 1335429) (lf 1335429)) (node (lf 14966579351) (lf 1008892084881113116) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 114359947665440) (lf 40136939708425) (lf 40136939708425)) (node (lf 2039929) (lf 7231844335302459260950) (lf 2039929) (lf 2039929))) (node (node (lf 1663115) (lf 126450682724363) (lf 1663115) (lf 1663115)) (node (lf 15503581351) (lf 136347495596072) (lf 15503581351) (lf 15503581351)) (node (lf 6107619411) (lf 6125057697579801018376) (lf 6107619411) (lf 6107619411)) (node (lf 3293449) (lf 972888580521803802) (lf 3293449) (lf 3293449))) (node (node (lf 12013756563) (lf 136348502523990) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461703188) (lf 136347495612460) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 140202833862863) (lf 7453178237092054122508) (lf 140202833862863) (lf 140202833862863)) (node (lf 3506491) (lf 891813892429758502) (lf 3506491) (lf 3506491))) (node (node (lf 85231410240267290920763402) (lf 1116976278525247512) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 17114341567) (lf 105558754000960) (lf 17114341567) (lf 17114341567)) (node (lf 8121032807) (lf 828747003763834900) (lf 8121032807) (lf 8121032807)) (node (lf 3424627) (lf 1044949475913433156) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483101701) (lf 102263909990440) (lf 2483101701) (lf 2483101701)) (node (lf 123705863954589) (lf 5771722792) (lf 123705863954589) (lf 123705863954589)) (node (lf 8043708269824413548682) (lf 5460866824533992112136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1121531562716496056) (lf 891813891356016662) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 647185) (lf 981886979388424203) (lf 647185) (lf 647185)) (node (lf 12550791339) (lf 4832264236) (lf 12550791339) (lf 12550791339)) (node (lf 16644833497) (lf 909828288926007304) (lf 16644833497) (lf 16644833497)) (node (lf 3211543) (lf 8191102054232423186464) (lf 3211543) (lf 3211543))) (node (node (lf 702645114753925252) (lf 1144040757645852683) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16577454231) (lf 1116998268757737524) (lf 16577454231) (lf 16577454231)) (node (lf 123710025212065) (lf 6272640659568023879692) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211591) (lf 936859784308146214) (lf 3211591) (lf 3211591))) (node (node (lf 1286173) (lf 85766739132444) (lf 1286173) (lf 1286173)) (node (lf 141300197744801) (lf 9150593972437638709312) (lf 141300197744801) (lf 141300197744801)) (node (lf 8523735143) (lf 972867689397911572) (lf 8523735143) (lf 8523735143)) (node (lf 3473789) (lf 1044957173300133982) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221798021) (lf 136347495235595) (lf 13221798021) (lf 13221798021)) (node (lf 8265006124671624741008) (lf 139646432870440) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 936861435992506508) (lf 828743704423596040) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141304358756543) (lf 999913476552638486) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1433735) (lf 1116998269764829248) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 1116994970222805036) (lf 4228243499) (lf 4228243499)) (node (lf 121510733439131) (lf 1044949471886901256) (lf 121510733439131) (lf 121510733439131)) (node (lf 3473693) (lf 972885282389524512) (lf 3473693) (lf 3473693))) (node (node (lf 1253401) (lf 864774695634141208) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957909018) (lf 119852807929908) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9445746397716005191840) (lf 882806691430170636) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3539277) (lf 909831590682116158) (lf 3539277) (lf 3539277))) (node (node (lf 121506572230797) (lf 1035913683047645212) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624729795) (lf 1117004865827684428) (lf 13624729795) (lf 13624729795)) (node (lf 958547) (lf 1071957876316946452) (lf 958547) (lf 958547)) (lf 702645106632753163))) (node (node (node (lf 79791760605864921497911300) (lf 126450682658827) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 801734203301724323) (lf 1116998268757737512) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 14966972619) (lf 972859992011096072) (lf 14966972619) (lf 14966972619)) (node (lf 3162371) (lf 936839992293244954) (lf 3162371) (lf 3162371))) (node (node (lf 10805715081) (lf 1035940071326973963) (lf 10805715081) (lf 10805715081)) (node (lf 368681) (lf 136347495497772) (lf 368681) (lf 368681)) (node (lf 1008927827197264028) (lf 972858892767887372) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3195179) (lf 8560036937906308562980) (lf 3195179) (lf 3195179))) (node (node (lf 101715094446217) (lf 837753097467363352) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559197) (lf 1116994970222919738) (lf 12953559197) (lf 12953559197)) (node (lf 61029808136231) (lf 8191264172823892541452) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 1044946176573243466) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 9371783744745506291740) (lf 4228128799) (lf 4228128799)) (node (lf 47834058006599) (lf 8486511200076538052698) (lf 47834058006599) (lf 47834058006599)) (node (lf 991349) (lf 1071971070456479764) (lf 991349) (lf 991349)) (lf 83571944112152))))))
set_option maxRecDepth 524288 in
private def p29487 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1be288dc09101e20b3402280a6829f04240b0814e9fcb034406a852e8d67014c7f240cb8d66032a0c2c05103091bc623c80e882db1bc4055408582da0212844c0630196018c8445119946e28d41c38a48a22f025485850ff820e43fa88ac68d0d2d444e037858d083144461eb8432a21f0b74835508d8e7e1d3e3da874e8d5b018c06586ad0f661a5c03f800520d91d06065908d02a11ac606586ad0d621ecc3d186970e8201f40038408a17f081404990bea21b00ec055508ba116032a881c0f508d2440a885c0f508de15ec881510981961ac434d807e8d6f1adc065510782fa1302882c06302ca0542881c2b308421a2603186888e53032c35987930e520e42880c0cb0d661e4c3948394a1ff12d485850d182ca434287ec6ad019543361ad8394a0db41b4149479d8f761e742fa46f9814e433437c50fb8aaa125287cc3d907e943de03182a5007e01ea87ac16501e60a9c16b9078a1e7018c020842300f941e603190990efe1be41488011000a41e284cc0630d3e1b1484c508ba1160a5a878c7930e5141ee065907b047143be36086d08d0b005c06586850d051c0e3bf8702a1db01b40ae821d068943ae08890e6a1d3039c24a50e780da087c0ae4b33825a04ac59950e3840a024c871473b8f461cea3a3c72d0e8d43960888144a1c70e440cf872b0efe1b52378c6f10195438602b90df84ea0a22357c6af0195437685b8232a1b7016c85d50d98d361a9215bc35b056d435e24f850309a5435604a82b6a19317fc86450d38f921c663dd8718a1a3018c07981fd0466053c36086e8882701c423b83d90825433e02d8144a19b1dfc35446238c46432e32487a70f761ee2349c6930ed143263038622a18f1f243bac7bb0ee91ea63d587a88d6b1ad406550c58ee21e343e647638f761d8a861c603061e0c7a32cc60f0a121962860c30f06391f163e387c520a142fe08690b0a17b11ec074468f81f21a3a85dc273051142be301830f215d1bf63d986fca173014404546f58f461bd285bc6e90d371e8c34d50a980ce0a9c85450b580ca053a859c165046542c603280cb211a0552857c31d206e0d7a38bc7c70e2d42b6081855504bd42ae301831d209e188a854c03d00f51a8e3da86a28dff1ed437f508ba1161bd2853c24f079d427e033909ea10f07ec0e180cb01521bc635687b30d411a3e04c804d01611a0637886f90d021a3c34b8745210d429635880ca8d13032c35686b10d021a2434b8741210f421c03f50a38f461d02850c6f90efe1d1284fc26d052542761eb84b50821426e086908ea13301ec001814ea12f01440445095813e424e23a80e8a1234234065508fa112032a360c7a30d814236360908b8f461ac2844c6b32016053a385c68f0e15421e003840a8d7b1ecc35e508582be0212841c07b20cf032c83386968da71e4c3695071a0e2032a83ad0750de14206101814e8ea71ecc378473d80d60212367c7b50d9d1a363d9873c8d0b1ed4357400983421b3c36986850d1a1abc3a980cb001210b283fc6d30f261d4a83ec6e5046941c683886b4a0f7419c37241b9813606e2361c6c30f261bda83cc14f00f641de35e90758f661a5a839c6e70d731ed435c5071852241be34786f8a0db1be4065868f0d6906f604d81bca0d709b414841bd823206f2834c30b01961c24833c7b30d591e5603782ef04e60a82348c6910f294196303865720c73f44310506180e20f6420b505f8042417601a82889fcf014c7f346958f8a1a543dbc7b70c91416e04d81bca0b303941d750218b4a408281bd0370e2d415e13d85fc8d271a4c3d75055845214d2829c0ad08c941463039038a05b40b438b504f8f4e1c3e3dd870ea09b180424d84a8a097184420184b8a093039c296503d8c9214dc81e87b8a08f185c33c83510c7941168028036a08708bc1da50418a6640fe3b1903d8f761e1281dc22d076940e63208658a06f1f1c3865007863e1c4632490070e2118962ff86248f3f1e7c2fa50358dba1d963d587648ee71dcc3e386d8a067184c33450318ec240be3e38772a05b1f1c3d2502b89721d843b6c7c70ed940a63d58710a04f0dfc328502585d60b0a811c4f508721172810c621092f14cc3d487ab0f0d123624680d5092d407e338863aa03b180424d84a6a037007401983f4a03309dc13a8376a02f09d4161501587320dca045c06b01153fb61ef8feca027034406a85268e471ecc391501181aa039412c500f80e2104a806c74320171e4c361500981b6038401b50078f561ef2802c2770bf9400e038847d0825021e0358103010d400624380e89fff045c2524ffd89f211827fdc4791ff308542934ff78066051a0c2c0ff00d606140424087830e021a7fac4f908c9098606780dd04b9096e13080d104b53fce309863c9fe315247f7c4790929022603580889fdb027c23e843e9fd715642a886509fc7151c29e86508a53027c1ed8fe2882b01c41ec84148a4b14a407285249fd311dc24a4fe780d604040444fe580d604040434fe3889a11d421f4fe188ee104a7efc37f1fbb13f43284fdb89a219243b987c70f6d3f6613c82c29faf13e43284fd5822e04840f84fd38bfe181c32085990b3616742de86230cae3f463d28fcf8f8e1f127e6c5ff0c1618927e5c121036d3f262ff86250bd20c727e3c6430a06127c26844478b6e111a310c5ff0c41) (ReplayFast.packedGroup 6 0x471226ac093012e190c26a877b23961ef28e8c093012e13dc27e8909125623fc83791c50eb61de28e6c6450c36024c04b8095239a0d841b183830bc219ac3d087b70a021d6c81784d51256473e8e284f511fd473639086492397180448451c986f6230c44f91c7861e0d8a8e2c097012211228e1d0cb0c4947063318372a37b024c04891bca37f024c048837d105a46f611681caa377435c8da8776a3731ea43b28621094e16741f38568a36f088c1e451b58f521892837c49d09ad1d160338745214641bc8d9d0a5001a0a4a8d8c09708da1d328d7c09901f603a28d6c01d051146ae27a84eea3530164059516f820645ba8d3c40b222a01fa8d2c21502061bc28d1c065096a1ed48068154a3431af4350519f838e029a8cec2d907660e428cdc04101ea0acc211807e8e530b641d98728a33303c422280470155465e020841f0816465688a807c9f97085c08c81b48ac7138c7e5455d8ac6192c2ae519380a602228c8c2092169463e0da81b9024213a28c6c0550289462e2658526a31311e429651878c36199a8c2c3e10bf941d683a8292a30715542465181a1fa0fd28bfc477083545f62818234a2f705dc873513784ca44dc87b5179838608ca886c05b221a1e5a8bbd0d9015145d62e68666a0fb1af483e516d875e0df48b65173888202a28b8c0e7091d45be2a4825ca24306242aa9120833f0d6c102819ea2db0c4c1bb500184424002380c26705721c04143516b87a610228b4c05f07e944a610e806d2251459e0ae91658066403a8b1c23501521a8c3735155890e455219fc33f066e17f28b0c483083540061799000a2bf120c20c515d8d761a928adc21d211542de85b8234a2b30f648abc483201d4556332913ea2a700c40a25151861e0d726c0cd730af63602888d1110d49453e3618298a29b054400bd00b002d452e23b848ea29315cc2d643bd877a19428a3c3d9201d451631b84c4a28712d40aa51418e9a41f289fc2f30ba944f62a08494a277406414450ef82a243bc0d05139804e0a2289bc6970ea60a4289ac37f03e1444637a8290a21b00c40a3510b8d7a421a882c6a50d8242d2881c6490e6a0ed287ec3dd0bf943d603d907721013fce3388ff28e031bbc38046958d2a19520bcc0ff02f242fe027873ca15f1ef484ec78b0a651d763ae87bca11704440ae508782ca4202836c6370b590d2e02a90e486870d0c2fc834a872b08341ca4009812e00227fbc0211fed1be604886f882db02440b6506580ce41b23e3c06721151f0e07790868f83025c88147bf85ae442a340c0690d010ade04a82b68f77025c88847b985c642fa3dac46b2139053e0fe814e8f6707f488247ab83fa43d23d1c09122191e7e32290ae8f2f016c14447938c82419203fc06300fd01ee031807a8103018c040407d80c601f2041c0630105135632184d489a3190c268419f8126067a148c067052102ae04880aa8573025415c41a1812606820d2c09303491036034840c881701a420540a78122029a217c097085d10260348408882301a4208440f80d2103a0d1c09303450a5603382948533019c14c429380ce0a4a14bc067052d0556032815482a301940a8415380ca054a216c097085910c604b84308153024405443218c060c8218fc603063d0c8e3018322895b180425644ab8c0212aa254c60109510c76301831c8577025415d4433812e10ca32ac6410ca90d76322835c89af190c26b44d38c86134a1b1c64506c50d86322836086bf19141af46278bfe189a253c601094d195e3208656810b01b404247918f561e7a3b7c7ab0edd1b263d586c88f1b1eec3dc47578f761d5a382c7bb0e091b6e3dd86da8d0f1e8c34346ef8f461bba35dc7a30d751d363d990fc8cff1ecc33f47378f661d3239ac7370e691c8639b87208e2b1cdc38a46e38e6e1b8a365c7370d951e2e3c6878a8ef71e343bd47718f1a1dc23b4c78d0ed11d763c6875c8dc31e34370478f8f2e1e423adc7970eb51d2e3cb874a8d171f1c34547818f8e1e3a396c72d0f011bae3c986ea8d071ed434147398f6a1ce2376c7b50dd919263e186488f7b1f0432447b98f7219223d0c7bf0c911e6e3de86488beb1e842fa468b8f3617d200bc68b002d1a1e34380168d071a0c00b467f8cfe005a86ec0f300c64372899c35b040a0b7c1c8510f80ce443a840c10d00ca4202854c1fb215144c607c804d0e79444e23b9112a183180c86050d78c86435a32cc6410cb1409604e9024a02f027480b4fe180e23f82897c1011fd13fc60818ff0887f027c21f40b7813202da05ac09901690a8603782a0858702741614fd9813a3f62046c06b011902ce04c80b281630264058415d80da05727e5c09b1f9506de04d81b6836b026c0da41bb813606ea20bc071082d10660388418a0070f7c801512d8202425a895c6730ca144a617990bca1bb437403d50a98126042c0e0819e8e0f1e5c38341ef81ea42a20f6c1ef0c9e07b2880c2d901ee0ecc1855085809a03e403590849ff715247fd43958a1e42c40aa85130d8a0f341ca450f8a22143c880512783c201540a45125842a151412c51238a8a096a20dc0710835448631b84c6a23f1514808c2150a591dfe808852c8e5742641e6c77f0e550f161e6864d078944761049078a0d7142458c47558e5a1d52042c04f01091b363d986cc8df30b5c078906b058e)) (q (ReplayFast.packedGroup 6 0x184c0678071203e4a4424a8f7325262164426840310894a4e03582a719814a4607080cf00de1254791528f8936412c946c5330eda1e0a42cc5ab10b14a2e7c1928981c2033c24a5287826241328cec1ff23394a1616b90648d031a0414952838bf609fa940c26505ca0a4a93fc053011549f6242841aa4f716349085279854e3b0293bc5c90b2549d61ed843ea4e7186c334527185b603c4852526f89c6416a936c0b1016a49ae1be8fdca4d313947f650ef840604340e0816121dd499e07c80888293076c0a451d586f64752932c06d00d6094c0c748938fba1fec09987e8903f224c4088131103d224e096812b1125498e03782a1005a03a2930c6190ccd497e3048620a4bb013c045525b8bce17a4918525989f61582913c61b073e489a8dcc5b5237216c292bc43908c51c1e2b5856900be1c1a92ac059016d494e7b78cc9083e3dea388c6030e2149466558f1d083e3c7a927c615249b19e431d524b8f1a17ac2545075a0ea01fa924c09f01323ff2923c12d209949161668d52a487005c0a752419b5e367c0e18cf2a47313cc91c487b813e026c24c849d09de21ea91fc31f247b1c543d886249213242432447118e22430291dc7a70e1e430291bc5ff246d48e604f809b0a3a13b291bd0cb0b4e188291ac59d0ad548ce24e84a8a46312a4917c31f245b1c543b5479f85061e7a915c01b005a0a22914c03b00f5489e33a866a8f431e8434885dca44b027c04e85b4a44719143c652218b6e1ef290fc49508c1487612383c8911304cc44447598eb21e6a90dcc17094d486632783ce9a630714698521785d209e41505215a0ee42d22f7c059016917962f285ef0971484e13e85fca42309cc15044938a5a0344249508d88d20f5c208908d0865483e03382650cfd483623683d70afe1042905c57f081d482604b846b0e99481e1598f28a40b0b8c10690a4a40703c407b8c44a40308648ffc36d036947f63068656a3f7084c07451f9842a03a28fbc555098147d62428418a3e711dc24847c58f8a1e928f8c6910f5946568ca8408a18f431c26951ef820603ec67e51ed899e10b28f5c2d505ae34fa8f4c6d30d4e02a28f3d0d9014d45ce3c587bca2df03b401d916f0a92123c0df9172a3cb027417580e8a3c704240868ce8a3c3047c82d51df8d061a623a0c0650e814356163826d21a9477602f8036a3b719cc33342b98c3a17f2133c2d504ce0b1415c4c1b8542007c044447d88fa306a848c1fd2122054a8ecc36d2049475e29987850f0e1d8c3d484ad095210742f38620a3ab0e5c1898370a36f0e0c8db47cb89361f2a8e9c5090cb214d48e5c78b0f991f2e32c84a90eca1f2a8e2c6790ca1052608981b48287052400e8142a37b1424299482d8eea20b28dcc2ed202d46d61aa863c98370f7c20d49098dc6073243fc44f0919135648484d510fd306607e80b4927f0164229870787b60fd226ac4d5127e18043208091012a16e438387a0982f1da43de493b8a0a14d2499c49b0ec6129a495c38706c124762db91c491ff15ac2b4805f07ba0fd2477c71b2052430a46ec24f0791230e27a91d48fb313dc3ec489f8ec61424416c7850a651f660d784ea8ebf024c04b906f093a1ddc3acc76509511b7e303862489ab025c04886df0e3a1d6c26a88ff089316dc22444d589aa19d446e867312661b7c38f86e1237a20b438b8671127617fc3ac889f0f6d1d6604980970c86191449588c3087206bc60d46df89aa19cc499867112761b7c48e860b0a02408447746df8eb224ac3af861b0bfa024c04a830d06261b7a3afc4d50c8619c449d85ff0126025c24c84d70ef6227c3de475d844614e23acc4d50ce224ec33989330cea237432587d9011e025c048875d09322474484860b0eb223fc21c84ed0b6a16c417685cd0ebe1b748de882d035203a405684bf1af91d7e26a8671236a24ea3acc4d50ce224ec04b80910b6e46e43ac84488ebb1354338893b0bfe19cc499867511ba192c04b809109d213ac21c88ff0b6e11243af875b0dc61e848de86451831135626a8933182e24ac279875ca39317dc2744c17a392190c60b877b09aa24cc27c88ff121216dc30087bca393305c3be872101260254328887f0606472446e423f849a08fc0744c19918606bc4164c1789aa24cc8e58c1912561d7628e89090c02474c47f8c1709d217dc33585b70b6a19441b288c30c8a1d7260bd1d311fe16dc484860109aa24cc28e91d70cd6199c2d78651182e1d728e7c1330399305e04980950c8a473c60b51d78b6e025c04886050c2624ec31287a70eae11228e9c4d5126614748e991d5887213a28e9c43909aa24cc28e87d9011e13b42fb866b0432199c17985cd0ca203a41b3848b231e09342b051cf86ce230a60cc093012e30628e5c093012e13cc60c892aa37f0e0c1da44d589aa227e2dc887e8dbf0d8c46144d589aa473c46e91cb11861b7c328485b8c92178c31246df812202548df86df10fe1c1e44f870705a20a0c42d51cba3961914049809523a5473e0498095239e230c322889f0c0647428e9c89f23a31edc187871706c5473e26a91cd86f6194260cd06f1211135626a91d11059135626a88dd0126025c8de86df0db21b8c3ad902f239e24ac32184d70bbe192226ac61b0126025c8e688c3073219ac28084d5125613d426d84d911fe306c60c875d8eba) (ReplayFast.packedGroup 6 0x1f84138806b0cfe373c2a08dbf1989373e33f806b1b9e09c26f8c1af06260dca6e7cdbf1981370630d929e9b6f17942c0467f8fc209c433f841f07ce01c46db85411b8136de0388025003236f4971467f8fc209c4424807100de01b40308db31b6e15042a2853b0a86373c0798df103063d9c32892df1ee6390c7498f230842024c0868f850ace3c1c01f826521ee1a5c35e867f07f61eca6f8d2a904e1379e91e90c29b9f36fc7674db79b6e4aa40c1817d1da537066df8f769b6f01c401280191b6e3ddc6dec183028936de6d984211b6e15342a98dbd1ed636fe0c192a89b7b03cc036802900320fd42208457255219440c192df1d2a391c6b3810d04061a2a6dbc0f300de01b401280191f3a3e0c72f8f431f7e060c0fe856702823c4c0df90b721ed36ce012801902be05126d4cf670a823daa3f0d2d700d64b144248da901c2033c2108db325da0384067806f0ace12547a087e11e2136ce20f80e1019e12547cd4da981c2033c03892d725ed0b26038806f1e7109c61388071059237b26d2c7a70ec612b2634c02900320fd2164c07104e237c494485411bdd09c607080cf04e210841648e031bfa44f470342c984e221241649289083e378c6348d9b8ace36f2634c06f1b8a1f861528852859309c420f8849019e01bc036801918d21f846cb8dc51bc637e42a2853b0a8636cc07981fd255e159c6de8651007e099415290f70d321a7437686eb050e08d411c81bf076202c41c08cfd03860b246d2836b1b9d1f86036806b0a8215246f28d991b6a063c0b2806f0ace36fc3f04c6980de01b47008dfb1b92366c6f385550aa636dc7e280f322ba11042268c691bea36a423483d72152132c21687510ace1a6c87b8dc0a2bb0384067849098d304340fe80f30882115c680868b83864572138c06b18d24bd41388859098e319a138c06b258e319a137c27104de1a2a97dc57f05ca42948518411002642c297ac06b18be4bd462d818918cd4bd60358c6900da088c0c792d7258f1504632484981c2033c035853110924b1c979c49518c94b9e3a190a3201642940058150a58f14c49634ccb883a332a963d2c710b2212407080cf00d612542638cdaa58f212407080cf00d64b1c24a8cc0a58f060c42492c6a5a7009400c84fd028d32d61518cb4a0e30b5c03090708f87024c3e1484990924bcc42c92d325cd4bce979859d25ea125c31352f985c641e297ad2f5083e4bcc42c80e1019e01bc24a8f411f36159c78882a510b94bd607080cf00e24bda979c84925ce0384067807125e64bd497bc4951f4d4bd642c92d2a5e7108442492e710b2038406792d325db12547de484981c2033c42492ed08424bc624a8dfca5df1c3c19152ed81c2033c03892ec90930384067807110924bb624a8deca5ab037406792d49093107c9448de300de371442c85671b7a0a9442452eb83123bd2974cf7508423e22973c0e1019e4b5c24a8f80a5cb4b94211841f1ef14b967b184211ed94b8e7b99297883e3d9a8ebc2a7252d212642e91d710914b860f580b0a5bf009400c81db028d457601d9105015139be0e3915c9a3b347473781c51a5534760e381c11a394b76038806d1c42058c6d852db8c0e195296cc4390b614b5e42c84bea5ab062412f52d38306131a968c3d7085942a606e8025036e49ac82d4385893a129c3b0902f0e2e134c0e090a904660e141ae52cf81ba033c0af825f25714576054915d0271469e00a8005234d407e309901ea5630df495852cd8936412a965c8e70266206a95dd2bb11cd4b260fe874ca57301b403592b8a583185c1a8924ca32f057c2604dbf9b8e0a946df4efb87a6465a77cc07100de01ac65682ad1df13ba6037806b19620ab477d48599dd20d4c42c92c100d64b143f082a700de4a247a052c181ba4b04067825f10b24b1c96492891dd94b26036816525123972963c06b258b4a2466d52c380de01b40358cb31c72059475e52c186a23ba295fc06b19c13ba642c8f8701c2037477486710a593ba607080dd0c7a184c296485981c2037442c852d1dd14ae695992b918be01b403592bd82c231d295cc06d256601ac64852b3a56605940b38d92a56736bc0b18e1a8d870a643618154a553009400c8144a517058c7214ee9a566057c06e80cf25163ba47dac35104bd3ba6959928b0c6e01ac774928919b93ba6037806d1dd23ed471d4ee980e23ba277ac0dd019e097c1bf82589dd305949548ef51dd210844224fc582c605946db4fb580e201b47338e5908420aac4224fb3920204c444b4f4f9f663d3479d85771e9d3ece7e28fb30af23ed27e2c57b0afe3f12959d2b30c6e216407080dd0a5a4a2a959d2b306a6216495c52bb903604cc44652b390b24acc95cc0df01ba01bc03683430c2e0d249268313075d4ade84e9038a56b16fc32a509da13a1f32959d2b306a21fc2959c3050fc14ac627b81af03e14abe0b281671b2d4ab69488802a5570aa464752a980de01ac75f8c9b05563bd2449c39906f60f2a40fc81f11254a9e27b8650a54b01bc0358db91b5a0aac62d52a382624a1c950d22d21854a7e037806d074e4a76189834ca53701c4036806b1c7e32f40b28ecaa533200c3fa84030ffd216642c84c0a52f01bc0358cab055a3bda94ac2a70fc14a4e036806b1c8633040b28ece90b30d4c42c529180e201bc2cc485981c2))) (q (q (ReplayFast.packedGroup 6 0x114c6df8dc49b1f01bc0308cfd19de11342aa8cfb19d6363604b8165109105b62208c590416366c2aa80ed0076024425a820b08de01bc03085671b1a01e40b28dad02da36aa6c6c06f00c221246dd82ad10993166220806d1b2e115c2aa8ce71b1a0804036806b18b203b401d84211b3a01bc6c88061054e05b42b38d8e90a31a2c0a4806d10a212d49448d9690a30524345846f00de01b442884211b2a4a246cb8dc50416369467e84531b7f37cc04b82d7054e03d483880112161369694484411b3703b401d806f1b8a0184153816d1b35365607080cf25e1214603580e1019e4bca345c0710d1621446f64d4b8c6e06242624851861236fc0f145818b7e1602349c6930c4d1a2e18481e302924a246df854d00e2154c3288555005200646d8868b07e9210606e802520b61aa61be81b68d1701ac0388c6100da36540b280f3041614c428080dd0882113422b8deb19f2025c235803b0d163684354918f037e458a354c06b00e23184079806106b20d9c3948de08d170594079868a8613078c0a480e1019e01c4036802900320c2435483f50882115c4208dd31c7e358410588510929313e38a832290a301ac0388cbd01da01b471f85550aa64a6c765865125be1a2c74748418d5200a400c83f5089a0c2403581e302921404036884118be31d465f84b52512154c32892df190e13b426789129083052435481e301c2033c03684211082214472484b5189e1252428c84108421aa4014801907ea113418481e302921404037806d0ace4a242a98c4f0ca212d496f8e411c66383471584ed099e0a944284c4f87ce4aa425e8901123e369431348418d5201ac0f1814901c2033c0368d93096a12542aa818d25721ffa419c4cf1b3d1aa603581e3029201bc03688331bae33047218f230842082c25a8f850ace1aa478392931d9e00fc15280f300f61a5c35e8152906701c47b946a982fa4aa2184c02900320fd427e8455004a051c6eb41e383c600a40128019061213e427d83f5028e20ca184c30903c60384067848f08aa1aa4419c07100d6319c6f7841f1bc91aa60f1830901c2033c969848e8d1704343454309829201c47d3867f00de01b4627841f1f363d0472e8567096a3c44152884c83c7052403581e319b63a54037806d08de09c420f8f9b1e8239742b3820b096a03d41538f110fae099483841e38292140407080cf00da018418488412512352c20f842110661aa46cc8e511cca078c07a82a70ace3fac71784911c4a00fc2208457040205b468a46a98292352c25a830910824a2435488338a0201bc0368dc71c72078c25a88329a9701c40378f3900e201b472b814906122104944850100e2352c0b28def1dce078c7f54d4b85ae0c2415380f50292082c83c487588de018410584b50fae212607a82a705ae1d343a08697000601ea420c30900e20524037806d1eea391479284b50d530a9c426430980d6330c94486a902921404038806d00d6078c6688c7f08de082c25a884100d616743eb806f196601b463f807119a2018432887e11fd618cc33988d51932247c491830907664bec3c94841829201c40358cd100da31fc25a806f1966338c154884c906721d4328867b060623520f1c64d03c6157a3f0c67b0ca20f042af46a980d6319a33fc271189d152e7cb84231f61151e20f84211f451006038806b19a109c62108fbc82931f8433f86a90a96107c0a488691f4214f47cd41498d5209c43f0867f0a8e3be40a48f8103c615920a4c2710fc219fc354854b1df2107c037806d1082052476f8e510f563cca0a4c2710fc219fc354854b1df22104210806f00da05247798f4b0f5639920a4c2710fc219fc3548ef900de01b40a48e390ace0a9c71784011a2a15661668832829309c43f0867f0d522104424806f01ea156475e92c30ace07f477e803f055a01ec34e86eb046a08e41d98f2d02920d9c2008e810386352a0a4c0dd00de052487a8e80908315240f18f868ab31aa415382711e2615644204f13854e20ca77cc5470ca1152e33f854b1d2b01c47d3454b8fc219fc354854b00e201bc03685491cae3ce43d58ee685bb0b7484f4e07854a44da420c3031081380e0128019028d37d616687a321b201ea650c2a71df11566012801906fe051a2a5c0711f5d151e07080cf00de01b403080f51942107c2108df5054e151c7d08fbb1cc63f0c2b3855909223c5c778844108ae00fc0fe816d1b11151e036854b0a8e3bb43d58e5c9beb3d242a38f4099430b2465480710f563282654c07100da395a650cfaf0a963b9a354c67f0d52313e0358cda83c705ec012801903c604fa434c029003213e41fa46a981c2033c24882710d5221a20b6c2d704ca0b340b64401819e0064970416d82da02ac20086a50dea0a4a434c8690add311e15192848d5309c43548869804e1e5a354c6a90ad51f4e30986388d53115c22684410fc219fc95f85490a8e14f42b38869239a0ec4650806b2406037c01382c30fa6311c6278ca500de01ac02280ab0d521c2c18582a31965313e037806b05ae0b546544c4780d6480c038806f00da01846278c45188e31446248c4123d607f4151846920d1328606f806b004e0b0c6508c47058a312a434c56708ae19fc03588691bea0b34652486990d20c144194dfb858616d26fac06b18a9328616382cd1941373e2e386688cff) (ReplayFast.packedGroup 6 0x524092806d18aa063c64c87cf03fa04240308c8b01ee423a645c06f00d60b5c6594c5580d6336c2a881d502920384067849502120374067806b004a0064298854919c2082c23784b50faa1ffc36382490e5a208c28b84cb036e322c0e284cf18aa336422780b28aa301ac0ea814901ba033c0af81611932336c2a8825f0a92338425a8fb28aa3154494445538bee17ec1a64261829201ac13085531a1a058c6614d0d8aa601b472245538292049413092b900d601b42a98c750d164a2a2a9c06b04c205240b1812525721a2c660426180d6098466080e1019e154c24a4ca9808604240fe91051b35154e2a9826100d61554661455380d601b41308c7503aa0524092818d0ffe330c25a85411989098607a826087d300a400c845b07e909860a4826103aa107c03783e903de3c721f4c149007a098403d83e90ace475a200c44d09210fa60ea842104c2052403781ef1e5109860ea842101c2033c03886970e6e098497292e91f0a10042aa848f088211347bf82c988d20f5c21742618d2e1af434c81d5029201b41f484010aa63e04721810923223d8465482610a8a1f547c1426182921a8c01e802900320fd406e8025088211442298d65015206fc0e282611d260efc1644ca9829207540368e43021201bc7918697007a3df404b83d7241e1f862b38f068aa70fa420080e1019e01b42a990fb1c89154e07080cf21f601ac0ea8149024a01b40c992890a920c247c344018d2e1af40a4806d00c2154c2008ed1029e39122a9c14900da1a5c35e80611d9e053c721440180d60524092806d031a1a64351803d01c2033c2a9848f0882115c3f08401098f140442c84c68fc3386c6cd8d0c8aa71a74375814900da14c42a9854d0a8219442008e1b1c8e080411a81c7038234346e28e0c8803052434b86bd03aa04242008ed30fab082c2a7c4b502a110060a486970d7a01840a743e98d2e1af40ea841f029201b47b48f671c7a04241f485551b523b2425a87b287d3075420f92891ecd0b268e681b483ab0b2403881d507d21a2c7b943bb87060d0a164c0711eea07563f081d507d20524200807101ea32a40b183bb0a9e0b2415382d70ace44dc787454f80e200642a78c191f4d0eee65480711f4e35dc6ba816301ea038406e80cf00e201bc0308f390faa3e9416b81ef07761a5c34c86a322de352c7d74d758052006422683f49a97082c9044d2b8032115c60c47e1829210041f4807100da1a2c3f081631ca9347613282d72222328616680a68fc310041f480710d16062403792951e6d07561f4840100e207542a5868b0d710756200807102920fa40ea8d4b1f4d1546129824f103d075694485490aa21a2c3f081d48fab03d4038806f00da395c79c8f91054e0b5c88e41d580e201bc03687d51cae3ce40b1810903de1a5c35e91911f224a247f581d521023a723eac55525a91ae67ca84231f55153e7d384570a95141e06e80cf03124b5412b854f0aae079e0f3865087d30524038806d0a0e3884084806f1d72049420092dd01ba00940f782d70d2e1bf435e91911dae0fa40df86b91a56347490081b51d860d6486a46b9829210042838dbd07d301c40368e210212049496e806f1d7207bc34b86990d721a8c07a803d00c204e47728ca11db60fac1f480a91b7634ac76190e11d62483c04b87d5089e3b8a650c071005200641fa844108ae02a46954507994235d4200814902ce01c4037806d1e6e39540f782a705ae3e9c3e881fd0212059c07980610d2e1a7435e874d0dd61ecc11a85310a0e4b5a6bacca10292033c0388019037e071c0588d749bc313d42304dc783de0b5c8334dc5819e00646dfc1dd0161328607080df01ba033c038806d194207f40fd81ff040238fc7088e4b1cb236fc42083b706ce0ebc28e84949b7f32840fe806d00e2080472c8fe32511328607080cf194212526b6d0d903dd3286200814902ce03cc01e8d6d0dd21a6c03d8019004e0a246504d958a9a36526b6c531080205240b380f301ba01c40128235047206fc0e38dbd1a3a06d46df8367076635b26dfc0dd037e009403881491b7a34740db84f3038e01c432885531aed36f606781bf003202c26cdc1c71b3536ee04a826d0d0536ae0218d9b81de02a26cbc6bb0da1075606e802503aa0d9c0da440180d601c42008cce884f071c8b144019b2e01ac038806d18f205246cd8c9302c2109c2008dab097a01c40358cd50b4a01c40358cd50b5221726d5c06b00e2335465e8dab100a18bc2d092ac9b5701c403585a519a9109e03580711b2e366c649842719a1369602180ef1cdd109e2ce814900d601c40368c7902c232f431b84270e961eb43138805069e217418288de9b3701ac038855519a1365e03580712512333a6cac5530ca13646036806b18f905260a48d8d8ade318e00c913898b3059485b807a90a30b34055468b8aaa4a22184c4b50ffd078e1be8650829300a400c83f50612078c01280191b7a05220b6c06d00d608041058c6e82930524345846f03c601bc030885118b2082c25a816d18c610846fe8dcb089a15546fb8d8d1b71318e220846f00de01ac0308c6518ba31ac226857b18c61ed41eb873f1b1f1d3c217416d82921a2c0f1830910a2316425a83e70b3a18dc0b684290e961eb4313891e82db078c0a4868b10a2316425a820b08de01bc0b68d8f08ae)) (q (ReplayFast.packedGroup 6 0x1892343c043084d154631b8137098912de1328c4684d30f0c96a41378612052413081d504d236343cf818902be01ac0148019096e04dc64b8ca908820fd209bc4b707ce06240af8c69088204da1c2d1730a7104de0218091021201bc03580610aa2323c65781fd038e03bc6cd846907ae39bc35286a10d4e1aec36086870d9a1cdc3a686eb026e1f54188842d05aa0e122a8c0a100d632a464a920305ae11a42a8820b1936150496b455180c20244084908e896f06240af810901c20374037806b00c215446958c6918a231146248441012e11a41eb81fd01ee0b5c28c84b7096a1d3c62b842d0a82462a2a8c18900d6325c0fe806b19ae11a404b806f1962057c084806101ee15423cfcd8d005200641fa8d8d08a635d4134806b0f3e0244629479f9b1a0c246ba826904c206240358c971b1a114c2208d7504d201ac3cf8c528f6713940db479f83fa09a40af814902120754037806b00c2071c0778dab0d4612dc16b8cb08cff113c60c455185ae423a2a1c365202d14660fe80f70e8113366ca849486d7024c048809501be01ac01384cd1886312c1b582c2899b024c04b806b0032371460c844f191112de35f86af07fe0542135d00d082109a618482610312057c0ea8149083e12dc13484cd00de34ac1358eb6899b09a40ea8421083e052401e830904c206240af806f099a3b0475b8d270ace31a40768eab08820ab46fa44cd84d212dc184826103aa052426680f518d211040c4815f0212038406781ef0d2e1af43ea8519227a34ca28cc1ef0d321a8c01e80ab021207bc34b86bd23221a643518421007a018401280270a3202a416381bf038a150c2b38e751db2476476345439d5e3ab49008e68899b09a425b81d5083e052418482610312057c135c10901c2033c0f786970d7a1f5489e8ee084d307540a4815f00c219fc0fe80f3096e0754210841f029200f40af8309021201bc9448541097a09a413587d51a563cd2135c53101e6033c00c86c10dd208d40df80b084d30c242a0853103fa052408481d500de09a46a18f35038e41f43ea42698612150429881fd029204240ea806f00c200a400c83f5088211342a185510ace109c6078c0d1a8e353469a846907ae12d43ea891f0d7e1b1c313874f0d061d1c3d3842d04d609a43da84cd0c121e722a8c1091a9e3d346cd91a10fa9150e04880971a8d12de0ea8421083e052401e830904c206240af806f096e150c07985510f3e3d1479887b300f6159c77447b3883e01bc798810901c2037434b86bd0e6e1f543d98c691e860fec1ff844108a6149c79f84cb08591e7e030867f83fa03cc08481ef054e0b5c34b869b0d7a1d4c3d9840307fe46ca2a8cc6301e6108401e810900de01842a885171e8a146478a455181e6038406e806f1a9234ec15290f70d2e1af43a987d50f6646446c284031ae214b494086651b0d146604885188a87107c210803d021201bc0308edd1d763bbc2a18d2f012203b42b38eb30a33099428c90f707f6477a2a1c5430ace3aca2a1c06f1d7600f4030826518d2114c775809707ae477c0f7451984ca0a9404880ed21ee1a5c35e8753241e05441fe80c50525145e31b84be896f107c0c480e101ba00a401284b709e613e443484fb0a7606dc21f8edd1f3a3a647cc84b5099e43ba25bc421083e12dc03782a71e8a3ba42b38f30896f10840c4806f096e3d143d58eee896f03d40af803d00f61a5c20f818900de018425b85670fa221347988edd07fe0b5c96444b781ea00f403d86970ea61af4084806f0a2e107c7988edd1e1a0b5c25b4517821203d401e807b0d2e1af43ea86990d4614c4037802900320fd422085171d763d0c0fe8c591b36150c0e08d490ca2371473f451781ea0b5c3d591371d6512de3d9826508060a4a1cac4a50bf90c260a481d500de154420f8163061219fc7a08f9b01ea0a9c16b8567226e3c42184c1490aa2058c092806d00d60e540c787ff029215440b181d500d604940368395031e1f3c20f806f00c20ffc1848f331dbe03cc0fe8dc68613075420184b7029204242a8816300d604940368395031e0c2428b806f1a563f8c28c87f10f3e3af40f782a705ae1a5c3a982968f3f01ac092806d031e14c40b1803d0fba210428e88090f3e1fb41be881e8f3f06640fe80f301ba00941ac81b5037e31643f487e5070e1e7a3eec06b024a01b40c781ed0fba1cb60e381c11a411466035812500da063c1bf881e8a2f075420f8fa11aea34ac42e4395896e07542a8814902c604242a485171aea34ac1ca87ff096a217228bc4b70a9205242a8816303aa107c0378f3310ea3e821cac149024a12dc9328549044614c40ea855102c61084084826100c235d4695885d041611bc25a87d510a61f5c46a86c70e5a189c28b85190f621cd41da8389070e03d41ca485d83aa10840a4803d00de3f0c7a48d891f7202441eb81ef0d2e483c2b38f1690a712d464544b7829215440b181d504c212dc42984b519161ffa429c4b70aa22164944806f1e820a9c42e44b781c2033c24a81d50aa2107c7cd806f1e8219fc2108917096a12dc31087af0f16159c78882a50a66214a48bc1490aa2058c0ea8421024a01b403589170ffe189c0c787af044633663c5853899170d4c48f4c55826624022a8c14903aa0494036806b0aa231540c78c8b07fe1ffa645c55100d6) (ReplayFast.packedGroup 6 0x31f663e84aa9c1b305c2564e09862637de1d283709beb40d48264def88ea125268bcd170c4937ae3388c9491e300a447848cd805223326f2c5ff0c0622826e3c2eb04320eba6e2c033004205126dec03120b536ee33b8650847708ec0744d9b874e366a6d5c7cd0ca936a633a86669b37186c3374d91870e432481691509b1b430c82790c89b1318642cd4d878b3e497a6bbc5bf0b3e1e4a6bac3471ae3085c08c81b69adb18946a6c7a70e1e1d8c6404d4b8be612a26a4d22d0951350e1408d3b87ce15ba69acfc720624132699c103092934762d58d1c9a63325c2544d2f8b5615a2695cc170955183630692b49a4f0e941a34d1d8c2a164a4abc1330262255a68bd2ef0f4d345624e906f2062129a4a6c13302622532689c0e304bd343e8e3903721811f163e286249a1b04cc82647dd826608b43ee904c81bf037c01b4d098bfe18045ad4d078b7e47f266bc0652121332e2bd85069963167c2df8506995f0d3c1a14ca98c821e343d390c8911b00a44464ca18266326a40dc0291035326e2568c97a45a0c8a473c02911cd25261178948992b184c3354c8f8226051a645c20f04b932062548c7d8be60c7a63dc64523a124263008133121131de3208607238531c686586268df3019c37c426981e609a20b6c0f702d91a1e07786868b0318342c04c6d856649e2634c09124e131660339204892711e42494c578416468a629c2df2199214602288508a97108466545478a8e152a628c4f524ad3126238920a988f010c8cf42b785be0ada622c4690f751ed603487b4951713dc5454c43830e0a120f7c21b03dd1ece10d87b29883010c6cd414f80ca053a3d1c0ed0f4530661bd901490bb19d442e4559843615622a1c2eb0a851f4e33887d2981f013493345638436158a606c671206530161748fd8951706bc276493f812602548e34917890e0bb407449078b5618ec194859490eb0c4c1a2486984460f3a42ec39f24e51ac63588001001e4652429c43f0b6921060b292f88fe303d434047e58bf60d223e7c05121751e7e16291008d03469c340472d8ce619aa377c05b028d1bb63968d311ce51a2e308860b0c1e301232fc59f0b4e2a2a138ccdb04e23e9a1f4c03b07d11566090926e8aa305d4898452b84ca0b8c14845078c0e418c32a44278b0a49f21f4c0ed23ce01ea1b5c12109ce416a142c0ff011909a6101816520fa421a130d187075d07be23f84e50a55075621b85b08293091c1bf8675079104de02c80b0818b023404580d50042403a014c029026e0754062806d1cba107c728806f1c72108473282a71a5634542b385591c5d0316036806b18fd00a6036806b026e09840ea80c5050a05240148c6f0d1631f2014c0e1019e00a400c842701c2033c24a841f03de01b471182690ca107be06e80cf00da13f40f78e23031209620f7c06d0d16115470f4149850a0314036813703aa0524037836b007a059c283844103de4a2471b8d131ada366a0f7c50703de0fa422c855083df038406784950882059c079806d01c2037403780610aa238dc22986511cb6025c23483d705ae07bc34b87370e9a10b40ff82010996393472f865f0a55141e07080cf00520064213c48f07ea15421fec4fd03ed0dae035813700da03149448c7c850b031409b81d501c2033c142841f092a3642142c261018a4bac036806b026e07540a480e1019e0a146378c7718fa123c6958441089a310463d804308d20f5c6cd82c98d421cdc2174285a5d601b4092806f007a108494485511cc238dc2b38e2d054a388c95780f321ee1a5c34c86a30ea601b40378e3704ca0b5c14983fd02da344c6e28e150126042c907416d838e3282062c13703aa0524164816d1b2a108420f803d0a821554037806d050a031405d836b02ce08047338e531c76159c7038e3086d702ec03680dd00de009470f8e191c52389c6958567040e08346838e171c1238741538367036a06fc68e42858842107c01e85410aaa01b4037806106d6387c70c8e291c4e34ac2378d07012203b415382d70d5e1d3435186ed0d2e01ec2b38e1704ca0b34650812b05090dae20f854100de01b403080f302ce0dac8ae84271ca638d4687846f1b8a383c16b81ef0126419a213c06d00de0184695844d1a12345c688846f012e371a1b5c16701e600f42988427088245720b6c2c90a821554036806b026e07540a48c6f190205b46ca86ef06d6141c62046ef88de01b403580191a5630646e28c770882113c63683d318f6042c0e084cf085a41fc0d0450780da01ac09b82c903aa15542a08c8102da11bc6378149008603bc0e3806b00da01bc639806105ae1abc3518ca118c631c2143c6a50dde0a1a164c1371b22075409b855100da09840a4812500de00a400c803d0842398471b85071c464abc07983f50ace110471690f70d2e1a6439b86a31b36344c49f82c91cb5141e03688690ace155c71680f500da01bc71b82a50312037406786510782095c28381bf1a3a344a2a8c06d1b22107c72743098932129a09bc30904c2154409b462f893a129a09bc137061209840ea81490f9e1e7c0b187e5252218bc26247e580de01ac3f287f10af632c43458c8e8fe3241c098889c8fcb01ac66f868b19391f763b187d18f0a14e23e7c14902c21e7e09b830904c207543cf862f25224a623cfc137098a0c2235dc6551fa2)))) (q (q (q (ReplayFast.packedGroup 6 0x430a91ec6730c2648ee25e863ca1df01741fa50bd820642f2774c59f21dd158628e85609bb308b429a4ce39bb2330c0b18e4499a316cc602859a999b026c04c8ee88a8f151c6668cd119c548be23584cf25a1487e0ab8348a2db17dc2fc812280470df404d809d01ae03648b68022816b03e405a51d781a209148eb40df81b2037a90dc6cf0d31163e2c785fca41f18742cc4d1381a6344a905c20f20b548160fb81f30226433a866c21303d93bbe01b81ab1ddd1a2e34590cca407142485751fd866617f28f5d2b319224af462f51d1861e47428f3ca53149e0fac52851d98c8a2cda5cdc6430c8a2e6a780d2451e0136f66de82c29dd3033406b8ee8a3af416c0f94e25813e3892781c22106e534f669e82c5059a356269ecd3d058e3c0a8e8c38706bd470e29684eca01b034480651ad842e05728b9c56b22e63f4602f856884ef09dc7e850ed8432416a7a9c031235938961ed8036995317fc6544d9998fe36d463381651b313266084815098ff326463f81671c4932660b0816319310f8e1f1843e9ea343b41a44cb79ea232dc20f8f529a13180c68451bf868a46f60bb834ca3770bbc150419783a607640cb51b5870e0ed27c9cef107663e4a668c41d19a146ce2fb8ebaa34f18748b785fc94c3298452651538506343a651d15319460a9c77b51a3850643028cfc349232b04742fe518781a603441d751738b6a437c2b5516f862a0c5c01b516388f2123a8aec2f10541195e30386568d77181c35d484980ce2122869c3872072434c1b05153855a0a8c6554937926e24bc2818922a27b331c1538f2898f7127c288904a9363180c63d49ad931214444c349ab935626c428889ac936726cc28189ae8d6301a4358513980ba051289bc4fb1b7529868608a60822b045408b85fc8aaf155c33e511d81aa039412f5111824217f2882c317068908ee122823a9f2b18047ca510186a60d1287bc3871183230428488baa19348ec8644d07870e341a416c505105943be2db8622a1ab0d5c7874e818c42432474050cd8c122fea865c2a9056632aa863c5b7246d42ee0d784eea16f058c70350a98ab6159428f823ea13f18742ca4bb7893a126c5db50918c1e424432a509b8cee12f48da43a986fa0ea40d383729cd312747344e5f893a397a244c48b091203a27e1cfc31f99424686284ba9f871e9c3d287af0ec61db43c58fc28f8b181c3e24f7f8a023dfa83fc1af1c3941ce39b86a0a0e314042de866e9caf395c3cd4fbb9f761c3274ec49f1d3a134a835c38320d3183c24f8511218e40e21fec0af07f9419e1a9863aa0c704c4711505d8a0a41aa4d5c5050a1226aa829c671181a121c64a504f803e454a74ece9d097540de23f8526a06708bc8df5031835e3b92816c5030a69326e0988c9a9fa315a402f82889d630df475846578c4a3f4432b50158c1646ea806c0e5091d401e30c86689fb30c0c17f8a749f8b0c145704fc3a09a12ec0b0853498ef17fc63b4a7986060bfc53c482d905a13427ddd02f09a5227e44f901c9f7341043174fb38c720d5426047998f161e627d8c3031f4b0c1451e4a41860a29027a1cf4300b207d271ac3eb1c693e8e1a9863e9f4341741fa4f9d86520dc2779cef309dd3e660188035094938be0988e2e9daf00d476b430186020bdc0654aeb9f322bac1828a429f330c0c17f8a7a9f2f03542964f958a661e143b1924a9f230fac80e4f7f8b7a199a7b0c13124653d36280866a9e97125c3124f4383e207d407d80b49e7f007c01a83f48bcf179c71a485b90b61c5418e85ed0bd2470a79cc5ad0ad13cd61f8856e9e6716e43114f318132027c06680db243d3cb601487f48047026c0118eee9daf00c42528ed686370c6c1b84f158cfa49aa789c1031cb93c3e0ae83429e1b435c281882c9df311fc2408e2a9de711fc2964b699de62da42818b629de714242828b5e94b30bfc52c4ee586fa3b941b9821303e131c62ff8c709ddf0dcc1ba809d06353bae04d809d06e90c6e18c831b006d3ba612f81f29dcf180c8034ee583e207d407d825e90b71ec442d4ee388c63b8607e84949dbf16f468e4edd827241cc11a4edb8cea0e643354ed98c0e48fa76bc3190bf93b4e281882d1f8d3b1e032909a9d8716ac31f4e6f872e0c4c7374ec185060c7275ec51125b53aee2cc85951d6f12148074eb3a00a0a226a4cd4906413ac60d78eaf86260e9c1b94ead86260e9c1b84e598c863962755c6711c1d3a763b787769c5719c47154e9980aa02c20e4c22903912fe6288850517f139fe2fb8e7e9d2b17fc8e14e818c12182c5fd4e7f853a166a311c5ff0c45165e80185969ceb0c4c1d183709ce70c4c30b85fc9cdf21d41a6834f02b939a624f8b0c9ccb125c8644e6186260de272fc49f17d1397627e90529cb704c42544e558e2a395272cc49d1c69395e8148e558bd20c72729c12d1321394625a8d009c9f48bc2564e4d8a121952725c49b1a91391e3c087a49c83088c8df4e3f8f1646f271cc2810ad538de07182569c6b180490d4e318c0238c43de494f8262253a6a5d0290eca352c1904e318ed24a1a717d22f250d38b61168227131538ae30986669c4f0f8c2fe4e23989e192270fc37b238938761bd8313072e0dca70bc1331adb496c6b64e15897e3c92708c4a3036613aa255c7130e2a1da432485eb0955383e1d3861b0cd5) (ReplayFast.packedGroup 6 0x374296806d00d6005c48f83530ffe366406e80cf1f69005e476807100de01b403580610a12216495f8faf1e92398c7008c3d0fb600f40b18109100a063c111890b0962183c28486410a6a1e143c187631f9e09bc80e865907a6005c8c8457d805223ca0bdc17b12460494476806d00d6009400c890f028a41343b487630f5e1e142be81950446200c29a457d92463f341a98940871706bc2fd837282f7049407080dd0a5a23b403780250032009c0a2815f0716142495f88591e923e1c0bd8ef101e615f41718e0705123c5a2bec5090f8a101e3e5890a8717009400c8145028e23b409280e101ba14b408788971202101c1c58d6d25160d4c27b806f00da01ac0ca81d10fca13aa203c913071721646b6891e821f186c08743118bf217dc0d787d906fa4702087c8310d76202442c88ed0c0a043c485814b89364a3425c410f9062202442c86bb02961e4407080dd0a5a043c30e8939080e01bc0368e3b1072250445087db11da01ac485929b02be0c441c1838907160d0c96a81831d7e37241188129211d0c468e987cb1e5e088c092832d0319043e418880910b21aec4a088a11bca23b4485849b0c821f6c30280610c3a24e4202857f0afa195484887c90f9a1d8c3ce878b209a043c1888535026a490a41cc0e101ba14b442c8941253e23b2418c6bb1012216448f48098c2e1aec476861b2515200e038806d1eea12d4722479191da237c42c861311c6142446a46bb82961aec3c888ed11aa142430d88e28d771e4435d861b12251aee404879111da1aec27b86050c4a1e9c38788031c2e2404284861b121d200e280880310451aee47688090f2214042fb84eb033220e411688ed0a02181431287a70e321c3c35d88038a12186c40188308d7717dc35d835f10991aee2fb86bb070e2132401c80310c1213641187d9117520e630288ed0c4a33643d748098f2223b430d92a9112d1e463c888ec900717dc3ec88c92346220a3c8c6051e951aee30d89228beb13dc81845e5835e15d61be83728297181447692991072213430d87910aea052c491892f1012127c7e690150f4e1e943d781990e1e1db43c584bb0a6a058470e90c31191052e2ba8791109a20e4476929902961aec30e85bf1235052e2f2861d0f8a1aec17383b10c0a052c2df892882973f343d7878b20aa1e943b687a70e1e127c80a85350976052c0b090c321c5179630e8cb1100515d63c8861b109a20e494c8caf0c0a18741a788c107060e5c5cd87c50c3e17fc491890f127a232424d8f3b061e1d843b485f50eda1ebc2f285750c4132be036806b004a00641a79288903f00a44744791903e066407080dd0c3614b4426883911da4a64302806d00d600943c8861d195e0d3c4608383072e40e40da87c9048e1c640c6835f024a22ec3e588b4995f187c038806f00da01ac0128019028a130c7a48e6319c23ebc70081631996200a3c8c6051246243c3c8849b11823f0c4044791893617fc30283830c3a0e5c49e88c90c8a0c3c1af871b0f521dbc3c886210aea12e240fd2990c3e213407080dd0c3614b42fb84eb09ee207c0128019028e20e4476806d00d623041c1834f031a334c11185350f0a1e0c3b18fcf20a23cec49148c180de01b4657481f804a00640a3881f0986380244ec19b21ad213630d884c821f043c08484a886bf0c3c1af484d907223b494c8605255a248c42688c1061e345c949889d247d345e187860500da01ac91f812518aa3e7c411484da55a244c2808839253218142fb87d9104623b406e80cf00de01b4035802500320e5c1a1834f109a4a4c09f8259025608a462d8d17054a36b2956c8ed0a124a6441c8fcd0f4e1c3c3b192ad11924304140890f255f34ec80e52ada53223b47e687a70ec614244898501107217dc3ec8831255a413448752ad8266243a942d287121d3cee036806b0986243c826812502660634123883099a701b4035802500324a2244ec131120120e630d88ed112e038406e807100de01ac29688a50a1222746698f3b054e20e244ec8ed112e229428480e101ba14b494c861f113a4ab4037806d1c76225c1a79284a55b23b444b88a50a1201bc07080dd0a5a130c7a4489d9996187444e4ccb8afe332a94cc8ed2532228444b88590c264aa628488a4a533186c94c529f80e201bc7a48faf253e38fc3e6529b91da4a2c07080dd0a5a242c0128019100a051426181311c014a66476861712824a2c07080dd0a5a242c48f807100de4a6c7a48faf253e1f2494c8763250e201294fc6050caa15fc30e8938a537185c25f4f9f848e3e7a94cc06d00d61f243e687630f16413429a812504463e7e1a7818c926f107c7cf491391da24dc284850512254a560149290a527202428487fea52323a428488f2a5172504284891ea51306540c98247028d4a16038806f25033c7c93cc4b51e4d49c60b181611939477e8ef807e91db00a4476526f8b2245720b6c04302d9314e1028c52a4cb058493250bb89ee42ea428c0f110a1311e0778c46992b19c464a4b9b8c822e6a91dc6170cee0d4c91d508f80ca423a394c1ff0e51499e03292e6920f185448350a18afe48348508296a4cb07f464c46f78dee1a7403d8005052538363008e0c8ac319cc2798560a30301748c0525f80ba406c0a04c958c26199c1798c94a4af406c89c524b8c32174c33452458266)) (q (ReplayFast.packedGroup 6 0x19043228b809a33185c8334d1786fe050a670c353068505ee220817a99bb01748724cd999ba10847d44cd382663b9a45ac49d025a12a2376c6ed1169332e27d912a996b14049134caf81b6035c04f809b2385305e8268601182d329e2528e729927029422546b98b3a108435c4c7f813a026c1d38e6098f3070c11a4c7381b6035c2964c6f813a026c1bd8374921f18644874c55831649fa624d2170b6530f6240913e8f4743643d14c1382e60d1a5cdc4e51ff12a2e88a83ba900b113c07e8804945b2f140998a0a936b1a5c03d49b388ae46a24d5ca2d02662fc24a0ca19026227ba49ec133138924e64d589b3136924be1cc837b125319d41e349238ac617f248fc5c70b65246e1a28349043a467c0ae49138bfa0cd42cd490f8b8e164a485c5c710b9241e321879a920319c44838c0c91e7171c71548ed88722a2a471c21b1e05165630c85c70b29237e46f8cb5194d237e15382ad1dfd235610182071ccd029e0e3804301de029c2dd8c4091a304240fe8edc816b13cc27d81b6809b013405a48c5a03a126c81548a98c02180c4c248a5918a229445448c98226045c27548c5838e22a2460c477083122e62ad81030abd222644488b891773f840108088916b33fc6d381c31b6922a669481c11a3522960e28e6c850f01447594045808a0b341438850900700fc40148a18566020a44bccc302ca3912441c2a10662415a430c03b014d213608681509073045409f4831a4260b0a411c21906da463a408c4cb036d20269099024900b11d42484803855a01ea3ffc03b00f91fee06880e509211fc610d81b48fdb02540498d188fd3058467947db820202323ecc98b130e14244c847d782021254607848d08ea118a3e5c6770ac91f162d5856a8f6704648d6479d809e05123c8c0ff04bd1cce3a2840b0e5f003c00a90648de310e48d546c989e6147427546bb853a0a2228ac5150195181621e84e88afb0d3c12383c48a6b017c712450d899e39ea285c57f0af23de2263c2d70fe1130e107809b0206424a0f3c1e903cd12ce0ec81b68963018c88444158b1a1052257c03d0216070407981a1243601f224bc10100d60884378440781fe15921ddc46907ae10221dcc10b03f6068214ac1190f6509be1df83b90ca108c6105914282f731048d0814e82d304042a09162816703f423a844f0166008421f412f8ec61d22030c061103d04a672590c281c30e0c7a64061802e037406780610a022164070825f0986049c6e08128824f01b40358025003208c2070c0610a0203740708527002e049c33a885911da3704094812f11423f343d7878b20aa204409ac37f254d04be6e08129025e23147e687a70ec64a1c45a412f9b8204a433a92a312160374067806d00d605ec63f8ef5254e0962094c7e9100a04d43f64127898e018600b9227002e3cb4476888d00c208bc0934061802e3cb44468061024f370445492a311a1018609480cf01ba097c796807100d6009400c84970252033c06e825f080e005c79683bb00da01ac70d8c6f00c20aac1ab86371c51018609480cf01ba097c038806d1c4212bc259806b18de304c47680171e5a0eec44684070c0600a403084b120861ccc39786c904de05a409781270a1601fc34b875305220a54061840523bd142e036806b01ea31ba258c017070637ac2614497896a324c0b181451b61101e038806f00da386425a8eb88777489c06e80cf00da01ac012801904be08c60a28d9882f7182c6f341359f9a1e9c387876321821fec14092ae8253005c06e80cf10b2489c12f84c300de01b495f8f491cc61eac778401782f6005c476857d021f3f342848496802f05ec0878897002e049409489230c0e037403780251bce39bc45d4129924623b4037806d11aa04a43ff8ed90dbe0c343d8834d0e6a40ca00bc10f002e05ec44b83bb080e04a649188d50dbe1ec439a80290fae23b407080dd0a5a01c4037806d00d601840af89011c2e35b40948135096214d4286850b0c0a0ed432b823105b61d0485290a30d3601f46398c4918f1181646a806f00da0e0c94e90f68a6b01bc03687c507060e1c1a685fb109912c649188ed0dbe1ebc3c589130a650eee087801702f6225c49188ed0776125c36f44078c3e130a1ddc61f1226130c4808d6d18aa208c1dd84f7048e44d21ddc0dd00de01b40358025069e39bc0c68247036905ee0bd84b1123d05ee476817b11422294284885882f70eec0bd815f002e043c94d815f01c2037429688ed019e21644898509080e097c47192cf045e18dc43092a50262243a203c8ed10b214240af80dd019e0d4495c825909ee14d438d876525090eee6d9817b802e23b4037806d02f60eec09281830c0a21644a083430706101a302d29511d914d6037806d06860d241c185fb062613ac464819906bd0eee0bd8017021e23b41dd80290a6a4a4442c453592824a2c1a7860f256e237c0378383070e46f418988c4877705ec476806d00d6063411184b125162504037806d0a6a1e0c7e783bb0cb112c6476929510b105ee30288ec802f038406e852d11da05ec00b84b08c0b20149498858896301b4035819319c64a4c7c3401782f6038406e852d11da01c4037806d0afa190400b85ff0c0e1b7c3d28fcf103e142432c92bf1f5e3d247318e0105c612c466581090412058c85a826f229d005e2be817b01c2) (ReplayFast.packedGroup 6 0x3dc07a8ceb1db230fa013c1f9043a08641108ce723c6153c680400f81ea200a003c213043a0864675900119cd000675c800101a2001c0a9800e800f340c00380138bb23412007c0071a0a339c007808119f1003e07280e31dba16341504001800e34146738c3f05ca0004009400799ce003c0718077000e49bc67c80dd187e0594675820f042a084c67491e31a0233d4013823081bb339c76c8ceb0fd233fc62e8cfc80ef034400f80771ca61cf203bc0770002339a03bc27304f233c413d800f19d6083c1098ce906f233d41ad8cf119da0b1451a40278d7e1b1c37f8747004e098c139827919da33c416282b6804f0a8493785730b0e33e4681846f08424142009cceb042633d410a8d01041e33a40078013000e341423982e701ea099a009cceb042633d41078ce9001e039407180dd01ae3024605827b04e609e46768cf106f20d6c4ae823b1376073c3718649059628d2000cc3f001e03cc0b280011a0a001c139827919da33c401f807b0d2e1a7c35e870b00261e7c67a401383f2086401391e302a1000661f816501e607e435680130002000c16d908e8027059400780f303f2004c03d800b2429004e1728063001e07e407990f5210633a4173821919e9003e77880e3002630fc00782e502ca01e46828ceb2062083c10a82732422478c680926f0ae633e411884b508de1b1c3a3840e8027004c06880770b0e16346828cf90102054e0af808c810311c476c8ceb19fa09ac67a80f719ad01de2b48fe719f9004e06880e31835003e0718c3f001e4844818400f8102340c61f85730b0e16342c58d0519f211c40078ce7042233ac0798efb19ee037406b829d054a0ce40ad8eff19d9003e0408d030b0e34142c68cf908e230fc0078d010442085424b8cea801f33e425a8d050ae607e40a986c70e8e41442088077001e004c84782e70d8502061598c3e800f038c15085871a0649bc67c857303f2034467f8007010230fc210840d1a0211bc75c8ce7096a1d0c828440d843e088410a8ce70d6233aa040c73d24fe01442b640079a0605646738007096a3404110821519d63914358400781c605646738d03054215cc0fc81530d8e402c3a3869d1c8a30fc2108081000e1032172ccff02be0b946819033a28a33ca75fc41919f10b9667986ad05ca33bc8198ebe8d5b11c42368e1919f10b962bc82ab05ca07e482a8ce7042233ac07986ad0842108c67c8cf7082633f282ac2e503f20594675820f19d2024c07a87c6a0670594675903319fd414625a840ea067039406890fb19f9125e61f849720630ab46764cd783f20b9c2388cd7096a340410d8ce923c6024c8474cd7a4ce335c04a902b801e33c42088573242d125e3588d03187e03cc071927b242233e42b985871a0a11c477d8496a003421c67446b18bb2341461f80f319ea07e407280e305b20acc39590990ca60f348ce8359180a1754678859106b633e467486b104363402728c80319d91cae07983b305661cac1c946b181e607e421084b508de0b643584267821a024c0fc9088804f09e4678827319da00b401390010b22099c7288cf8a00300d4016802724fa33e425a8d0119fe121c80086650442447c7978104a02b164493e46c39be633d224bc56719ed09ae17781011db233ac0fe92251fce022424b8cf7003e34041e982a1096a15cc13581528023317467f400d8412019400690a521621bd40088298801b002c00686c29f870ecc3a686e50d6a0f34197919d2266339c1ac8ce902ca423c5d981071e991bf60fe901485633f0c673426784ce30fc0808cfc84cf164467c85871a0603ac01f8421056201fc34b86fd04cd046e08d9194a02b339c0ff8fc3867633d23a1c7432016054a7dac5730ba93ebe67e8fa98a8233fa7cfc3591e9b06fc0da4f4983fe0b643a64f3b812a0b7c852417182e233ca797c47b0cca15042964f1787be3f82152c2a519e60cbc6774f0382e6439a77fd0fd23b93bd6037880300f633b401c8273008200dc87e8cf69de33afc6794edd806a0a7420d4e51a0023942710c46f1c42340276ccc4319fd3afe1978ce69d730cbc6794e6d82ea1aca6f9c32919e5198e02f81f9040207fc0fe81fb1a0233d46738ce908f21504036809b023214b4293866309c60cdc8028df2936b0a5c3e38753000226d2733c5d91a05398e15182a719da30fc8968cfc9ca733fc722c18b19e538862348cfb19fa027c24b46ad8af238843564e3ba00633e2710c001001a41d22e9c071244a174c70dd1a519f938668018cfa8ba7174c10a84830a5a152467e4e0199e605dc67f4df3a1fa00da6f3c57f07a611c4208435f91de0d7a6f2c18b2171372e7cd841f19b5229645292409b932a841c38a64976703cc85949cd976628140998b3e9353255c4d44947928e37244eb813113993726095812d1585251e4bd8947026625ca6e0c4fd08b936ce6f9844519f936c602e81468d5b0b9415586ac993b080c80586d30dd605448be81a0942f256c4b2813312891026009840892a7254c50b813113d931b6865913c93e331b49558c9c92af255c72989f0993f327c11782291379327e53d8227138931760c587da8783150408181890782085412f48df91be31ac1538dca91bf0acc1548c5c855f237c15782b3193d36b608a91389b4f040485f42af855e237a64fc2a9193d0b462dd82d09a53))) (q (q (ReplayFast.packedGroup 6 0x41c00e828d0d0601d40458c3e802b054c673826b020e423c0af8065214a1bd485182e519de0a4467c87c705320054132840b19da01e419ed0b9187d0ac614b82e519de0a4467c826b0afe0ac41488cf905ca33bc2bf85bd046234040cf8ce9004a00ac000809709aa33ec23f84e501d236247f2429785ca33bc1188d01033e33a41488cf90002039c14b8095012e33c467d82ed09ca3414297857f1b12135214bc0d305ca33bc0a98ce700ca09ac083801d214a423c37a815f052e34141768cf1221e0a9c39e8c3e852f0a4467c826b0afe398c14b42e58462340417282e919e20254135807702a6339c03282ef19ea082435b8755081a1ad41e680e700020cf467583b3041214bc3298392881b067c674829119f2132c2728c4519f50cf617282e919e20254135807702a6339c03282ef19ea082435b875501ce08c4680819f19d20a4467c8cff0a8a0b2c7fc8cfb09963112172c19f19d20484019801d004a00ac01891a705410b2e23f8b9a854b0094015800101d603a423c8cfc84630a946778231033e33a4090811f067a17f2118ccf5052233e4083815319ce08c436387470d820a94677820b096a0194135807721623cec81542a582a6339c105829119f212d41358107003a01dc1528c3f05963414155874102be022a165c07702a6339c105829119f212d413582b78afe398c0d242a580ee054c673820b052233e425a826b054e06942bf8d05054a0aae04a809719e216bc67d42a582a6339c135820b052243fc67c41a58e8a1cbc208419f833e33d401581a5004a000415580e9054a33bc0a9829119f2339c1658e21056d0b2e04982a519de054c673820300ee0b942b984b719da09ac67987c7054e33fc6f28c3e85570b2c1558d0485cb06941528cef052233e40a98ce7004a00ac000819f19ea0b942338e21056e03a2172c19f19ea01dc1658d0502a6339c1018093052233e41358107216212d48aa8d00833f069403b82cb1a0a0a94677815319ce080c049829119f2019413580250056000420686af0d6a1ee40cf874f079a12d46788d0119fe0b9407485af19f60f5c21984cb1fca149c329854507260ecc675440d82a6339c012802b0002119c07483df99fa040415bd1ef187e1eac67541a580ee0b2c68282a519de054c6738203052233e413581070002039c17982ed19ea33c41ad82b7033e069423784cb1a02173c29742cb80ee0a4467c847102a6339c101826b01260a94677857f0563398c3e342a580ee066416582a505d20bbc678819f19e90a9615282b0867311e42a0852685970a4467c815319ce0094015800108ce11c42378d051a0233f417890bd01d20c5c0808123187e128c0ad8fe4854b37cc03b82a51a06161c1488cf91a0a11c40a9819922da339c101809304d6041c847815f19fe0c5c8a28346833f0a4467c815319ce024c101810704d642c467f84b51a02423c0af80650d6a0f3435786cf033e0d6c89981bf0e520ec48918cea854b06641488cf902a6339c012802b0002167419c82f105960f7c23380e919fa47bc152810119d61a5c8858c3e87bf054c14881990b3a0ce417882cb19ce080c0498cf900ca09ac0838025005600043a680cb0d2e402c1188d01090e0a940744339a2da164a009c59100250a468b2847719f901fe03f800505210ade36a83cd0e061b4437a826d056e0a4417e913285cb119c2428487090233e46808cfb099e1eea165c0250056000407580e9055711ec67e415382a633ca152ccfd23de04046758c3f02ca1084450426b855634141528cf904d6041c0008317059615cc2e385c90b1e04742518ce70a5e340462b8cfb0b5e0b5467842cb84d60b4c158c03105410aae173827b84f633d2152c26b0d8609ac01982e7202a341213dcdf304d70b5c67742678eaa10ca0b8c20b040e08046738ce919d60464000817102b908ee105820d056107e618a8e7f0571056e3298ceb03fa03ac178816519e60ca467a82d907661cac1c98d030e4e161c34d92111ca1000e0b281fd020e000c8f18f4d21b9054e18b811d23f90376151912d19d902060b990ac8003000467e402799e641b467f401188de020467c4001800230fc003c01119e500060008cef00ce07e40038d03004e33d41098219044203746758ce91a0203cc049815319f202042098cf705ae0a9c0209082810311cc2358d05010233ea0a9c02719ea086467480930442340410e8ce701ba000467781f908de12d4424408187be109a013c153004e339c1088ceb01e6000467781f901ca034415383b3010208e429884948103054c0138ce7042233ac079821719d2024c10f8d01000233bc171806703f21b94375874d0dee11bc2b9808119f1054e0038d0302be40cc67f402781ca03440138cff02ca054687d8cea804f000467782a7000233bc0fc80f525f1001e00380f319d6039406890fb19fd001e0a8800119de0aac0fc800719f215ec210873305c633d406e802720ee020a003c00119de0aac0a881f9200633ec04b800705ca341406e8cf505c61f1c2b991f481bb084c10e8ceb02ca339a003d00319f6000467782ab01ba34040a880e5000e43cc8a38cf6800f025c0008cef0d2e1a6c35e8c59000e33d20a8c00119de0aac05f80dd1a0211bc67c846b1c3103760008cef03f2087c110821519ce33d44208cea810311ac23e8cfa80ef) (ReplayFast.packedGroup 6 0x3540038c3f00c61d34852908310921a5c37a800501060a4c20185731d7d031e01f8ce7002203ac0038c3f018241e2000c00119e901fe2a282ca801b42d483b8802800301fc0498ce9001600fc67382090022001c61f800d000247bc6758165076642d486886c5037e0f34064407f807e339c104801101d6001c61f80630e9a429437286c1007e339c104801101d6001c61f8063001a00048f78ceb210e0ecc3948ce91f3e2eca03bc2731dfd009e0b28015a3de33aa008ccfd004e33e40a680c719f6009c67c8477000201c403b80dd23ca33c40088cef04da005416b8007187e0a9c00682dd0de61bfc3a782bb06b2124422084310996067403f4077818e33ec04b8077004e33e40a6c573118101de00a801119de0b5c0038c3f054e01dc3e340dd99ea08340ff8d011fe233aa063c0271c75005667f803f19ce119c0138cf900e2001c61f80010d5a34140638d0108d633f467d9095002a0542063c6ad1a0a00fc673802719f2001c67e802b0ba647d201fc00d00020372013c00d0002009c063803f01bb38040ae402782e233f40038c3f00ee004467782d7054e056c06e80271a0a1a0420f8cf7031205348508cfb02a711d4200414d82be0034000814d02a506260088cef19fa056c0038c3f054e0b5c0b880770d02107c67b8cff001a00047038ced0cc633ac0bb8ce704163fc4680417782e605720b8c01119de33f40ad82d7000e30fc1538077001a000401f815d02be26d20adc57f0af6009c682403f99fa004467782d7000e30fc153807719ce33cc01f857302b6341401380dd0f8211bc67d8d01005633f42a48ffb059633fc26c83c1031207d4892415b802233bc6738cfd05ae01dc23882b7096a33fc68080bf8a823fba01fc01119de0b5c0038c3f054e01dc01f8d050afe11c426a87c6807f339c67e801119de0b5c0038c3f054e009c23d857b0842135426387c10f7e33ec680802b0a9216bc67882dd0ea61a5c8cd8cf7089a123a008ccfd007e0bc46828e67000e30fc01f82e919e20bbc67a801119d633cc8908cfe807f01bc03b8007187e018c0008cfd212a33ec04b80bf19f200fc23482b3055a340c0138ced19e634149088329065e0b6c2b98cf519ce082485290a30f6a340467f8faf0a2d02fe67e806f000211dc05f403f99fa01bc000803f1a0211e405fd22501d100fe67e8007187e00fc210802719fe341411d82db07ae11a404b8077000e30fc03190a5214602fc3da8ef0817f0b6c03b8097000e30fc03186b70eaa46c434b8573242233b4401815b017e33aa0adc555091a1104217403f88d2025c67e806f00ee001c61f815b004e341416d823b0d1212c42b9803f242233b20adc007187e000491280e908f634142bb82db02e21f020aac4810b69041e82b82a081bb108434040c981ba06d2003c00719f9004616f82b5012a02fc37e80f300de018c006800100060acc1568cf31a0633b41978fc304e6339c23380c902aa01f40088cf700be041a0aac46700de003401c804119ee041e712841519f611a467c40c987661a5c064872301bb0d648ce4011883e004467c8d010b1a457a064c00d00021a5c34e87230dd644cc5d98f4d19d1000e05f86fd00ee00340008df319ea0ecc06e80c919e60cbc198832719ce3bd4001921481bb33d4678809b19d239841ad883e819302fc37e8077001a0d64189919d0e4e0f3434d90991dea0d0467340bf82ca3bc2013c0c9020230fc681847b19e602fc06e8cef054e0b5c6758077001a000401385730b0a33e467f81070d02107c67b856719da099414987530d2e200c0af816502a705746734107801a0044680802b22f6339a013c0271a05037606985870baa0cbc0ad8ce6819311ec6818001020e0b5c68180c919e602fc675807708f600340008cff0c6e12542d685410ae616146808cf9002208040d284b519ce05dc0ae40c988f600040648cef054e037461f410799de0326178858724c502fe67f810308f643ea05dc555091d01fe82d8ce880eb0804904402b99d630fc0b2802b017e03240378cef1c0e318c676402ba44a33ac61f801508ce000407487ab19de056c7d48467000214b200ac2f10f5633ba006c29119f2067c674811f02420034238846f08d234146808cfb19fa17f43308fa903dd00360a98ce704d6041c012802b000208c46808015001a01d468282ab090e03a467e91ef020233ac61f81650a3101d61488cf905ca33bc2bf82311a020034152801502a6339c13580250056398c0d281fd1c3633aa006c01505ca33bc1488cf902a6339c135807500ee01fc682857f001a33d41758cf11cc60b7467e86fb0e8e48346f38cfb0a5233da03fc01502a6339c135810705e60bb467a8cf10412445a03ac015046234040cf8ce902a6339c135810709ca33ec04b807500fe34141798cf5041242c203fc19f19d208c468084e519f6132c00a82e519de0a4467c857f211901d600a82311a02054c67381070176055435f874f0819005603b815319ce33fc1188d01033e33a4012802b002a07f41048ceb19ea386c2a280d301ce447c7fc83a1035a322a00ac07519ea08c468082970562341415584870cca3ed400a4075852233e40a98ce705ca33bc032826b020e0ac468282ab214a1abc847869b0dea057c00a8403080a01d4295807f067a33b203ac15f05ca33bc0a98ce700ca)) (q (ReplayFast.packedGroup 6 0x34a428e88b10bda184c2008027097a264c5bb8e2f16e901b61be8ad080d7482c0fb4061933a14744d040298c863f6a006c0f50019009614e909e8033046c0ae4017908a01841a88017005200643fa4017908a0184036806b004a21642808017005237ac1cc888d11ce23a44568129024a4b2c123818c819f19ec1bf90a680c323c406788e70052057c42284c511d23f343d38763248e206c093824f00c1049e0af8126819f3cb4067884504a600a44748fcd0f4e1c3c0c9886d1c060494446814d21860e5c4564193869e2112067c84500da01ac796881f097e00a47e688e70f4e126c3b184a9024a063c12392ba80e314042de8da8804b12f40c9401982be239c01488e9108a033c038806d00d6009400c8145111a01844368ce30262093c89288cc932b0df46f8497f8b5a38e20cac673200d064e036806b03260652466cd931ba612d46ed41938492064a436c06d00d606348f58f2c908b2334014884505fa21b24abc5c71b1125561568cb292a717ec3f482c106ed0dbe2fe836f1061252e0cd8f0c926f337c49b8faa928316c42da82ed106124062e38900895712ac18f85ed0be634aa48bc2730ad523765128a1f0a2228ba45cc4f3094922860788d64912f02940004861a00616c242dc2c51a71213604880971a3d21260498ec69083138423f83e2907f07bc82d4725812a024404b8d568d9f0814629835b0e4a1b3c0d14803893e2eba3ffd15d18911f963f285268fdb17f43f4c4a3094200da3f2c52f0ce619a20a7c14f04651f5e523830314fd1f1e28085328e671ccc1ae40278ce61cb42af80270ab51bbe3778db10add1f06320864517391efe1dc921b00f507be0f783788f77027448b47b981a2039424a47b5869a0d3c87347ab827607b2285cf8f0a163ca228dc43b09e6146c276407b807a03cc0b3807a8f3f025416a90a48f0302540488d548eff118409b845c837706ec3c185328ef7186c28e872c8ee316b42b547598c86191459a47539fce1f5a3a3c19f13d108c632685c724e608c42d947459a76129a3a1c481087d1cf64ab89a9143604ac5ae41938032009403581928e67172c2d8472f83363eec86142ef82aa0bbc271472b966e27fc0998b908327051c0c94729a03636c2393c0ed2451067e0cf89a302662622171cb3305c625fa385c70b128204b40958b5a8e17269c4aa8133131d1c0e07780aa8dff04ac0d285f31dcd1bf66dc82b318b51bee6dc92711c511bde7358e791c161eac64242e385c627dc098894a85c704cc095899485bf0b8c16f8f188deb28041178a0a8de707048da46d58ad61c1c8dc46c7836a13ba2a4c1fb0a91009e081802685cb07ec17246c584423cba361c60f1c991ad615392068d6311a496846ad830242fa040c211010105de10881768d5303b43ff43b983820ee2011c02f0045174630f85d0859719cc165420f83a2083a34fc0910fd906f610b81bc8d1703f44d9468986fa3bba341c317233d1a06301885a89571804255466381ee1ca22e9c4a12365008e00d80228ba3181c34541e389ee078a2c8d003082611822c5c5ff0c062d9a0adc4e502b5153e02d90448a9303bc63c452b8406213228bc2c710c1138e2fb87e4898f372c7d34299893a1ef472c877b0532134225bc6091dd112ce28492b6896307746f044af8f1a1e143d08f7f0a6512b62fd85f71db6138c60c414f8dd21b040a744978b7e1e82247c2150efd110e2db85dc88630a7413f4415a4760572207c4f92255069630081a4881b16e4654440b8b721e6a013c47b004d1016307849b09721dc46d544018a3a38aa1efc5ab25810f3645c84910ab50f2609984ac878311ec24a43938b8e16c21aec5b50b620bb42ea4341858209fa19eceb51c66059465543318c021d62118c38304610bae301906285d307f411a42e582ce12ba16ec12b0262280a01fc56f18a2015c01f42cb8c32147c2e88666837718443b687811b6d06d60da81bb043613a215dc0a1058e3c0215bc0d31c6d0ac64a982b1025a04cc4c642b1934a04ac5ac42ab8cf64732152c46f096a104214cc443215d0a5e23591ec80ab07cc02a81f08527016c02b81f48523018c15382d72105035e06680d704b90a3608981b6841f044c10781b684f7461420b426d8b3616642de859d0a0d09ae01a82c305da07520d0c04701de070c8f481a084cb06046d3423b86da15620acc1590626349a118c2b506b908262db8e3483df1aa41b841ad8bc631c20d2c12d0eb104fe0198021027d067e0cf8a1502562d520cfc12d026227a20cec09f08fe47e20c4ce431bae058c660417186f60f220adc21b206d05562fb85fb068d05468ae85b2829b19ec1bf88dc80ef185c3d9834680df01bc03b40dd912e3b42064c133254212b2063c7150b721922041c4390b6900fe05880fd204500ae07e80b0804f0bcc8fd401582be050c8f54013822612ca008c2192199001e0aa85d4800b10d42d8400388a617ba000c00105b209ea000c001000633bc01f8ce707be0042001c00519f200440038c3f002633b467e91ef19d60ab400182792226340c2ec926f1a09004e00880d3000a33e493d8d0304e6004c1504005807e339c008800708e211bc67e91ef1a0a00ac6804001800a33bc6f98000800b00fc6738011000e30fc0138e63007e339c00880c7000a07f400a40059cc600fc673801101d6) (ReplayFast.packedGroup 6 0x45c232fc5a50cbd0ef67f685b0876f0edc1de4b7b8b3a15a25bbc59d0ad615a402f861d0512417c48b8eba96e719145c84b6f93be16ec5084571a17249fc2b8427784ee15aa5adc5031801227e44f8aa684bb0354072825c9673186c1d685210cd52cde09289a8966704cc19849a993522652597c4f30ca128be0aa8106927b24f454d4a2d81a23e5a499c9330f91283e1e48a5494170eac0744a0387460e940744a0187b23ada4ffc52d043613ba4fbce4302ca33024dac021011526ce11080e89353390495849a7a44e121c42e49a586260e5c6ba8e1c824f0d3c09349a3893e1cba0b8c39702e1267618b921e8973140425c49538f660d324a7c29d241d243e820904c91d30e7c474439d873a03a247bc49b02663522478c113028123460b088d08897112c2d848e9869e24a2336c5c703aa403c48742618cda084c13048e78c32171c337425781aa039412b41f5a1da416c290872c80d701ac0fa40278c26009c71548cd88720e4a3ddc799129d069624d81a48b3713ec2cd4017802e1eea3f6c0170fd91fa600b87e8804f005c013454f802e153a0cec0170339230e00b90949163005c77f4535802e14d2456c017234d0c6e00b831a911b005c85e44c3802e130a344c0170d1121b600b8e248913005c2444859802e45ba422c01723c9208e00b91ae847f005c11f40e9802e03a201bc017006d1fd664b92868f3304cc09689808f1308b41c2c5b70709196e28e88c28b37005c33990a88a3704cc094444ba006166a1e6d1c910350efe21c84ec871716dc857419389fa02b48eb414d86fe13f48e24149833602940e6406d8bee0f8c420917480c3005c0308641029a190c5e788f700da052421c85b507160b0401f83f307e21fa401b81b30de10526320814d032601845e0848d02920efc1e68a0f1602029460880b7816e495402b856e879b19040a68643179e01b41c584e10cb50efe2808641029a2f442f18f4b17a505260c9848d089605221c5c37d071642ea0c9c641029a190c5e784f300da0aac1e640618c8205340308bd117920efc28081930c862f3c2f585330f0a1d8c25383e71a5e455432d84e10b610efe030806d0c82190c0a68bcf077e12340c9844b8c8205345e48bc10c862f3c2f586471872146c27b8a0f0f120f9c25387670eb6112c0528b008f13005c3278641029a190c5e788f700da15bc618865b09be13744a98c3700ae1114608465b9ce601b228dc641029a190c5e7851b0e0e23fc274451b8c8205340368631239a0f36580830317510efe476866080c30efc0c9814d0c822f243218bcf179614c45a483cd247601821e6c5ed1c5d0efe3208643029a2f3c27981930cee01b42f68bc9077e0d9c1b28b490a36020c1e68bcb097a38bc4d043bf829a19043218bcf09e636ea0c9c641029a2f24320814d1692064c5e98643179e01b46b681250266283c0f192b1077e19f22d1c4870a59064e0a6864117a62d245e486410c8605345e7806d1ada04940998131141e268412492b0829b064c33885a3029a01b432d85010a3a078c3cc814d0c8e208c3c48a01173e04cc7ca47898fea1e241818af48feb0c0c4e94369802e078c91287f506d200fa411c5ed0bd62f1451692308f332ce41818abe8f1317ac09987988cc313d421c8083104613b232dc1931d5601b20c9c5a300da064c30c85c70b6221642708401862617f20c9c7890b46196c330865d0802193c0c946618b4616c496c886c8803005c2d1865b111a1e24912806d0cba19843288f3908020da604183f305820da43f6465b80da196c3258e0e8cb7168c32d92d91159196e00b85a300da3ce491288450cb622b4461808307e617ec16087ec915b168c0368e111e72489479f860500be1dc2446c4bf0f13168c28e867309e60c843c4872d0bee230c274886d8b5a1c1a42cc6190b8e1e243374605802e1fa43028036908b383c036481f860628e240dc51d23b51fd627a86508f3312a481f8dd88f130e9c03645a38c8605345d08305150d053600b806d0cea0dec1cc8c6f029a168c290851f0c3619a42e780e904aa0f2a2d1c14d00da168c2fc866118321d160ad85b08b47168c0a6806d07320dec33a8669090e3fe41e545a3829a01b41bd86750ca2136c757419383261942200c48d1871053603686751c1d01b6694864500da2dbc3218b79029a2dec1dac51d244d0c862e39260829b19140368b6f0c862de42f683b509ea2ddc5978401238a2b441bf89f316ea04cc826876b0e2a053419044018c8a0ed45bf86450c862de459792d91a5219142f685c716fa361c3d3870f15a23b0453143b58c8a34a45b983b50b462dfc2008d290c8a01b45b786750cda14043a245a38c8a34a46f58c0d0a0216f42e38b7d0a661e2434884430b46298a3a2c6450bc63d2c5bf44018b7a171c5be859f1b0e47c422143b58c8a01b45b7839f1a51094e3cc8442832713d42468149897e30e2093c39f029101b6322806d165d046e28e86730abd01b63228b75024e2dfc2f6811b0e1e0c7418f813313e601b40a6c28314c501b6321864516f213dc694867100da194208dc64502362dec39887850f8e191408d8b7b1a52049c5bf86710c862de46f58383076a08b418189f300da4a9a08dc645024e046c5bf41278c8a2dd42f585e30c8e1a0431282810f4e1d8c3a2411b802e190c3228b7909e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c58284df062610f226fc6270f4e1d8c1f382b909322ed20abc86d0ba104ee189895306e5048e1be8313035604ec0ab8fd5024510f62ff843d19522dcc3c644dd86ae3e2221ec5ff08621e9c31085e30bcd10c63b18bd0833f067c4a843dd8b62210433743cb81ce41621dbc29d0699095608a86ee84a70c5421841f7a20a439c1a141ad835a10f430f84bf091a3e020d6c56f20360d3c89c8f3f176e187412981ad06fe3d0c32883c303ee17bc02c80d307ea32141ee836e835b094c1db8bb70ade0d3c93f861f07ce167c12a8d291a0206b468242558c3a0c4c70e892304a9094e5db856b0ade10f42cf861f0c96193c12984f717de0e5c70e81d70795094e30e856b0ade0d3c93f84c91e7e02dc27f84df156e33442de85cb0b0e0b0c2da84dd05720c9430c822312aa094a30cc64f0c960f2a26fc31309be3872121c24310b910f65ec837b087a0e7c3bd8852887b18945ec837b1926167c2b783e7141e1864912856b0c3e16b421e861d00a62adc6688587194524a61cf89288c3318942b783e70ad6167c30f834f17b20dec2d68d4d0c32283a6a6c56f0ad616b493f8d298c3a369a5ecc56f0ad6187c33d8bd917dd324e30f856b0ade2fbe2d68f3f1a5217242e592751bf52f6633d861f062615bc2b585ad203618745f84a0f8c4e2f643d38763141d0ef61de8956960b16dc58244478f5a1a443d38757088d0f26099925b1a9a188212ac6270f4e1d8c12a83c88c330b2c2e386190726206c93a4b098b6e16e45844ac18b6e16e45604bd9995231c450dc64514e10f263b187570bfe1e3465485eb094e2c5c50d8c9317b1095658185b70b7227541e48ac084a317ac2538bee848309041288d748487090c12a8d748f471e8c393443da0363cfc1fa87e908792ede5db856a952316e44eb4a0f9522407450789c2952328f42dd8a909b6f10e496c835d19e21dfe23d877e976b129c5818ca9176936ae2018c2897a32f443c64b05960616e480e8b0490a715bc79f901b1a52173c42982c31909111e22384431b5310ac6d443bd8b0a0ef26d4c5bd0b612ed65da8303162d369e2b584c5156e25542c38cd09b3b485c7ce4d89a42e1ffc14d80069b0f372453a467b8cf62cba694c5b30b620b0c073927499e716e42db8ad28faf34a43eb48378132255441b4a3b8d1e33ca129cd3d1486094c51d48379a7a20da036c06d0b6935d69128d2a9adb0eb45054d558a8212241d5872c9247248c4734d4993aa27647c889d29a530c146944d39886a03a2695c5cf0b9a03a2581c5b90b6e2c0a1d0c6750742492a694c2ff15dd349e21585b49a3f10e427a84ed0cba4b62682c6210c461e9c32285eb0ec6129c5324d03860628d229cc5b90b6e2c2a129c2530a7134062dc85b7147533fe713846297e333dc2b74bed97d22fb444e8bf099fb0fcc2b74cfb8b6a16c42e79016978b186c1a390e70cd50f6e5e283db0b6933e6161902501c6039c2e787e50cdd214e010801f0b9e17341618852837306e410c821b0cd533de87e839499eb167c63847bb890e0d7232dc51d0cb619843dd497b92fa48cc4bd4c8384fe32120b2c165190631aa679c64f08ca118c3dc81011185097612e8d3299cf37bc2314cd79922339c76443e58bf60f92135c26b19ad33c606980d50ba91a56320869499df16e458b4bef8c82190c5f74ced8b6a0bb42d84ceb8cee18f2674c5a518e1339e20f8eca99c7161c2d946c78586001a21ec43d0d8d337e02681f289d73bcc2754cd7886e16d222fc099013e033406d845e8df711e424841658df6059c0b28d9c999f11bc6674c9d993a2a22661cf9b19b6108c7de4c83a4e2320a133c2670d6d32ce80191f50b6132762848a8e9917322c2bc857b1ef5322e78f85771e5532162b7886d0b692ade8018aaf8b0a16c2176c2ed058525564aa82a3054e32924aac9551df920e602e8838913f2abc54e889f156d31e6077907a89bf137c2fe4c6f807a00ec000493781e608e22a5c54b126d30066008f8498c73dcc94b8cc098b712342634c59a2be47d47154c5398a63da262bc5ab249d314e661841f1ee931167238620987f0e9c3bd4c398c36206a379d1d10de6430a08dc4f3023530de6078caa976f187c2d649e796a62d042018b5890072edc40149998a0614ca4a6c2ff15cd0b764a682dd13311eee2fb872c8f331e643dd89e6929338b44a4451781da145a618c3dd1ffd2ce63398b38909b024c42641e582fa07940a1407786a201da60dc641220530660319082852303d41484c11821a32724f5c0f71e911c46322871086373bac18d4949929227aa5d6d01d15ad117e24a845e9007200c5d64c0b947a0c0c53a4c09843e087433548e38362302427685fb11c530260d884ee8d7304cc727454b8d72152c6674c01998210847b94bd3922e0a225e8c5eb094d1b1e27986c6979f0c0c5194bcba4fa45843334bc987e215a25e2c5b30b6a173421f4bc1a03a28fa32fcf5320be0a2425290048b3f167c32f47b58c360d143da9226976704741a34baf8f6a0d125bdc05700b607da2cfc59f246a2dec02f859d0c361aec5bb4b9f81c600625bbc59907b23aea312c4fb0cf6409a2e8c7e909d1001e00385b28b3f169c5bb85d1246a0a045cf859f0b3a15a41f386250f4e1c3c3b1831d0be6129a5d4c1172271167e2cf8a5a973f167c54e4b9b81a6) (ReplayFast.packedGroup 6 0x403c19c900307a2132c790846d088a1f0c2168e7b0eaa02ac355872705fe4662185c1031d6a080407e8d41020232ac23980eb05b61d140318c690d36034475592510616417c7f04eb98202040c06a80d102be459c19e4eab99563ad4354829582be0cf40b38eaa81571a6435186970e8a3c7416d81011956018c07e8d41007602440818eb501d63ae44f5874d1e3607f471981190156111479084e5052a06f40df8517058f0db478c40ab815602a416381bf24023c6275cc0d101a60334238846d1e3e3c8493484e50912404a3a2cf2508263c7c23882db0b7a0404655806301fa350401d809102063ad407580d10e8a31a434d830b0e12306403d815f067a3aae8458dc28e13159c35a430b812232ac031874d0e121abc351803b19463bdc1858c188e8b040c75a820103f63c9c73d85410e891eee2de8860896310e496c87bb06ba13b423d84b10ca139fe82f8f53094939e6708856a8ba7186c6f5834d140e439a1e1c5ab0ba507c61e181f09c2310e430c4a078c2e44024cdc21304bd1816708803f01060b041f986048ba7185c69783f31aaa17f43f689170ba5211630a86388f331e644cd8a0702562d023f2c9c114a604ac4b24017908a005c3f24b299aea17522f5c5eb0bda48c2255c60109552ad655a82ff165139be1bf83ce9a4f0ad469384d68d7b03cc8a0455d947a38bc4ac425780da19dc2ad84fb0aba48ec823861704ae0adc35e863880db19dc2ad84f309f2184c6f58ff31c1e0c942fe8f9900d9399e7a082a719b5398e2c382f1242128265e18b430266282254aca95169e0a0c58546c38a12427436143018d4e11ac04b80ef188e0c041194e55807603b472a4e5787aa111472ac29720e602a24d9c4791365387600d802f07e9269663a833b19550e5e6a68acc83673c2c1668d6a827704ec0b8877123aa0b0409d81710512017c79c41b196f60a2209dc3970c3a06c409d834f0afa269209dc1b30c3a0e5c1bd85b122e6161c09d41b39c3a0c4c30e85fd0242389c25281b1862638740d884e7057106c630e8e1d036606c473785b10b0e45ca729cf35035939462ff8e57246d393e1bf86751fb939361f3803e9c8f1854761468986fa0e9c7568cfd05823cd43444e458c92395431141718c2e01dc33c835102e2411a31dc6150c753356387876319a924a61a889289b3b0dfc89b4cd5863e17cc72d4af78626367409d46bb8c3a2f242b483f31d761aec2b54a8595ee0bfc542486190c234721dbc5fb0bee0eda656c0ff23252e065a490c11701220e30b83568553220c66a82a91959220e15982a71e79163e1788883064e163a6f2c069012e11a4852430b81ee0b3488d82270615255e67189569b6f026404f846097b332fc66284cf190d151e661917f0a8d2cc65988de491db13d46db48e386fa13dc21c88ed11c63f8c5ec46198b6a186480b4e418936082222ed0031182418422e4e238c06388a71dc58523e91e7e078879e8d7b16ac2ea44098d7a1a3425a846f08121f5271bcf992009085617f830512ed084e10982151bd52f2e8c28bca9c5b0c144e844058a22101253bc94d147e0c0c53b494d860a2532714c5c7089510fe713843e880f0234080840697474474699406d99f201b237ac6f50452089c5d14ceb8c2e33aa6afcd61189a107c6af4e2580c601a465e4e219ba6317c20f8dd08ccf457c8fa86669c3711ec7154e1988f61752705c61b073e07dc91344eb89ee13aa48dc5f71235381e32592188e7b3c7c2378f2685631cf42df82b08c7716ac31d4e0392b23806181895e9bf717242d94853a3764574606470b8a0a214a264c70b0992050c6fc4bb3976617f26f9c43922e537c630b86770c7537be862860c9bcf11f446090611b8137962b7843919f537862dc8acc8a4f138429347f5962a2c7c4f087f515bd336666c8fbe92530dfc4944dcb8a1236e26e4d0610ad136e629991cb0c191ffe13987fe9b4f1ffc3414d798b72251a671cc0519c5041e1508f99020d35561f883f310b1353e0998a9e9a9b2c5409989e099a3171c6684a1b8c82286a673cce7091928be30b8a2f06852f16018831517891dfe06a84350efe16c203bc313072e01dc70e4d398f6613aa609c617123717ec48d46958c1e144434a417186260e5c609817096e719045b94d298c82480a499c9330d85125e32084969a0b18442df8d048057015c0154d1fa00616442314d058a121a5243ac61b10e9324e21c902318a233b400f802a990b04042324bef9672186c6aa4875874e21d25eccffd0b6216d405680168f771eec2d84bd1886e00da2d1cb3106fa168a598c4fd06fa2cc43284bb5998e1e8c6b44b31835e347a582c4350b6210d423d8dc0941f07542d982c1006d04f609e83fc941716cc2d882bf1a71168e27e843925b223b447185a2835313f421c81a909d924ee49d868892a7353c2bf8d7892770b0418d4923962e385c4f148538a1228721a0c319068121263398b390c3634ac33392730a3e282a420c6410f351fd618788f68f6b04c43fa466f873e1ed2302c4ff0c09080e10188488c33039c39944b38c1e12ca171c1bf05c506860fd81a08bdf488c59845e78c862b1a2e8c5c70329172e8db893a89ff026c04f84ec89bf0df4756443d860a340a0d6cbb70ade15ac30e81ad0b3e2adc21e85c719a20c4c1d383dd057110f61f386270f4e)) (q (ReplayFast.packedGroup 6 0x113473d88c91e42070c2678950810b003c2aa8eb50a823c9c10080a70d5a32ac079873d1e3e01a42988009083e010403e86970d3a1a6c20486eb1c6624dc088816f02ba456c3fb8b391e3642941c489a0808f011c6a081eb001e021479140479e46011c73d81db001e02166ca8f24808f021475a8585195600ec07680471e3a028400784fb037e14c400480a7033215240f986e90dce193436086a30152110479180870df6157a043c00f0012150492b90ef1e4e05bc1ec8e331e3e04343ea408586b6003a023c04701da03bc0438caa808f003c0538f25010a38cc356804707ce06fc2988009014e32ac79185551d6a0ba437486e70d361a8c35480a924a211048f940859e4a003c0df85310012029c088816f21ce3c9c0428cab1e46155475a8201046a1ba434d813f0d51044e35480ed22ed003e792800f220e3ad2007c113014e3c943568cab01e6003c78e804100123fdc0a1816f1c663c8c7f08f1f24a20f4c03e8a850d3212d439c8f2722c611041f741139e463c940538265195603cc0bc8e7b028e044c34b87371fde123424a887f1e4e11dc7908f1f088248ba089c00f1e3a3c941328cab00820024089807c828f003c78e8f2504ca32ac02081bf0012051a0bcc00f1e3a3c941328cab008206fc00481d9028f35040a380a90d4a1a6c08986a8828f029c2208445201a2e6c4618f208227003c05392511fd23c8a007cf25001e3c7c2138f23089a3c841eb84571a82115422084c102de38cc28b8cab097e044c02e81791e4e12d454284211e5218c43288147037e076c72a8e7a82f33c8c0538fee822f32ac00484571a821134790817908423ca423483d7022e45242084117995603b401d844100ba1cfc35180a9037e070c6478e7a8227406c0888e330226045c0078f1f1e4a130425f81811956045431586131e52108454284b51e4e1bc4292400f801e36c483081150c2a3852007c00f1ea60f6408a856b0b12105a007c05d028a3c940df81e11cf6002405391590d5a05bc0be8f27195638cc75a80f31822003c2b39061097e18545bb400f8d3a00240078ef683c3044c377805d07b20fd427e81d90b21068e004852512723c9a0bcca8b0d51002679281a31d6a029c0af8f230aaa00243dc82588013068c75a8f230aaa00246a082df195600ec07680a7037e1254246846708ee11d42208f1f1e4202a41eb82c881eb104c78f408782f23ad2004cf2303463ad419e850f015e002465580871e490026791850f089e3c8422083d103463ad419e81d31cf607846e1810b03d206fc0af81631c663c940408205040e09bc7938f1b08d6133c16c80f50011143e1e88427891a3c8a1e8c1a31d6a0d6e1ad8f22867b3c8c0d18eb502be029c19e825906b71554792433da10a32ac0d18eb502be084471981630679081e1088f03023a382c1ad420583463ad40af80a70422097c10382051e4e3c6c781839f023a0d6e69c852486971704795433da24e370a17dc7b31c65068e0d18cab05bf057c14ac0a70119068e0d1807304463c9419e815f052a08741a2861709890a5603982230529068e0398223084e3c9c0b38dc3067a0444079815f0bf20d2c6a0803b066e0c4c18a91391e3a04fc1e88f1f0e7a2e7c17d8f27040203cc0e18f1b1e4e018c1ad82c31e320b7c0d143d18f6639ec0e18e5720063c8209fc11122723c7401d807324a2400c7918fe10f663c8409f8e7b037e395a1adc3d11e360244031916b21460b64852434b80e6088c0b38dc3067a057c1a541a386b6024c287835b0126068c36786d30a291616792851783024972239c2e51cf5109e75a847319550f4689c8f1c8617132c93a42fb8f6639ea053c0a71e4507fe0e3907d24c902ae0ba8e32814f03ac07e81011a8232ac01d830b014e003c03e87271dee02ac3849250815702ac7958101195603f46a0830b014e1c9c71d86b4814f02ac79581011956040c75a80fd1a821a5c34c869b0e6e1a8c05381ff05f63c9c28b84131e3a108c7948585084e11f41e88f21088a11ac21745179956018c0488f1f24a21cf421089eb0f3e3ca478d8f190ace3bdc428911b088206fc0e1901b240239ea17dccab1e4a150417d8f1f24a21084794848d088221442b38ef685f7456478e8e3b08463ca20ffc1ff1e49029e792830b01563cac0808cab02063ad407e8d4101d607fc0538dc30e8a145c79082fb1e4e456471d85688a2f03ac07e8d4102063ad40808cab01563cac18581ff014e370c801874485f7040c75a80ab1e5607fc07580fd1a820404655830b014e370c34e86eb0d2e018c068807505b20b5478d8f1905f608cc0df81c31cf6044c8ff40a78d3a1bac34c86a30d2e018c6118c25038e311c05382350466145c17b8f190b5e42bc03a8f2083ff08040ff8f270d8a3c6a3a2cf1f0d3a1bac18580ab1e560404655806302063ad407e8d4101d603443a284690e7a3c842a086c502b63c6c73d83b322f11d1634b809113d63c6c3628f27081238cc236c16f21150c2e0808cab02063ad406882948157040465580fd1a8200ec0818eb501d61d141858f2708da4944055807d08e7057c19e816721d6370a055c46d1e3e11c41858f2705b60404655806301fa350404881031d6a03ac34b80ab0e9a07ec73d446d9e4a0c2c79387451e3a0b6c0808cab00c603f46a0803b02063ad406a80d11d72) (ReplayFast.packedGroup 6 0x1ec03f8f2101ea3c741ea80471b86012c088846b0402002409c8d41022e3c7c0898de50216428c34d874f085a0fac03ec07d0776021c6554117814e045a09cc3d5088a3104839842c822f3f8401084771b7e1332085c07b00fe3c84088846b0402025c03481130d5d02f6058807f1e4203d478e83d50222011c6e18e7b099e0ee436b8755052e110422283eb1a820b940268caa8163011c6e180f51e3a012c088807f1e4200240588e7b0216070426780bd027102c679280f51e3a0444100807f1e42011c6e18009027e14c40a38d41016203cc65581171b2902c600480471b8601fc7908111040203d478e813f0a62051c6a08f25016238cc2a88140828f111434341419e4a1534298807b008e370c07a8f1d009601fc790811108d608042808097001232ac03186bd214a06fc34d8d7100fa13a492884a11fc102c609f853100f6011c6e180f51e3a012c03f8f21022211ac10080970012029c08488d103421d040df8d41096a3c7c7f08021016104fe792807b00fe3c8407a8f1d07aa011c6e1804b022211ac1008097014e123424a844108ee3c7c0348113214a1abc360873b0d460fb462092511a8202ae2a880ab028d045e0ee868e817b365c1dc407b814e01ec05e8cab010e22ec78f4087810e044205ec07301ea3c7403f80bd084649447948477155e106205ec0f500e63c9405e82d3008e370c78e804b0222088c00480a700fa1a7437581411e3e11dc7f0802f01d2045c0c684c1027e06fc3cc41418012011c6e1804b017a01f434b82d300fe3c8423580a71df610242b98e33022e0d2c23d8b28822f01fc79082170a1a078203dc07b1c66029c16c82d505b63c6c78c8f2b013a44a203dc07f1e42011c6e1926500f632ac0a0811680f7402c34e86c10dd202f40238dc301ea3c74025811104020024053807300fa01ec9288477092a14c417c823881eb044410080471b8600240e181791c6603d493286c120161ba434e817d017a08cc7f38cab05f201ea0bec11102f238cc07a80471b86042403f8f2108d6025c004851881eb12d407a417982f2070c03f8f21022211ac100809700123f9c655806301e605f473d821703d23ca4792841303d63c7c26583d71ae206f40f986bd1bca14c428190a3082215cc2d6863103ff49ac24641f38136029c16980e908f63cac17382e1058e3c6a0f5c4131e3e3f9c0be8e7b03d601fc7908fe7195603cc03181c3022211ac100809700121af435785310e9e1ac4220848c83d7085c04d80a705a603a423d82db1e5507a621080f482fb32ac07980471b86018c0e1807f1e4204442358201012e002426787bf07721b4c36680cb0dca0be4119417983863c940f48e7b013605e410b817d1cda32aa0bec07f1e4204442358201008e370c00480a700c600f4079807d0d2e1a74346873700ea1bac169823501d211dc78f83d70776140c21941798222011c6e180091c6605e4655803d01e601f434b840901e905e60f4822300fe3c840bc8d4108ae05f454241e99e4a044403f8f21008e370c004810b099e0b941dc8cab0da21acc36081751c661f5407a41c3808e370c0df81c70d1635020d0c4451b4904460888f24822f303c6a0411182223c9a089c0ef01e630dc6a04111814e3c8c23c84950a823c8a05dc9ff0a4901fe80180bb1a8201fc75a80471b86071c79181c31e3a012c7928009022e11040888cab24a2044a05dc0bb089e3c8a05dc1171e45021e043829480ff3c94053807f1a823c8c23a844f017501fe0e18f251e4607a403f900324a101fe0238f250386370c03f8e7b038a3c8c0f48cab1e3a012c0048113088206820f4c1870fb501fe0488f25008e370c00481191c66042403f8f2704163c8c26182d320063c7c39e84b501e21d020e1c1c31e45046608c817683c3011c6e18211042e11cc75a413f8aaa04fc75a41c3889a045a0d0c0a71e463c9423a80ba82f3011c6e180091c6607f40a081790882310434386a10a621cdc78686b1225e3c7a0bcce33028207f40238dc3044600240be8f1d088a1a1c298817882fb38cc02386b30826064478f816924f105e6053914b22c64a020a0c1fd008e370c03281c701de0024053926503fe1afc360900b0a621a8c3748c410882458c1808f2682231104215844d089e044478e8d410d4a1a9c351809101de1b0437581791cf63c5c0a04179808e370c004810b0a920684769852b1c6605d43ed41418282086c2728338828f499471941419e3e01a40238dc30012029c793873d040202ac3578c9905a638cc10b88c2827f00242988541046a0804793411788ea029c2484111808e370c220844f18823502086c4cb0a5102ae25a808705f5028608487d4810f12d40558f24810b05d48b340479e4a003e0078085010e011c78e83d921de13e468f4047814e003c3568cab010e350401d80ed0122018c29880091e4615542a08eb51e4e08040508f2108d60f54222810d1cf6045c49b80470ea21d5434d86ab02221ada023cf21008e10b4265828d04320ecc78d411781da00ec222820100c6002437486e70dca1a6c351920902231c9c17a8702821b070c72b40a1a0060212043c0a7008e3a62042cf231e3e029c00780470d5a15542a08eb51e4e021478e808702de12f471984b5022e1ca2043c0470d16350402e800f0a823c9c2aa8eb50a9a002492f88f10282))) (q (q (ReplayFast.packedGroup 6 0x25a21ddc6410773259c4b28e41039d0c0626083b912ce0c041de8959077e25b41dd89711c9e38021ddc3bb12d625943008d04877f18542d587c51a5e2ddc0be8bd2877b0eec4b5896512ce18041dc83bf0b561f4c6948970860325ac1dc8945077a258c1df86150b5618e43e9867912e2257c12d864106010efe4b58967077225b46e5897118b2073c24684031f4d0ef64a2896512ce0ee41df896d039e25941dc83bd12d50efe3e28d2f05020f9c65081e8877b4a3c6e585010a0625c46f5866112d10eee2dc8958877325bc1dc8963035a0a042db896f0d0207a21dcc3b912e225bc4b586df0f5e38fc4b343b983d225bc4b28e17128a393c10a40bb890e02ea1dac35b0cd907d603d81f48713238c2d1435b8b9200121a5c641182d0cf60488c78867317dc1ee42fb8c0210c217cc09d106d055e27f815685d30ef42ca40e1826612740cd872f01c20d7a0e4c12b03910a5e2d5856c845b16e467441cf949e2a141168a63039e0a5c4b041cf85d22a24542822d14c6073c17282fb151e0be4539838709650be633c82f885f7073c1728671103e29cc17cc37f06aa091c1e742e9949e0be44b0822d14c62a1414bd2a3150509661aa8296845b0b940b88258844f0df489b41cf839e180c52741cf839e2a2417d8a73137e08b41748a85193a018481e85b91471073e17281cf247625820e7ca83150a26fc09682fb14e6089c0309247034a1dac37181cf059e28e217dc2e5149e0bec5418339097a2a144b092a302e2298a19cca8505d22a244df8a4f150604cc64e890e85f7411c17242e985f6293c4df8339125e0ba219cc2fb06a20b92180c22d18421e2217dc2fb151226fc5398a83150a1f7452742fb937e0b94030807b150e0bec91e8961150622d43008765081628e217dc2e506a2096217cd23b05c90bd62ff8e4485d3298c542851b15050b961728a8c85cf16e463842e594720b862dc82df80c233d216ac979132e0bf44b042c9974e0c0c57f42c794b22b220eac5c703a90a5e33c921c852b16e43de428d810637cc2b390e118a109be17f83031501097e2aa8ba284b3207c539423fa262023493f8c84847338bc2f68e30846729ac17f8ada8353126c69841839bae18dc6fc411b8c2e045203ec7f5159901ee03d851d0ce60c8203dc51d035237ac64a807d023648e42798561030601ec1da823301d212240808239097a184c00c8deb1b760d9c36a863723d6085610a8e02847330fc27981a90a3a01f42b081831b7601ec91c8c951bd608cc07480fd03da0ed41c0423384320efc3fd41a980fa158428e82330ff606a432d423384721dec61c923900f601f4958856105e612242d686d483b7254c6c541838a3a13cc23a847b079901ee279851d00f62324377407b8ce613cc03d85f70d92076c328407b80f61b240ed8cca80f719cc03d81db254d01ee2fd807d00f6147427988c9023613b421c91810466060c0b78349242215ba119d0cf0add01f691c861b046601f411cc51d0ce6383c1da8381165d08ce2e68c3884470b744f242179ce60e9c1898553023a174a0f0c6751125044611181e1042e04444c185b71152125c4c84223930216a44ad41e1931e07844c8898f0c0e04444c185b70c82188a088c991130e183c088898f03c2188445487a90c8208ca0f4c1e912b504464c88223130219dc27c8111131a08d44c38991131226b46f78c7a846b12c44764233881625ca111c9870c1e194c3ec898b130240846dc898f042f2634088c9810222260c10b89011321085e2db8985130e126c3208e348223261c3f583c3120226244c885110b5626044c389850fd6044410b8983179205f445642178c1e3e441f58761118a3f3c1fb8edf0ca904462d58985042e23fc2d587eb0ad20f9c1e18110842f16e44b942078b562112102c6430f1907ce1a8885d121619c41cf81eb9c162f148ae41e985fe25ca0f0c5a51301070e2b5817d0cbd070609984aa83470fac54241a182fa3e820cfc889102d05f67e8856a82f300740444177a42e39820a3cc8b0a1505065018e60827f05bc66e41398c0234a201fcb31007d04665608ca8822f122c72e41138a22127c75e8da909a1044672c89888217142473240f58b3e189a077c609188a160a042c085162102f693f80b1a17215ba055c97f2181029e1c38656810f175c32b408586062ec409d8b8b0b722d5c3888283153501fe18182ff149901f611f807b8a3a206c179872c80973d147e0857f1f55011e7a3857b1f590026791800900963ad405390fb1e49002600484771e450026792807b00963ad403a807f1e42011c6e18009014e05dc0b98119023a449473d8f2709e2133c0cf407b80963ad403a82111e4a05dc0b98119023a01ec2aa8f2280f7012c75a80a704be382c27581a280eb011c6e180751c66042403f8f211e3e0f5c23480091e4601ec79387d51b1e1afa03dc04b1fe23ad203acf230882012c75a91831e49012e7918f2500f603d478e8111040201fc79080471b86002405e80870096350407784451882051c35286a10d46140c3608075021649940318f1f1c6632ac23b82170109012e05e8f2500f603d4088820100fe3c840238dc300fa3c7c0898de500961b04055925080fb02f408b8f24809701ec0238dc301ea3c740258111040201fc790800902263794851869b00f9021e05e80b11e4a) (ReplayFast.packedGroup 6 0x2448e781cd025b04b40f4414f9146053c4178093012207241bd88c7127e1c7c37082288393053c41781350126025c048867b125a24348378773239d053e3128135826a07240e58259100e0b8c463837b11d204d40e481cb128624840e4813503960d8c04b8093125a243483787750f0a1df43718259076202e406080910c1e34d48168e9d1146473c0a742e3812e024c09a81c9039624b4486906f0efa1c841714363826a07240e5892d0a062482171c93f114509660e48135039624b4451890d02621d7a0e5c25905c60d8c44a81cb0efa1c8449f839982e222da1bac4c1208d0d8e3af836303d204b44098375029a22421bac097012634541f5888e86c7025c049906f0efa1c843bc875b0eee1d943af867901223d84099893f0fde1f7c93584490ff10b8e1718914862323bc49f42e384b2200444d8905254605c445f4259812602441aa825911362454475890505c624bc45f893f0e361c7c3b286e11f22473c47e8e4f10510b8e48a83550cf224c471f871f0f9a24fc32c88bf07060dec1e3425986aa19e404980970122072c3be86e30e420c4449f836304b2240c68a91cf05c649ac412425986aa19e40e5877d0e4224fc1b1892f06f61dd43c2809304b224442e5906884b3140c24f83550cf2072c3be8721127e0d8c497837b0dc61ddc3b78093012e024468a91cf07ce34bc26a904b103a23d483582588623072c3bb876f1132223c188889486c7072c3bb876f116e22f445783118a064b3431d84d48397024c04b906f1f8e240a0e4c135126a249c48c849f0126025c26b82c70efa1c8449f8171046504d60e4813503950b8e0d188fa826b05c433c82e31196190418888b7110e024c0488909026a2052188c5b910cd0b8e33c8311026a0d8c17182c686c7024c0488095127e1c7c37091cf136216e44064311810a0c4449f871d0eb6247433c83bf11f10c4633c82e3914e226409a80a31025076e26a8091012a076c1888d3f1a8a16bc2bb8d5083b713541718091012a35742d781da862302442bc857b1af616bc3c042e3812e02446c08d468397072c41788a31102217c0498095050641fc68788c68397228c0e489430c82024c04881cb121224320e5c5b911010726049809107ba072445181cb118e24fc38f86e107da20bc114d1cf1219072e33a837b073212b449081cb105e06bc85d831106ea16bc33441cb9146024c048890d026637d48e741c98392219433a861303960d54497924d112a221c2ce86010c8a07120e5c675026a204c0498091012a07a411481cb0db21b8438b8171110e0d8c2f0821a839310141f6840907de07240a18171012a0b8c1a88e0b180a3732209c58722b9072620283ed08120fbc0498091127e1c7c37091cf03921ff21f7c409012602440af841307de24fc187871b0e3e40a437091cf1d82212a1f7c093012222dc09991cf206a0fba209c6130126025c4978edb1c3e0d5426d84d902861ff40998da288131024208c1711029102649f830f0e3640a4760880a880b19d409a880d0126024420481cd080a1b72204c13310e110163b29029063e17cc254887087df0d5449788b7209a22f21eec87d058e0fb441583dd012602440428133239e352c36e43ed8cea04d21eec28310a90e762ee90710a6502be27e8dc108ca02bc04f439b87360e7214ac295058d027e04f8bd087ab16cc3a185b487a70b1c0f48949045227921e8c6491dce1c54187832314de0a0c56f43cd871206bc66f426791ba1424133423f89f208fa1c7c2ff128d0e2e06990e884e309c48308cc285bf3d4c8674295a18608ca133c503145108ae3ed81031b3108960e782ff1f89086e322829483a307440a1421384261e420e2c5b9095d02ce86082328147142432080b3071602cc22086c30b8a170c2988653038a149424984cb014608a4115822504ce14b410d821f183a080c60a426788fe120c61a8c33012e01a41eb82668147194c29881c50a4a132c05984410926177c36185c50b86183c28481bf0a6e307c3c287870f06404424786db0eae1dbc7e7847f0906057c48e9039186a30cc1c7806907ae10cc3a887550d821adc05190810975071605984410a6214242468c3a81670b7c2598387021e06fc28486530a62372c36185330b7a1e1438787190eea22741e683d125b216cc2d888610a4a0ad45b291c706a2430c0e28f830166359a1e8c7750e1e4b645b3924517d90f362de83cd25b22ef21e6c5bd25b221845dd43bf89ea08d216fc3bf037e0b7c3dd86c2877f043c28485330f0a1c3c5a7924517ad0b7e16f85091b9614cc3c2870f169a49145ea42df9b96284211ace790b5608d216ac1b905fe25d2051c0a30456072a10bc21705aa0b7c4cf42d585aa07a40b88993042e25e40dc83bd85061c4210bc5b912f105de326837d1c1e0e9c73982170ac605da1ddc7e5025a04c44dc40dd81ba0ee665181b9842a0c040f481b912de073c2d28625128a0f244b241b98372258c18083bb12e201ec4b48643077106e61dd8971037224044b641b986020eec4b8807b039e13e42b9845d12ce100c20786130cee380c4b4837f239a345c4a28a1712ba06e40cd8da087770eec4b1830112ce190433b89650c02126c1de85ab12da16fc0f489590b722ccc34a894512d204d470043bd860219dc35d8967039e0c0427c865312da100c2df8235080a)) (q (ReplayFast.packedGroup 6 0x24e009887105fa212a048c86f011f219404b80930eea41bc43c87190db6024449f91cf10ce0e2440640558606004a026c7b10e6a002c2208055035a025c049877520de1c6438787050db6004c0488281009a21e4432893f239e0c8c4338b37101901562208705001606b41408871009b024404a82d08027002c07a8311002620ec17f886480271e9c09d8719127e20f417f8866801701340098135009a002c36e87651116234c68688d6809b0c0c18288348017002c09a8819101a0bf44054013801604d404980911032222c8e788d28017002c440800b026a238417e885e801704d40e4800a801b17f41b98e2702421292005c055009a185c18980130016389c653400b80160134006836d06220df404b8091011e358c6b783b31a5a075c32886351af9023e005804d001a0db4188837d012e077c0e98651011e06447af408f8c6645ca006c00d0016013418980b90186024c04b8575011e368c4268e9106a60ca419590e1226239f47098e77216e3222047c013009a0c4c30b8e2700aa329a009c00d009a002c15f83130c2e01541be808f0126025c048801d006606ac49d8eaf074a004c1a98e911a3619fc74940138a4a06ac0478093012e3b9432584fd002610fc0748da3109a3a8407c80fb127232240b38e70802706ac00e80d5223a49b40f6400d809a002c02a800d00260d4c30b8311012e0244057884d06da083c6b783b31a5902be08a918c8027024c04b80911d22358c0d38012801b0134189861700aa389c73981150949002e02683130c2e01541be8091012a0ddc7048371015e0ca400580130e4a356431a863724d610fc7f6927703b5002e026837d06260dc402a80af011e024404a800b20be16cc2da83d5090249ac5018635015a3562005c04d06fa0c4c1b880af06520ddc0d58617011e0d0400580371c4e16d2005c04d06fa0c4c1b88055015e0cac1a98e090c2e002c0608091012a047c0008d0b1a6e03743c88c4b02c6003206ec72507fa10fc24085b2815f024404a8d5301ba02bc08fc0590add02be04a80971eaa02440578d5281bb025404b8f550122354c02b80af8cfe3d5a02ac04d06fa08d402681af07120c441be86170626265402a837707060e941948353058217d43cb80af01ba20d441d88550fc6211c4318603045e16ec60d40dd855e18cc95340af89ee0df43c883cc80ab0c4c1be808f0126025c04884f70bca06bc1d283a31d22346c1bb843b10460b0402a87ec809b047c026819d0126025406e819706a602bc49583870e321cc48da81bd05fa21f411787e6837b215482187e2815f024c04a80af1109065e0498097012a3a447aa8dc71ebe0e1c0e5419187663b32026c19d009a14040c8811f90d622ac049809505d9037643382fd1079013610c819d0396025402680dd041202446ad81d31d8a047c455822f0fde0d4c7ac411f833a037404a811f0126065c30790d305d9065e46b819d01ba0646181811f812602544358867110a434c307887681bb06740e580dd10fa142443b40dd833a072c06e82330a1222f206ec219033a03740e58505012602541b0871d0eb60c0c46c8439123a233a06ec19d04520374284821881bb22144658093012a02be453915310c501360ce82090b5e30141108191032e01342cb84d508fa3d3a026c1dd03be19442d781d31b8e18c43148633009a44c406e80d301c60af4001836b0bfa047c0578f930399037660290171062037427381bc832f08840c880911b0906462d7820908ea1ee4246823b092901360e981d9032e064402692d9037908ee06992d91b7908860ce8219039614241714209841216bc110823b10fe024c0488d250bb2348a11dc093012221fc6908093012218dc68d422181263aa42ec8ea701263a9431b8e928413024c04a82090d3d086646d830310f9067613e8ef9043206746f58e2b192a16bc1d6808f01d2024c04a869f1d0a208c07c832b06521bda0cec21904fa024c04a82210d3e08ec742835306c639ac07d8d1303390d8e04a80931d0e0ecc188c86b05fe210a176c88b0b7226c211dc27d044219942d942219df2184c2d78c0d0442149c404421984fa184c10c85af1c56303411d8808843309f41bd815b0c26024404a8deb04320dac6a983250bf909f6338831106c616c404b8093012a3a24176902504fa301473e85c71d223a7c26a86710c26024c04b8bcb0c6e3a6c2bd8ea285db0c443388093012e025460683991d123a5c60282ed1cfa09d40f38e771ce20a8c1d9884287330c441bdc67106c707740ef86508623184c42683111bd615644a043118ce2184c0488097012a355c4269025101209f411d8d7f11e6358c5e5832b1ae6344425a82e3929a213a12cd1e10ab217f211ac671254d08a646b8925070e22f2104c87f1d1507360498095119e22ac2db89b11115072609a81c88397221418188e48393073489b923b06fa13ec0e5837d0391072e0e581cd91160c0c43241cb8cee072c098875f062222fc45e88af00f6126c4658641041208d445941cb8fe60c0c3f341c98126025443888b71a1e053e141884a826b04d40a79047097a072444a87fd1b3a208409583110731072682384bd0392072c31288128397411c25e81c9039636743ef41cba08e12f40e481310622367420841c983921b748148765039604cc64041cb83d2491c44c41c98126) (ReplayFast.packedGroup 6 0x74c0ea40a7897e316a041c00d02f2020c0e3864501ea1e9c38790c1039a0a042b783f307ce394c35d84fd0c3a1e947e787630e321ea42ff879b03ae2c344398d55156e338c456844b19a216f46778ebd014e2c3c05c8ae483af129c24c887b115907565e08a3c839b187c141822d05c9071e00680f50f4e1d8c0e382810ade0f9c0e6828314ca16e417d41cd975a2b520e3c00d01ea1e9c387831d0bda071c5ba822d15a9071e07a87a70e1e00343b18179063a0c342f9861d037b129c1f3856f033f417c7a9828d072905e600680c181ea1e9c387859f035a0a048608cf30335020e00680f50f4e1c3c2cf8083035a0a048608179063a17b42f480c082f32e0c1e489f48107003407a87a70f621cd4041828102f21c3c9128e53037a071c0e6830f2186191438c87a90bfe102c91181d503a629d4379819f1541075627c856f1aaa0fcc2b5861d1af20d3c4568ce301721a0c5f841d3860a2b920e6ca6505062b520e3c179010a071c5328b87060a182c0878f4b16e232d45c841c781ea05e40de80850f621cd43d7878b038e0ec46ec903b060a14041c188e71b0d071e07a87a702f217fc91185b9010a2b94586890b021e33ba0dec00d010605e44e0828313ad05e604182810ade0fcc1f38e53001a03d43d387630b3e0f240bc419f8462103a0bcc4a7203a126441388ac817318743f684a3053a094c15a9151238e10e41c18199175e13b2041c00d01ea1e9c38790c10ec6167c18e8323061a17a4041856f07ce02e40cf8178817302e4317819b0b722b520bcc56f07e61aec30e84f50fda17f414e8ab708722334395826d1fa614041c184ed1f960eda041c6bb20be3d4c2b38c93001a03d43d3870f063a0c3425282b8801b06f416380f50f5e1e2c3ae8083037a0b1c07a87af0f160034085c7c7244d00360de810b0c3e12fc04181c70c3a0d5c48f85c703aa0e4c1da8e29156e10e40fc829f06520cbc193800d11ce0ae412a9013094a05e40c741c781ea1ea461785ff0f36171c2eb8f8a810706f408582c701ea1ebc3c5808316d214cc163410b821603d43d485ff1216068c0e3864515821e6a0e3ca4b060a2cb20d1c5c706260e9c19c82b8821706f416380f50f4e1d8c2cf81cd02162d4c5a581a3088d00de194803719c506f60de80f50f4e1d8c0e381cd038e2b0463b41cd96c62d745a88f911691072e07a87a70b3e17fc3c68ca90c8602520e3c1c7037a020e07a87a70ec6020c912828d0ade394c1f383f3115a1fa424c82c1094e2b0c5a08b730459071e0de81c7039619040e68511158e08b45a141cd8c822b141168a8483972d2404a8acf0c8608b20e3c1bd038e297c0e4c2ff159d071e30e859f0a0e16f4225829f053a03d42cf85070b7a16c421585b30c821e9c3ba87a90bfe0b0c18982b90f3612642dc84d1158d0036161831306fa00320dec2cb0ce601ec30e80f50f4e1dd43b1891f0ba2171c1908393037a1404215840f0a86400c2b7891307ce126425384d116a906f62e385b105d20cd421f419d850216e4340419b85ea178c2f690aa8017002c8a64197801645020cac00b052105b60058c1882c7002c342415b80161462065c00b0195056600586ae81e31f847b3408184de2bc41828a48806f06540c88081244a06540d6856f07e60f9c72983130c3a17f424c858702b617fc14e859d006e1fb40908bb3022a03c46078cad03da229431387a70ec609443b1878d094e2a42078c1ad02b604ec2d985b106b60d94226845308a2280c3288f810aae0412040c5870b1a0a7c14e861d02760c4c1ac859d1ea648ac86d87cf00de0a247108c6324a6015c6af81970102058c0ac85b30b6205b4461810301e1058e6318c5302c60852078ccd7031a311c19d86a11eba1c8c8ce408181e216342c392530c3a04ec04085b2832f301c2eb8c7082db0b3c0b68c0718e105b616780f1010230a4638416382ce097c66b408185b60c4c1ac8471083e020419d836d1c7a05b40b182028103002c6318c531c4a0d1c7ad80810cc6335a0adc3a702b5065609d87d682b70c4c6cd819524e619342d8815b06e5064609d822482f72afc5c090c915a105b67478e8d083e321a06fc0df0541054e6788e1908f6054c39940178a3e005a0b4c717205e066c69391c6829f34cc1e241358c6e318a093d2a314d1047e04a8613213607cc04a40f986a20e7c05240dd860a295a061cb0f1c2e276a05cc6210f4e1c3c86080b8818316dc74a40b993f6385c5c440a1812a2be45a180a1179a16e403082e505063942050c0a1015f0c140e740a58ce2184c3358bc510a607da050c6710c262e84050909b07be0e7c42e835103d502865d08a85208e2f0c5a184c106aa24bc5bc8129024e282204bca7914822ba204acaad05fe2c92049c22f0fa202460988cd4811f059c10081c707d2010c18190dc809f013c0808f84809f303c6b4808d0112425c0278f091bba024c7c6808f1ef202443528f89030e05b476a408f81120084047900e8127303c6b4808d0112013c6ee8f8501263b547c4817502d205ec7244093830e3e22048c15f0d823e240ba80a11c91023e23b8f8480ab353c52e404d8c2e3e8a009cb4f13de0294566400b8016004c3d380f48027004c026805510e2053c44a40558502002c0d68055011d0136181804d0e1e002c7e48864809b013404980550121)))) (q (q (q (ReplayFast.packedGroup 6 0x286030830315f901de91d8613074e02940bb8af680c302bc0bd80a1039e0bfc030821715ea048454292a300ee2b42030c12100c22c0482384bd150a372c57d40a183222b82030c225024215cc82381d5024224a409086710c26194c030814f02f6064457a89d3026605e42db8af309ea0284070813b15a1064617f81ce82f705ec0e7414f839e053c0bdc2ff157d053e0908e1f208e130409081cf007e2a1417f8ad10a36274a090c12105c204840a7828103bd053e090814f01ea1e9c387859f032205ea0a7c03702430b24090813b16fd04860e78b47033e2bfa01fc1a707be04845ac814f16a6100c33c8613007d053e0d581cf029e2d020d5c355125e299417f8ad4834f184c1aa892f0cf219140308b8707be199c6d58b8c82430d544978121039e2dd40a7c19f15e9048630983df0cf204842ce80850c060714589814f08062c320a7c6790c260f7c01fc66706aa053c7b94037806e03d43d3870f001a186c5db8281034e4304340831d061a17f40d5803f040a2c0c73f84f525b20da432e8604807f03d43d3870f001a2edc14081a7006e0c8c099861b063a0c342fe85f30d02191c3b1905f1ea6129425383e7007e16e45b784b713a906ae0d3800d176e0a040f98037034603d43d3870f0b3e07cc3408323063a191c09985e91e6627420d3c1f300fe28cc1828abc8173187c5db85ad0171037627e81a701360df402f8b7b1e2634ac5054083858e45441194037806e137c15f8eb106fa3abc30d836f010639fc0d6408389be0b041be8eaf03560c4c1d48c7f074e186c27e868911622c1407480ad1e2607ac902813d036100de07a87a70ec6186c0fb922504d6083c04180370ade21641f383090bf9020e0fb81f301ea1e9c2cf80dd050233ec21c819b0b721c3c05987af0f16020c8608ac713320782041c5b90105083e0f981a30c3e03d43d6874b0f4e1c3c2cf85ff0c360814322878d0b722b0c86082810ade2bd41f3842507ee33443b8420586062b52101c5cd000907de0d681f7050203d43d3870f0bfe03040f185ee83ef03d43d3870f01ba06b414080b30c3616dc07a87af0f161eb4348859f08860e742de83ab202e16ca06ec0dd0ce601ec07a87a70ec61dd40fb8e0f06fa3abc28081990406066407a87a70eea01ec0f983031006134c53c42038ca6080c0508b0f16323e447ee8b06840739a426941f781ea1e9c06e807b0c3e17fc10187590f1a07dc560420381ba187c06081f7967201ec30d92251092034c126848b015a045c2cd8d55098a07dc67b40dd83e603d43d3807b0bfe080c06e81a3040a0c0c58740dd840619cc0f980dd1fae0e047078501001a03d43d2876d0f4e167c03d85ff0ca6083c10c83c9040a028450e92cd144d086610180f50f4e07cc03d85ff0f1a0c0c3218b3c841f17fc10785e70f19080e33981f301ba3f5c1c08e0f0a02003407a87a50eda167c2dc8203041e2afc56592cd1589083e1e489df13b24b344e942038b7219cc0f980dd1fae0e047078501001a03d43d2876d0f5201ec2ff8b0f16262c34734904b0405037610780f50f5201ec0f985ff15821e6c32180dc841f06b430d80c1062601ec73f85fc833717fc3c6819b0eb1082626284dc81bb037459e420380c2102c57a41e196760c0c5624047808e078209ac1350a95011e485804680973c0415d885a808f2174121804704820dd2023c243091a07cc55a85ad0ad615a43ff9061008e0904025823d049635d2025c1f30991011e023804a83f30eec18041f78f56478488841f38c3e242c42e85cf0ee23d4c908866f0b5a09da0a7c39f134e0d3c0a741eba1fa33fa027c04f1801078e56090c119e5077e2b5861f001a16b20edc26711ba1c2c51141d9a0be15aa023c0470af215dc79b40b381660b1a0ebca5b218229b20e9c49f02d1031e58e80c717720bf455341c790d20e12063caa7038e074c5fd81d716c2180c3208b1d018e3b020ebcb61038e0c3c0b88b94838f2d8455a81c71639074e82381d317ee075625e80f883a714c4553904716c219d40908637125e2e540cf8b1c838f16e43408283154d06f614087c483630df449d41a39fb22b920cfc5b9077905e677385f3066104863098fb3203d02e60be90de81072b644cc8ad6806f33f40d6400d801a00dc041819d0359020e30e8083062617f40bc819f1ca6233425281210172193475741798c3a020c01b83130bfa05e42b783f30346094c0d884f509461fb47988db702ae02642a08d3c836316e40e541a382f215bc1f3803701ea1e9c3b1859f0346094417341a3813a05e42b783f30c3a020c18982c10fd905e6041861d0626067a05cc61d074e373a053d05d1e9500de01b80a709f21874041813b001a0c4c2fe849901ea1e9c3b1859f01722b941e484a71cb627441f3897706fa0e242b782491dae06c205cc0a70106187418985fd093203d43d38763037a3e92053c00d0c3a020c09d83130bfa03d43d887350f4e1d8c387859f035a0a040538323024a1a0458183c920be3d4c25289a91a91029e5718ae515ce3e4457040378c3a020c09d800d062617f430f80b9034619f405388ff02f216d46fd8ab7070600dc1f18fd303c6248a053c1ad0c3e23fc2b38ab721be014405380af15c105e61bc85b51bf6139c1f140b98c3a020c09d83130bfa126407a87a70ec6067c2b783e7094e) (ReplayFast.packedGroup 6 0x383c6eb90b902ca012c4a38c4324b105966028c13101101b601384bd001e0184309872d1c5600e44da81348073184c71d8eb7203e0c948c2401180c2371408a8eb722721e7409a400f804e018425e807b0c261504396801104ca050c6e281bf1fc23ffc0e18809022a17f489c90cf231a051419283350072357c65b800f19461be2008c06d004e150464a86130e5a15540088613004e1504715847b00da155403d8677034e1fec70781ed03ea478480d843f237215ba008c01101322fba008c1ed0022026c244406d8c26009c2a0872d0aaa018425e807b00da407c1958185038e073c0b281d503c207ac01f86430b720c0c2d0817914ea0f7c54e41eb807e190c52a8a530b72127c19841e18652237a0eac5a90389073e01384bd05fe06e20e3c027097a01ec4a381c70502073c0f48c9712f5073e309806d004e150439684bd128e061480f81c7050201ec01f8e690656155432181650bb6388c1988ac2838f01b42b541c3804e150433b8e0e830b01b480f8c5d004d01b601385411c5612f431b8e3b00da01843ed8e2100ef0e3c0e2406d8c26009c2a085550c6e1cb425e807b0d6614a403b856700da0fd4207839f0b6a0d941c0406d804e12f431b85411c56184c3968555003e00740368015043a105203bc6b31c56184c01a90fd0ace0cdc8f5806d88260ee2013cff316720d4c30980191fe601b46f5818506a649fc59c802700ee07540e381cf09f214f492a87d3020a070a0e3c1d500da30347f987d306a6411c03d8613056e071c0edc587020d071e7f9835300ee071c0c241d580ee01b47f987d3030a0d4c93f8b39004e13ec0e7824d0387255460690530b0e070a0e7c0771fe606141a9927f004e01ec33b85650a52081c4aa81cba42e16d203bc06d181a3fcc0c2835324fe01ec30981b900ee366402e8c310b1e0d3418b8315062621b44a04077a08e01b46f58c0d167219dc29f820700ee19441c0824d1ae9071e93f802712a901b60368e2b074e3fcc1928329075606141a9832b004e411c309927f00f625540dc81c724fe06e417c859b0702072c29f912a839720e46cc41c7a4fe3fec6cc8c310bf901b67f98329030a0d4c93f802712aa1994036847b1fe60c941d5818506a60cac59c86130cee06e41038b290916460411541c390a60a6c9314185804e15ba0bfc17f24b9009e3e98ff30c263d4c82f8567004e070c0de8185050e22e43e540279fe6411c309912d004e3f8c7f591370e5a4434195818e804f44b4823905f1ea648ac03d86130c9e009c2908ffb082a063c7ff854e831f063c6cc8214838b0eec50b41c38cee081c62c41bd898e01820d8c4bd0c262ce400c40758c6e375c7838075002a0a8c50b401780f6148400b41ab9f063a4c2678f7c834f150407e8e1b09210686309807b044e33e41ed41918b761a020bdc07b007d05de726803e8257347c23b8ee0824f2adc65941218d2618ba067c4f5007d029e1818a48812f405c003409598c6018201fc03f014e025c1bf86791fba0d44067812702422f8449480951b962f6a090c1210c06029c09380972582167401f85b71252125c04a4127807e029c04b92c106a219e40b8837f1fba16ac5f18b651732180c32281c7019e2ffa090ca5705fe2b1a08fc48d1ee504462fe8e7f0ad5030e2d0806080930e1c0248d90814f025c01f8625024207cc04a86070186029c59040c3824207cc03080950b4a103205acc672262022c0468285080e1bb400e80d1016900fe04b8111007e04840f981cb0b72030a088c03f024203d40f980950c821ea42c5840b158d00fe1a88171022200fc4f48b35058e2d7c09580a3012900fe088811f02e200fc0938a250466146c5fa41579c964912093c11106a204ac09380948257269c913839f1ff20f12093c11f022205c401f81270f0a1c3c0958db902ae0f7c51341578ec61c3c0999245209a2e4a095c65303b614249228b92824f044408f865300c205c401f83510c2e14cc0ed850902660f7c0638b93196616fc06482551bbe0f9c6eb80af1c4100fe01f8084823f0dd4088c11f0ca6018491d817106a2049c095811105aa067c4be412b828601e40a78747025604c450a414f98be1f6c6eb412783722a8c52b81271531048659182ff155500fe1aa8be718ae2fac01f8dcb012901263c98d8d2192171402482c50e0103761d3831309be1a242ba80dd21bd02fe12a80008177040405f40af82020f02052ce63001102860c08187181e2292030c0a1044a18940bd80a5014204841129047097a085c54280610f32430c3898769015e2f1c9238a0c815f08941ef8120814b04841128171014204841129047097a02bc3cc8217150a05ec0308b7d13e62dd4923876b014a313a057c0a10c4a0892052c1bd0241028603080a1039e0bfc57e40a1824216ac05086170385028609081cf00c202841ef8171014a2d12050c121015e19c403080bb06a618ec05040bb815e1304090867100c2081c05040af815e02ec09084f7195e34bc3e285ab07860682057c0bb024202bc1a98217039e0d440a1825b0f321bd469785ab24fe1bf205dc121015e073c1a88061060a2e92057c061024202bc1ef8171168a2df40e7819f15f902be09080af1a5e1f142d5863b00be192c65783c31e7e43e480d88ff0e0e347405d8156815f0184050c0a11749029657e819f16f9)) (q (ReplayFast.packedGroup 6 0x82610280cf19da082405880310fe108ee0678205007d08d6181807483ef17340fb85b080c31094030423188520182117c3fb00c108b61ff806084570fe40304229883e0182112c42100c101e603c80608443107403042198846018210bc40300c1084e2d48060841f132c252420d8996416a01fc4ed007d0826277803e840b10e401f41f7887600fa0fac4e7007d07ce270803e83e3128401f41ef89ee00fa0f5c4f3007d078e007821280cb003c4cd400b80ca002a0f0c3171765077e9128a0e83b70a0c09041a58c8206920ecc55d147d075e138806083ab148c252400d801a26aa009c00d002501560068054839f00341e8407d801a01f20e6c00d072d071e0068ab48387003454a41bf801a37820dbc00d1a9906c60068538835f00343e041ad801a1f5a0d3c00d139906860068e5e833b00345fc419b801a2fa20cbc00d172d064e0068bbe832300345854185801a2d3a0bec00d17bd05de0068baa82cb00345f24141801a272209ec00d142504d600689e08247003459f4121801a2ac208cc00d1571045e0068b14822700345934111801a2bba087c00d1655041e0068b9c81f300345fe40f7801a300a07ac00d17e503be0068b8481bb003456f40d9801a2e3a065c00d16d903060068a04817300344fe40ab801a29ba053c00d1461027e0068b1e810f00345544075801a2b32036c00d148d01ae0068a5c809f003453f4039801a288201bc00d153d008e50c800d806e013c043800d244a2edc6c4861900ea13f470884351ea6008c1bf8fdf0072433c03580ad21c20e6c00380e320b607c4787403986fe064c1cd857c8047003430f80230b5a05f2011c04f001a2edc7a9803700ea384401f8619086a09ac21582811b12489407a87a70eea1c3c2cf80870046187c04f885921be16cc0038cf105e6038c169883f0a5e435423e8e37007202cc7e38a768073057c0df8531049201842d690970ad231b401c82a913e2113419988d500d201b407b8cd9199e065a03ac03700ea013e01b808706fa003430f804f017216b400385b302fa0bcc18d4087806e021c05580a70046169c0068e810f4a3f3c3d3877511da00fc17f81131589021e05580a7010e0ec401185a7001a3a043d6878f0f4e1c3c5db88ed050200fc86482ff063a17c4060813b15b903062d38d77196216fc2c0820d0a2603bc034828f072243c418380ca8157029c3038641010e008c2d381ad0502030486482ff218e02aa060c023014e169c08c40ab82762b4a053c0230b4e003474087a70e1e2edc14082ff014d021e01185a7001a3a043d3870f176e0a0417f8087014f278c567832302662c5a043c0230b4e003474087a7176e0a0417f870f18ee16dc0438ac113aa0c8c0998b02810f008c00682ff11da187c006803f176e3d4c01185a71d021e947e785ad017215a413b91730b66001c1f38c3d01c604840f78b1315ca341c56a407b85fe0c14576407581ea1e9c38781ad0502078c2cf80c100e9013e82f8e528093151c0304023806e008c0248a49060604ec5404023804631dc2dc810f147d012601b8a1b004600dc03085a5045a189c52487af1c7e28fa011c0f50f4e1e943b187751f9e008c027800d006e286c0248a5314aa296c52f84b7203a044c0bb8a50809303d43d3870f0046013c006861f009202ac4dd4049809203d43d3870f009e1d8c19190c30502299469d8c7c8093013c01b8a1b01ea17fc3d4840b0091013e01180f50f5217fc01b804f139621042dc89b6809f04ec0ef804f01ea1e9c3878281033a0c8c024c1331479008e0248625001a008a027cbcf1499008e02480231a0206b402781ad0502340407a87a70e1e075c043807b014e2982043c0f50f4e167c0cd404f809213ec07a87a90bfe013c0d780d8809f0df4149913a80470034024861f0b5a07640308037010e0e24935831306fa008c27d859f1b9208241248123027a15ac25290df0bfa0dc407c832d009d021e50d85ff01ea1ea43cd85b91492446404340498b3e187c1638857020e29ec08880dd046600dc0248ab281bb037478a411194860b1c0d68a9305020642083c1f31566190416380f50f4e1c3c09d82332182073452140a781ea1e947e780a71a0e340a07cc3131d5a475473a8df7091219f206cc907007d02c6274803e80eb17fc3c68ca923b101b621082a71e8900e674182a71919009e1f58060802f4ac401f40119ed63d942678e8c801f004401c8017004e003c030813522be455c01a802105120a5a01cc027097a02c400bc0391e7e068401384bd002200e42a2800f002e495493f8104802f00e470e80110a3e14840748027002200e425e901b00f614840db8613002e147c06c806d00ea0e8407c407582820e02036c027002214ec89540398072034c0079249109100e6013800f249200442a2851f0a4212f403d861301d200e40568117044e36b412c81ec807300e403683f300f6184c32f856a80db009c0089159097a050c2a2800f00f6184c2d58567036202f408380748073009c008800f00c23fd4697868f22be04d2008c0270c261cb47158c95001e12f403d81b1002200e4036901f24fe159c0ed8ca3031206e2036c637064a044201cc613004e12f40078e2b00221cb401c806100f604d40368165064a17f4045801d0949059601384bd001e0184309872d1c5600e409a91310cee) (ReplayFast.packedGroup 6 0x21c03a823d00de1234163835518ae2d644f38dcb1ee631645ae408780de2d4c0138b4a80d7003403a8355010e08f4037848d185a315c0358f85185603c40478b4b0b6e1e343a482ad0461023e006807506aa315c11e806f091a3d9c8308f7313ce30b4615901d042e1da49108b4c810f003403a808714a629541aa8c57008e296a03ac00d06a201d203ec00d0c6e031462e8ded044237f203ac00d00ea050c82384c100aa07a403e8dd1010e01e40a7408780de479a03ec00d00ea050c82384c100aa07a493f8c5f18ae01e452d906114aa01de10b8dd280eb00348238d9d098101be006814d00de0f7c00640718a06184410b814a80df00340378b5316b22b0c10b807116ba372c163823d00aa13e411f81e902861174529807918c101c60068b5316b2085c823800f18b213041aa8c2700e101be00690470c0201bc00782c709820d5480f892f0b3a01d45658ac51576085c3228cb5215e175c0dd40758c0201c60069047001e13041aa892f058e489c28085330f16086c17f8a4a80df18040378a5f14b6295451985b90c82126c682833100aa0b1a037c00d00de01c411e82c700ea372c0e440758c022dac56585b91a5101c603781e900f201c44f68b6b159616e40d24071801a411c26084f900aa050c10b823f08ba3182037c2ff158901b63d08071215d01ae061821314b500de771848c802300dc00840699fde457c04a405981b23dca01dc417012900e600686150b562ddc697403797b208a401d4029801a089c0ff402383ae159c0de401381c64122006c00d00ea0bfc035400d8026003412180dc8027004c17f8036802700340098243032d004e0068013035a04ec0598058801b180c0148645061e008c3248715063e004c0d680550019008e03486030052004c32287bd0ed20c3c03680230272334c01c406d802601da011c0230146066a034c6450c0600a40348501215d01a691381ac802706b4009824300d201b40878119033e041a036c1ad00aa01b403782ff01b901be0368029033e045c0898139013d01b60148037024204e40434069835e342401481ce80c308142304059835204a406e82830155013e254922d052900a62dc8243036201643b88281038e06b4014804f1c9e01f2027c5b9009e073202cc1ad0b72045c0d880291216073402c82050c3216c42b785bd07ce24cc04f40598a0a12744168fb908560f9c30c856e809f372c04f4047a03a04bc02740298b7200a40898625035900a60d685b90362044c27c8055055616e406e81bf022e04d40ab809e8027393c0d88d09008e19143c687850026042c014404f842e030c0304029809e03ba009c029002601b4023835902f60154861870d0e261b8431292270a020164120814905fe050202cc13d03a605f2009c2c700aa189400980588053013c163804706b200a41c080690b5a049c4ab406d8226076c02381b10e2101a60bd86730ad615a467d830b021a039c28f85cd04c24962027c04700da01a40cf804e80d30c0c03640298ce600a432840598c3602dc05f404780b2011c0d6405981ba0bfc055403b9eee3a3c2678f70804b0d4c91d861702be407c68c864b004a331c01d8f79045203647b6848d08823cc422b805900d23c246aa815300de051c636889e80df01bc3ca81e080d335a40348cc680b30d4c0128cc700763de406c822900b23db2034c2ad059a2ed202cc94f1a3248ec325848d1e62185c3e28d551ea622c201dcd190c960d4c91d80c71f0900961a9803b01b2330468c864b06a608647b38f73228e0f6420b9003090a0094034846100b240247a9856a80d345a43e2403b9a32192c91d8353203e4b040af87b9231201a40638cbd1eee00ec23d85d91ef500ee24682191ec611347b8846b08ae3584076803b185211046998ecb04020acc0b6808f0f460b3c17b8e0d0345031e095848c80d348ec246844106a6407c3dc9189244a013411082251976331422b844d189a32fc03480f5018e03ac25a86b118ea1d5423681730d56317c6208c9081eb15dc2bd8cc900120bc470c40eb818e14445ad4069891a113465f8cc50c2e15cc1eb846f00d20fdc24684410f7216642c9828b053e11ec4468495192203ac21782010ea21d3c0ac90a305b20a944d28cb881b33e141128cc08183029c6e8407781ea03e403b904c817331946fe82251bd9020e0188319203209d46fb8810805307ac04181a10051020e041861b04aa03040d38177016e225c08840b3817204cc06c402981de02cc0d880831a12186c12a80290606192c70780dc8053020c05b81eb0c9e14047f1802908560c0c0c88135022e06dc6d981c0816702cc077c235024502ce04180b301820c0c09a40b383d6190c68481b10f6e06840b4408389fa06c404181a3060a00da041c4fb03de02cc684808301de064c182812081df190c14c40b389fa061412180ef03861c42041c0f709f607bc27e808302ca140c0be40838b6e192c280861b0cd60e0c68484fb03de090c32186490e2a1edc38b8a770a06020c05982c5022503de27d80f703dd090e09d81ac80db0444182806c848304d406e89a3013d07362dc810e819733247b782291ef5029e62f82291ba501de0658133014d01563128077047a015417f81cc80ab01540a0423d897a411a03bc62500ed058672181611d9d067623c918a81ef067407b850301f1))) (q (q (ReplayFast.packedGroup 6 0x4032412384ae0032090ca070019047e0008882823b391c006411b90a6003208ccdf10019045e31d800c822b28bc006411398b20032088c00105b9043e20a800c81af000406b410b99c20032084c001193d041e3e2800c81f31f2c00640f79fe6003207ac001199903ce000918681e3414c00640ef9c560032076ce73001903ae6f5800c81c3407c00640df8fa6003206ecc0d001903660008380819312f400640c78c660032062c6710019030e33b800c818318b400640bf8002068a05cc00113c902de00089bc816700041d740ab8002096a054c0011499029e2d5800c814b000453e40a38c6e003204fc63f0019025e31e800c811f000455e4081800228da03fc00112ed01d6318800c80e318d4006406d86a60032035d05701bd016e006827300b6046c06f4041801a0104035859d001237b405c82211bf231546f1406b801201ac6f1821918ca37e40c580c480d728042ec8dfe80cf00341a980088087010c027cbcf007d010e182803e8083060c6fe403f800201fc55e400b8c2e0032004c00900863dca004c00d00d6013c004806d007e002c06a84670906425c7c18cc1004a159c7b38041032a3e04035820b040201c2021c06d0016035484b8cc10502036411480f08017013c036803908323dcc00580950ace0362005c06b1f02013c01c84191ee60024033803f02ea060460781871c86375c6b288a11d9e042402181fd05ae01d4005822b045e056a03ac06d00a2098c144400b82c608b400540719c8605cc767404f80da01ac027800d0f9e16ac012404f801a1f3c012921101ce1064027406d801a0004037806d0f8a32cc7b9821700f501be0008a7680db00343e2800d000201ac7c084bd14ee2bac0368a45060629f2036c00d042e372c7b98c59007501ae01f805480b301b489c403f82be01ac03781891f0200fc801809522720164036c00d0c56045201fc06d1d9e01bc03581891f0207940af80710a8a07440d5803e80e3465c7c0406f80da3b3c108815f02ba04740068617062e17f2036c06b1982057c0b389f71f02375c09f809508da03946e2900e80d7057c035925d011602346eb801d01a205740b0406b82be0a12031cceb001901560008214809f159c04a403b80020202019c0011f62068a013c001181500162608db4800300341a8800d208e0014000805509810006006800500de050c0b880011bad00564608dd6800b0034019823d007600540028085093605c40274015807600cc00a802700c62a746e58aa080c70034019806302e20054013806f00d601b46e589c7248a29b2036c9cb248a29c2031c00d0e261e2c38a806b006605c40138a1b0c06192429985b90a12292201dc00d006601bc03589c3152e04cc0b8800114ce430c3898769007612a2019c00d02e200049608617006601bc12a8182807701ac2f986b907ce375c006801500de411c7fb8181007500ce006806b02e2018c09982ff0065018e037806305fe275a031c00d004e08f404282ff161a2c5c0518ad48067003411e8015004e01bc4ef89d913ba372c4f1401598ae0032002c05500de24f40354001801a411c000855502061254246847b00090006006802700de01ac82383b100da14c411e80550a8215340a18daf0fb6376c62f820100c600cc6e980c108de1a2c000807103323f2c00a8d9305aa0cf425a835f071a26ba038c00d00de08f40a18055208e1f6c62f868b18de00046d780f30a82376c10085310762367c4528269046e364c37386a30152110480d87fb082900ce6ed90031fc2375401983e1036a20cc058406d801a1234036844d004e01c462b835c80e301bc246806d08aa1dfa036c00d091a01bc33c806d020212540738a3b079d01b60068c571c0e01b40138ce701a6025c2b7406d8f721234037845910fe03f401b8fef08ee463c023c011007d009e0068047004e01ac038901f0b3a24bc309806f011e30b403685b900ea2b52047c00d001e12341018d33073e0f12023c00d004e315c80f859d0c8a01b42dc8047011e2304006800f091a01c4309806f00d62c3410181330192095424a8101014d023e00680710c2601bc0358b0d00eb04cc12a8dd6808f003480f859d004e01c4322806d0b72315c023806b0a362c4a023c00d004e01c44a58c5718b2407c2ce806b0c8a01b42dc830f001e085c03a80cf008e3dcc3a98cbd0bae0ab41538f7b014a3c12023c06b147a23dc6a1804680eb0034007811e80e30034013901f0b3a01bc047864500da16e44eb800d203e1674013808f0c8a01b42dc8c5700de277c006802700ea315c62c800f125e01c410b80471ee60f9c246856f040a46e2047c92f00de26ec17f89ce80db0034309806b0c0601b203ac06f138624bc037806b13f2067c4ec4027801a003c0378027143e00340378027001e01ac03a8c57145632cc10b808f1e0a0a0c4ee408f801a01bc007892f0466009c035808518ae28ac10b861109360c3c140831d0e1a1db425c9226804f0034007808500d604cc4978233248a1c4c3b484a90936126406486790c2601bc070802704122f72043c1f7006d01d6006800f125e08cc035806f010a271409992450e261da4254849b154901be006806f049e091c1ba406f801a19e4737406b801a01d411e82c706aa01bc62b848d00d6021c0478027169a085c6e58f7318b22d42047c00d00d6) (ReplayFast.packedGroup 6 0x1c05f800905060c8c3898769017e41340374009800202a405c80090186084c03c80b5014631ac03e927f1bd1002600080a9015604ac6da80a300de41343b586cb02d601cc37e4007804a0bf40e24001800e003406281170002046c79f9217001211342da4001800e003c01e800710ea000400680e10022031408b801f0ace0f9c2ce800b1aaa0fcc1f88349068a17f464183830932083c48d82b5040a05d42d88ca30b7a199411d8199004e129c3b387610d221c5c2ee83610b7228d2008c0110132027404d800d000e0384007800b1e62159c27e82550096035c452880e802300bc00d83f5001b001c007800d019a036c016400d800e03140068117022500362b7801d012a003407e8010801b008400e8095002a001c0078d6d00d20032008c015003a008400b8007001e025424680110016001c1d59211133a000482f802902de014a00bc00b0022001c1d59211133a02541d383ad001e00040b98129048a016c00b4029800e0e9c062818d067e083c067865108c603640fa81ec8043001c0628116803b001c000800f009a002200ac0010022001c070800b01ba38ec00a801d012a05d4085815520ae046a00ec00701d6003c3dc819d0089005600385c701b90046003800f006d003623d80ee800f001c00080c9001a42e40838028801b001c00080c90186002c08b800d083209ec072831300320072006c007023200342b380110186045c6c48ca2801b001c0618117001a049400080c9012a47dc00a91eb00a900560038001012a153406491f70a82008400681250f66043c02380e3100a38640f680148043001c0618117003f00c40058da6802b0ac40654011800e000406481b9001a013c0988026801b001c00080c9001a046400880590027413c3cb856e80230054009807700dd00360618116800f00dc0088007014e003200bc0951fe2123446184fd016208340234011800e041c3e78038800f00dc008801700122304246838b1c32001c0108f7b199211040af801f0452115c7b74021807616fc2b783e7113d007e6b581b30f45001e1c580071945007607381350229001e90b8006802f00440008037001605d46218c0f0302007418980ed06920d1c90b91bb006200d4107804b002e00f4067856b00ea19441b380a1027226da00ec037000205d4005801d02160d1c90b831502a1007600880f3232615ba008c001006e002c00e801102ea02243e7805b068610040794011806e00340938001006e00342b380750016025424687b9071646249088683003e0c4c93580ed002200ac02e40118016389c0f888110021007e0008037001a159c04a87b907164844005848d08be007405991bf10b210dc1f2401d80be008420b8051012a0e2c2468057003a007c363805d81da083c067820508c5016e177921109c5014e005854f00b6138a014c00b011a022c06980d1003e0074150815d1ea200a41a1404d817602bc0774045891a033c1028086807b1234004403789820002012c111004a04b405f401380f6291418180a48003018c08e80011f0e3e0407b8a2d002631cc8c489b3043e0452016c49500110006016806f0a120002016c0f7007500a618980b2804700a42b7802300a600da014c06d2171008e063804d0ae1000e01a800b0046245c75d8035082e000a011c0350006029c20b4003803e00d4016803d10b200a404481bd0006008c2b382bd04fd000e01e8029003e022400180238ad6483c0114003800600f4022806d003e00a404481bd0ace25540dc8041009300cc0988042808b007c01a802d10b2002c0148089037a027c1a283490bfa159c10e9283058202ca01ec003122e029c6c44003818a04cc07b861b005200d4018802d003e000c14d832900d603c407581d501d1000e014801f011206f479f80df0ace2554062844104c601047a08cdb1f4e3c4401e80451b06000c09b81e71f6e3f74776846903ba059c0ca81fb1d4900de0058037012d00a6014801f006e0404004403780da022a014c0490ade018406982750052003c003402980ce018402480d5006a106c0de805d005200c400f827501a612340388037000e081430d820f1d6501c63278083019d017600f803101aa034c06180c5015a1232024c0490ace019c1a080611e7e017422681ca80bb3cfc02e810500e2116c07c800900da01041c781f88093018401a80491e7e00c400f806700c2037c06a80d3015b17540ef4067803e00c403380f700da051402e80d102ba04ea033c06101aa034c2ea8c49003e00d40168859001600c407980d100ce0d32038c0ad0209019e090815c80c3029c06a8035201e253a02ec03501aa403c08180ff01f606f400f802d00623cfc01a800b10b217f410780cf00c1010607a80670982010407a805d026501060338041027a047c004817f00e206f208fc0410012019c08f8dac827b03d403384c081eb002403380f50146010416f856a81eb030c03380410266002408f817f1b5a06f406181431b8a13ec8b0855a80e3371420b405d8012031c038864d0c9601040bf80670286371407a8cdb1f7a089410c8fa71f3601745d490ef10b20ae46f3400180022baa012c00104450036012800c801f003c006413b8002063a03dc00100f504e60008e2c809b0134006413580020f2a099c207001904be00081e3001904ae00083d28253000412e4065801a)) (q (ReplayFast.packedGroup 4 0x54c0914007802606e40988016800b0024013803b0c82004c0dc80050152020409885b91c45001600981b9060628cc3da8a3e8007004c02a8049000600fc0018009060a00ec5198a5314aa16e41a54003800602fc2b4856b07ce0a0464d4003800e00140af80150ad215ac8b9810d1ea614d42608002800f0014019801b003219040038b1b161208e2003c5b9000e0a0c1754005806600141828d01002d001600f815f00660014182801d147d007e061803302be49ac00b85b9087a0c3c18281d8803b38e43da401b81263ec200cc0090075005e2f58178802b08148b9400180460002009c06d0001003e0608000801b028c000400b811e04c403f400980020024036805480130004005806d00ca040c097800d0012003c733804e801f0004005806d00ca040c007401180f2319a007c03302620102005c00100da02f400780091b320004062800b181201b400c400f8002002c0368dad0025003600083290016002406f80dd0826415c0758279006a00c410781f30b690026000800f00da1302003c00100da06e41638aa504720212002c303000e02fc00281e903720a0c0d4806e800b02fc00381430012001414183230e261da4943806e800b00340558143000e0424002400d8286001c05f8009001e003405b803b0c8216e437f400d8286) (q (ReplayFast.packedGroup 2 0x16fc009800105fe002a000c003001a15cc021800705020a0c03f8079000200446728955209e4572003c00705fe01fa003c003001a01e4000801105be3292000c003001a0002002c0330006029c0028013001200ec0dc8281001e003409880070b7202440408a450ade1f242df8dad012618347028a430a02) (ReplayFast.packedGroup 0 0x180a70086001403d80090076010c00283050066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29487 : (runProg 6 (evenMask 217) (s29487,get4 s29487 0) p29487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h40 h44 h46 h56 h64 h84 h86 h90 h91 h100 h106 h107 h114 h117 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u88 := (R u24 Z1182 24)
  have u27 := (R u91 Z1341 91)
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
  have good : Claims4 f s29487 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4019,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z714 7),(R Z4979 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1771,Z5846,Z1771,Z1771⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7167 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z165,(R Z4247 u86 86),Z165,Z165⟩,⟨Z864,(R Z5126 u84 84),Z864,Z864⟩,⟨(R u71 Z2019 71),Z6761,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,(R Z7328 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4554 u106 106) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u24 Z1196 24),(R (R Z5257 u86 86) u100 100),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2401,Z6898,Z2401,Z2401⟩,⟨Z3521,(R Z7502 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z587,(R (R Z4787 u90 90) u100 100),Z587,Z587⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5531 u100 100),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2634,Z7025,Z2634,Z2634⟩,⟨Z3757,(R (R (R Z7759 u28 28) u40 40) u44 44),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4083 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z751 71),(R Z5027 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1828,(R Z6333 u44 44),Z1828,Z1828⟩,⟨(R (R Z3092 u44 44) u64 64),Z7195,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z247,(R Z4306 u90 90),Z247,Z247⟩,⟨(R Z966 u84 84),(R (R Z5156 u84 84) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2126 121),Z6794,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,Z7385,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z431 65),(R Z4615 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1312 u28 28),(R Z5285 u86 86),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2437,(R Z6928 u44 44),Z2437,Z2437⟩,⟨Z3596,(R Z7591 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z621,(R Z4848 u100 100),Z621,Z621⟩,⟨Z1588,(R Z5590 u100 100),Z1588,Z1588⟩,⟨(R u56 Z2672 56),Z7061,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3840,(R Z7812 u44 44),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4138 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z790,(R (R Z5065 u84 84) u86 86),Z790,Z790⟩,⟨Z1924,Z6714,Z1924,Z1924⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7251 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4394,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1067 117),(R (R Z5197 u86 86) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R Z6843 u28 28) u40 40),(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨Z3425,Z7421,Z3425,Z3425⟩⟩,⟨⟨(R Z488 u106 106),Z4730,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u91 Z1387 91),(R (R (R Z5353 u90 90) u100 100) u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2485,(R Z6961 u28 28),Z2485,Z2485⟩,⟨Z3645,(R (R Z7623 u40 40) u44 44),Z3645,Z3645⟩⟩,⟨⟨Z653,(R (R Z4911 u84 84) u106 106),Z653,Z653⟩,⟨Z1644,(R Z5662 u100 100),Z1644,Z1644⟩,⟨(R u56 Z2832 56),Z7092,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3878,(R Z7848 u40 40),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z88,(R Z4186 u84 84),Z88,Z88⟩,⟨Z810,(R Z5102 u84 84),Z810,Z810⟩,⟨(R Z1974 u118 118),Z6741,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3254,(R Z7285 u40 40),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z329 71),Z4463,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R (R Z5235 u86 86) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2332,(R Z6878 u44 44),Z2332,Z2332⟩,⟨Z3456,Z7465,Z3456,Z3456⟩⟩,⟨⟨Z547,(R (R Z4756 u84 84) u100 100),Z547,Z547⟩,⟨(R Z1471 u30 30),(R (R Z5385 u90 90) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2504,(R Z6994 u28 28),Z2504,Z2504⟩,⟨Z3707,(R (R Z7736 u28 28) u40 40),Z3707,Z3707⟩⟩,⟨⟨Z689,(R Z4935 u86 86),Z689,Z689⟩,⟨(R u65 Z1700 65),Z5725,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2937 57),Z7138,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4046,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z722 7),(R Z4994 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1787,Z6029,Z1787,Z1787⟩,⟨(R u57 Z3020 57),Z7173,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4260 u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z5131 u84 84) u100 100),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2058,Z6773,Z2058,Z2058⟩,⟨Z3322,Z7337,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z389 1),(R Z4571 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 (R u24 Z1202 24) 56),(R Z5261 u86 86),(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨Z2407,Z6904,Z2407,Z2407⟩,⟨Z3545,(R Z7529 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z591,(R Z4791 u90 90),Z591,Z591⟩,⟨Z1562,(R Z5543 u106 106),Z1562,Z1562⟩,⟨Z2647,(R Z7031 u44 44),Z2647,Z2647⟩,⟨Z3761,(R (R Z7764 u28 28) u44 44),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4091,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z771,Z5035,Z771,Z771⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6543 u28 28),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z3102,Z7200,Z3102,Z3102⟩⟩,⟨⟨Z269,Z4370,Z269,Z269⟩,⟨(R u24 Z977 24),(R (R Z5163 u84 84) u107 107),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6806,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3378,(R Z7391 u40 40),Z3378,Z3378⟩⟩,⟨⟨Z450,Z4630,Z450,Z450⟩,⟨(R u91 Z1372 91),(R Z5305 u86 86),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2450 u107 107),(R Z6936 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3610,(R Z7595 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z629,(R Z4867 u106 106),Z629,Z629⟩,⟨Z1595,(R Z5597 u100 100),Z1595,Z1595⟩,⟨(R u56 Z2685 56),Z7065,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3860,(R Z7824 u40 40),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4150 u84 84) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z797,(R (R Z5072 u84 84) u86 86),Z797,Z797⟩,⟨(R (R Z1948 u40 40) u46 46),Z6718,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7255 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4418,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,(R (R Z5201 u86 86) u90 90),Z1082,Z1082⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z6847 u28 28),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3434,(R Z7445 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4735 u90 90),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u91 Z1391 91),(R (R Z5362 u90 90) u100 100),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2489,(R Z6966 u40 40),Z2489,Z2489⟩,⟨Z3653,(R Z7627 u44 44),Z3653,Z3653⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4919 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1655,(R (R Z5671 u100 100) u106 106),Z1655,Z1655⟩,⟨(R u117 Z2863 117),Z7104,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4202 u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z819 1),(R Z5107 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u7 Z1990 7),Z6745,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3259 u125 125),Z7293,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4478 u100 100) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R Z5239 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2342 u125 125),Z6885,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3471,Z7471,Z3471,Z3471⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4760 u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1478,(R Z5396 u90 90),Z1478,Z1478⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z6999 u28 28),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,⟨Z3713,(R (R Z7744 u28 28) u44 44),Z3713,Z3713⟩⟩,⟨⟨Z693,(R Z4944 u90 90),Z693,Z693⟩,⟨Z1714,(R (R Z5759 u106 106) u107 107),Z1714,Z1714⟩,⟨(R u57 Z2941 57),Z7150,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4058 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z736 71),Z5007,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,(R Z6083 u40 40),Z1791,Z1791⟩,⟨(R u57 Z3032 57),Z7181,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4271 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z938 u27 27),(R (R Z5138 u84 84) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6783 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3335,(R Z7356 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z415 65),(R Z4587 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),(R (R Z5270 u86 86) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2413,Z6911,Z2413,Z2413⟩,⟨Z3566,(R (R Z7557 u40 40) u44 44),Z3566,Z3566⟩⟩,⟨⟨Z595,(R Z4798 u90 90),Z595,Z595⟩,⟨(R Z1574 u27 27),(R Z5550 u106 106),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2658,Z7040,Z2658,Z2658⟩,⟨Z3789,(R Z7778 u44 44),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4118,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z778,Z5056,Z778,Z778⟩,⟨(R Z1895 u53 53),(R Z6611 u40 40),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z3114,Z7212,Z3114,Z3114⟩⟩,⟨⟨(R Z294 u86 86),(R Z4376 u100 100),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z986,(R Z5176 u84 84),Z986,Z986⟩,⟨Z2204,(R Z6813 u40 40),Z2204,Z2204⟩,⟨Z3385,Z7404,Z3385,Z3385⟩⟩,⟨⟨Z456,Z4647,Z456,Z456⟩,⟨(R u91 Z1376 91),(R Z5329 u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2454,(R Z6942 u44 44),Z2454,Z2454⟩,⟨Z3615,(R Z7607 u40 40),Z3615,Z3615⟩⟩,⟨⟨Z641,Z4876,Z641,Z641⟩,⟨Z1606,(R Z5610 u106 106),Z1606,Z1606⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z7075,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,⟨Z3864,(R Z7828 u44 44),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4158 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z801,(R (R Z5077 u84 84) u90 90),Z801,Z801⟩,⟨Z1955,Z6725,Z1955,Z1955⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z7268 u44 44),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4430 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1101 u30 30),(R (R Z5223 u86 86) u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2316 u46 46),(R Z6865 u44 44),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3445,(R (R Z7449 u28 28) u44 44),Z3445,Z3445⟩⟩,⟨⟨Z515,Z4743,Z515,Z515⟩,⟨(R u91 Z1427 91),(R Z5372 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2495,Z6970,Z2495,Z2495⟩,⟨Z3665,(R Z7644 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z679,(R Z4924 u86 86),Z679,Z679⟩,⟨Z1659,(R Z5692 u100 100),Z1659,Z1659⟩,⟨Z2868,(R Z7129 u28 28),Z2868,Z2868⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4215 u86 86) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z827 1),(R Z5114 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1996 7),Z6750,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3291 126),Z7301,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z4506 u100 100),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨(R u71 Z1174 71),(R Z5246 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2347 u125 125),Z6889,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3498,(R Z7483 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z578,(R Z4767 u84 84),Z578,Z578⟩,⟨(R Z1495 u125 125),(R Z5511 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z7004 u40 40),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3722,(R Z7748 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z701,(R Z4951 u90 90),Z701,Z701⟩,⟨(R u114 Z1744 114),(R Z5772 u106 106),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u57 Z2946 57),Z7155,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4071,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z745 71),(R Z5019 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6269,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z3055 121),Z7189,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4279 u90 90) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z943 u27 27),(R (R Z5149 u84 84) u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2083,(R Z6789 u44 44),Z2083,Z2083⟩,⟨Z3352,(R Z7372 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z424 65),(R Z4595 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R (R Z5277 u86 86) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2426,Z6920,Z2426,Z2426⟩,⟨Z3591,(R Z7568 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z599,(R Z4828 u106 106),Z599,Z599⟩,⟨Z1583,Z5561,Z1583,Z1583⟩,⟨(R Z2663 u113 113),(R Z7049 u44 44),(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3831,(R Z7803 u40 40),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4126 u84 84) u90 90),Z35,Z35⟩,⟨Z783,(R (R (R Z5061 u84 84) u86 86) u100 100),Z783,Z783⟩,⟨(R u117 Z1905 117),(R (R Z6675 u40 40) u44 44),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z3118 u122 122),(R Z7223 u44 44),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4384 u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1046 u53 53),(R Z5192 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z2210 u44 44),(R Z6839 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3413,Z7416,Z3413,Z3413⟩⟩,⟨⟨Z462,Z4702,Z462,Z462⟩,⟨(R u91 Z1381 91),(R (R Z5340 u90 90) u100 100),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z6949 u28 28),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3633,(R Z7614 u44 44),Z3633,Z3633⟩⟩,⟨⟨Z649,(R (R Z4905 u84 84) u90 90),Z649,Z649⟩,⟨Z1635,(R Z5620 u107 107),Z1635,Z1635⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7080,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3874,(R Z7837 u44 44),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4170 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z806,(R (R Z5081 u84 84) u90 90),Z806,Z806⟩,⟨Z1965,Z6731,Z1965,Z1965⟩,⟨(R Z3234 u64 64),Z7275,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4439,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u24 (R u7 Z1137 7) 24),(R Z5227 u86 86),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨Z2323,(R Z6870 u44 44),Z2323,Z2323⟩,⟨Z3451,Z7459,Z3451,Z3451⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4751 u84 84) u86 86),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1447,(R (R Z5377 u90 90) u106 106),Z1447,Z1447⟩,⟨Z2500,(R Z6978 u44 44),Z2500,Z2500⟩,⟨Z3674,(R Z7649 u28 28),Z3674,Z3674⟩⟩,⟨⟨Z683,(R (R Z4928 u86 86) u107 107),Z683,Z683⟩,⟨(R u65 Z1689 65),(R Z5716 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 (R u24 Z2885 24) 56),(R (R Z7133 u28 28) u44 44),(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩,Z3955⟩⟩,⟨⟨⟨Z161,(R Z4223 u86 86),Z161,Z161⟩,⟨(R u65 Z849 65),(R Z5119 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2012 71),Z6757,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3303 126),Z7320,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4515 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u24 Z1187 24),(R (R Z5250 u86 86) u100 100),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u126 Z2388 126),Z6894,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3505,Z7494,Z3505,Z3505⟩⟩,⟨⟨Z583,(R (R Z4772 u86 86) u100 100),Z583,Z583⟩,⟨(R Z1499 u125 125),(R Z5524 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2620,Z7020,Z2620,Z2620⟩,⟨Z3738,(R Z7752 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z705,(R Z4970 u107 107),Z705,Z705⟩,⟨Z1766,(R Z5800 u107 107),Z1766,Z1766⟩,⟨(R u121 Z2957 121),(R (R Z7163 u40 40) u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4030,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z716 7),(R Z4981 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,Z5852,Z1773,Z1773⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7168 u44 44),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z166,(R Z4250 u86 86),Z166,Z166⟩,⟨Z875,(R (R (R Z5128 u84 84) u100 100) u106 106),Z875,Z875⟩,⟨(R u71 Z2021 71),Z6762,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,Z7330,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4555 u106 106) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 (R u24 Z1197 24) 56),(R (R Z5258 u86 86) u106 106),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨Z2402,Z6899,Z2402,Z2402⟩,⟨Z3524,(R Z7508 u44 44),Z3524,Z3524⟩⟩,⟨⟨Z588,(R Z4788 u90 90),Z588,Z588⟩,⟨Z1553,(R Z5532 u106 106),Z1553,Z1553⟩,⟨Z2635,(R (R Z7027 u40 40) u44 44),Z2635,Z2635⟩,⟨Z3758,(R (R Z7760 u28 28) u40 40),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4086 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z758,(R Z5028 u107 107),Z758,Z758⟩,⟨Z1834,(R Z6409 u28 28),Z1834,Z1834⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7197 u40 40),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z262,(R Z4307 u90 90),Z262,Z262⟩,⟨(R u24 Z971 24),(R (R Z5157 u84 84) u107 107),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u121 Z2128 121),(R Z6796 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,Z7386,Z3373,Z3373⟩⟩,⟨⟨Z436,(R Z4618 u107 107),Z436,Z436⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5290 u86 86),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2443,Z6930,Z2443,Z2443⟩,⟨Z3606,(R (R Z7592 u28 28) u40 40),Z3606,Z3606⟩⟩,⟨⟨Z623,(R Z4860 u106 106),Z623,Z623⟩,⟨(R u91 Z1590 91),(R Z5591 u100 100),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u56 Z2673 56),Z7062,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3854,(R Z7813 u44 44),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4139 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z794,(R (R Z5066 u84 84) u86 86),Z794,Z794⟩,⟨Z1930,Z6715,Z1930,Z1930⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7252 u28 28) u40 40),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4403,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1070 u86 86),(R (R (R Z5198 u86 86) u90 90) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2291 u106 106) u107 107),(R (R Z6844 u28 28) u44 44),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3427,Z7427,Z3427,Z3427⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4731,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u91 Z1388 91),(R (R Z5355 u90 90) u100 100),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2486,Z6963,Z2486,Z2486⟩,⟨Z3647,(R Z7624 u40 40),Z3647,Z3647⟩⟩,⟨⟨Z654,(R (R Z4912 u84 84) u107 107),Z654,Z654⟩,⟨Z1651,(R (R Z5664 u100 100) u106 106),Z1651,Z1651⟩,⟨(R u56 Z2833 56),(R Z7097 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3879,(R Z7849 u44 44),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4187 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z811,(R (R Z5103 u84 84) u100 100),Z811,Z811⟩,⟨(R Z1975 u118 118),Z6742,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3256,(R Z7287 u44 44),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z330 71),Z4466,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5236 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2334,(R Z6879 u44 44),Z2334,Z2334⟩,⟨Z3458,Z7468,Z3458,Z3458⟩⟩,⟨⟨Z548,(R Z4757 u84 84),Z548,Z548⟩,⟨(R Z1472 u30 30),(R (R Z5389 u90 90) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2505,(R Z6995 u28 28),Z2505,Z2505⟩,⟨Z3708,(R Z7741 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z690,(R Z4936 u86 86),Z690,Z690⟩,⟨(R u65 Z1703 65),Z5727,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2938 57),(R Z7147 u40 40),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z3979 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4051 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z723 7),(R Z4995 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,Z6031,Z1788,Z1788⟩,⟨(R u57 Z3021 57),Z7176,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4263 u90 90),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z917,(R (R Z5133 u84 84) u100 100),Z917,Z917⟩,⟨Z2071,(R Z6775 u44 44),Z2071,Z2071⟩,⟨Z3323,(R Z7338 u40 40),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z392 1),(R Z4582 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u24 Z1203 24),(R Z5266 u86 86),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2409,Z6905,Z2409,Z2409⟩,⟨Z3550,(R Z7530 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z592,(R Z4792 u90 90),Z592,Z592⟩,⟨Z1563,(R Z5544 u106 106),Z1563,Z1563⟩,⟨Z2648,Z7036,Z2648,Z2648⟩,⟨Z3762,(R (R Z7765 u28 28) u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4095,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z773,Z5037,Z773,Z773⟩,⟨Z1871,(R (R Z6549 u28 28) u40 40),Z1871,Z1871⟩,⟨Z3105,(R Z7205 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z270,Z4371,Z270,Z270⟩,⟨Z980,(R Z5170 u84 84),Z980,Z980⟩,⟨(R Z2161 u46 46),(R Z6808 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3380,Z7398,Z3380,Z3380⟩⟩,⟨⟨Z452,Z4631,Z452,Z452⟩,⟨(R u91 Z1373 91),(R Z5312 u86 86),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2451,Z6939,Z2451,Z2451⟩,⟨Z3611,(R Z7596 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z631,(R Z4868 u107 107),Z631,Z631⟩,⟨(R u91 Z1597 91),Z5606,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u114 Z2694 114),Z7068,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3861,(R Z7825 u40 40),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4151 u84 84) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z798,(R (R Z5074 u84 84) u90 90),Z798,Z798⟩,⟨(R (R Z1950 u40 40) u46 46),Z6719,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u126 Z3202 126),Z7258,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4419,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1083,(R (R Z5203 u86 86) u90 90),Z1083,Z1083⟩,⟨Z2295,(R Z6858 u40 40),Z2295,Z2295⟩,⟨Z3439,(R Z7446 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z497,Z4737,Z497,Z497⟩,⟨(R u91 Z1392 91),(R (R Z5364 u90 90) u107 107),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2490,(R Z6967 u44 44),Z2490,Z2490⟩,⟨Z3656,(R Z7628 u44 44),Z3656,Z3656⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4920 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1656 u88 88),(R (R Z5679 u100 100) u107 107),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u117 Z2864 117),Z7105,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4203 u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z821 1),(R Z5108 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u7 Z1992 7),Z6746,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3260 u125 125),Z7295,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z334,(R Z4483 u100 100),Z334,Z334⟩,⟨(R u71 Z1169 71),(R Z5240 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2344 u125 125),Z6886,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3472,(R Z7474 u40 40),Z3472,Z3472⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4761 u84 84),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1481,(R Z5411 u90 90),Z1481,Z1481⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z7000 u28 28),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨Z3715,(R Z7745 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z695,(R Z4945 u90 90),Z695,Z695⟩,⟨Z1723,(R Z5763 u106 106),Z1723,Z1723⟩,⟨(R u57 Z2943 57),Z7152,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4059 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z739 71),Z5010,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6175,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z3045 121),Z7182,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4274 u90 90) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z940,(R Z5141 u84 84),Z940,Z940⟩,⟨(R Z2080 u120 120),Z6786,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3337,(R (R Z7357 u28 28) u40 40),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z418 65),(R Z4590 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5272 u86 86) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2415,(R Z6912 u40 40),Z2415,Z2415⟩,⟨Z3569,(R Z7558 u40 40),Z3569,Z3569⟩⟩,⟨⟨Z596,(R Z4814 u100 100),Z596,Z596⟩,⟨(R Z1578 u27 27),(R Z5551 u107 107),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2660 u113 113),(R Z7043 u28 28),(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3823,(R Z7791 u44 44),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4122 u84 84) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z779,(R (R (R Z5057 u84 84) u86 86) u90 90),Z779,Z779⟩,⟨(R Z1897 u53 53),(R Z6633 u40 40),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3115,(R Z7217 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z295,Z4379,Z295,Z295⟩,⟨(R u24 Z989 24),(R Z5177 u84 84),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2206,(R Z6814 u44 44),Z2206,Z2206⟩,⟨Z3386,(R Z7406 u40 40),Z3386,Z3386⟩⟩,⟨⟨Z459,Z4655,Z459,Z459⟩,⟨(R u91 Z1377 91),(R (R Z5330 u90 90) u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z6943,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3616,(R Z7608 u44 44),Z3616,Z3616⟩⟩,⟨⟨Z644,Z4882,Z644,Z644⟩,⟨(R u24 Z1614 24),(R Z5615 u106 106),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z7077 u40 40),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,⟨Z3866,Z7830,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4162 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z803,(R (R (R Z5078 u84 84) u90 90) u106 106),Z803,Z803⟩,⟨Z1957,(R Z6726 u40 40),Z1957,Z1957⟩,⟨Z3211,Z7269,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z321 71),(R Z4431 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R Z5224 u86 86),Z1129,Z1129⟩,⟨(R Z2318 u46 46),Z6866,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3446,(R Z7450 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z518 u27 27),Z4746,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1430 91),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2497,(R Z6972 u28 28),Z2497,Z2497⟩,⟨Z3666,(R Z7645 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z680,(R (R Z4925 u86 86) u100 100),Z680,Z680⟩,⟨(R u1 Z1663 1),(R Z5707 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2869,(R Z7130 u28 28),Z2869,Z2869⟩,(R Z3907 u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z4216 u86 86) u106 106),Z141,Z141⟩,⟨(R u65 Z840 65),(R (R Z5115 u84 84) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1997 7),Z6751,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3293 126),(R Z7303 u44 44),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4510 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R (R Z5247 u86 86) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2377 126),(R Z6891 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3500,(R Z7484 u44 44),Z3500,Z3500⟩⟩,⟨⟨Z579,(R (R Z4768 u86 86) u90 90),Z579,Z579⟩,⟨(R Z1496 u125 125),(R Z5521 u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2613,Z7016,Z2613,Z2613⟩,⟨Z3733,(R (R Z7749 u28 28) u40 40),Z3733,Z3733⟩⟩,⟨⟨Z702,(R Z4967 u100 100),Z702,Z702⟩,⟨(R u114 Z1757 114),(R Z5788 u106 106),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u57 Z2947 57),(R Z7158 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4074 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z746 71),(R Z5020 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1817 u107 107),Z6271,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7192 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u91 Z954 91),(R (R Z5150 u84 84) u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u57 Z2086 57),Z6790,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3353,Z7377,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z427 65),(R Z4602 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R (R Z5278 u86 86) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2429,(R Z6922 u28 28),Z2429,Z2429⟩,⟨Z3593,(R Z7588 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z609,(R (R Z4839 u100 100) u106 106),Z609,Z609⟩,⟨(R u91 Z1584 91),Z5565,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2665 u113 113),Z7050,(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3833,(R (R Z7808 u40 40) u44 44),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4127 u84 84) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z785,(R (R Z5062 u84 84) u86 86),Z785,Z785⟩,⟨(R u117 Z1911 117),(R Z6677 u40 40),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z3119 u122 122),Z7224,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4386 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1049 u53 53),(R (R Z5194 u86 86) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2212 u44 44),(R Z6840 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3415,(R Z7418 u40 40),Z3415,Z3415⟩⟩,⟨⟨Z467,Z4703,Z467,Z467⟩,⟨(R u91 Z1384 91),(R (R Z5343 u90 90) u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2481,(R Z6954 u40 40),Z2481,Z2481⟩,⟨Z3635,Z7615,Z3635,Z3635⟩⟩,⟨⟨Z650,(R Z4907 u84 84),Z650,Z650⟩,⟨Z1638,Z5627,Z1638,Z1638⟩,⟨(R u62 Z2792 62),Z7082,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3875,(R (R Z7843 u40 40) u44 44),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4171 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z807,(R (R Z5083 u84 84) u90 90),Z807,Z807⟩,⟨Z1968,Z6733,Z1968,Z1968⟩,⟨Z3242,(R Z7278 u40 40),Z3242,Z3242⟩⟩,⟨⟨(R u71 Z326 71),Z4443,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R Z5228 u86 86),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2325,(R (R Z6874 u40 40) u44 44),Z2325,Z2325⟩,⟨Z3452,Z7461,Z3452,Z3452⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4752 u84 84) u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1461,(R (R Z5380 u90 90) u106 106),Z1461,Z1461⟩,⟨Z2501,Z6979,Z2501,Z2501⟩,⟨Z3675,(R Z7733 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z684,(R Z4929 u86 86),Z684,Z684⟩,⟨(R u65 Z1692 65),(R Z5717 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 (R u24 Z2891 24) 56),(R Z7134 u28 28),(R u56 (R u24 Z2891 24) 56),(R u56 (R u24 Z2891 24) 56)⟩,Z3967⟩⟩,⟨⟨⟨Z162,(R Z4224 u86 86),Z162,Z162⟩,⟨(R u65 Z851 65),(R Z5120 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2013 71),Z6758,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3306 126),(R Z7322 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4519 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 (R u24 Z1191 24) 56),(R (R Z5251 u86 86) u100 100),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨(R u126 Z2390 126),Z6895,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3506,(R Z7496 u40 40),Z3506,Z3506⟩⟩,⟨⟨Z584,(R (R Z4774 u86 86) u106 106),Z584,Z584⟩,⟨(R u126 Z1530 126),(R Z5525 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2623,Z7021,Z2623,Z2623⟩,⟨Z3739,(R Z7753 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z707 7),Z4971,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1767,(R Z5810 u107 107),Z1767,Z1767⟩,⟨(R u121 Z2963 121),(R Z7164 u40 40),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4010 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4042,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z719 7),Z4989,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1779,Z5868,Z1779,Z1779⟩,⟨Z3018,(R Z7169 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R Z188 u84 84),(R Z4251 u86 86),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z885,(R (R (R Z5129 u84 84) u100 100) u107 107),Z885,Z885⟩,⟨(R u71 Z2022 71),Z6767,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3320,(R Z7333 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z386 u88 88),(R Z4559 u106 106),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u56 (R u24 Z1200 24) 56),(R (R Z5259 u86 86) u107 107),(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨Z2404,Z6900,Z2404,Z2404⟩,⟨Z3528,(R Z7524 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z589,(R (R Z4789 u90 90) u106 106),Z589,Z589⟩,⟨Z1555,Z5540,Z1555,Z1555⟩,⟨Z2645,(R Z7028 u40 40),Z2645,Z2645⟩,⟨Z3759,(R (R Z7761 u28 28) u40 40),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4087 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z762,Z5029,Z762,Z762⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6411 u28 28),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7198 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z267,(R Z4310 u90 90),Z267,Z267⟩,⟨Z973,(R (R Z5158 u84 84) u107 107),Z973,Z973⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6802 u44 44),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3375,(R (R Z7388 u40 40) u44 44),Z3375,Z3375⟩⟩,⟨⟨Z440,(R Z4619 u107 107),Z440,Z440⟩,⟨(R u91 Z1368 91),(R Z5291 u86 86),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2448 u107 107),Z6931,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3608,(R (R Z7593 u28 28) u44 44),Z3608,Z3608⟩⟩,⟨⟨Z625,(R Z4863 u106 106),Z625,Z625⟩,⟨(R u91 Z1591 91),(R Z5593 u100 100),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u56 Z2683 56),(R Z7063 u40 40),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3858,(R Z7819 u44 44),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4142 u84 84) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z795,(R (R Z5068 u84 84) u86 86),Z795,Z795⟩,⟨Z1931,Z6716,Z1931,Z1931⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7253 u28 28) u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4414,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u24 Z1077 24),(R (R (R Z5199 u86 86) u90 90) u107 107),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),(R Z6845 u28 28),(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨Z3428,Z7431,Z3428,Z3428⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4733 u84 84),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u91 Z1389 91),(R (R Z5358 u90 90) u100 100),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2487,Z6964,Z2487,Z2487⟩,⟨Z3649,(R Z7625 u40 40),Z3649,Z3649⟩⟩,⟨⟨Z657,(R Z4914 u84 84),Z657,Z657⟩,⟨(R Z1653 u88 88),(R (R Z5665 u100 100) u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u56 Z2834 56),(R Z7102 u40 40),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3880,Z7852,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4191 u86 86) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z814 1),(R (R Z5105 u84 84) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1976 u118 118),(R Z6743 u40 40),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3257,(R Z7288 u44 44),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z331 71),Z4467,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R (R Z5237 u86 86) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2336,(R Z6880 u44 44),Z2336,Z2336⟩,⟨Z3469,(R Z7469 u40 40),Z3469,Z3469⟩⟩,⟨⟨Z551,(R (R Z4758 u84 84) u106 106),Z551,Z551⟩,⟨Z1475,(R Z5392 u90 90),Z1475,Z1475⟩,⟨Z2506,(R (R Z6996 u28 28) u40 40),Z2506,Z2506⟩,⟨Z3710,(R Z7742 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z691,(R Z4939 u90 90),Z691,Z691⟩,⟨(R Z1706 u113 113),Z5736,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u57 Z2939 57),(R Z7148 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z3982 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4055 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z725 7),(R Z4997 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1789,Z6049,Z1789,Z1789⟩,⟨(R u57 Z3029 57),(R Z7178 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4266 u90 90) u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z921,(R (R Z5136 u84 84) u100 100),Z921,Z921⟩,⟨(R (R Z2077 u100 100) u120 120),Z6777,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3324,(R Z7354 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z398 1),(R Z4583 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R (R (R Z5268 u86 86) u106 106) u107 107),Z1235,Z1235⟩,⟨Z2411,(R Z6907 u28 28),Z2411,Z2411⟩,⟨Z3563,(R Z7541 u40 40),Z3563,Z3563⟩⟩,⟨⟨Z593,(R Z4794 u90 90),Z593,Z593⟩,⟨Z1568,(R Z5546 u106 106),Z1568,Z1568⟩,⟨Z2649,Z7038,Z2649,Z2649⟩,⟨Z3763,(R Z7766 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4103,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z774,Z5040,Z774,Z774⟩,⟨Z1893,(R (R Z6551 u28 28) u40 40),Z1893,Z1893⟩,⟨Z3106,(R Z7210 u40 40),Z3106,Z3106⟩⟩,⟨⟨Z288,(R Z4374 u100 100),Z288,Z288⟩,⟨(R u24 Z982 24),(R Z5171 u84 84),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6811,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3382,Z7399,Z3382,Z3382⟩⟩,⟨⟨Z453,Z4643,Z453,Z453⟩,⟨(R u91 Z1374 91),(R Z5327 u90 90),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2452 u107 107),Z6940,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3613,(R Z7601 u44 44),Z3613,Z3613⟩⟩,⟨⟨Z632,(R Z4869 u107 107),Z632,Z632⟩,⟨(R u91 Z1598 91),(R (R Z5608 u106 106) u107 107),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7069,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3862,(R Z7826 u40 40),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4154 u84 84) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z799,(R (R Z5075 u84 84) u90 90),Z799,Z799⟩,⟨Z1951,(R Z6721 u28 28),Z1951,Z1951⟩,⟨(R u126 Z3203 126),(R Z7260 u40 40),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4422 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u24 Z1088 24),(R (R Z5206 u86 86) u90 90),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2306,(R Z6859 u44 44),Z2306,Z2306⟩,⟨Z3441,(R Z7447 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z500,Z4738,Z500,Z500⟩,⟨(R u91 Z1393 91),(R Z5368 u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2491,Z6968,Z2491,Z2491⟩,⟨Z3661,Z7630,Z3661,Z3661⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4921 u86 86) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1657 u88 88),(R Z5685 u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u117 Z2865 117),(R Z7108 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4206 u86 86) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z823 1),(R Z5110 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1993 7),Z6748,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3261 u125 125),(R Z7297 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4486 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z5242 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2345 u125 125),Z6887,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3489,(R (R Z7479 u40 40) u44 44),Z3489,Z3489⟩⟩,⟨⟨Z574,(R Z4763 u84 84),Z574,Z574⟩,⟨Z1487,(R Z5417 u90 90),Z1487,Z1487⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7002,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3716,(R Z7746 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z699,(R Z4947 u90 90),Z699,Z699⟩,⟨Z1734,(R Z5766 u106 106),Z1734,Z1734⟩,⟨(R u57 Z2944 57),(R Z7153 u40 40),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4067,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z740 71),(R Z5013 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1814 u100 100),(R Z6213 u40 40),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z3046 121),(R Z7183 u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4275 u90 90) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z941 u27 27),(R Z5146 u84 84),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6787,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3341,(R Z7359 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z421 65),(R Z4591 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5275 u86 86) u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2418,(R Z6913 u44 44),Z2418,Z2418⟩,⟨Z3570,(R Z7559 u40 40),Z3570,Z3570⟩⟩,⟨⟨Z597,(R Z4816 u106 106),Z597,Z597⟩,⟨(R Z1579 u27 27),(R Z5554 u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2661 u113 113),Z7046,(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3829,(R Z7798 u40 40),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4123 u84 84) u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z780,(R (R Z5059 u84 84) u86 86),Z780,Z780⟩,⟨(R u117 Z1900 117),(R Z6653 u40 40),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z3116,Z7219,Z3116,Z3116⟩⟩,⟨⟨(R Z296 u86 86),(R Z4382 u106 106),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1023,(R Z5185 u84 84),Z1023,Z1023⟩,⟨Z2207,Z6816,Z2207,Z2207⟩,⟨Z3388,(R Z7413 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z460,Z4667,Z460,Z460⟩,⟨(R u91 Z1378 91),(R Z5332 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6946,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3619,Z7609,Z3619,Z3619⟩⟩,⟨⟨Z646,Z4888,Z646,Z646⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5616 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7078 u44 44),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,⟨Z3868,Z7831,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4163 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z804,(R (R (R Z5079 u84 84) u90 90) u107 107),Z804,Z804⟩,⟨Z1961,(R Z6727 u44 44),Z1961,Z1961⟩,⟨(R Z3232 u64 64),(R Z7273 u40 40),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4434 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u24 (R u7 Z1132 7) 24),(R (R Z5225 u86 86) u106 106),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R Z2319 u46 46),Z6867,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3447,(R Z7451 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z519 u27 27),Z4749,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1439,(R (R Z5374 u90 90) u106 106),Z1439,Z1439⟩,⟨Z2498,Z6975,Z2498,Z2498⟩,⟨Z3670,(R Z7646 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z681,(R Z4926 u86 86),Z681,Z681⟩,⟨(R u1 Z1666 1),(R Z5712 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2876 u120 120),(R Z7131 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z3931⟩⟩,⟨⟨⟨Z155,(R (R Z4218 u86 86) u107 107),Z155,Z155⟩,⟨(R u65 Z843 65),(R (R Z5117 u84 84) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2007 71),(R Z6754 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3294 126),Z7305,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R Z4511 u100 100),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨(R u24 Z1183 24),(R (R (R Z5248 u86 86) u100 100) u106 106),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u126 Z2382 126),Z6892,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3501,Z7486,Z3501,Z3501⟩⟩,⟨⟨Z581,(R Z4770 u86 86),Z581,Z581⟩,⟨(R Z1497 u125 125),(R (R Z5522 u100 100) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2616,(R Z7017 u40 40),Z2616,Z2616⟩,⟨Z3735,(R (R Z7750 u28 28) u44 44),Z3735,Z3735⟩⟩,⟨⟨Z703,Z4968,Z703,Z703⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5789 u107 107),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u57 Z2948 57),Z7160,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4075 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z748 71),(R Z5021 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1821,(R Z6273 u40 40),Z1821,Z1821⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7193,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4294 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u91 Z958 91),(R (R Z5152 u84 84) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u57 Z2089 57),Z6791,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3355,(R Z7379 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z428 65),(R Z4603 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5280 u86 86) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2430,Z6925,Z2430,Z2430⟩,⟨Z3594,(R Z7589 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z615,(R Z4842 u100 100),Z615,Z615⟩,⟨(R u91 Z1585 91),Z5586,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2666,Z7051,Z2666,Z2666⟩,⟨Z3835,(R Z7809 u40 40),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4135 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z787,(R (R (R Z5063 u84 84) u86 86) u106 106),Z787,Z787⟩,⟨(R u117 Z1914 117),(R Z6689 u44 44),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z3120 u122 122),(R Z7249 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4387 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1062 117),(R (R Z5195 u86 86) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2287,(R Z6841 u28 28),Z2287,Z2287⟩,⟨Z3422,(R Z7419 u44 44),Z3422,Z3422⟩⟩,⟨⟨Z477,Z4706,Z477,Z477⟩,⟨(R u91 Z1385 91),(R Z5344 u90 90),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2482,(R Z6955 u44 44),Z2482,Z2482⟩,⟨Z3642,Z7616,Z3642,Z3642⟩⟩,⟨⟨Z651,(R Z4908 u84 84),Z651,Z651⟩,⟨Z1639,Z5630,Z1639,Z1639⟩,⟨Z2825,(R Z7090 u40 40),Z2825,Z2825⟩,⟨Z3876,(R (R Z7844 u40 40) u44 44),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4182 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z808,(R (R Z5086 u84 84) u90 90),Z808,Z808⟩,⟨(R Z1971 u118 118),Z6735,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3245,(R (R Z7283 u40 40) u44 44),Z3245,Z3245⟩⟩,⟨⟨(R u71 Z327 71),Z4451,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R Z5230 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2326,(R Z6875 u40 40),Z2326,Z2326⟩,⟨Z3454,(R Z7463 u40 40),Z3454,Z3454⟩⟩,⟨⟨(R Z541 u107 107),(R Z4754 u84 84),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1469 u30 30),(R (R Z5381 u90 90) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2502,Z6980,Z2502,Z2502⟩,⟨Z3677,(R Z7734 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z686,(R Z4930 u86 86),Z686,Z686⟩,⟨(R u65 Z1694 65),(R Z5718 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z7135 u28 28),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,Z3974⟩⟩,⟨⟨⟨Z163,(R Z4227 u86 86),Z163,Z163⟩,⟨(R u65 Z854 65),(R Z5122 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2016 71),(R Z6759 u40 40),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3315 u120 120),Z7326,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4523,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u24 Z1193 24),(R (R Z5253 u86 86) u100 100),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u126 Z2394 126),(R Z6896 u40 40),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3517,(R Z7497 u44 44),Z3517,Z3517⟩⟩,⟨⟨Z585,(R Z4776 u86 86),Z585,Z585⟩,⟨(R u126 Z1536 126),(R Z5527 u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2629,(R Z7023 u44 44),Z2629,Z2629⟩,⟨Z3741,(R (R Z7754 u28 28) u40 40),Z3741,Z3741⟩⟩,⟨⟨(R u7 Z710 7),Z4977,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1768,(R Z5816 u107 107),Z1768,Z1768⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z7165 u40 40),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,(R Z4011 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4043,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z720 7),(R (R Z4992 u100 100) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1782,(R Z5991 u28 28),Z1782,Z1782⟩,⟨(R u57 Z3019 57),Z7170,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4259 u90 90),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z887 u50 50),(R (R Z5130 u84 84) u100 100),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u71 Z2023 71),(R Z6769 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3321,Z7334,Z3321,Z3321⟩⟩,⟨⟨Z387,(R Z4570 u106 106),Z387,Z387⟩,⟨(R u56 (R u24 Z1201 24) 56),(R Z5260 u86 86),(R u56 (R u24 Z1201 24) 56),(R u56 (R u24 Z1201 24) 56)⟩,⟨Z2406,Z6902,Z2406,Z2406⟩,⟨Z3531,(R (R Z7526 u28 28) u40 40),Z3531,Z3531⟩⟩,⟨⟨Z590,(R (R Z4790 u90 90) u107 107),Z590,Z590⟩,⟨Z1557,(R (R Z5542 u106 106) u107 107),Z1557,Z1557⟩,⟨Z2646,(R Z7030 u40 40),Z2646,Z2646⟩,⟨Z3760,(R (R Z7763 u28 28) u44 44),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4088 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z770,Z5031,Z770,Z770⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6541 u28 28),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7199,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z268,(R Z4311 u90 90),Z268,Z268⟩,⟨(R u24 Z976 24),(R (R Z5160 u84 84) u107 107),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6804,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3376,(R Z7390 u40 40),Z3376,Z3376⟩⟩,⟨⟨Z443,Z4623,Z443,Z443⟩,⟨(R u91 Z1369 91),(R Z5296 u86 86),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2449 u107 107),Z6933,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3609,(R Z7594 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z628,(R Z4866 u106 106),Z628,Z628⟩,⟨(R u91 Z1592 91),(R Z5596 u100 100),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u56 Z2684 56),(R Z7064 u44 44),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3859,(R (R Z7823 u40 40) u44 44),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4147 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z796,(R (R Z5071 u84 84) u86 86),Z796,Z796⟩,⟨(R (R Z1945 u40 40) u46 46),Z6717,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u62 Z3181 62),(R Z7254 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4415,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u24 Z1079 24),(R (R Z5200 u86 86) u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z6846 u28 28),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3430,Z7432,Z3430,Z3430⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4734 u86 86),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u91 Z1390 91),(R (R Z5361 u90 90) u100 100),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2488,Z6965,Z2488,Z2488⟩,⟨Z3651,(R Z7626 u40 40),Z3651,Z3651⟩⟩,⟨⟨Z663,(R Z4916 u84 84),Z663,Z663⟩,⟨(R Z1654 u88 88),(R (R Z5667 u100 100) u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u117 Z2862 117),(R Z7103 u44 44),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4199 u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z817 1),(R (R Z5106 u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1977,(R Z6744 u44 44),Z1977,Z1977⟩,⟨(R Z3258 u125 125),Z7290,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4474 u100 100) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R (R Z5238 u86 86) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2339,Z6884,Z2339,Z2339⟩,⟨Z3470,(R Z7470 u44 44),Z3470,Z3470⟩⟩,⟨⟨Z557,(R (R Z4759 u84 84) u107 107),Z557,Z557⟩,⟨Z1476,(R Z5395 u90 90),Z1476,Z1476⟩,⟨(R u114 Z2602 114),(R Z6998 u28 28),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3712,(R (R Z7743 u28 28) u40 40),Z3712,Z3712⟩⟩,⟨⟨Z692,(R (R Z4940 u90 90) u100 100),Z692,Z692⟩,⟨Z1712,(R (R Z5753 u106 106) u107 107),Z1712,Z1712⟩,⟨(R u57 Z2940 57),Z7149,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z3983 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4056 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z733 71),(R Z5001 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1790,Z6051,Z1790,Z1790⟩,⟨(R u57 Z3030 57),Z7180,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z194,(R (R Z4267 u90 90) u100 100),Z194,Z194⟩,⟨Z924,(R (R Z5137 u84 84) u100 100),Z924,Z924⟩,⟨(R Z2078 u100 100),Z6780,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3326,(R Z7355 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z402 1),(R Z4586 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),(R (R Z5269 u86 86) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2412,Z6909,Z2412,Z2412⟩,⟨Z3564,(R Z7548 u44 44),Z3564,Z3564⟩⟩,⟨⟨Z594,(R Z4797 u90 90),Z594,Z594⟩,⟨Z1569,(R Z5549 u106 106),Z1569,Z1569⟩,⟨Z2657,Z7039,Z2657,Z2657⟩,⟨Z3784,(R Z7768 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4115,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z777,Z5041,Z777,Z777⟩,⟨(R Z1894 u53 53),(R (R Z6555 u28 28) u44 44),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z3107,(R Z7211 u44 44),Z3107,Z3107⟩⟩,⟨⟨Z291,(R Z4375 u100 100),Z291,Z291⟩,⟨(R u24 Z983 24),(R Z5173 u84 84),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2200,Z6812,Z2200,Z2200⟩,⟨Z3384,Z7402,Z3384,Z3384⟩⟩,⟨⟨Z454,Z4646,Z454,Z454⟩,⟨(R u91 Z1375 91),(R (R Z5328 u90 90) u100 100),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2453 u107 107),(R Z6941 u40 40),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3614,Z7602,Z3614,Z3614⟩⟩,⟨⟨Z635,(R Z4875 u107 107),Z635,Z635⟩,⟨Z1603,(R Z5609 u106 106),Z1603,Z1603⟩,⟨(R u117 Z2761 117),(R Z7072 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3863,(R Z7827 u44 44),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4155 u84 84) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z800,(R (R (R Z5076 u84 84) u90 90) u100 100),Z800,Z800⟩,⟨Z1954,Z6724,Z1954,Z1954⟩,⟨(R u126 Z3209 126),(R Z7267 u40 40),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4427,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u24 Z1092 24),(R (R Z5207 u86 86) u90 90),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2310,(R Z6864 u40 40),Z2310,Z2310⟩,⟨Z3443,(R (R Z7448 u28 28) u40 40),Z3443,Z3443⟩⟩,⟨⟨(R Z514 u27 27),(R Z4739 u100 100),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1426 91),(R Z5371 u90 90),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2493,Z6969,Z2493,Z2493⟩,⟨Z3663,Z7631,Z3663,Z3663⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4923 u86 86),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1658 u88 88),(R Z5686 u100 100),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u117 Z2866 117),(R Z7113 u40 40),(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4211 u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z825 1),(R Z5113 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1995 7),Z6749,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3263 u125 125),Z7300,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4495 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z5245 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2346 u125 125),Z6888,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3491,(R Z7481 u40 40),Z3491,Z3491⟩⟩,⟨⟨Z576,(R Z4766 u84 84),Z576,Z576⟩,⟨Z1490,(R Z5509 u100 100),Z1490,Z1490⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z7003,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,⟨Z3719,(R Z7747 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z700,(R Z4950 u90 90),Z700,Z700⟩,⟨(R Z1735 u50 50),(R Z5767 u106 106),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u57 Z2945 57),(R Z7154 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4068,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z742 71),(R Z5016 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6247,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7188,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4278 u90 90) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z942 u27 27),(R (R (R Z5148 u84 84) u106 106) u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6788 u40 40),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3351,Z7364,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z422 65),(R Z4594 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5276 u86 86) u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2423,Z6914,Z2423,Z2423⟩,⟨Z3589,(R Z7561 u44 44),Z3589,Z3589⟩⟩,⟨⟨Z598,(R Z4826 u100 100),Z598,Z598⟩,⟨(R u91 Z1580 91),(R Z5557 u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2662 u113 113),(R Z7048 u40 40),(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3830,(R Z7799 u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4124 u84 84) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z782,(R (R Z5060 u84 84) u86 86),Z782,Z782⟩,⟨(R u117 Z1903 117),(R Z6655 u40 40),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z3117,(R Z7222 u40 40),Z3117,Z3117⟩⟩,⟨⟨(R Z298 u86 86),(R Z4383 u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1044,(R Z5186 u84 84),Z1044,Z1044⟩,⟨Z2209,(R Z6819 u28 28),Z2209,Z2209⟩,⟨Z3390,Z7415,Z3390,Z3390⟩⟩,⟨⟨Z461,Z4670,Z461,Z461⟩,⟨(R u91 Z1379 91),(R Z5339 u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6947,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3620,(R Z7613 u40 40),Z3620,Z3620⟩⟩,⟨⟨Z647,(R (R Z4904 u84 84) u86 86),Z647,Z647⟩,⟨Z1633,(R Z5617 u107 107),Z1633,Z1633⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7079,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3873,(R (R Z7833 u40 40) u44 44),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4164 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z805,(R (R Z5080 u84 84) u90 90),Z805,Z805⟩,⟨Z1963,Z6728,Z1963,Z1963⟩,⟨(R Z3233 u64 64),(R Z7274 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4435 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R (R Z5226 u86 86) u107 107),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R Z2320 u46 46),(R Z6869 u40 40),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3449,Z7454,Z3449,Z3449⟩⟩,⟨⟨(R u91 Z522 91),Z4750,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5375 u90 90) u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2499,Z6976,Z2499,Z2499⟩,⟨Z3672,(R (R Z7647 u28 28) u40 40),Z3672,Z3672⟩⟩,⟨⟨Z682,(R (R Z4927 u86 86) u106 106),Z682,Z682⟩,⟨(R u1 Z1672 1),(R Z5715 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 (R u24 Z2882 24) 56),(R (R Z7132 u28 28) u40 40),(R u56 (R u24 Z2882 24) 56),(R u56 (R u24 Z2882 24) 56)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨Z160,(R (R Z4219 u86 86) u107 107),Z160,Z160⟩,⟨(R u65 Z845 65),(R (R Z5118 u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2010 71),Z6756,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3302 126),Z7314,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z4512 u100 100),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨(R u24 Z1184 24),(R (R (R Z5249 u86 86) u100 100) u107 107),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u126 Z2384 126),Z6893,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3503,(R Z7491 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z582,(R Z4771 u86 86),Z582,Z582⟩,⟨(R Z1498 u125 125),(R (R Z5523 u100 100) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2619,(R Z7018 u44 44),Z2619,Z2619⟩,⟨Z3737,(R Z7751 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z704,(R Z4969 u106 106),Z704,Z704⟩,⟨Z1765,(R Z5797 u107 107),Z1765,Z1765⟩,⟨(R u121 Z2956 121),Z7161,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4003 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4082 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z749 71),(R Z5022 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,(R Z6329 u40 40),Z1822,Z1822⟩,⟨Z3071,Z7194,Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4295 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u91 Z961 91),(R (R Z5155 u84 84) u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u57 Z2095 57),Z6793,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3357,(R Z7384 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z430 65),(R Z4614 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5283 u86 86) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2435,Z6926,Z2435,Z2435⟩,⟨Z3595,(R Z7590 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z620,(R Z4847 u100 100),Z620,Z620⟩,⟨(R u91 Z1586 91),(R (R Z5588 u100 100) u106 106),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u56 Z2671 56),(R Z7058 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3837,(R Z7810 u40 40),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4136 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z788,(R (R (R Z5064 u84 84) u86 86) u107 107),Z788,Z788⟩,⟨Z1919,Z6713,Z1919,Z1919⟩,⟨(R Z3121 u122 122),(R Z7250 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z4391,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u117 Z1064 117),(R (R (R Z5196 u86 86) u90 90) u100 100),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R Z6842 u28 28),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3424,Z7420,Z3424,Z3424⟩⟩,⟨⟨(R Z487 u90 90),Z4707,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u91 Z1386 91),(R Z5350 u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2484,Z6959,Z2484,Z2484⟩,⟨Z3644,(R Z7618 u40 40),Z3644,Z3644⟩⟩,⟨⟨Z652,(R (R Z4909 u84 84) u100 100),Z652,Z652⟩,⟨Z1642,Z5636,Z1642,Z1642⟩,⟨(R u56 Z2830 56),(R Z7091 u44 44),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3877,(R Z7846 u40 40),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4183 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z809,(R (R Z5087 u84 84) u90 90),Z809,Z809⟩,⟨(R Z1973 u118 118),(R Z6738 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3247,(R Z7284 u40 40),Z3247,Z3247⟩⟩,⟨⟨(R u71 Z328 71),Z4462,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z5233 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2328,(R Z6876 u40 40),Z2328,Z2328⟩,⟨Z3455,(R Z7464 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z546,(R Z4755 u84 84),Z546,Z546⟩,⟨(R Z1470 u30 30),(R (R Z5382 u90 90) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2503,(R Z6993 u28 28),Z2503,Z2503⟩,⟨Z3679,(R Z7735 u28 28),Z3679,Z3679⟩⟩,⟨⟨Z687,(R Z4932 u86 86),Z687,Z687⟩,⟨(R u65 Z1698 65),(R Z5723 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2936 57),(R Z7136 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3975⟩⟩,⟨⟨⟨Z164,(R Z4235 u86 86),Z164,Z164⟩,⟨(R Z859 u113 113),(R Z5125 u84 84),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u71 Z2018 71),(R Z6760 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3317,(R Z7327 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z365 71),Z4535,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u56 (R u24 Z1195 24) 56),(R (R Z5256 u86 86) u100 100),(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨(R Z2396 u106 106),(R Z6897 u44 44),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3519,Z7499,Z3519,Z3519⟩⟩,⟨⟨Z586,(R Z4785 u90 90),Z586,Z586⟩,⟨(R u126 Z1542 126),(R Z5530 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2632,Z7024,Z2632,Z2632⟩,⟨Z3756,(R Z7757 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z713 7),Z4978,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1770,Z5818,Z1770,Z1770⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7166 u40 40),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4014 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29487 ok29487)
