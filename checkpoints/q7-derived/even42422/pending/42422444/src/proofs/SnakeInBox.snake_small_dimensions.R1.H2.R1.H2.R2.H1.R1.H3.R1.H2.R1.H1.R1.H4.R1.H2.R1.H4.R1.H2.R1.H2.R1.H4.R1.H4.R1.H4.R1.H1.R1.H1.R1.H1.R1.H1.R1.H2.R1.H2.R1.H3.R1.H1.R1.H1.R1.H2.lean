import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s34436 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10469212171) (lf 90117) (lf 90117)) (node (lf 94569074278532) (lf 1035953265466703912) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 9150593976835685220424) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 138003608895582) (lf 7449927727) (lf 7449927727))) (node (node (lf 1400971) (lf 13690830859) (lf 1400971) (lf 1400971)) (node (lf 130303739076749) (lf 125355869110316) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416017) (lf 119853881704534) (lf 5436416017) (lf 5436416017)) (node (lf 2105589) (lf 7969876220142187741192) (lf 2105589) (lf 2105589))) (node (node (lf 14161240211) (lf 837755298235498524) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629418) (lf 7527109351664846848054) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1126021967331803290) (lf 134699569905676) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244321) (lf 792723704303091732) (lf 3244321) (lf 3244321))) (node (node (lf 1946329101) (lf 5637570600) (lf 1946329101) (lf 1946329101)) (node (lf 14161633475) (lf 1035930175722389562) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 137999715434528) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227993) (lf 972878685722574886) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1335435) (lf 918828887084204043) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 819749695819005996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982156300426) (lf 1117004865827668044) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1666396739890462770) (lf 1130522266477199422) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7527046280383705464964) (lf 15033171979) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879678096) (lf 12482723892) (lf 11879678096) (lf 11879678096)) (node (lf 6107619411) (lf 125358956118106) (lf 6107619411) (lf 6107619411)) (node (lf 3252619) (lf 7231790286609372577804) (lf 3252619) (lf 3252619))) (node (node (lf 10256777044239291965446) (lf 9150485866255372320796) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953559197) (lf 918834385179476022) (lf 12953559197) (lf 12953559197)) (node (lf 105784551419033653416149022) (lf 137998641659924) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260715) (lf 8560199059796312801302) (lf 3260715) (lf 3260715))) (node (node (lf 4228112411) (lf 102260219002920) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 109964048269376) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257831) (lf 134701986906148) (lf 15638257831) (lf 15638257831)) (node (lf 3359079) (lf 127555698294888) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630814725) (lf 100064886947894) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 105564659515436) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323589) (lf 9150611993433217990732) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224480056518695862450) (lf 1130534362313244752) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302667) (lf 1008892084880736284) (lf 1302667) (lf 1302667)) (node (lf 1387137825643986964) (lf 13422362676) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104422856315822162) (lf 15435907174) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3293449) (lf 7453178237092054122508) (lf 3293449) (lf 3293449))) (node (node (lf 101165137297544) (lf 10469670940) (lf 101165137297544) (lf 101165137297544)) (node (lf 105015911309471) (lf 8265123229802647207990) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510288929) (lf 1130488178931875862) (lf 6510288929) (lf 6510288929)) (node (lf 3391803) (lf 127555160834080) (lf 3391803) (lf 3391803))) (node (node (lf 10625756967207516225564) (lf 109956934729768) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15436726472) (lf 1026926274868330560) (lf 15436726472) (lf 15436726472)) (node (lf 7047258153) (lf 1130507971215212582) (lf 7047258153) (lf 7047258153)) (node (lf 3359091) (lf 1044946176573243466) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9740061023700435124228) (lf 102261695397895) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 164929764409356) (lf 1035922479140995116) (lf 164929764409356) (lf 164929764409356)) (node (lf 14027448523) (lf 119853881704532) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161192) (lf 8781388844198808289288) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14027202705) (lf 918820090991247388) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669463) (lf 704564) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711950553) (lf 1130507969201946632) (lf 16711950553) (lf 16711950553)) (node (lf 3227925) (lf 1044936278015803404) (lf 3227925) (lf 3227925))) (node (node (lf 120407060603027) (lf 10469851164) (lf 120407060603027) (lf 120407060603027)) (node (lf 869299194305118384) (lf 8265006138411358617658) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6913024067) (lf 1130534358420930582) (lf 6913024067) (lf 6913024067)) (node (lf 3342661) (lf 1044936279626416164) (lf 3342661) (lf 3342661))) (node (node (lf 12013887651) (lf 126450682986536) (lf 12013887651) (lf 12013887651)) (node (lf 13490495625) (lf 112163608428616) (lf 13490495625) (lf 13490495625)) (node (lf 136355080093896) (lf 1130525563669954602) (lf 136355080093896) (lf 136355080093896)) (lf 85771235426332)))) (node (node (node (node (lf 155655) (lf 9328820264) (lf 155655) (lf 155655)) (node (lf 125355869642884) (lf 15435874344) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979623499) (lf 125357748158536) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040902862) (lf 138004682637422) (lf 16040902862) (lf 16040902862))) (node (node (lf 80999653353768227677749252) (lf 7114227723) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 136350985551916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573321) (lf 123152416637014) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007229) (lf 8560262102494514708488) (lf 2007229) (lf 2007229))) (node (node (lf 46732801122323) (lf 102265050841116) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015911276699) (lf 8264979114614571089974) (lf 105015911276699) (lf 105015911276699)) (node (lf 745549) (lf 1130496974353940492) (lf 745549) (lf 745549)) (node (lf 3309861) (lf 7453250299084138692628) (lf 3309861) (lf 3309861))) (node (node (lf 103914386137229) (lf 126450682724392) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 8265123232001670463546) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003056068993060733092) (lf 16845766688) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178845) (lf 8560262118987189125158) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1597603) (lf 981879282806915083) (lf 1597603) (lf 1597603)) (node (lf 126456052375714) (lf 8412535047308448284716) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436448843) (lf 8265123241897275113548) (lf 5436448843) (lf 5436448843)) (node (lf 2007251) (lf 1103500669115629636) (lf 2007251) (lf 2007251))) (node (node (lf 253969) (lf 868359) (lf 253969) (lf 253969)) (node (lf 3691421747) (lf 1008911876090232884) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 136354072559706) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 8191020978444014092300) (lf 3318163) (lf 3318163))) (node (node (lf 100615985488019) (lf 8265060165114212745244) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356244527) (lf 112162400469046) (lf 35738356244527) (lf 35738356244527)) (node (lf 123160269373646) (lf 1130496974890811412) (lf 123160269373646) (lf 123160269373646)) (node (lf 3440941) (lf 765696601867157530) (lf 3440941) (lf 3440941))) (node (node (lf 6375858207) (lf 1035930175722176552) (lf 6375858207) (lf 6375858207)) (node (lf 1026932878649893058) (lf 8486421113790339317824) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040911015) (lf 1103489671851704356) (lf 16040911015) (lf 16040911015)) (node (lf 3359083) (lf 1044939578966605886) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221568645) (lf 1026920779927552054) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 109962706092076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027697860) (lf 1117004865827848268) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8121147495) (lf 1130531064717836382) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 1116978477548240924) (lf 1187857) (lf 1187857)) (node (lf 65425170161687) (lf 13690830900) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426882133) (lf 1130485978969063432) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 101164465258508) (lf 3244301) (lf 3244301))) (node (node (lf 118759605059720) (lf 1116978477548617756) (lf 118759605059720) (lf 118759605059720)) (node (lf 105565935550622) (lf 119858981978166) (lf 105565935550622) (lf 105565935550622)) (node (lf 141302345490641) (lf 1130496975025029142) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309887) (lf 1044953867785797664) (lf 3309887) (lf 3309887))) (node (node (lf 1335331) (lf 13422362664) (lf 1335331) (lf 1335331)) (node (lf 57729796874309) (lf 9150593972437638709312) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032777) (lf 1130522264866586662) (lf 8121032777) (lf 8121032777)) (node (lf 3408249) (lf 1071975470918910040) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740205152083120300038) (lf 918844280247222283) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 103915728511147) (lf 981879282807259180) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695947) (lf 1035951066443415636) (lf 1695947) (lf 1695947)) (node (lf 141303956185273) (lf 7453250292487068925960) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812111379) (lf 10469408796) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322647) (lf 14630469684) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376087579) (lf 1130517864806744072) (lf 6376087579) (lf 6376087579)) (node (lf 3211543) (lf 8560289126291302236172) (lf 3211543) (lf 3211543))) (node (node (lf 8043492070650799079562) (lf 864785690750451752) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027620231119024) (lf 7527172404258653405242) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789635) (lf 1130494776270176282) (lf 15369789635) (lf 15369789635)) (node (lf 3260747) (lf 8781695104366632828964) (lf 3260747) (lf 3260747))) (node (node (lf 55528894275619) (lf 123151745466408) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638143177) (lf 1026930672914825288) (lf 15638143177) (lf 15638143177)) (node (lf 1630363545429098570) (lf 16443179184) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 819740897712504839)))) (node (node (node (node (lf 548883) (lf 327687) (lf 548883) (lf 548883)) (node (lf 30239724216359) (lf 837764092583641132) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291179273090748661770) (lf 13422641224) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449944145) (lf 138003206307928) (lf 7449944145) (lf 7449944145))) (node (node (lf 112710479126669) (lf 119852807929867) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 1008906378532012084) (lf 4228243499) (lf 4228243499)) (node (lf 123709085524113) (lf 15301640278) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249018049) (lf 5682263784414951669772) (lf 17249018049) (lf 17249018049))) (node (node (lf 10182981059645083369476) (lf 8486367050803601473564) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227824150620029082) (lf 7379562420672666271798) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794653) (lf 1130507969470382092) (lf 794653) (lf 794653)) (node (lf 3260711) (lf 8560289130689348747284) (lf 3260711) (lf 3260711))) (node (node (lf 846763051944411276) (lf 918834384642424872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55531042021381) (lf 9150593969139103825978) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029942616103) (lf 138002265882656) (lf 61029942616103) (lf 61029942616103)) (node (lf 3318163) (lf 972874287944499242) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 11543863340) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 8264979109117012951084) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 9150566957436944203852) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 1130517869235929162) (lf 2023635) (lf 2023635))) (node (node (lf 385035) (lf 16644137080) (lf 385035) (lf 385035)) (node (lf 12550856883) (lf 12885426228) (lf 12550856883) (lf 12550856883)) (node (lf 5704933397) (lf 126458870415456) (lf 5704933397) (lf 5704933397)) (node (lf 3482023) (lf 675616912067182604) (lf 3482023) (lf 3482023))) (node (node (lf 14563860629) (lf 112160655638556) (lf 14563860629) (lf 14563860629)) (node (lf 34638576148527) (lf 1026920777310175286) (lf 34638576148527) (lf 34638576148527)) (node (lf 123160269275294) (lf 1130507970007253012) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391797) (lf 828753601236353050) (lf 3391797) (lf 3391797))) (node (node (lf 12819095703) (lf 1008911876090232872) (lf 12819095703) (lf 12819095703)) (node (lf 1026932878448541828) (lf 981890277923520576) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274597) (lf 1130525563267301412) (lf 7047274597) (lf 7047274597)) (node (lf 3211631) (lf 999917876343980120) (lf 3211631) (lf 3211631)))) (node (node (node (lf 11074183301) (lf 918836583665713163) (lf 11074183301) (lf 11074183301)) (node (lf 837764100167843978) (lf 8412634126500250615852) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062963875027648652) (lf 123151745466452) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7986798647) (lf 5460866824533992112136) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731785) (lf 7527046286976412385308) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091763) (lf 125351037141044) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287332425) (lf 137997836353544) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162383) (lf 828753600296828940) (lf 3162383) (lf 3162383))) (node (node (lf 85231410240267290920763402) (lf 119857237147676) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028256) (lf 9150593966940080570422) (lf 175926223028256) (lf 175926223028256)) (node (lf 140752589668568) (lf 1130507970141470742) (lf 140752589668568) (lf 140752589668568)) (node (lf 3440961) (lf 8781397866791225835556) (lf 3440961) (lf 3440961))) (node (node (lf 3422871587) (lf 1026932871938015272) (lf 3422871587) (lf 3422871587)) (node (lf 57729259970569) (lf 1035933474525855808) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 134701986955306) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506553) (lf 8560226106682844512324) (lf 3506553) (lf 3506553)))) (node (node (node (lf 109960827576452) (lf 13422362631) (lf 109960827576452) (lf 109960827576452)) (node (lf 130303739125925) (lf 981879283881033772) (lf 130303739125925) (lf 130303739125925)) (node (lf 1958095) (lf 125351439925332) (lf 1958095) (lf 1958095)) (node (lf 9445854497302812229816) (lf 909823890879496200) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10134659219) (lf 7527091322972686172188) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 15033172020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 1103509461182251016) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 6125012668180596998164) (lf 3326231) (lf 3326231))) (node (node (lf 1286173) (lf 1008900880973791272) (lf 1286173) (lf 1286173)) (node (lf 5570601027) (lf 8265060181606887161914) (lf 5570601027) (lf 5570601027)) (node (lf 1876069) (lf 1130507970409906202) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 882802295128490022) (lf 3244369) (lf 3244369))) (node (node (lf 29139809902597) (lf 1008926169741606952) (lf 29139809902597) (lf 29139809902597)) (node (lf 128107668906181) (lf 981894675970048072) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676909) (lf 134703329181764) (lf 15906676909) (lf 15906676909)) (lf 85767544340491)))) (node (node (node (node (lf 1204357) (lf 819749693805658123) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1008900880973856812) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 1008918473160163404) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 138004682702958) (lf 974947) (lf 974947))) (node (node (lf 112711552835717) (lf 119856096428122) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 864793387331960884) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 8412724223781565628506) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 6272559594774731063308) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 900805693153017884) (lf 1237015) (lf 1237015)) (node (lf 12953559227) (lf 900819986669961270) (lf 12953559227) (lf 12953559227)) (node (lf 12839366270349736509468) (lf 1130525561656688652) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3522857) (lf 8560027923010472411158) (lf 3522857) (lf 3522857))) (node (node (lf 2214846487) (lf 1035927976698888232) (lf 2214846487) (lf 2214846487)) (node (lf 97926681115943859833552900) (lf 136351925076026) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 134705744511008) (lf 16040927463) (lf 16040927463)) (node (lf 3424613) (lf 7969903260431649685546) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483134469) (lf 425991) (lf 2483134469) (lf 2483134469)) (node (lf 1333122667058085896) (lf 864785692227010604) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 130306155323595) (lf 1008918473831350348) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056371) (lf 1130531063375659082) (lf 2056371) (lf 2056371))) (node (node (lf 81605370723245044590002182) (lf 918820090991149084) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824083) (lf 981894675969933364) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 9150621013826612281444) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 792718206208000012) (lf 3178761) (lf 3178761))) (node (node (lf 12416360585) (lf 1026906483659014172) (lf 12416360585) (lf 12416360585)) (node (lf 11732412989545260630046) (lf 12214501430) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690018385) (lf 1130525562193559572) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359031) (lf 1044925280483049504) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293661) (lf 1116998268757737512) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503843529) (lf 105560230494272) (lf 15503843529) (lf 15503843529)) (node (lf 7047274537) (lf 134701986922534) (lf 7047274537) (lf 7047274537)) (node (lf 3441009) (lf 1044939579503476798) (lf 3441009) (lf 3441009)))) (node (node (node (lf 73735) (lf 102260353220619) (lf 73735) (lf 73735)) (node (lf 102266058326154) (lf 94563772039212) (lf 102266058326154) (lf 102266058326154)) (node (lf 7449747535) (lf 704596) (lf 7449747535) (lf 7449747535)) (node (lf 16577781943) (lf 792716006916276232) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456909) (lf 774704904928591900) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 688180) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691792317210438565960) (lf 134701986676744) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293455) (lf 909823891147931660) (lf 3293455) (lf 3293455))) (node (node (lf 87421711769747) (lf 123155772080156) (lf 87421711769747) (lf 87421711769747)) (node (lf 141300197744825) (lf 12214681654) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913040483) (lf 1130522263792844822) (lf 6913040483) (lf 6913040483)) (node (lf 3178821) (lf 972874287541846052) (lf 3178821) (lf 3178821))) (node (node (lf 15235063971) (lf 5772050472) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745161) (lf 918844280918343752) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835899593) (lf 1130511270018580522) (lf 136904835899593) (lf 136904835899593)) (node (lf 3416479) (lf 8560262142076933308496) (lf 3416479) (lf 3416479)))) (node (node (node (lf 352267) (lf 981896878281670732) (lf 352267) (lf 352267)) (node (lf 130304007577765) (lf 1008900881645305900) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 136347495776340) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056379) (lf 1071953477465128968) (lf 2056379) (lf 2056379))) (node (node (lf 10403111059) (lf 8264961085922410414108) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 15435874356) (lf 16711688377) (lf 16711688377)) (node (lf 122610245001371) (lf 1130484879725854732) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 765693303332274196) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 100059182432296) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 102260353433658) (lf 15235326147) (lf 15235326147)) (node (lf 13134550210374361710628) (lf 1130522264061280282) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391829) (lf 855785095410728998) (lf 3391829) (lf 3391829))) (node (node (lf 55528894341157) (lf 1026943867054456872) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311039013001) (lf 1117002666804428872) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960551) (lf 138002669371472) (lf 7449960551) (lf 7449960551)) (lf 1026906486276390940))))) (node (node (node (node (node (lf 155653) (lf 10470121500) (lf 155653) (lf 155653)) (node (lf 125355869642914) (lf 1117018059967332392) (lf 125355869642914) (lf 125355869642914)) (node (lf 50033081294923) (lf 123158724870216) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076833871) (lf 134705745100904) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1663115) (lf 119852807913483) (lf 1663115) (lf 1663115)) (node (lf 6936768500368374268044) (lf 126455380754476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553310987325458780586000) (lf 1117012562409111638) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105581) (lf 8560172030501967134728) (lf 2105581) (lf 2105581))) (node (node (lf 7748434236364146507923) (lf 837755298369716252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629402) (lf 837769591886659638) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1126020317460381850) (lf 137998104789004) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277089) (lf 8560027921910960783380) (lf 3277089) (lf 3277089))) (node (node (lf 86322065875085) (lf 5771788328) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 102261695610938) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 137999849668640) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293529) (lf 999900283486847014) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1597579) (lf 94563637493771) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 819749695953223724) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982089117834) (lf 13690896460) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023669) (lf 1130525565012131902) (lf 2023669) (lf 2023669))) (node (node (lf 7527046286980976582794) (lf 15301640203) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105564995944592) (lf 918839882200645684) (lf 105564995944592) (lf 105564995944592)) (node (lf 5839151171) (lf 126458467762266) (lf 5839151171) (lf 5839151171)) (node (lf 3260675) (lf 7453151215494289850380) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279781031942) (lf 109961632350236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12684992669) (lf 8043699250522946633782) (lf 12684992669) (lf 12684992669)) (node (lf 12913153249393756454942) (lf 1103472078591655956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309867) (lf 8560226081394077073430) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 981886979388424232) (lf 6375596059) (lf 6375596059)) (node (lf 125907840344261) (lf 918839882737614912) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911075) (lf 138000521789476) (lf 16040911075) (lf 16040911075)) (node (lf 3408231) (lf 130854233178222) (lf 3408231) (lf 3408231)))) (node (node (node (lf 9463472261) (lf 981884783653765174) (lf 9463472261) (lf 9463472261)) (node (lf 32438747488291) (lf 7527172396562072010796) (lf 32438747488291) (lf 32438747488291)) (node (lf 114912724033677) (lf 125358016593996) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040053) (lf 1130525566756962392) (lf 2040053) (lf 2040053))) (node (node (lf 1695883) (lf 1026906483658653724) (lf 1695883) (lf 1695883)) (node (lf 169328347742228) (lf 112155823800372) (lf 169328347742228) (lf 169328347742228)) (node (lf 1777753) (lf 136354877866086) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 8559982881516640485388) (lf 3326217) (lf 3326217))) (node (node (lf 118757323341960) (lf 981870486714236956) (lf 118757323341960) (lf 118757323341960)) (node (lf 864796144299327646) (lf 8486484158687564480566) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510223393) (lf 137998775877654) (lf 6510223393) (lf 6510223393)) (node (lf 3473723) (lf 127555697704992) (lf 3473723) (lf 3473723))) (node (node (lf 87046201075363972919820304) (lf 1026930672914726952) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15436726466) (lf 119859653066816) (lf 15436726466) (lf 15436726466)) (node (lf 66527500738633) (lf 1130511269750145062) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391859) (lf 1044949475108126800) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740205138888510980100) (lf 102263910383674) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351104630041640972) (lf 94565114216492) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1712335) (lf 1117012562409111636) (lf 1712335) (lf 1712335)) (node (lf 206716307161176) (lf 792724803009429512) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 936845489248239752) (lf 85767544537116) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015642841239) (lf 1008926169741606964) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885001) (lf 1103489669972656136) (lf 16711885001) (lf 16711885001)) (node (lf 3277077) (lf 8560172032700990390284) (lf 3277077) (lf 3277077))) (node (node (lf 120409073885339) (lf 136349911810076) (lf 120409073885339) (lf 120409073885339)) (node (lf 9445602264933595545776) (lf 8486367067296275890234) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181459523) (lf 134700509429786) (lf 7181459523) (lf 7181459523)) (node (lf 3162443) (lf 8560172045895129923620) (lf 3162443) (lf 3162443))) (node (node (lf 15235113123) (lf 7114227752) (lf 15235113123) (lf 15235113123)) (node (lf 14564335817) (lf 109956934828104) (lf 14564335817) (lf 14564335817)) (node (lf 136355080077512) (lf 1103509463463952426) (lf 136355080077512) (lf 136355080077512)) (lf 774704900767711243)))) (node (node (node (node (lf 155659) (lf 125351036780551) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 868392) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 9150620998433449492552) (lf 58829979639883) (lf 58829979639883)) (node (lf 1958094) (lf 138001461477438) (lf 1958094) (lf 1958094))) (node (node (lf 81000833945388945089052676) (lf 9329000532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 100061195714612) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 1117015860944044118) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941693) (lf 8781623031379431981064) (lf 1941693) (lf 1941693))) (node (node (lf 46732801187861) (lf 7527136358968959959068) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 8486340043499488362550) (lf 105015911211163) (lf 105015911211163)) (node (lf 745501) (lf 134701986709516) (lf 745501) (lf 745501)) (node (lf 3162407) (lf 1044931880506163220) (lf 3162407) (lf 3162407))) (node (node (lf 86321998758028) (lf 136347495333928) (lf 86321998758028) (lf 86321998758028)) (node (lf 55530505183301) (lf 981886980462428218) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 16845832224) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162463) (lf 8781695105466144456742) (lf 3162463) (lf 3162463)))) (node (node (node (lf 873787397950750852) (lf 1026915279751708679) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15436529831) (lf 100067101294636) (lf 15436529831) (lf 15436529831)) (node (lf 44535388921869) (lf 8412697194487219961932) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007219) (lf 1103509465208782916) (lf 2007219) (lf 2007219))) (node (node (lf 385041) (lf 868363) (lf 385041) (lf 385041)) (node (lf 3959857203) (lf 1026926274868150324) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 1026943867457142880) (lf 14698569875) (lf 14698569875)) (node (lf 3326211) (lf 8559955859918876213260) (lf 3326211) (lf 3326211))) (node (node (lf 100066162565266) (lf 8412634117704157593628) (lf 100066162565266) (lf 100066162565266)) (node (lf 35738356244511) (lf 100061330178102) (lf 35738356244511) (lf 35738356244511)) (node (lf 1008928926708908190) (lf 134701986775060) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457325) (lf 101165404782618) (lf 3457325) (lf 3457325))) (node (node (lf 10671579287) (lf 102261695397928) (lf 10671579287) (lf 10671579287)) (node (lf 918844288368394372) (lf 918839884214009920) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577781927) (lf 1130514568150859812) (lf 16577781927) (lf 16577781927)) (node (lf 3391851) (lf 972885283463430212) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000375941) (lf 100064887128118) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 918828887621337132) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 936861435992506508) (lf 13691076684) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147479) (lf 1130534363252768862) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140957193) (lf 10469310492) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 5772050484) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348809) (lf 1103466580228128776) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260685) (lf 855760899175350284) (lf 3260685) (lf 3260685))) (node (node (lf 118759605043336) (lf 10469687324) (lf 118759605043336) (lf 118759605043336)) (node (lf 105015844192414) (lf 8412724203990356328502) (lf 105015844192414) (lf 105015844192414)) (node (lf 141302345441489) (lf 134701986791446) (lf 141302345441489) (lf 141302345441489)) (node (lf 3350935) (lf 1044957166320730144) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 112155823800360) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 123158187999296) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032745) (lf 1130525563401519142) (lf 8121032745) (lf 8121032745)) (node (lf 3424633) (lf 1071984267011932264) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9731907717) (lf 109956800512007) (lf 9731907717) (lf 9731907717)) (node (lf 97318390292621) (lf 11543429164) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 123152416637012) (lf 14966972619) (lf 14966972619)) (node (lf 136904835801273) (lf 101166882029576) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5570207763) (lf 6863008536317934354460) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 1026943867054456884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107586635) (lf 1103500665089097736) (lf 6107586635) (lf 6107586635)) (node (lf 3227927) (lf 5682272796012252938260) (lf 3227927) (lf 3227927))) (node (node (lf 8043618172539944263818) (lf 918828887084204072) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1153027620096901296) (lf 900822185693216826) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15369789603) (lf 1130496975293464602) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 828755801064947750) (lf 3342667) (lf 3342667))) (node (node (lf 29140078370853) (lf 125351037157416) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564270217) (lf 109958277005384) (lf 14564270217) (lf 14564270217)) (node (lf 1630363545429098538) (lf 16845832368) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 819740903416971292)))) (node (node (node (node (lf 548899) (lf 1138728) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 864785690750517292) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291233317385855918090) (lf 136352864600136) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 202317522337872) (lf 138003608961118) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 112711552868493) (lf 704523) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 1026920777309929524) (lf 7449468971) (lf 7449468971)) (node (lf 8265082710607389065360) (lf 15435874390) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17248821441) (lf 666609712812425228) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537312403) (lf 105563585773596) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150619963546) (lf 864791189650931766) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 696397) (lf 1130514566540247052) (lf 696397) (lf 696397)) (node (lf 3309863) (lf 693636808134836246) (lf 3309863) (lf 3309863))) (node (node (lf 103364630315148) (lf 100061195714600) (lf 103364630315148) (lf 103364630315148)) (node (lf 97926090784102505085681668) (lf 123157785346106) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13208400242012188368994) (lf 138002668584992) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3514795) (lf 1044931881982558250) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 102263909990452) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 8412553061706957799468) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436448781) (lf 119860458373196) (lf 5436448781) (lf 5436448781)) (node (lf 2023603) (lf 1130522267282505802) (lf 2023603) (lf 2023603))) (node (node (lf 385055) (lf 774704900767809564) (lf 385055) (lf 385055)) (node (lf 12282388643) (lf 918844280247222324) (lf 12282388643) (lf 12282388643)) (node (lf 46734814781461) (lf 15033253984) (lf 46734814781461) (lf 46734814781461)) (node (lf 3514795) (lf 8559964867118130970636) (lf 3514795) (lf 3514795))) (node (node (lf 12416376969) (lf 85767679016988) (lf 12416376969) (lf 12416376969)) (node (lf 96111964126363120197550110) (lf 1035927976699134006) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610177917086) (lf 1103489670777962516) (lf 122610177917086) (lf 122610177917086)) (node (lf 3424565) (lf 7453250302382673575962) (lf 3424565) (lf 3424565))) (node (node (lf 14966579351) (lf 1026926274868150312) (lf 14966579351) (lf 14966579351)) (node (lf 1026932878649892996) (lf 1008911876090396736) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731273498665) (lf 1103509463061299236) (lf 57731273498665) (lf 57731273498665)) (node (lf 3285391) (lf 1044953872617767000) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 918836587893719098) (lf 13221666949) (lf 13221666949)) (node (lf 94569476931722) (lf 8486421102795223040044) (lf 94569476931722) (lf 94569476931722)) (node (lf 1695823) (lf 125351037157460) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 792710509358055432) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957257) (lf 774704903452196892) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957927) (lf 126450682986548) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 1130493675550572552) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 7453250294686092181516) (lf 3211535) (lf 3211535))) (node (node (lf 85232590831888008332066826) (lf 8412724189696705167388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 21475368992) (lf 123157516910646) (lf 21475368992) (lf 21475368992)) (node (lf 140752589668560) (lf 1130511268676403222) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473729) (lf 101166882258980) (lf 3473729) (lf 3473729))) (node (node (lf 11208532131) (lf 1035940071326973992) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 1116998268758081600) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835916005) (lf 138000521838634) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539321) (lf 8560262135479863541828) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1138699) (lf 13422362635) (lf 1138699) (lf 1138699)) (node (lf 130303739125901) (lf 9150566939844758159404) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 1117018059967332436) (lf 16040845519) (lf 16040845519)) (node (lf 9187586568371679461560) (lf 936845488643768328) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10403094675) (lf 819740899725983772) (lf 10403094675) (lf 10403094675)) (node (lf 12953526455) (lf 1035953265466703924) (lf 12953526455) (lf 12953526455)) (node (lf 12765570287405265141786) (lf 1130531058946473992) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162395) (lf 6272586620770541846548) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236565) (lf 1026915279751708712) (lf 18143888236565) (lf 18143888236565)) (node (lf 1614019) (lf 8412634134196832010298) (lf 1614019) (lf 1614019)) (node (lf 57731139018789) (lf 1130511268944838682) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260753) (lf 936845490657034278) (lf 3260753) (lf 3260753))) (node (node (lf 55528894308389) (lf 1026940568519524392) (lf 55528894308389) (lf 55528894308389)) (node (lf 119310502109321) (lf 1008916274136924232) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906480301) (lf 138001864065092) (lf 15906480301) (lf 15906480301)) (lf 85771235786780)))) (node (node (node (node (lf 1335429) (lf 819749699509993516) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1026915279751774252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 1026932871938080844) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 1130511271360757822) (lf 974899) (lf 974899))) (node (node (lf 112711552966797) (lf 14630469643) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751766673) (lf 102260219002932) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 1008926170412744794) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 792714907673067532) (lf 3195139) (lf 3195139))) (node (node (lf 47832447049751) (lf 8043681221830785957916) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107373) (lf 8265042165009354391606) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 1130534357749841932) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 828753600967917590) (lf 3162411) (lf 3162411))) (node (node (lf 4228128799) (lf 1116992771199516712) (lf 4228128799) (lf 4228128799)) (node (lf 97926681115943860034904068) (lf 7527172407557188288576) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407277777063) (lf 138004682096672) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457381) (lf 107764488994884) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630618117) (lf 425995) (lf 4630618117) (lf 4630618117)) (node (lf 1333122667058069512) (lf 8265006130714777223212) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 114912724082829) (lf 9150593979034708475980) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 1130534361910591562) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 85767544438812) (lf 1187979) (lf 1187979)) (node (lf 29140480991253) (lf 1008916274136809524) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704818709) (lf 126459138850916) (lf 5704818709) (lf 5704818709)) (node (lf 3211529) (lf 828747003226963980) (lf 3211529) (lf 3211529))) (node (node (lf 14563844233) (lf 1035913683047972892) (lf 14563844233) (lf 14563844233)) (node (lf 106115691405495) (lf 981884780365398070) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690018337) (lf 1103509461987557396) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408183) (lf 101166210138144) (lf 3408183) (lf 3408183))) (node (node (lf 53330676293649) (lf 12885426216) (lf 53330676293649) (lf 53330676293649)) (node (lf 13826064578) (lf 1116998268757901376) (lf 13826064578) (lf 13826064578)) (node (lf 66527500754985) (lf 138000521805862) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457393) (lf 936856486981271620) (lf 3457393) (lf 3457393)))) (node (node (node (lf 188423) (lf 981886982677020730) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 981879282807242796) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 1008926169741606996) (lf 6375989323) (lf 6375989323)) (node (lf 136356019617974) (lf 792718205939564552) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 14026940557) (lf 94568469331996) (lf 14026940557) (lf 14026940557)) (node (lf 135802505339063) (lf 119852807929908) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691900407449987481672) (lf 138000521560072) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3326223) (lf 972874285931233292) (lf 3326223) (lf 3326223))) (node (node (lf 102815008792731) (lf 9150611967044938924060) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197744817) (lf 7379562422871689527354) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181475939) (lf 1130525562327777302) (lf 7181475939) (lf 7181475939)) (node (lf 3195205) (lf 1044931881579905060) (lf 3195205) (lf 3195205))) (node (node (lf 11476983971) (lf 119852807913512) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 8043699260418551283784) (lf 14027399365) (lf 14027399365)) (node (lf 136355080093924) (lf 1130514568553513002) (lf 136355080093924) (lf 136355080093924)) (node (lf 3383707) (lf 8560289163674697580624) (lf 3383707) (lf 3383707)))) (node (node (node (lf 614411) (lf 1026932871938015243) (lf 614411) (lf 614411)) (node (lf 103915728511117) (lf 123156845821996) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448841) (lf 868436) (lf 5436448841) (lf 5436448841)) (node (lf 2105595) (lf 972878683709308936) (lf 2105595) (lf 2105595))) (node (node (lf 12013723795) (lf 819740901202378780) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 868404) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 1130485979237498892) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326235) (lf 101165002129428) (lf 3326235) (lf 3326235))) (node (node (lf 1946378261) (lf 105557411659816) (lf 1946378261) (lf 1946378261)) (node (lf 1663171) (lf 981886979388637242) (lf 1663171) (lf 1663171)) (node (lf 1603336999258325028) (lf 1130525562596212762) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490133) (lf 882806693175001126) (lf 3490133) (lf 3490133))) (node (node (lf 88255274378863047984037892) (lf 1035951066443415592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035209) (lf 13422477384) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960527) (lf 134704671359064) (lf 7449960527) (lf 7449960527)) (lf 85771235967004))))) (node (node (node (node (node (lf 286725) (lf 94567328481320) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 15301640232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50032947060803) (lf 8486529204579442917448) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503516619794991923246) (lf 138004279984232) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1155085) (lf 119856096297044) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 1116987273641803820) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858317001) (lf 14630469718) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105533) (lf 7969930263337716285448) (lf 2105533) (lf 2105533))) (node (node (lf 1220629) (lf 8043618171436002656284) (lf 1220629) (lf 1220629)) (node (lf 1414162721943142426) (lf 837769592020877366) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 794715) (lf 1130493675819008012) (lf 794715) (lf 794715)) (node (lf 3326241) (lf 792724803814735892) (lf 3326241) (lf 3326241))) (node (node (lf 103914386186389) (lf 123151745187880) (lf 103914386186389) (lf 103914386186389)) (node (lf 1613893) (lf 1116994970223018042) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 138000118136864) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342681) (lf 1044936279760633894) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1335443) (lf 94567328809004) (lf 1335443) (lf 1335443)) (node (lf 12215181474) (lf 8043600165833586163756) (lf 12215181474) (lf 12215181474)) (node (lf 1679437) (lf 1008918473160179788) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 1130531062570352702) (lf 2056437) (lf 2056437))) (node (node (lf 7527046286980775231620) (lf 15435874315) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12886352016) (lf 105558753935412) (lf 12886352016) (lf 12886352016)) (node (lf 5839151123) (lf 1117012562409242714) (lf 5839151123) (lf 5839151123)) (node (lf 3285391) (lf 7674512144379207122956) (lf 3285391) (lf 3285391))) (node (node (lf 10671546515) (lf 918820091528314908) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 8265060179407863906358) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 1130494775867523092) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375405) (lf 8560289131788860375062) (lf 3375405) (lf 3375405))) (node (node (lf 4228112407) (lf 1008908577555300392) (lf 4228112407) (lf 4228112407)) (node (lf 125907571875973) (lf 8265060184905422045248) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007335) (lf 138001058660388) (lf 15504007335) (lf 15504007335)) (node (lf 3457383) (lf 882809992380973118) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000343173) (lf 1008906378532012039) (lf 10000343173) (lf 10000343173)) (node (lf 58827831894059) (lf 900814489111822380) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323533) (lf 9150621000632472748108) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007269) (lf 1103509466550960216) (lf 2007269) (lf 2007269))) (node (node (lf 1695903) (lf 1035913683047612444) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 1008918473160097844) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 16643981418) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178765) (lf 8781343810401557757964) (lf 3178765) (lf 3178765))) (node (node (lf 118759605059732) (lf 1008892084881113116) (lf 118759605059732) (lf 118759605059732)) (node (lf 105565935583414) (lf 981884781439172662) (lf 105565935583414) (lf 105565935583414)) (node (lf 53332287299617) (lf 1130493676490096662) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244351) (lf 1044942872669356064) (lf 3244351) (lf 3244351))) (node (node (lf 10625756967207516225552) (lf 1035937872303685672) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1646665) (lf 8412724209487914467392) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 1130514568285077542) (lf 66527500738601) (lf 66527500738601)) (node (lf 3252619) (lf 999917876880851032) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605864921497911300) (lf 12482723851) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 164929764360204) (lf 1116987273641623596) (lf 164929764360204) (lf 164929764360204)) (node (lf 14966989007) (lf 14630469716) (lf 14966989007) (lf 14966989007)) (node (lf 206716307046488) (lf 828753600028393480) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1204243) (lf 1008892084880834588) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 119853881704500) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354476007624) (lf 1130511267736879112) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326229) (lf 7969903243938975268876) (lf 3326229) (lf 3326229))) (node (node (lf 120409073901723) (lf 819749693805658152) (lf 120409073901723) (lf 120409073901723)) (node (lf 1153027620231151800) (lf 864793390150582330) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7181459491) (lf 137999044313114) (lf 7181459491) (lf 7181459491)) (node (lf 3195211) (lf 8560199067492894195748) (lf 3195211) (lf 3195211))) (node (node (lf 8338730055520019054755) (lf 136347495596072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 981894675970031688) (lf 15638077641) (lf 15638077641)) (node (lf 61030076801067) (lf 1130531061228175402) (lf 61030076801067) (lf 61030076801067)) (lf 774704907143184412)))) (node (node (node (node (lf 286731) (lf 126453166161960) (lf 286731) (lf 286731)) (node (lf 30239321546787) (lf 16643981352) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829979607107) (lf 126457259802696) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040902862) (lf 138002266783818) (lf 16040902862) (lf 16040902862))) (node (node (lf 81000834017446539126980612) (lf 136348770959444) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 100061329932340) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724066449) (lf 15033172054) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153058959936815292) (lf 8781695088973470040072) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10182836931262867980292) (lf 864776895999770652) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 102816351084699) (lf 837769593363054646) (lf 102816351084699) (lf 102816351084699)) (node (lf 794709) (lf 138000521592844) (lf 794709) (lf 794709)) (node (lf 3211559) (lf 7674755343157132083220) (lf 3211559) (lf 3211559))) (node (node (lf 103364630364308) (lf 426024) (lf 103364630364308) (lf 103364630364308)) (node (lf 55531042054213) (lf 119859250413626) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041038983332) (lf 138001460477984) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211615) (lf 101166882308138) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1089541) (lf 1026915279751708683) (lf 1089541) (lf 1089541)) (node (lf 126456052375714) (lf 7084387488397454164012) (lf 126456052375714) (lf 126456052375714)) (node (lf 42336231399437) (lf 8486484170782192386124) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056439) (lf 1130531062973005892) (lf 2056439) (lf 2056439))) (node (node (lf 647185) (lf 1138794) (lf 647185) (lf 647185)) (node (lf 3557187603) (lf 1035933474257109044) (lf 3557187603) (lf 3557187603)) (node (lf 119860928987282) (lf 9150612004428334268512) (lf 119860928987282) (lf 119860928987282)) (node (lf 3416479) (lf 8781316788803793485836) (lf 3416479) (lf 3416479))) (node (node (lf 10134659209) (lf 8486421093999130017820) (lf 10134659209) (lf 10134659209)) (node (lf 35738356211759) (lf 981884780365381686) (lf 35738356211759) (lf 35738356211759)) (node (lf 123160269373598) (lf 138000521658388) (lf 123160269373598) (lf 123160269373598)) (node (lf 3522861) (lf 855768595756744730) (lf 3522861) (lf 3522861))) (node (node (lf 12819095707) (lf 12482723880) (lf 12819095707) (lf 12819095707)) (node (lf 8412634141899923931268) (lf 112163071557696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394278) (lf 1130517866685792292) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3441003) (lf 1044942877501489220) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074117765) (lf 12214255623) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 8043699245025388494892) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062963875027697804) (lf 136353133035596) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121147447) (lf 1103512766159634536) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731789) (lf 774704901304713244) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 119852807913524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769431) (lf 1130488177992351752) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293453) (lf 909804095509102604) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 8265123215508996046876) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 8486511180285328752694) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909264) (lf 138000521674774) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375425) (lf 792724804888477732) (lf 3375425) (lf 3375425))) (node (node (lf 2885984291) (lf 112155958018088) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745221) (lf 8486529200181396406336) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047028777) (lf 1130531060959739942) (lf 7047028777) (lf 7047028777)) (node (lf 3449251) (lf 8560262132181328658494) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13490004101) (lf 109956800512011) (lf 13490004101) (lf 13490004101)) (node (lf 130304007577771) (lf 8265123224305089069100) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 1117015860944044116) (lf 16040714443) (lf 16040714443)) (node (lf 9445854497302812360920) (lf 855780695350951944) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1812127763) (lf 7084369465202851627036) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 1035951066443415604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107586587) (lf 1130522262853320712) (lf 6107586587) (lf 6107586587)) (node (lf 3277079) (lf 675621310113693716) (lf 3277079) (lf 3277079))) (node (node (lf 8043618171440365453450) (lf 94563637493800) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 109963645616186) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 138000521707546) (lf 15504007363) (lf 15504007363)) (node (lf 3178833) (lf 101166882275366) (lf 3178833) (lf 3178833))) (node (node (lf 24741763391493) (lf 136347495612456) (lf 24741763391493) (lf 24741763391493)) (node (lf 15638012041) (lf 1117002666804412488) (lf 15638012041) (lf 15638012041)) (node (lf 1630361895557480490) (lf 134702926528574) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 837755301926486044)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94561490010123) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 94563637559340) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 112155958083660) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 24696963176) (lf 134705745166440) (lf 24696963176) (lf 24696963176))) (node (node (lf 95118293049477) (lf 1008926172627337306) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 100062672109620) (lf 4228243495) (lf 4228243495)) (node (lf 941365585509941392) (lf 136347495776342) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303889002688) (lf 6051198665889813790732) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10537312389) (lf 7527172387765978988572) (lf 10537312389) (lf 10537312389)) (node (lf 9224218816401005428890) (lf 8265006136212335362102) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 696349) (lf 1130517865075179532) (lf 696349) (lf 696349)) (node (lf 3408169) (lf 8559982887014198624278) (lf 3408169) (lf 3408169))) (node (node (lf 1302559) (lf 1008906378532012072) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 125356808634426) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 138003205521440) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375461) (lf 1044936280029069354) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630585349) (lf 125351036878855) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 102266124582956) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167947789) (lf 8412724216084984234060) (lf 5167947789) (lf 5167947789)) (node (lf 2056419) (lf 1130525565817438282) (lf 2056419) (lf 2056419))) (node (node (lf 647199) (lf 85765396955164) (lf 647199) (lf 647199)) (node (lf 12282388627) (lf 109956800512052) (lf 12282388627) (lf 12282388627)) (node (lf 5973385285) (lf 136354475212896) (lf 5973385285) (lf 5973385285)) (node (lf 3547567) (lf 6125012663782550487052) (lf 3547567) (lf 3547567))) (node (node (lf 14563860617) (lf 981870486714220572) (lf 14563860617) (lf 14563860617)) (node (lf 11732417495893935505438) (lf 100062672355382) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843297) (lf 1103492969312894996) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 1044936278955327514) (lf 3473717) (lf 3473717))) (node (node (lf 14966841503) (lf 1035933474257109032) (lf 14966841503) (lf 14966841503)) (node (lf 13893181635) (lf 1026926274868314176) (lf 13893181635) (lf 13893181635)) (node (lf 8121032807) (lf 1130534359360454692) (lf 8121032807) (lf 8121032807)) (node (lf 3375473) (lf 1044957171152650334) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221798021) (lf 102260219002891) (lf 13221798021) (lf 13221798021)) (node (lf 102266125508746) (lf 9150503889449974857772) (lf 102266125508746) (lf 102266125508746)) (node (lf 5436465227) (lf 7114244180) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 7453115184498247565320) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436088337) (lf 8043555121041219354652) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957911) (lf 7114227764) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 1130494775062216712) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244303) (lf 101166882062348) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897477251082) (lf 8486511165991677591580) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691421873) (lf 125356540198966) (lf 106115691421873) (lf 106115691421873)) (node (lf 140752589619408) (lf 1130514567211335702) (lf 140752589619408) (lf 140752589619408)) (node (lf 3522881) (lf 855780697230000164) (lf 3522881) (lf 3522881))) (node (node (lf 11476967587) (lf 1117004865827602472) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 12885770304) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108608659657) (lf 138001058709546) (lf 128108608659657) (lf 128108608659657)) (node (lf 3187075) (lf 8560289157077627813956) (lf 3187075) (lf 3187075)))) (node (node (node (lf 106507) (lf 112155823800331) (lf 106507) (lf 106507)) (node (lf 103915728511141) (lf 119858310889516) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 15301640276) (lf 1712209) (lf 1712209)) (node (lf 9445854496202495295672) (lf 972874285662797832) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12013707411) (lf 819740899860201500) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 1117018059967332404) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066955) (lf 1130534357481406472) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 828747003763834900) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236557) (lf 1116987273641295912) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 918836585679126586) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339076) (lf 1130514567479771162) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3342673) (lf 1044931881714122790) (lf 3342673) (lf 3342673))) (node (node (lf 55528088969221) (lf 119853881704488) (lf 55528088969221) (lf 55528088969221)) (node (lf 128106595131529) (lf 1026930672914841672) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307430383788) (lf 138002266718282) (lf 130307430383788) (lf 130307430383788)) (lf 981870490002604060)))) (node (node (node (node (lf 1597573) (lf 837764092583575563) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 1116987273641361452) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8043708269824413548682) (lf 1035940071327039564) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811059) (lf 1130514569895690302) (lf 811059) (lf 811059))) (node (node (lf 6346382602072256233604) (lf 14630871130) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564995944592) (lf 1008908577555300404) (lf 105564995944592) (lf 105564995944592)) (node (lf 6107603027) (lf 9150593986731289870426) (lf 6107603027) (lf 6107603027)) (node (lf 3219847) (lf 828743704692031500) (lf 3219847) (lf 3219847))) (node (node (lf 10256632915856606773254) (lf 8265042150715703230492) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12685107357) (lf 9150485880549023481910) (lf 12685107357) (lf 12685107357)) (node (lf 53332690034775) (lf 1130485979774369812) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 1044931880640380950) (lf 3195179) (lf 3195179))) (node (node (lf 6375612447) (lf 12214255656) (lf 6375612447) (lf 6375612447)) (node (lf 112713432342723) (lf 900825484228100160) (lf 112713432342723) (lf 112713432342723)) (node (lf 16577798375) (lf 1130494776941264932) (lf 16577798375) (lf 16577798375)) (node (lf 3506533) (lf 111063023878218) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483200005) (lf 837769595577647158) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 8412580083304722071596) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 123158993305676) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 1130525566220091472) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 85767678656540) (lf 1302673) (lf 1302673)) (node (lf 169328347856932) (lf 1026930672914726964) (lf 169328347856932) (lf 169328347856932)) (node (lf 12544182333624451366932) (lf 15301689444) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227913) (lf 7010456379322219577356) (lf 3227913) (lf 3227913))) (node (node (lf 14564139157) (lf 85769021194268) (lf 14564139157) (lf 14564139157)) (node (lf 106115691405471) (lf 1026920777310191670) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332689952801) (lf 1130531059751780372) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 936839987327189024) (lf 3522871) (lf 3522871))) (node (node (lf 10625612834976808796176) (lf 918844280247222312) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 126457663258818) (lf 12885590080) (lf 126457663258818) (lf 126457663258818)) (node (lf 8121032805) (lf 134702523793446) (lf 8121032805) (lf 8121032805)) (node (lf 3482023) (lf 972885284000301124) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 1026922976333217803) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 1008900880974118956) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 1026940568519524436) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 792723703497785352) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 819740897712701468) (lf 11879456905) (lf 11879456905)) (node (lf 101717107859607) (lf 123151745466420) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930377) (lf 138001058430984) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178773) (lf 1044931879969292300) (lf 3178773) (lf 3178773))) (node (node (lf 120407194837147) (lf 125354795368476) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115557171377) (lf 7527136375461634375738) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778806307) (lf 1103509462121775126) (lf 6778806307) (lf 6778806307)) (node (lf 3227973) (lf 1071953479344177188) (lf 3227973) (lf 3227973))) (node (node (lf 12013854883) (lf 123151745450024) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 8265060189303468556360) (lf 14564270277) (lf 14564270277)) (node (lf 128108541542600) (lf 1130517867088445482) (lf 128108541542600) (lf 128108541542600)) (node (lf 85771235328007) (lf 8560289168072744091736) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 1155211) (lf 112157300195339) (lf 1155211) (lf 1155211)) (node (lf 130304007577741) (lf 8486529189186280128556) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223437) (lf 16643981396) (lf 6510223437) (lf 6510223437)) (node (lf 2056429) (lf 1044936277747367944) (lf 2056429) (lf 2056429))) (node (node (lf 14161207443) (lf 100066027552796) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 16643981364) (lf 1531963) (lf 1531963)) (node (lf 1126021967331868874) (lf 1103466580496564236) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178785) (lf 855765297221861396) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 109955995041832) (lf 18143888187405) (lf 18143888187405)) (node (lf 1728707) (lf 1008908577555513402) (lf 1728707) (lf 1728707)) (node (lf 1603338648727093284) (lf 1130531060154433562) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3359063) (lf 909828290939273254) (lf 3359063) (lf 3359063))) (node (node (lf 125905692565667) (lf 1117015860944044072) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107668906121) (lf 981894677043822664) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960495) (lf 138003206242392) (lf 7449960495) (lf 7449960495)) (lf 1116978478823964700))))) (node (node (node (node (node (lf 548869) (lf 102263909990440) (lf 548869) (lf 548869)) (node (lf 125355399856260) (lf 1117019159478976552) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829040083011) (lf 9150611991234194735176) (lf 58829040083011) (lf 58829040083011)) (node (lf 1958118) (lf 134706147754094) (lf 1958118) (lf 1958118))) (node (node (lf 42334217805837) (lf 125351037141003) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 11543593004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573325) (lf 1026943867054456918) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007277) (lf 8560226073697495678984) (lf 2007277) (lf 2007277))) (node (node (lf 29139004465171) (lf 837755299711893532) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015911276715) (lf 8043618185729653817398) (lf 105015911276715) (lf 105015911276715)) (node (lf 745557) (lf 1130494775330652172) (lf 745557) (lf 745557)) (node (lf 3195173) (lf 828753600833699860) (lf 3195173) (lf 3195173))) (node (node (lf 103914386186381) (lf 125351036878888) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042021443) (lf 12482936890) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041039229092) (lf 16443113504) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359067) (lf 1071957877524906022) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597587) (lf 94567328825388) (lf 1597587) (lf 1597587)) (node (lf 15436406946) (lf 8264961094718503436332) (lf 15436406946) (lf 15436406946)) (node (lf 44535388921925) (lf 13690912844) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 1130534361105285182) (lf 2007267) (lf 2007267))) (node (node (lf 139275) (lf 136348770959466) (lf 139275) (lf 139275)) (node (lf 1466419) (lf 105558888153140) (lf 1466419) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 14630600794) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3293443) (lf 7969660049559096819724) (lf 3293443) (lf 3293443))) (node (node (lf 12282159251) (lf 8043699236229295472668) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244535) (lf 8486421108292781178934) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195679) (lf 1103475377126588436) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391789) (lf 747682203089240090) (lf 3391789) (lf 3391789))) (node (node (lf 6375596055) (lf 1026922976333217832) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 8412634137495366893632) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577847527) (lf 1130507971080994852) (lf 16577847527) (lf 16577847527)) (node (lf 3309929) (lf 972881984928546878) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074084997) (lf 1008906378532012043) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 8043681230626878980140) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 126457528238156) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023543) (lf 1103509466953613406) (lf 2023543) (lf 2023543))) (node (node (lf 113260302041226) (lf 85769020833820) (lf 113260302041226) (lf 113260302041226)) (node (lf 34638307581975) (lf 1117004865827602484) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 1130480481410842632) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 765688905285763084) (lf 3195149) (lf 3195149))) (node (node (lf 972878684649324680) (lf 1026906483659030556) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105565935583390) (lf 9150566945342316298294) (lf 105565935583390) (lf 105565935583390)) (node (lf 123710025179345) (lf 1130494776001740822) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277119) (lf 1044949469739221024) (lf 3277119) (lf 3277119))) (node (node (lf 10625756967207516209168) (lf 1117002666804314152) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 48933703852101) (lf 8486511185782886891584) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731139051561) (lf 1130517866820010022) (lf 57731139051561) (lf 57731139051561)) (node (lf 3375481) (lf 1044953873154637912) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9740205152082650513412) (lf 12885426187) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318390292645) (lf 11543412780) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 1026943867054456916) (lf 16040730831) (lf 16040730831)) (node (lf 141303956300009) (lf 8781397851398063046664) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1543675923) (lf 1026906483658752028) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 1117012562409111604) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 1130514566271811592) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 8560262104693537964044) (lf 3162391) (lf 3162391))) (node (node (lf 6862900449933387776138) (lf 837764092583575592) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1153027620231151792) (lf 105565599039546) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15504023779) (lf 1130493676758532122) (lf 15504023779) (lf 15504023779)) (node (lf 3244363) (lf 8560226089090658467876) (lf 3244363) (lf 3244363))) (node (node (lf 1351717) (lf 688168) (lf 1351717) (lf 1351717)) (node (lf 14027399305) (lf 1008916274136907848) (lf 14027399305) (lf 14027399305)) (node (lf 61030076604459) (lf 1130534359763107882) (lf 61030076604459) (lf 61030076604459)) (lf 85771235524636)))) (node (node (node (node (lf 286739) (lf 9329000488) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 819749693805723692) (lf 56627600613411) (lf 56627600613411)) (node (lf 99739700883462732043010058) (lf 1117002666804592712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040902862) (lf 138002669437008) (lf 16040902862) (lf 16040902862))) (node (node (lf 95118293082253) (lf 688139) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 981884780365135924) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 1117018059967332438) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249018081) (lf 5534689831825006821388) (lf 17249018081) (lf 17249018081))) (node (node (lf 10182981046450943836164) (lf 8043645193033766928412) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150620029098) (lf 102266795671606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794701) (lf 138001058463756) (lf 794701) (lf 794701)) (node (lf 3227943) (lf 8560262109091584475156) (lf 3227943) (lf 3227943))) (node (node (lf 103364630364300) (lf 900819985864507432) (lf 103364630364300) (lf 103364630364300)) (node (lf 55531042086981) (lf 8412724206189379584058) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 138001863180320) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 855780697632653354) (lf 3277151) (lf 3277151)))) (node (node (node (lf 872488965) (lf 11543085067) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 837764094328520748) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448837) (lf 981896876067078220) (lf 5436448837) (lf 5436448837)) (node (lf 2023651) (lf 1130534361507938372) (lf 2023651) (lf 2023651))) (node (node (lf 253963) (lf 16643981323) (lf 253963) (lf 253963)) (node (lf 3959873587) (lf 1116998268757737524) (lf 3959873587) (lf 3959873587)) (node (lf 5704933445) (lf 125359358771296) (lf 5704933445) (lf 5704933445)) (node (lf 3449251) (lf 5682272791614206427148) (lf 3449251) (lf 3449251))) (node (node (lf 12416376981) (lf 918820093004709916) (lf 12416376981) (lf 12416376981)) (node (lf 35738356211743) (lf 1008906378532257846) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008928926708908190) (lf 138001058529300) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375413) (lf 7231862351899992031258) (lf 3375413) (lf 3375413))) (node (node (lf 14966579355) (lf 105558753935400) (lf 14966579355) (lf 14966579355)) (node (lf 1026930679425286276) (lf 105558888316992) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 1103500666968145956) (lf 1908841) (lf 1908841)) (node (lf 3539307) (lf 1044949474571255888) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13221601413) (lf 900822184887795723) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431523) (lf 8265060173910305767468) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062962225558880396) (lf 119852807929940) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986798679) (lf 1130534363923857512) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 7084324429206577840156) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 123151745450036) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882121) (lf 134699301470216) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 8560027917512914272268) (lf 3326221) (lf 3326221))) (node (node (lf 50031738724379) (lf 981870487788011548) (lf 50031738724379) (lf 50031738724379)) (node (lf 21475369022) (lf 1008906379203444790) (lf 21475369022) (lf 21475369022)) (node (lf 123709958062288) (lf 138001058545686) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408193) (lf 828753601907441700) (lf 3408193) (lf 3408193))) (node (node (lf 2886000675) (lf 1008918473160097832) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 125357211287616) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500509225) (lf 1130534359494672422) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473785) (lf 7969930296323065118788) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13490069641) (lf 981894675969933323) (lf 13490069641) (lf 13490069641)) (node (lf 95119232770189) (lf 8412697176895033917484) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827023) (lf 15033172052) (lf 1827023) (lf 1827023)) (node (lf 9445854497302812360888) (lf 882802293115224072) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3422740499) (lf 7379517370382741323804) (lf 3422740499) (lf 3422740499)) (node (lf 9076626847213796245654) (lf 1117015860944044084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107521051) (lf 1130525561388253192) (lf 6107521051) (lf 6107521051)) (node (lf 3293463) (lf 8559964871516177481748) (lf 3293463) (lf 3293463))) (node (node (lf 8043618172539877081226) (lf 981879282806915112) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 918836584202731578) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 138001058578458) (lf 15504007331) (lf 15504007331)) (node (lf 3211601) (lf 855780697364217894) (lf 3211601) (lf 3211601))) (node (node (lf 55528357437477) (lf 704552) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912455598217) (lf 13422461000) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676941) (lf 138001461411902) (lf 15906676941) (lf 15906676941)) (lf 918820095219302428)))) (node (node (node (node (lf 1138821) (lf 94567328546860) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 94563771777068) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813212455107) (lf 981896874993287244) (lf 113813212455107) (lf 113813212455107)) (node (lf 24696914000) (lf 138004280049768) (lf 24696914000) (lf 24696914000))) (node (node (lf 112710479093893) (lf 119853881704459) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 12214255668) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322158224) (lf 868438) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3162371) (lf 6124985642184786214924) (lf 3162371) (lf 3162371))) (node (node (lf 85771907383428) (lf 900805693018800156) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 105565330604086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 630813) (lf 1103500665357533196) (lf 630813) (lf 630813)) (node (lf 3457321) (lf 792723704437309462) (lf 3457321) (lf 3457321))) (node (node (lf 2214846491) (lf 1026920777309929512) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115941660810297348) (lf 12483117114) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257891) (lf 138003608223776) (lf 15638257891) (lf 15638257891)) (node (lf 3391845) (lf 7453367404769078444074) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409392645) (lf 125351036878859) (lf 1409392645) (lf 1409392645)) (node (lf 1333122667058085924) (lf 864785692092792876) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 114912724082885) (lf 8486511192379956658252) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056403) (lf 1103509465611436106) (lf 2056403) (lf 2056403))) (node (node (lf 647215) (lf 900805692213231644) (lf 647215) (lf 647215)) (node (lf 12550824099) (lf 109956934729780) (lf 12550824099) (lf 12550824099)) (node (lf 5973385237) (lf 1035953265735155812) (lf 5973385237) (lf 5973385237)) (node (lf 3383707) (lf 6272586616372495335436) (lf 3383707) (lf 3383707))) (node (node (lf 14564139159) (lf 1008892084881096732) (lf 14564139159) (lf 14564139159)) (node (lf 11732417495893667069982) (lf 1116992771199762486) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510338081) (lf 1130514567077117972) (lf 6510338081) (lf 6510338081)) (node (lf 3522869) (lf 96768029392928) (lf 3522869) (lf 3522869))) (node (node (lf 999903581552459926) (lf 105560230330408) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503794371) (lf 1035933474257272896) (lf 15503794371) (lf 15503794371)) (node (lf 7047274569) (lf 1130496976098770982) (lf 7047274569) (lf 7047274569)) (node (lf 3408241) (lf 972881985465417790) (lf 3408241) (lf 3408241)))) (node (node (node (lf 7231862348606289805445) (lf 102263910203450) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 837764100167843978) (lf 112161729380396) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6376005711) (lf 136347495612500) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 792714907404632072) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940489) (lf 8412490002516081475612) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091751) (lf 136347495596084) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769417) (lf 1130496974085505032) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260687) (lf 855780695619387404) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897410068490) (lf 9150593952646429409308) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389105) (lf 1035927976967716918) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 1130517865746268182) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 882802294994272292) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 13690830888) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874249) (lf 918844280784126024) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 1130507971483648042) (lf 136904835915977) (lf 136904835915977)) (node (lf 3219847) (lf 8191327260602071187536) (lf 3219847) (lf 3219847)))) (node (node (node (lf 221195) (lf 112159514853452) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 8412724198492798189612) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465225) (lf 15435874388) (lf 5436465225) (lf 5436465225)) (node (lf 2056411) (lf 1044931879700856840) (lf 2056411) (lf 2056411))) (node (node (lf 14161191059) (lf 8043600157037493141532) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 15301640244) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 1103463281961631756) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 7010456383720266088468) (lf 3244315) (lf 3244315))) (node (node (lf 2214830107) (lf 11543085096) (lf 2214830107) (lf 2214830107)) (node (lf 14161584323) (lf 112162668904506) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339044) (lf 1130517866014703642) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277139) (lf 1071953479478394918) (lf 3277139) (lf 3277139))) (node (node (lf 29140078338053) (lf 14630469672) (lf 29140078338053) (lf 29140078338053)) (node (lf 128107668971721) (lf 109958277021768) (lf 128107668971721) (lf 128107668971721)) (node (lf 1957999) (lf 134704134488144) (lf 1957999) (lf 1957999)) (lf 1008892084880637963)))) (node (node (node (node (lf 1204363) (lf 837764098019508268) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 11543150636) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 927853687049044106) (lf 112157300260940) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 679987) (lf 1130517868430622782) (lf 679987) (lf 679987))) (node (node (lf 7526974222789667537028) (lf 1117015862219309152) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12886352044) (lf 1026922976333217844) (lf 12886352044) (lf 12886352044)) (node (lf 5704933443) (lf 123159932829786) (lf 5704933443) (lf 5704933443)) (node (lf 3227907) (lf 7010429357724455305228) (lf 3227907) (lf 3227907))) (node (node (lf 10256777031044682629126) (lf 8412616103305648078876) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559213) (lf 109963377180726) (lf 12953559213) (lf 12953559213)) (node (lf 52232909938767) (lf 1130488178797658132) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244331) (lf 8560172038198548529174) (lf 3244331) (lf 3244331))) (node (node (lf 2080595991) (lf 918836583665713192) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 900825484362317888) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805324288167) (lf 1130496975964553252) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539301) (lf 118759605272664) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630683653) (lf 918834388870463542) (lf 4630683653) (lf 4630683653)) (node (lf 58827026571307) (lf 864785693569187884) (lf 58827026571307) (lf 58827026571307)) (node (lf 130305886871693) (lf 8486529206778466173004) (lf 130305886871693) (lf 130305886871693)) (node (lf 1728691) (lf 1103509466014089296) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 981870486713860124) (lf 1695889) (lf 1695889)) (node (lf 169328347856916) (lf 1117002666804314164) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232775720983) (lf 136354743648356) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260681) (lf 7231817308207136849932) (lf 3260681) (lf 3260681))) (node (node (lf 14564139145) (lf 1116978477548601372) (lf 14564139145) (lf 14564139145)) (node (lf 106115691372703) (lf 12214517814) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510288977) (lf 1130534358286712852) (lf 6510288977) (lf 6510288977)) (node (lf 3359035) (lf 909820588183601184) (lf 3359035) (lf 3359035))) (node (node (lf 10625756950164884652048) (lf 109956800512040) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15436677314) (lf 1008911876090413120) (lf 15436677314) (lf 15436677314)) (node (lf 7047258185) (lf 138001058676774) (lf 7047258185) (lf 7047258185)) (node (lf 3539313) (lf 1044942878038360132) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1122313) (lf 1026922978950807610) (lf 1122313) (lf 1122313)) (node (lf 164929764409380) (lf 1026915279752036396) (lf 164929764409380) (lf 164929764409380)) (node (lf 7449862223) (lf 1035947767908483156) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264484952) (lf 828752500516749320) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14026940553) (lf 900805692213329948) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669479) (lf 125351037157428) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272265) (lf 1103486371437723656) (lf 15101272265) (lf 15101272265)) (node (lf 3195157) (lf 972878683977744396) (lf 3195157) (lf 3195157))) (node (node (lf 102814874558611) (lf 126454307012636) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197695665) (lf 864793388674187322) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181492323) (lf 1130531059885998102) (lf 7181492323) (lf 7181492323)) (node (lf 3260741) (lf 972878685588357156) (lf 3260741) (lf 3260741))) (node (node (lf 15235080355) (lf 125351037141032) (lf 15235080355) (lf 15235080355)) (node (lf 15638012101) (lf 9150503904843137646664) (lf 15638012101) (lf 15638012101)) (node (lf 1117020816129425608) (lf 1130522265135022122) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 85764591550475))) (node (node (node (lf 1269899) (lf 13690830855) (lf 1269899) (lf 1269899)) (node (lf 103915460010125) (lf 9150611975841031946284) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223433) (lf 1026940568519524438) (lf 6510223433) (lf 6510223433)) (node (lf 2056381) (lf 7674728314962298044424) (lf 2056381) (lf 2056381))) (node (node (lf 12013756563) (lf 7527109337371195686940) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 7379535399074901999670) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126021967331868826) (lf 1130488178260787212) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211553) (lf 909808493555613716) (lf 3211553) (lf 3211553))) (node (node (lf 2214830101) (lf 112155286732840) (lf 2214830101) (lf 2214830101)) (node (lf 1859779) (lf 1026922976333430842) (lf 1859779) (lf 1859779)) (node (lf 128108474425541) (lf 1130534358689366042) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211609) (lf 936849888703545382) (lf 3211609) (lf 3211609))) (node (node (lf 125905692565637) (lf 15033172008) (lf 125905692565637) (lf 125905692565637)) (node (lf 8560262142083443753096) (lf 119860189937736) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927759) (lf 134705074012254) (lf 7449927759) (lf 7449927759)) (lf 10469212167))))))
set_option maxRecDepth 524288 in
private def p34436 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4316862870ea1d7017486c50d788de435a874c19702ea02e404590e78da21f5436250e580fa010c04e50e38cfe4386096818ca1bf19fc0218045032141ee230907aa1bb1b5405c50db8392096286cc1cf043541ee03e867720f5435e33b8532a1ab4154869c02504b1434633b845d188a37d2838c07f20e1433e375811ca19b03b43524deb80c2000c08e4769808e403a0fac1f50ed237aa85ac08308c2031a3b4d0b5210219fc33c867705ae0d2c11280c1018a06d40d6802903a6063c2118d891ada34346d18dd31c0237d40ba84f104ba23520fac76903a607d2865d0c701711a9635280b8a1931f1437550c78dd643163e286d48d4b1a9436b50c38bce3552860c07700f235aa85fc04d040142f63ea86e68ed31da40fac22505ae37aa0f8c1ed03ea07c450d509980b6426285dc05b00660344856c06120df02e483786b8a13b0b5c11247698cfe19f403e8e19050a091433b801b005242b405e80c5032a06d4050809d084610940b88dd3004a425403c909d1ada38046fa80ed08be13c42f384130ed2054a37cc7b30df142b633f867b0cf20d1c1a582d706d5427633c909d06960b5c1738d4ea13b06c46a64e198cf242ea122c67f0cfa19e484e824500fa42b483b8e19050a42ee0ed82589c3341dc8498e18a15f0d340de50938cf20d5c16b8344a0ef42b46da8245215e373c83b822f046233d4727804321070fb40385077a0ee42b46da8dcf03960174122807d215e427433c8e0904d6379c03c828f2126420c1a582c504321c3c3e286d5018e114c05c5083a13a09141358de7051e01e402e8679036a392c83480b90daa1a843879073058a420a849cdcf213a0914704826b1bce0a3c8568d9b1b6a072c03e90af0cf2035472090b9036206b46b08d7f01da424c841d0830689424e02e82c521251a9635286ed023942e623180c6a15b091484e82771c11422e1a682c506891c2e845870aa0eb067c08e469d8baa081a34cc7d50e15091612280c12171091668d8d9b019a01d433f86991bce42b485c81b5036206b47258d611afe063c0ba80ed00b641a483a909701720a3c6e78225058a0474374869d0dea05441228960a173427485a8679217142b684e90b50cf242b485cd083068d42b668d909d1b36009484a8d7f02ea1a646f3867f0cfa0a2c0e98dcf051e017401480cd20ea01d433b80c5036a06c42118e4b1ac238ec83480ed09e242b285bc7d70de91a6668d909d216a366c066907500ea096c33c867704ce09646da8025005200e484a8d7f02ea022436286990de642dc1a380c5036a06c42118e4b1ac238ec07684f102a542de84e9083216b19fc33e90b38cf20a2414690b18102075412c50afa13a19e405e834705363822856c15301721bd4855c7d70da5427684e8e188ed31be43d98768a1531bf40df509781da016c84b505f8cfe19ec33c905ea14f19e41a380c7069a114c852c1bd214702e483786fca14319e433b909f80fe05aa836d06d02ea01f468d509d8cf238241ab8347213702f414e509981da02e484bc6d10da61b5434c869d0d421bf437a86eb037e054c28e811ea12b06b482a5093823a0864848c6ed0f661c42847c11d00c24236373908b8faa1ae2844c6ff210f1f5c36f50858fb61f02841c3571c31420633c907f8102095283ec0d51c8141ee21d8420a03b020c80e46a98d521c4a3d5c7d90f5541e638980b90d521b62838c6790cee41c2101c2030036082283bcd9b20eb065433c8677032e06646bf8d6100fe41c2839c1cf043141c607c816ea0df1f54368506d82e205cc0ba8d3f1a3641ae025809ca0d319dc22d9067988a38ea832c7bb1b69418e33c9061817a0d2a3ddc1d304491ac635887baa0bf03741b583468d5f1f2c35787b90c2941761b983bea0b700740148200a0b301247ff505781ae01c282ac6790cee1cf603f816e8e7711bc29946b788de153235ac6b50e791ab6181873f0e821adc356872f0f8e1cec15e866104620b2a829c1dd03be19023e8c32120751ace35987d0a0a30244228503fa07e1cfa827c2bf209b1f24825c7d90e6141263e586af0ea20d3a3bec77d0d6e1f1c331474d8d6e1d32823c04d040941161a882cd20871d3439cc7db0e71410653b850d14bd1e1e3ed8786a07f1f6c3e3503d8cf20c4418982b704a51cce3e68732a07702440c750398032009c1d5503783ae07548175035a05e40ce04081d504a540c61bd9002988b020c234837b084530fe61f85b10b7a311261fcc410b6a30fa33ac68f0ce90c5633c831b062940be33c8314a05b0c7c346502b8f661bb2814c469204f0ef42cbc5970b3a1902812c0c30055408e0eb81d90c81408623483baa03f020c677901d88d6108a80dc66d0caa0f0a80cc473018d405e07b84aca02b1a4433a50138caa19ca808c027022d1e2e3ea878aa01f0fec038500d8c8619d2805c679172d402606e8070a00f0fd403850058faa1db2801c08308d21072800c67b0aa915262a4868c8a5b339c2788cee8a5314b406285289fff037c1f780709ffb118c1f383bc9ff7118c1f383ba9ff317cc31b86291fef0c8c3464ff586421a32128c1db04a13fce33085771fe31f243cbc7d90f2d3fbe2f9868c9fdb03dc080818c9fd7122424880c69fd304040b44fe78b9e135c3324fe58c9a198a7f1c5fb0bfa02e27f0c2af064e0c027efc215046d) (ReplayFast.packedGroup 6 0x9ac12a51a588a6440c8d1c60b1b9d4686826913ca33f439c05c519d809a09bc0ea8200a3371b4c05c50058172120c80286d0a33303446c151979ba60bfc6f75195810238628c9c2c906a546460b881750c0a343a8c7c6790102099c12b518d83a64272891c0512245462e31a862d2281462602c80cb0112018c8c3d1050d914616076811ca3070bfc12351818a3a32ba8bfc679035a0d1a8bec60b1c1145ee03c82468e631f64398416b80fe19fc33b8679053a02f406c816b22f341540798192a2ef01fc33f86770cf20064028804d0a3d45d633b9173994e141c63d5171850a45be14580d9054945b683886390c5a050489282eca2d7182c6cd47418fb21d028b4c05901a206640de811d22cb43243805159817a0a928a3c2ab209d1ab63568d6c9a3f19dc33d85290a6612242aa4c898cf64562356cc89228a32240ac86390c5a455c64486ad22c2347a88cc0d91abd44563ba874b0d9d322664486ad1a3e04f46b750ef88c635e61b983ba99130a946bc867b01c235dc6b285550a8a32ca454cd670f63036413b829c8d5b35bc0ac8d650d5a066c87a82d91ae11ab66b6867f020a06346b7815905e6258489086051ace036403e82c50f6235c445482dd1a82386414e805b223235ac860825b0dda0a440e687b30d5922a60ac8d6f05e6282c6b49147045e04cc66647b19ada19fc082818d1ade05641798961224218146b380d9058a0b5c16c8d691a820a7402e81cb2232096c13586ed1ad643043d9828f0d5b1c84124460580fa036413b90ee85931f2c3a841598cfe0b240ac818d12c2445468f43318a6a14a20acca0b0d5a402c16487b102b22d620e1c723002a1e443534159a0e201fc33b83311156070c64480c5035e356c0ac8d47045638643dd82250b1e35246a2802903922bec0f584230492355438e845b0c161f5c3028d6082b341c40e18c89017a01fc33d867f2286452419283670cee19e410a8cc102b205b40c991651a8a22a411780431991459633d867f2286452419283671abf09dc1504159817a41c468e807f00320564454896102fa33ec13b809c991341c40e1807f0cf619fc8a19149064a0d9c33b867902d641540c98025003203641128d47042a33048ad88a99a8a2bec11781f30462332465e8d5f0baa01c20e1c67b0cfe450c8a4832506ce0b1c0e19055004a089433f807f0cee19e40b58193194e2bec8ad8d9d03d62a1c04d85091895070e0d782c720e201fc33b8679038625840b68025044a445469241c3858e22a4455867f2286452433d832506ca066c0b891651a4a32246e580e7027e335406881bd03861c04864811ea2cb08ac57d87bb058e0abc8b28cbd03e6170415e823722cf1cd438bc7bd0e2d459631286350cfa16842c347b185921ab48058a0b0cfe19dc33c8b590662329c45688ab1aca41c46a182c71b0608ac70c87bb044a163c6c28d81004a00a40e48afb03d605b40b78a870492064c062809b0e3a108c3058c4b0fae36446cd84030c0b1ec4302511595f6428e0858c7a9c870064021851f832605b2164c6ad059203cc82a81af1c85070e33b8331194e147428f90a30385390e33f9143229219ec19283650cee0be409e8551194e31ec6628c971966132428e8e42991319ec2a88d471b06372c6e484bf0a763222164c6ad064a450c8a49163199a45846a081051ade0be45ac900b0d5a282c15782c9058e2bec6628d69057e1eec39b8d670eae08d488a51638cfe19ec09c8364a2c319fc33d812f06c9457e3058d608d671acc3bd46ad8d5a402a54ac67f017a2a5414e515d8cf20d5c1a246ad8d5a2d628adc07f0cee19e40b7816b0cfe009400c80f3152a08028acc53b097e146c2a88c88952b09dc0c9474d87ca1252356c2af14161d34662864d0d5a2bea3a6c74d17aa19e417c8e0b226e35ba3a6ca95055e1d3254aca9505561d328abc2f305d91f2e3e687caa2ab1b6405c51539ae241c46a8515185e60d928a7d0711add1de63ec8778a29b0aac15f514b84b2375a8a1c34d2286402a8a4c67922862d928a3cd691ae218e431686791a820bc41639143161945161ab8d6ea2872d641938bd48e9b0c0c39fc34f0e9a1cfa8a0c5ad227f11c4305513d85560af289dce1d08ba389a89cc07f0cf2095289bc1ad069541c60d59070a26701fc33b8679226544d603f86770cf200bc0188d111a6244ce079818302d944c6233860a8dbf1b7c3eb86baa25f35ac2f38d74a0bf02f482f452d8a5a3332896c4730c1544ae23380c6a253116c880512781ae4392892c0f32129448e0e98200a0d702f4060906aa24344848918cf902e633fa891c17d02ea347a890cd211aca05e4681511f8cf20be417b8344a23b0314305511b9b2206646aa50f5a1ea35040cb8d42a233047407680e71a3d445e12490ab817242ac38e471b8faa1c6a88ac7d30cc1444e0da8532a223117422c90fb1a2638c41f3910f8086415a886c677188a376a885c7c50e1d442608e8d48a20f1c04882c7c50d79435633b8c4519cd01ce33c807300ee01e46b48db7035a4352350c6a1219d440e33b845d220331146e2412380b602e48638122a1fb039407690fca1ff1f6c39f50fda12a35a287dc677188943e615e90f7a09a198287ac199033e3592398c731057943ce3eb86c6a10b18848428794a1e317e465350ef809a0272876c7d70e39)) (q (ReplayFast.packedGroup 6 0xc86746c7a32a031414c860b1bcd03be8d891951b0a0344301822d032a02f406080590cee19e436886d50faa1f1436286fd0dd604748de80e5069a05b46e98171053a03bc12d8088847f1b1c11691b1035a065402c823f000644d408e8291219508fe363822d236206b40ca80c100b219dc33c823f02da0094072811d0dda1ecc36b80b905220a4c11385a91c4d1b1e0659176847f08fc8e881ad047e3f9c0b88603045a45d40ca805901721b5c07787b30d8e1d1c12083391bdd3f9e1488dee847f05c430181ad032a031402c823f22ee03bc05c82910526182c71340ef845a46c40d69071032a016433b86390c5a1b4436a86d70faa1f143d986b90dfa1bac0308063023a039c07791b9238e06fc5a482ed05ee2ba465482bf209a3f9a8dccd03226634828bbd175018a03440698d931a0641ec8dd8d90847f05c48ca9175032a016404280cb0d8e096c11f825d01721b443ea86fd2372074c8bb82008d8f032c0d68195018a016404491890d8e0f143eb86d301720a441498e270b520f02301d195045a46c40d781ad032a02f406080590cee19e47118d971bc2034403c82910c0602e436886d50faa1f1436286fd0dd646f408e834d01ca000c0738e0102da34e414e81712266096c0448d188c0706bc33b8e48845b46c420381af035a065433b82c5045a372c7118d97232a378403c82910f7636c430190bb1c9339248f0cc451c693926062845d20e6392a301c22d035e0b142038dcb0f7636c48ca8de122ea03140608677046a089472480290c06108c72585e71c6908b620381ad032a031406080590cee19e411691991b82360c89491dd23be36dc89c825904b60094014816d084605c46e2807b23c21f5c36380891a0e478e8d38dbaa3c31b4c37f80b9065a06f28efc40722ea031487d8dc50bce468a8eec02f0062341c8998d24a3b7016401a83d100c544a633b9128845b031411691d988be182c83451d78532379a8ddc5e722d508b6162822d23761eec8e2c677188a36aa8ddc22d232a0b148d881ad032a03140608677044a08ac01484231b2238746ed8079052242ec11a85a11c7108b68ca82c5236245d40d6819500f608b42f38dd71b0a0a643dd8d9f20cb42ec11a822b0b423792116c2c52376471411685a9058a4192116c0c5045a183c0e98db4a38b01ec8ca91b1035a065406290731c4e366c6f38291217546ee112822b03a616a46da85a1046a393a8d8c40722ea41c46a391951a9243ec6aa85e71ac2436e06290738b52183a54ac195017a0cdc1a682a48c0703142cd860e880f45d40d781ad20e2065406080590cee18e4316867904160bc48dd86031a8635446ad80d1052a47048d891c5152a02e467d86d10da61b5401787d50fae1f14362869b0e1e41cc1178d45231e35240e7840702da05c40448241161d41ce060867920e6086486d8d48a36341c46a68603a362180c8e8c0d11b11180e8d891bb20e206b431c862d04160bc48ba81af032a031402c91d1045e38046c48da30c061ecc8e391cca3a346ec0ca91d1052a423a8eac0c10cf241cc10c90db1b09423e02c8deb0f221c4c10c800f000a423a6f5c0590d821bbc6f551d388be41a28d8d1b1237641c40d686390c5a082c178899ca18b431410f51d1a37641c40d686390c5a082c17881af00b219dc89a8d8d1c46034403086bf0f66471c5a451cd8cee2d228e5cc451b21471e38186ed032a030402c86770cf2047409080e50a3a05b40b881bea36302f4152822f239a46ec0d78195018a030402c8679069a471c14a91cb23a2367c6d891a704b234140e4807523620cda8e8c1af231e37848c78195018a02f4150860b04ee379c684845f00ea02e419b86d70f661d1a8e7cd85231e36028e6c0bd01a2032c6c08d5f1a05472e14a91bb22ea06bc0ca80c500b2180c3d98747066d46f60ca80c100b219dc33c91bca38f46ec8ba81af035a065406280c100b219dc33c8d8d1b4e03448c78dd70c061ecc3768703237b04740de80e5237946ee8ba81ad018a19dc8e382c7237608bc6f78da7231e375c3058e272393179c6228e1ca38f06b483890af20e22a5467d802f035e356c8e081ad1aa20a546a180d1032a01648e280b90da61f5c34d86d10faa1bf435c86c522ea02f406086770cf20184106840702da05c40de8089069a096c14e4407a0e2350c06280c10cee009c07280f30846005468e8d55080e05f40454a95a0e206bc6ad91c1035a354414a8d4301a2065402c91c501721b443ea86fd0d7244cc68e803100c208bc6a28a950c09471603c80751a92470e8d38cfaa38319dc22d91bf988a35528ddc1ad0182016433b8679058e44d46c680d100c21ae435d87d50fae1b4436391bb01620a3c6f78dd72272469c12c825b1a22009404491bd82e205b28ddc1ad1b1a03440d78e23032a016433b8c451c3a01ec22d80b8a15f37bc1638d4c952b05c483881951a8a350c8578a94a373065405e867f0cfa0a2c6c090af0539180e14781cf00f21b5c38880b90442163c301860f20d2392a8dbc679226d46d6076819f00f20bfc1638151230a46ce86486f68e471e443914da38cf2368c8588dd2a3631d143a487c50f221c3c36c82210172163c22f860f20d1463e0ea918ea35f108c6fa475d8f8a1d728d6c1d5051146ae06c91a71b6e0a446e091a986ae0a928d3c07d0cf2) (ReplayFast.packedGroup 6 0x36dc14991a286670cc4116820d1b7508461b983aa841b06d406880ef032a031406080590cee0ccc20386e7212e1c0438187c50f661a7c35e870f0dae433c0308211041a35b4700807701da02e400a845b06da46ba867c0d1032a016400090cf0422380405c845b21b343ec6fa50cf81a2031402c8069078a368c14790d90b1e0f0284bc19501a206f40e2867b0cf20ccc16283450cfe101c1b581b501de35b470081730a7634b409e8dfc8dcf101c06880ef032a01641178d0f0d721af43ea87c50dce1c040e28d6d036a0654076811f1c0219dc28e89f6880f0ccc16281b501a203bc0ca80c500b245746b78e1300ee03b42038da50066072c68786b90d7a1f543e286970dce1c0400a811f038a0db425f853d1c22383c363c3e30775101e0778d6f00ee03440ca8059231e46446ea9097051e02e422d90fb1c190cce07783331ada35bc1ab86c686670654068805900ee03b48c291690dce1bb40b881750faa1ecc36386b90dae1c44687840706ae0cca687c059045e00cc03043339a1e18146d24331845a0344077819500b20cc41998d711bde03b48c291690dce05c40ba87d52196344435c80630c0a00cc6d34333a19e065419880d1052a423c11781190c7218b4178822d01de031433b833322ea35b46b3918f0c1635fc881cc45225d0cce0ca80d1052a423c11780c500b219fc33b867b00ee03b48c291690dda1bac3d987c50d8e1b5c3a2836701720ccc30582ff029e22a42fd8b44a19f0cc408c80ef036e08b40ca80591ad237048c290cf0dd6341c3e2874523c636dc1488d9d85fe0cca198c11901de06dc11680d100b20cc46b48dc1219e341c881817123c636740778d691b8236dc17f867f0cf619e41b38b66a207433c68380ef1ad203440ca90af05fe478c6db50cf81de35a403b822d01a20654060867902ea06f4857870305fe1ecc6db86cb04aa096c01780889b3b01dc0ca80c5234e18146db8d9d05220bfc0e690af02e63494835825b048e182c38e8dcf0fae440c8cd50af81da01dc8bb8150866303bc0688195018a016433f867b058e35c48a5807701da42bc0b8818f066206f41b387010f8a1a7c35e90cf00c600548ccc3c506da0eea867c0bd0066357c6d350af858e452c08c90cb215d08b608c8679069a08b41628345219e0b1c19890cb229642be8cc91ab005e00cc6888da70c0a42ba8d5c0ef1ae203b403b8119036e034406280c100b219dc33d80630d721f5434b801506da108c2948e1d0aaa0dbc70d91a587ba0eea8ccd0cb01de35c40768077023206dc06880c50182016433b919900c61ae43ea8697002a0db421185291c3a14d48d25199817a0304016802f006a34448cc8e1aa34b03bc6b8807701a2065402c80630d721af43ea87c50d2e1c0400a81bf06de46ac70d514b818219e40e481cf2295432e08c80ef036e19dc1e291a51c3e432c70d83cf1c42151c29451ab817a03040b981751a62344402591998886027a865c0c51af10cc60778679058a0d141638119036e03440ca80c50cee05c419881bf0e021f1435e90cb078a14a48d28e1f0a8e38841e79198a34b0f1406283cb233335e470d433181de19e41628345023206dc33b8330a19719fc077818f02e219e41628345058e35c408c81b70a36034402c80630066432c85751778cee1bd43eb86ff226b0cc40df50cf869a19e411682c5068a0344077819500b219fc6b48dc100ee03b41938dbf219e05c40c68151027a1bdc37a8b871b921f143eb86eb0dfe047c26281bea19f03bc6b480bd018219ec33c890902e605d40dc8d251a0e2e4c025813d013e37242aa84430916370c1e78b6c845b0d3406880ef032a02f402c822d0d8e35a403b91850dce1bb43ea87b30d8a1b5c8d280b9226a36740198dbb1b7e0a748d5825b219e341a89ac0ef1ad201dc1a680d1017a36ec302829d1a0e096c880c02f219d1b1e07780bd0d8e0a946b646c7832a1b1c068805900ee461437386ed0faa1ecc35c86d70e2245646868407005e08bc03050cf82ea0222454cde7231e36d2363c0d1032a02f402c86c700ee461437386ed0faa1ecc35c86d70e2222a411782a5080f06540628da3039e0a3c05c822121a2163c3078e08845b0d34077867f031e08b436380770cfe03bc0c78059032a1b1c8c286e70faa1ae437687b30e2222a411786eb0f8a1bdc0768171080e054c0a884f12196368c700823d036a465a865d1a70f6236c46cf81b5236a369a454c0d1032a031402c908f00c20a3c14b80050066368c10e91a70b1e183c6f346c781a203bc0ca86c7211e0a3c6b691a71ad51b1e077822f0d8d101e077819500b219dc20387b30dda4614301cc451ae9101e06886bf080e180a363c8a91ad9101e33f80ef031e19dc6228033080d180e33f80ef031e0164030822f21f6101e6d587b11be908b6077817101a204640ca80590cee35a403b80ed230a1bb437587b30f8a1b5c37b815102a6440403b81950c7218b42788dcb036a0bc46e091430652102c05c40ef818a030433b86390c5a19e483881ad035e101c8d8822d01de0bc48cc8dcb1b0647748ef8db72272096412d8025005205b421181711b8a01ec8e68dbb238e469c3d98d070d960222077c0c5232a180c11f91d901dd08fe03c807b221903be8ca822d236206b40ca8059047e375c6c280d10d8e02e436a80ef0f8a))) (q (q (ReplayFast.packedGroup 6 0x3922697c17100e646548d581b1235e0a4417f80ef2182065402c867701721b4c36b87d70f661c743a3911d1a5e392c125cd97188a05cc0ba8e351a7234642f3906b04b6092a697d1af05220bfc33b84f120ce0cd46978c450d7934be33d867902e606e45c98551026e04c469750678cee419a8d7c6771c4631142788e1ca35744342788de0a323375c1498e26a11706f484591849b6b03bc03991952182091c12581cd1b6a179c8e24d299b0a05cc694517d80b2047a8bbc0bd054145ae1a6829ca2bf01cc8ca80ef229345d48978d7e882b179c20a510181de01cc8ca8d6b032a0164880510380e646546c280ef1ad6065402c867f1a12063c0ba90cf1bc244060d98d49230a42bc87dc3270379433e33b84f112a141a614891d69fc744143b84d0580e603146828def20e607d2682c0c51a0a43448be46cd8bce1b32206c29105fe00440098157081a0932682c0ef00e646548608dd30522065402c80b90dae1ecc3a386d50f8a1bac0778d6d00e646546e982ff032a031406080590cfe19f46c48d051c0206cc6a680ed023a42bc162817102e605d46968d0d0f760a148354d05a32a374c14882ff0cee19e45c6833909e20b146fa842300520892366c4ef17150cc636880b880e70314305807303620cc4203c407052e0a646e044079b9e0a5471343318d9a01cc0d8833101de065406080590cf2101c6e78d7f1b36389c725906900ee02e436887d50d7234146f3825903aa343c6da4d0581de35fc03b819500b241a405c86d30fae1c7437a80bd0cee0bfc0e7824704b641b40aa84f120cd101e366807303620cc40778677080e372c7118d7b1a0a378417f8fe320f311748f04fe39a0a37840e780ef1af601dc0ca80590cee02e436987d70e3a09342f391e09a0b03bc6bd8077032a031406080590cee19e412c8029039207542118db11c6a08bc019845d20f1101e36680731a0a101c8678fe31b76440487d822f1b4544060e58da2a1f7117c0ca805900ee02e436a87c50e1e19ec33f81b106ce1b6410c82c521f6163c06280c10cf2375c12c8029078543ee88090fb0459440633b8bc321f713c46fa50cf81de35b2203cd0501de101c6b64d0588be1b3407786771a0a45d46b4910301de065406280c100b219e412c91a7231e00a40e48cff1ace01d4017822f20f302e43e1c6d90da2163c3ea86b90f85341622f86cd032a016403b80b90da21f5435c84071a0a360c68791ce9a0b117c366819500b201dc05c84071fc61b5c3d9878f0da21f5435c86c501de030433c90791a0a13c46ed8255234e096c8808d129a0b1b340ca80c5017a148c29a853b0a7a34146ef83331bb93416077867f0cee469c8c7818f12a205d46878d04a0f319fc33b8dc51b6e13c48d3818f1a0e05d44a84fe3818a030433b86790802108c01482592219101e22f86cd032a016403b80b90da61f5c3b286f500e606c433b8c4500ee117c0ca86bd1b3a387427885e7080d367633b867905fe13a45c646bd8cee19e435e8d8c9a8b179c5c546cd80e606c419880ef0cee19e406880cb01a635946c68d971b3636246818d93234e41ec6c286bd9b220bfc2f384f1171501ce198807301de065406080590cf235046a38d5b00ee1af48e086cd1a92096401481d51a8a08bc88e8d61052e367436c80cb238635326cec0c50e27163c1e146d9a0f2086a366c073018a457c0398d47051e0cc46ad91c101de350403b819500b243ec6aa84f10bce350c06880b90da61f5c37a8765080f1054008817702a50cc603981b31a8e0cc46a6911d01de35040da8d51045e35148c78d4905fe1af403b82951a8603440ca8059080e358433b824d0e3a1f5c62286d31aaa117405c44078cee35842f391be866301cc0d98d47036a35446a186390c5a0bc41989143045a1af40778d4100ee0a54068819500b2101c38987910db202e420590fb1aa9101e14a867904320c9c4d6433180e606cc6a386bd01de350403b81b51aa20a546a180d1032a031402c8677080e086c2c7860f1a9a35846228d5508ba02e436886d30faa1f5c362871d0662352417f85e704991af606086790392073c12c8d48880f016403981b3036a35440778d411a86034403b86390c5a0bc40ca80c50cfe19ec38987910db2101c1b391491fc6457a203c1b300e603bc6a08d47036a354414a81950e261e4438787c50e8a1b341988d4905fe0cd2198c0ef0366350403b8d4301a2030433c8255234e096c8808cfa80e7065402c86390c5a04640398331080e433c1928295058e0bc48bb919122d6032c35e91d51a061c3c8d387c51b0a1d146ce516b832a0b1c14a9177232201dc062805923aa1c4c3c886d9017245ac8d1c67708ba472a35ed191064a19fc33d83670d7946460778d64a2ef03bc6b2822f058e19e46c491cf22530bfc58750cf80e6433c6c650fd8bce375a867c073017a362c8d48d88a12f06d46c64407869a01cc05e84068f870ef41e280648dcf1f643e186208d7b01dc1638295032a02f402c91850dda1ecc388872123aa08bc6c491cf053a073c17f825b048d101e1528d8886670f8c24b433180e6360a116c6770cf247341938b8c841b19dc5e14073845a0cc4106833300e60b148ae8dbe80e70ccc1168331041a06d46e5912921fa01cc0778d6901a206540628059230a45a437681750f66341c36b91a70172) (ReplayFast.packedGroup 6 0x2e436887d50d72019400286d89c5f13a403b80590cee030c2298e2f1c46068c62284711c3a101c6da80b90da21b4c3ea87d70d8a1d9470d800723d6375c8f6c5e70852104a8f5c679234e0954688825b0856023270dc415081e375c21591a71a210eb633b8c451c3a13a403b80590cfa0db4003801106de01940a98e1b046608bc0b88e251b4e0f7c2c080550c0a11341d6447988ea19dc33e91e90a4611e42078c33221a469c22651e99c6a378420791a708563462717c05909d211c422980770342101c05c86771c5e11d433d847f0aa6327a717c67709d234e47178ca717fe0ee48f3c5f9194538be36987d70eca1bd40d08453017e030c274807720ce22a420782ff084a109c21581551c5e346c0b8804f013d34e636887d50d7234e28f2cdb7234e341a69cc0591a71478e68891a71bad34a631c862d1a5204ac09b82ea9a53068406180770cf2009407280f104b2055c0a982ff1a51477e23280c6a3bb182c6da51d9829a19e40cb90f51b1a475e173834aa3ab19dc8e7c0830845472e33c85e7172d471e14b8dbaa38b19f4042842b089a19e45bb51c3858e179c58651c19b0a469c68151bf9a2a469c6ee51bd9bce469c68d51bb8796120a835c0830cee108c1ba84210cfa432c83580c689d313a48dcc07321ad46d605f82a0a36311942398e40a347119429948a98da21f5435c8de7010238646e78d0f11514646163908ea2d70a546dd51618cee01cc89a515f8cee44d6239853289d319dc62284e909de38d235ec0730cf21af41a351039b26432e0418e26a0db0dd4835c0d908a1389e23080e1018d36d61228e269b1f00bc0464d5192c217e44af4d31817e0a92682ce310cf619e42a98d910a7a2e4a3e1c0590cf2020470c82591b8a00a40e481d5052e36ac05c822f00661f0a35ec3571c2503be07780b8849719fc33e86790102095412c80c703aa092a307c00300c510162c784710c1d0cd6236860a8497036c14641c38106031a077c6d5220a0192039c0c501de092c06580d300e633fc6bb907b0c16457a039c24b01a201cc6c481c32126362a0e1c24b01a2032c68180d31b2641ec6c88073232a361488e8d9b0bce19dc33c8d8d03860bfc1b78b8b1b1e10142218b748387092c06880cb1a06034c6c9907b1b2201cc8ca8d85223a366c2f38d89015603bc8608d8d0d7a0bfc6cb81b31a8603b40e18d8103a609dc85f41c380b200cc0e681c30499092e03980c50cee092c622907322bd092e12580ef00e646548608195018a016433b86791a0a06d40d99099223a0cd46228d311aa21bd43eb86d320da02e26a8c15302aa03b417f8d509a63031403981b5213203bc8ca90c1032a01646da906b01710cd688e8d05036a092c33b867902e20cd46988c4520db430c89d4d3182e20cd488e80c500e634140da90990366092c07791952182065405e80590cee02e436886d30faa1f5c35c86f50e3a1d948368c451a6203b40ab82ff1c3a432c20a8d39800e018a698cd511aaa103420a4335a23a03140398d05036a42640d991951b6a0cd2682c073232a34c488e80c5213209141498d0521263752698d11d00e6341469c824b01de4654860819500b202e46989093048a440c33b8c4501de01cc8ca90c1032a016405c86d30fae1d9436887d50d72092c89a84151c1944d6062805906da001c1dd83c500c5440e03991951ba934c636b87b30f1e1b4c3eb87650e3a1bd48608195018a02f433b81b71a6205540a9801122020bfc7138c45082a3872880c6d70f661e3c36987d70eca44346c28de1081e109429185350a7a14ec6ee8ddf07c6124a698c195017a030433b8171215e41b486d8d8d188a05cc0ba8e1d1a6234442f3804b0826109404f50db8cee19e4861c2ff171941b66cd8e2720da0bfc12d8157001e091a857c6771b0a34a46f08523037245845e146db8db602e2845cd5b09e23552832ce4b09e2419a125c073032a031433b824b036a06cc28590992116430c622907322760bfc86d90af20c9436e6b0845d1aa9430e8ca90731b69426684c8291052641cc7135099a32a375c8399068a117142c12581b301de01cc8ca90c1032a031402c867701721b4c3eb86f50e3a3114839906b2116054400780ed049a430c6b0508b8496142c83586d10faa1bf40da81950cee0bfc89a8d8ca0d71b543e286eb0da21f5437e81b500e646546eb91011b0941968d18d9a9c930f141dd4db5a21a11746f34d2fa0d2464219ac0ef00e64654860819500b202e436a87c50dd61b443ea86fd1a0a375c8868d851a92440c30291851b3e0b14832424b81de01cc8ca90c1032a016433c91ab1a720cd40db8d2f048a0a4c05c86d10daa1f543e286fd0dd6092c6da8d5b2116365a6dac24b00e646548d580ef066a06dc6978245052634e486081950cee13c46228d9121323552125c0ef00e646548608d39032a01648d58335036e34bc122829301721b4c3eb871d0cee05c40a7824b029e05c40778073232a43046828d39032a01648d58335036e34bc122829301721b4c3eb871d0cee13c46228d9102e605d469b8d130c0a41ac12d8db49a5f436c039433580e634e48ca91ab01de43040ca8059036246bc17f8291017234bc36987d70dea1c740a8800f048e096c0778073232a43040ca805901721b5c3d987471a0a02f48b583349a73031433b860b23a6)) (q (ReplayFast.packedGroup 6 0x368e0aa917500e635dc6bf90cb225d22660aa8e2f1c9208b4061913f00e619dc33c840720ce41c40b7802501ca0964622889908c6368a833c4631aed3926061815522ea01cc33b867908ca46c42358d771c6205bc2f3802504b23772717c0c3227e055403986770cf211bc1168e49232a41a4717816f004a03cc1138c4520cd1a8611286d5058a1a82833d19520d2055411680d308a645d402c85a120ce01e405c86d10faa1ae483585e70c2238e2835c0d300b234fc727803107ae018a833cde70c223792724c15508de08b489f840701a6030c03986770cf238bc838816f004a039412c8c451133114c8ba8059113201e405c86d50f8a1bac72485e71b8a38646aa4e4980b2358470c8dce9133114c0618059113236dc6a4807b058e02e486391089c5f034c22980c302aa45d402c86770cf235fc622912f1aea463c8d3825500f6359c67f825b017200cc21590e70119386e2f38d489c330b1c08e4df38cee19f403f807d010633fc226910d1ae936b614a8db697fb01fc850816f01e62ff40634da381a2034c6c94bfd81b2064a4fac15500e619dc33c8d711bae183e03f860e9133055403986770cf235d46ed860fa1a605ba116c1a50352356c8388d7a82ab05540688d89045a05540688e2e845b055411680d11b1913a63df87570eaa0d4a116c22d02aa03446c48155019603448e0422d85fe13a4862420d845a0832209c67723c1092e8688e0882ab104c0aa84e900e619dc6fc860f1c124364231824b1ba6179c653460f82aa104c8988df88827104c22c84550c1e4584833441585fe0b1c583441382aa44fc6d681f520ee226403b807300b236ec20980b90346435c700441380e6016433c86d30daa1f5c3e287650e1e104c6e9808104b20d2c6d181c9058a08bc10c44138cee31146fa84e900ee179c20a841313ea0dbc119847b1be638141ef8bfc9b5b055489f84e91bde38246d68155010238646dd823d05320684274807700b219dc33c82591b46072411790f10db136b633b8679232e2e3244cc407238e41da206c28f1b75055627480730cee05548ca889908a636b43058e491b6a11742068e1a9c93474c274807321ae351270dd06b1c6136b6229845908aa41cc833489982aa01cc7248e1b02aa46542748077029a01cc02c867f0cee19e46d6834706960d3416282e72332182c12291b9052602e436a87c50dd643f407090cb018e01f444c818f0bce1fd46c881751a2546e60398ddd1b0a352407080ed018e45a403e81751a11466603b80592126426414980b90daa1f14375846321fb01648c28d569b5b386c0aa919509d201cc861860b1b5a436c87e4dad9c3e36d407090cb1b5943f633b840d1bb9430e84990db1139426623884631c81424e2318ddc9c3705540398e1b1c9306848ec48958a7a225270dce1b02aa01cc33c834b05ce0b1484983251c92465487e91dc9c3739240aa80731c36182c84c90d71c4542668ca84e900e619dc2998d458cee19e46f08e4b188a0bfc6a28e349c3701dc02c8e4902aa426405c86d30fae1d948ca84e90cee466486186d70f661e3c0aa919509d2386a8ccce490c15443621588789c9305548ca80730cf23924192834b2126476416282e708e2091487ec07700b2375414980b90daa1f1437591851a9d433e8b281c4a18b19dc33c8b8c9c9339242378e0e9c9305548ca84711a5e13a403b80590cee02e436987d70eca3924861cdd71b6a31148f68e1c9c9305548ca84711a5e01dc02c80b90dae1ecc3c784e90cee19e472490c320f311bc6f04e49a32a386e33b8679171a148c17f853d1b09383e0d081a31c451af623a867b0a7a154c33b8c9e82ab05542748e1b0d7a182c122867900e60d1c1ab86771c1e31140708e0d018e020444c85e71ba9386e35e81550cf201cc1a3835708c6383a35ec15500e6435c71784750cf6154c70d86bc9c5f01cc33c834706ae362a70dc4e90cee22a629e8c9e875b431405c4155875a055470f80e109d201cc33b88a90c1636d46228dad9c3a031c33b808121fa2262454c3ad02aa22762318e1e82ab01cc33b815508a614cc33b87c323a641e472547c388a6182a0aad1b9075a13a403986771b5a05546e3840d81c222740634155875a36b4305840709d219dc33c8155218619dc62281a100ee01cc454840d0f864432454ce3d1bc203846ec440d89d201cc33b889d018e053433f80e101b246fc6c9818f048f05d48674155834201dc02c80b90da61f5c3b2871d0dea13a433b86791c8222a483380e105fe073c206840f10b605541238425010e05c412d80a31a3536b60d083ad09d201dc02c86770cf211c420380b90da21f5435c84631b8e2e3417f8ddd231e343c6d644798fae1d921d6c3ad00e619dc23c85329bb302040634d398106108223cc46f075b11d4274807700b219dc717860f08f2388c6e081a3188a387430584071b6a02e436886d30faa1f5c35c86f50eca386c1b68e490759183e33b845708aa478223cce2f0c16101c33b8c4500ee068402c80b909d219e4307919921861b5c3d9878f0da61f5c3b281a109d201dc23c460f8da61f5c37a86d10faa1ae40d084e900ee016469c8dd905fe183c0ab4dd98cee311436b87b30f1e1b4c3eb8765034213a403b88a923d2148c5ff85391bb21f0c23e840e9bb344346ef840f07ba109c6ec51eb80b2) (q (ReplayFast.packedGroup 6 0xbfc3e14415836e0556039867d0cf2055404091a704b2006c89f84151aea33346b48d7f19fe0374063885b16ae2d0c833844d1afa10ac2c88c46882b44fc33c815501020964039841519c236d406e80c716ae22743088e24882b01dc89f867902aa020412c801b04aa096c8d3918f047a18e431681a121ae216c44a80dd082a031c1788b4316ae20fc71c8e3b129f1844718483f8cfa113441f894f10a60b1c6e386111b99214e42985f916b1253e6e782c7129d2d5e06e801b21052d0e06e83b900e1253e33b8e41237a41942158b22912b01cc2098ce690b7038485c441582aa020433c841504b1104e0398cf508ba335402e841290a719dc5a18b5708122c9a425c0e123bd20fe33e844d0cee422c6ab8cfb085630ca20ac0250c7218b409982eb0255104e0398cd519d2334c6638295007210ac067822da33e02320aac155045a452486b8e0e845b104c6b8912d0459104e8968e0e82ab01cc33b81550826452420a883f19c238746da80dd0bce212c299884380e6338433b91af17fa0f9c03880450086437c890894e907f18e431682f10cf20bfc41f8dc51aaa0b1c587483f85fe18e431682f10cee19e441f884b10862e2c70d85e7058e373a421c83f0cee14cc421484b88de2252421c4f121160b1c6e5483f85fe19dc33c8b07161a13c42f3873b1c951f0e039867919aa33248e18cf4882b104c8a486390c5a055417886771bae36dc6a482c70e761052211c04300e1105633b91ab1691104e31c862d02aa0bc4039867d226210543568d711aea33346b48d411aee03741638471018e01f42098df2882b0554211847121ae44c431c862d05e219dc33e841501ba031c03e844d0f8638748d78e1f221a34423e1c6770cf20bfc41e885b10c6214c8458409058e371220ac6390c5a0bc403986770cf233546648ce10a5a1052211d1310c7218b417880730cee19f466b8dd71bb636dc6a480dd058e11c4063807d1096210c209c44d081220fa0aac155227e452486b87c30cee104c70e8d8d235e36d42f38bfd07ce438c211894f02ea34425fece231b1a19dc33d85531c3e14f464d4413a1ae45245fe8d291b3a104a694c2ff0cee19e43664bfda1ae419486d48998266383244ac463112a387471a82ff1a09225633d8553112a388c2778d44912b19dc27890c321b636346da853d0bce326a3e1c0730cee19e46708ce719ea0bfc2f38b8b21ae14b23c7ce3101aa364237ac2ff09e24312210ce1f01aa3632206c07319a2035467441559bb610346f3845d1b6e01740398cd71ad6092c8608d8502aa108405c80cd01aa34246ee86e387ce108e0219008884319dc29986d70f661e3c36987d70dea379c22e807319ae03746f084f1215e054c008910082ab36146ed8de708ba36dc02e824b02aa02e406a909282ab379c83c86d70f661e3c36987d70dea361422e8dd709e2148c29d8154881b44c46ee807319ae03746b58ddb0cee19ec6c2847122be031c2a98de109e22252125c24b05220a3c6e0424b9b5a375a0fac4f11c2505566948dde80e719e4039824b02aa10341a3834b069a0b141738421084643d40fa846b17f9108e70c8421881a38bc125440d849601cc33b8679081a020c44c816f004e108c235834706960d3416281f4881b01cc33b8679113201fc0b7802504b222642109175081a368a350c7b30dc5103612580730cee19e41a3834b069a0b1489a81f58cee19e403f807302de0394850817120e205540fa9169034e365a0facd43033a356a0aac24b0f8642642068155066a07d20aac24b0f86426420680730cf20d2c17382c5068e0d348ca80830cee0554850816f0d422ff40b880e508da39241498244a13301cc06880d3220647423e1c24b0f8638be039867906960b5c8ca86791c5e01cc125834b00be45b2717d13f1c5d1a8633b867900fe01cc0b780e5004a42840b8824b06960b9c1628347069a465402c8bfd1c9202fc2298079214e02e43508d4282ab092c3e180730cf20d2c16b81551add1f0e12586390c5a10343e1907123a241b68bf91b706ae0bba3e1c0d102aa3592206c24b00e619dc31c862d0cf21f0c1a3834b069a0b14836807f20e242840b782ef02e20094072835704b21034724506d8cf2092c039834702aa45146b647c3a0da092c8ba87c30bf609123e1c7c320db226433b867900fe01cc0b780e5004a42840b89071049601641a3834b04b20d341628e4900f202e436886d50faa1f1437e86eb037a04746a1489991321086125815500e618e43168679068e0d2c1ab914f05dd092e210824b1bdd3f9e02c80b90d430164350424b8842092c70cc40121b1092e89f824b232a10846d1917484970554039867704961cec116424b8842436489f840708422264125807b0cee19e403f807302de03948e8907100b202e436a87c50dd601646a68dbb9c3236ea70dce1b1ac1368e6fa8dd30bce38224facfe71ba522660aa8d6c884345d433b913f084236d48e489f5084344fc03986770cfa226484c919517fa368c717847501061084211906d018d426633b8c45227e101c44c807317fa05548ba807300b235fc6b48d751c5e01ec22e918f234e435c6b38cff045a072c11780cb0bf21b62835c5e71bb92ff633f86770cf22ff2717c155229122668ba86771c5e22648ca90992126179c62284631c6139266a491691b09) (ReplayFast.packedGroup 6 0x18e431682f1080a037433f867b082a1b8c64d4895858e36fa371c40501ba0a94202813f027244c4838859b069a1b8c6e2911b1b221e3c6aa8e311a6e38cc16380e70a8a433c08e46e3880a037437182a101ba010c038813f027244c40a6815920e2182c30380c5231642841fa809b112a22a420491cd058e371c2138dc2915319ec2aa8b29058e371c6928dc91b8612e460c85451b05225633d85551aae350c68e8d591aa6151425c842718311b8e20280dd0d9b19fc33e88a8882b10540aa459b80b601746a34415a23a456a202c14d02b241c403f80730cee33546738cd11992017414a807b03360b1c2028cf508ba179c66b9139231e469c12d8cd3198e033401c822d08122d22202c07b00ba01cc33c913119d2103422a80b90daa1f143878405044207240e7825919ad055620a8155232a22748a444238b36181a20ac4151bde10546fa8155082a108c37186cc9087074c10346e385fe472c70446cda32a374a35ec45508ba3902211c155082a465430580c3018a11cc44a8422882b055403986cd19c21054366807319c223ac35e46cd82aa01cc3668ce7082a1af4366807311d6339a366c8430d7a055436688eb082b03748ca867f0cf619f415282a106ca1054371828a91ef41f46cd48eb81ba19fc33b867b054a2e241b246cda32a01cc33b867919ea1b3466b4843a25a1af237ac6f51b26033c68146f581aa033468a46bd82aa465403986f519c238746eb8e2301ba13c435e8db50bce210a35ece231b1a44c435e8e1e8deb05548ca80730dea339c71a8ddb01ba0bfc68282a502aa46546ed8d9100e6339c33f867b0cfa0d9437184151a26063c1458dab02ea097446d46f582aa23dc67780dd054a03747079195218219fc33d867d06ca105437a86e311530a2c1504899808621861f380708deb23ac37a8d9701aa115433d855320d219e444c86f51c96378417f85e7039a2184855824c8deb19ec2a9867709e21bd44548d8491ef22740aa48eb9c7a1bd46ee489d88e241ca44cc6770cf2367c6d88d8105fe13c444e441585e61eea0aac41502aa35b220ac41502aa37ba3e1c04700e110560aa8df5082a05543e181b30c7218b4178867b0cfe0d9c277820c8e77179c725441582aa37d40aa867b0cfe0d9c039867719b6105439d8e00882b18e43168414912b01cc33b867b19b6362470080d709e2031c2338553115237e2429c6d701711f0e33d867f02aa0d9c12386390c5a380420ac4f1082a083409982f0884719fc0c78dd305fe19dc33c8d891a1a38040ba84f11209105633f86390c5a19ec17583630419104e6fc8455017203546c44255a1c24392123c07319b5055633c8155018206541238d711aea35a403d805d052a44748a48d7f231e469c12a825908ba359c67f825b003600e4209822d019a3592209c073199a10b42158d731ffe35da123c155032a030403986350c5a19e403b824719c2370402e914b1716101c6da913b0826375c8f1918f04b2369c0148b570b5a38947fe85910462387c06786d88827091c5c5913b1b6a101c0aa8dc1229638740398ce1032a02f42f38413036e425c20a83e7084601740398ce100ee344406680b90da61f5c38e80710492011c12e8da6882b05541238dc11c3a2e2c6da85e7082618b40db90972276101c8a5805d00e6338403b8195018a02f406086350cfa108405c86d30fae1c74124825b082a010c0509083089216b41b983e10779105670f8e1d0cfe19f4688844d031e10ac0ba892e882702f40d98842848f055406080730c7218d431686791716091c6738dc51c76104c1788d55058e10546ed825900522d5c2d68e391ffa253a20ac6792251104e12380731132339a123cb8b080e0554060867f0c7218d43168679048e0bc420a918f234e09640c7802908262ff403b80730cee33546648cf519a2334c663805d058e117401c8175019a23ec874840911ed104e33c81550182105412c802904aa096c33f91a7031e463c11e86390c5a091c1788b8b00ee065406286250c6a19ec33e8413089a2d5c2d68587077a0fac33687c310a6225458682c71b8e47148f248958cfe063c6a8814f2242458c10647c39c82346c727842b187d10560aa84150c7218b412382f1171602f43e1889507ce108c31c862d05e21f0c33f8679031e2bfc17f88eb0bce450c4838b6522c64482475c6791b9e366c68d8d61058e05d44754aff8cee36dc6848d491b0a0b1c0ba84ef11ed22563e180bd1602010c8418b4305fe472c31a862d0b5a19f433c8dcf1ac2393c1638b0b112a11242db83e115fd1056123841497fb2d5c2d68ffc848f2e2c0aa80c10cf206cc5fe8cef07ce438c67d801b008609641234cfb817a01c2123c24705fe436c33c84f120ca365c68c85e702ea241a123cd091b0a091c6f04cef80e619fc2968cef19a2436c66b91a7031e091c6634bfd82aa06cc05e867f0cf62ff40998c9b86ca0a925fec67b0aa601cc33b852d19de33a44548cd0971744740aa4b89827e15542944b43817a01cc33b867b19ae010c2948071160f137c2aa4b018cfe19f433c844d031e2c1c17f8895161a0b1c6e38d831602341a586c6791a86355c5808cfa960f37746c28db71a1235242158175058e23c2580c175085623fa44ec53d1711225633b8679161a2c1c2048b00907f08c436c46cd85fe1b323e1c07319ae))))) (q (q (q (ReplayFast.packedGroup 6 0x339a371c07319c91b5e0398cd68dab01cc66a46d380e6334a368c07319a11ab60398cc88c4b01cc663459b80e63332296c07319e5147e2f7868c882b01dc074817302a1104e39a840b8f7a1caa1b4c5f305090d8e1b1817502e63a8a1b1cecd02f23bfa1b0c693063e3fba12ac5f3089108360d0805d058e46120fac7910e9105be38787c50e8905ae1b4868506c1053e05c86390c5a053c838906c829f19fc0fa91a7031e05ac0a786ac82d702e40b790630cf20d2c06281f52102182c0608407003601ec0ca81b1036a463c8d3825b02d60834122867704aa479a0b5c07302d6332212ac0b90cf205bc1a581b522ba102a106c6350c5a420c2d641f5841a1ab405c816f22ba19dc65380b90cf20d2c0da81f4841b05bc05c915d0cf20d2c0628dd50bce182c83b416f817219fc31c862d02de0bbc0d8820d01ba095404091a7080e063c00d812d00e2448409a8d1f06c6102e0fa8d6e86c719dc4a84255841a18b431c816f05de09541b1840a829f19dc653900b029e2582205c67f031e04b4890896084ab0374316863905de19fc12a80b90362037403e80c7008618e431a827700e2079409383b500550d8e05c862d0c7205bc17781b121ae19fc0c7820d0c5a18e40b782ef0cf619f41b18d651af6452467f9131089a35dc2a9853d0856104c4944363841a18b431c816f05de0d8c33f818f0cee102c27887f5082704b4890440b8186182c37144058e961daa1b1c0b90c5a18e40b782ef0362083406e80c71baa179c2389076841b092c0b7c0b90cf20d5c8ac834682d701cc6668cd10a5a334c66380ed007205d4066808902a6056636281558faa1bca05cc0b91c1a02e4705815502d602e4125816f0a3e053431c862d20e20bb40ac867b0cfe0d8c03f86770cfa19e4202919507f241540b680bd035e08940e982850142064c09d820d082a362a1fcc025044905be0aa851f017241c433e816f017a01c4205913307f20512205c67d089a3ffc227416f82aa147c05c907100fe19fc33b867d0cf242840b780f30326051406b807107f30fe41f98448817305ac6f7816b1bea05ac05c919513ea0554123851f027204fc106805b034a102c05e81af00e210546908d951b2e039c25f8412882b19ec2a88dfd0dea3802205c15502d619fc8ca89f5048e08340d2805b0a3e01fc33b8679214205bc0c980e501ae01c420584150827047c37687b30dae0f9c20944159b2a12fc68f8d96881705ac123820d02aa147c33f90a10326035c038816b232a37f444e8da31912347c700420d82d610540aa40b982d637bc0b58df502aa41c431c862d05e219ec33f816b06ce08348b5814d02b2166c03d840b082a069431280bd01921b4c05c462582aa05ac83886390c5a0bc433d867f06ce091c09c813f0a3e189403886d107f619b417d46d1a0e2166c8b58415034a104c36880e71a591b4e838859b00fe19dc33c816f01ca1b42209c07b08251b460d286d50f8a1bac6dd4415a0e23532104c0e7023905ae104815502d63874705814d00e6338406e91951bae1b440ac82250bce00946da911d20a905ae104919502aa41c433f86390c5a19ec33e841506ca0bb40b587bb22dd10561048155029a10540ac822500521cec7fd815504121054112802520aa06bc838814d02b21cec05e813f032a031433c807f0cee05b433d85530da636446aa8e331c6a1bd629d84bf19191b4e0b8919520e2182c6978e1b00b60a941a686f50d7a01ec36990a48e7708248ca807319ce335c44e85e719e9105620a871d81ba1b4237acd850bce366a371c73b1bc11b4e47b80d520d51056104815500e6339c44e8cf5082a0384368c2f30549108603f81af10951056039919519ae179c22e829120e2332402d8cd1033601ec674840d01721b4c3eb871d0eca10540b5825b0492004c0e6841119a610ac3d88cc6882b1b5c3d98747052201cc668819b058a10261a68336880f19e412c424b80e63372104c155041238740398ce100fe19fc33b86790496469c12c802502da064c09c8e0a849701cc670851f01ba01c41e2807b1b1a05348a9819920e2166c31c862d05e205641258dd70bce36d48988e1f0842115405c86d10faa1db4705845500e6338409f8e210a8a10a4241440588120832104c15520e218e431682f1080a037403f867f0cee19e410491a704b200940b6819322c60a92104c15520e218e431682f1082a101c33f867b04120d9420286cd81ba0a9228fc04500fe19fc33b86791c85082620286e30412037444c86cc8413101409c80dd0c4a18d433e80470ed23ffc2c2807f0cfe19dc33c82070412009413b851e8dc7101409c814d02b2225437a813920e21b8a37ac67f03261bd485046e38b36021402188a90dc6371488d8ddb0f1e38ec6d58e39039e01e48888591107d1b8e2cd807b1c361af40d288eb0bce34fc47b80e70dc523ae0d28db71b0a379c6ee8d9f1bca0b1c06a859104620eb2454c0dd21052256202813901ba456c6af86f5832a05340ac907100fe19fc33b86790dea064c0b680e50dc637146c88d551a6e344c163817d11f91b8e2cd807b1c361af405c86d50f8a1bac08e82c71b6e179c6e74415a262055483886390c5a0bc4202814d02b201fc33f86770cfa19e420a91a704b21134012816d0326458c09c820d1c1a10262048d4f112a2ca220ac15520e2) (ReplayFast.packedGroup 6 0x1ad632686b49c47388c77e81791d9538967128f2c9c7b01f403f8f2b1d7605f477a46b5859a198c35a87d29c771cac1b54e39892e113271ac01f002e045a3c8c02f00c6461c3c84e3380fa01fc0c74e31821620ca717c0bb0541389677b817d1d79388e0b981751d3d387e0ed82269c3b476c70dd08d0239386602780a083c307840f186409c2719040f1902e9c1f074c1134e0d9b260c8c04f4d1986e63462705c07b08b60cc2704c29503524372700c04b1bfb036413580a09bf306b418581669beb11c41e04df388c612526f7c26704af075412b4de78b7a15f46f2cff10cc115ee2ad857a9bc310ac2138ea09bbf1ac43e74ddd805e10ac0454dd789e2103a4fac03f13e91b7e1e784b90dbe018a6eac0e701da3a4236fc6df021d374e07f873c8d371a6c35d4dcf80aa00aa6e6c56d1b97196432040a58b1617bc2f880a49b9302fc113801b00e1371e0d580f9025536562348d94868706b418583429b8b0c2c12b4dc381b202826e0c33b05620c3a6ddc09b032536de2a8855309be12526d8cdb11316170457a4db18b9616f44c34dad9b4e0daa6d5c4e10ce9369e67785549b4715642bb4d9f89c215426cec6910d19366e3d7872d04c1365e17c86709b2b0dec1de43b38f021eb21d4c3a9003a0eca6c9c0db014136461ba83aa9b1f19b431785869b1b01d403c82608eef18ec2c3858500aa0ddc1d547258eee1c926c5c16309fd36262b5802a9b0b1f243314d838c8a147a6c0c56b0ad200aa6bfc31b0d1935f616483508e87098420587429af704f40c64d7785560c126bac07b00f235c26b9c7cb0f5935c62ad85ec9adf0c2c89b4d6d803208026b5c7d10642031c03e818e9ad30dcc8d24d67837a33840444d65809e027a6b0cd39239e0dd42284d5f80a2081a6add0bd0d8935660be80889aaf19141034d1d807a34726aac043013d354e23386089aa306ac07c81669a9f17cc227474789ee1d1a6a6c4df0a9d35260448ce1037d351e06e8d458092401a6a1c1a5058e04721fec04707fa01c26a0c0e1054134fe01980648a57139c29545a7804e03d407b83c30b47168c2d3864086ff0dfc1be86409a6f1c243534d2f8e16086a696c3571a3534a61bc83aa9a4b118c1de483f84fa20fa690c51d037d347e0e58d0f0e16086268ec1eb0219346e07082a49a330f7c1de4d158362031a689c357053934462c085e29a1b0d743464d07805e0f2c21880631a0b461c0454d03a0860d3a67ac34706920c7467a4cff8526437267dc4e702ad33d6158902e99e70cf40634cef836a212a676c1b5203133a6078812a99cf009c1dd4ce5837e022c670d0f30dfd337623783c299b711bc1e04cd78dc21b2266acfe30905334e1b98cd188de0eea666c15502a533261558300998f10c40454c9b81be403a644c3af0bde113261fc46307752ff615e8b8ba0961d3c1a74b898a8a06fa5b2c3df07752d0e2cc83c2961b16043fa4281823e4244110427f850209fc3464b0b87aa01a2580c53b097e06fc8b2811e95ff0cc485449f58972043a4a7d0370401241e08f91b302a5241608788fb8d421a8a47bc373078523ae882806491331884397489588c60f0a41fc44501410a1e23880c685070a1c34582828feb0dcc3edc3df075d1f0604487c10d911f662c082028faf036c22180a08fab0dcc1d7437986f20ddc32047cd809a0a0422380a08f8b018484687688f83441403047bd8e3e43243b447b3803a4042116c07504591b6602e86d8875b01741d647b1819a43a23d4c19921751e9e1bd90288f4b01e48c147a181a646ea3cdc07523111e66321901a841306641044793833245f23c8c0751b1d1e3e33b901e80cb0164032406180b20182033c05900cd018e02c806280d30164034415180ee054210cc05d0431023603a808c849301e4124415380ee054a0abc07702ad022603a8088882301ec208421d80ba0872110c05d0441086e02e821a843f017410f411f80b6047a090c05b0241047602d811c881f01ec207408b80ea022a126c07904991e063e687988e4f1f64393469f8f8a1a7a3b1c7c50f011b863e286e086631f5419846978faa1a5a3abc7d50ec51d563ab87548e6f1d5c39b472d8eae1cb238cc7570e311dee3c9877a8f131ef43d247858f7a1e6a310c7db0c411dde3ed87a88eeb1f6c3d0474b8e961e123b5c74b0ee91d863a587608eb71e443d347098f221c22253c7b3094d1c0e3d987028d371f5c34d47078fae1d6a355c7d70e0d18863e086208a331e2428c44a78eee129a00ac6ab00291a9e35380148d471a8c00a469f8d3e005234dc69b00291a5e34b80148ed303b402d9074882b065c20a46758c8619d23b2c64320251d263219014883b020c20e40a580fa0292050c07d0141161e3228586883f020c20f425981020962129c08104a50946040825084af020412b43118cf20c42336c6430cd913fe33b84fe8a0319dc28045038cee140a27ec67709f9027e03e809e813b01f404e40a380fa028a2c2c6450b091636322858c8b1319142c4458b8c8a162a337c6430cdd19ce32186728ce3190c33843178cf20c5a189c67906250c3e33c830e8e8f01fc7f4416980fe05a20b3c07f02cd05b603f816c829f10040a744078102101a3a2c07321a91cee1bd90208e57011c804470f81be1da237ac07319e91bce0398cec8ddb01cc67446eb80e6)) (q (ReplayFast.packedGroup 6 0x410e1b790429c130174704516181a206fa2d3c4710b4d43f603e90fca01f068c8074cc7819e331a6f9c0e11be5356601b8d589a0f033c68347a585221e923cdc02f0f3544a60ee9128a1eb015487a502988aa40a245ac1af1169457e0d790e0a1a300dc868515b8362475a6d1c5b11b45454e0da83489c1b036c706483f81b620fa104c05b04111e3e039878e8c0701dc33b807b0c05427e33b867902da009c84f80c5239e06b405c44f7835e13da3a3c1af0e8d451e8a391530141411e81b9046a2a7006c129514f82c614028a5c16309fe18fc817514980ee01e46bb5147817e094c014841ea28b11bc063514388de35a289fc1f904c544ee08282c2a26f0ac41754eed83e63bb289ac5b303de368a899c7970e29044625c8110a25f009400c8206a2530b4c1144d739ae6198a890c6171bbe199288dd08d00c54446674814a8c1311b43044ffd839e3ff2886c051022d249e28389269f2b3f047e585e71f29249e28a8513124d4426327864b198544062df9100957b16fc2db85c9197127162da85cb1389247e55e8be90216247a881d101180e172c4e151018b9a17245014c0b8b6216fc2de8c0a980b301c2da8c048f8300bc3e044f7820213da87ec0d72031415e02183fb20ad355606b8d54a1eb099c2c0820583aa0812116c0cf08b208b2875c56f005540a61b78427081d239e2cc902891af076c12947c181961f02466c041079215cc1ca48b588d613e429748b3916622d446681f311ad22d60f581ef11cd22ce45988c303f222d2874c04f0139431e01b90c6a1cf05fc0df50e5a0921992871c4250755438627c8168a1bf08042c550db892e43662a5868c9acf03346b350d7895a190286ad1930cc9434e34785548efb069484844c18c961df426050d182fa033404546f78dc21bda0acc03f02b1431e0be8ce499af00dc0668cd6a18b159c2c250c38f9e1992686c35f1a1943061208fe08d671acc332504fa09e198285dc1cf0db142e60fc82c3215f1fb42be50ab851e43aa68fc22f1a3d0d761ae8d1aa15343dc77c50a7829e1baa852c16305620c42850c7c920963be284cc5470285425e2b38586a127178c2f085670b151ec603b87b0a1230a548c8508ba0960b0a66bc17d19ad420e85e811ca10317cc04d8450a0fb1cc43e45079a28e199283bc1f90af9335e0458cd7021d41ae18e906aa0eb00d403183950e0e1aea44fc65705ea227a5fec2a917f941ce6d1906d8fda0af26bfc6791afd36ee1918dbaa0d7058c0c6506986320d9a833c22f1ea5392e3448e4aa0cb006c1125045833e0684822501b86360c420acc0cf034605e42788cc702b2406a831c1cb052e086a475c48311d61dc2821c455084e103c1c9902d8eba1d9a814c471077940862d08e0ea03f0dd420e501b81d205e40a944f789ee1cf280ad0530449404e04e9011863a1a32807c4f102ad402e02d81a722a9401e1c186409fff13e48184ffd851e08827f7c0fd025535f66be86649b830c646e04fe9844e00840634f2d8cf20c643464f298d2640b244ac89507fd3c9e1c68f138ab615d277ec38b0b8615d2160c5bd1dfa1e142bb86190c3a198482682c09dfb1cd43e782c10c36198277dc7b70c2d3bd6345818f031a012c050481f8ace207a779c5870b0a01546c84eeb8bf23ac62af85e89c9f0c8c2f9809b051139261cf83a5005539063cb8e358f6e1852697cf6b1efa179c7c347b98f021ee2644c5cb1025227e348866e911b34bc0324841810601f401180171912112a413c89f0a1a223240fc5d50b09206e0f7857c902f020c03f85008ffb0a3c19847fb804208923f3c4e10ce11f9624585548fc33bec77a81751d390d8e7798ebd05f21ff43f383630fc2206c76582af0c9a20943f287fb0992209a3fdc81702161fbe15f87370fa6198a3f0c7e11d9621023f0c81f004208941ab8e411d9639242f987e11c6a20f23f0c64d0ff21f843f787fb0b7a3bc42ad87c90f9e1e5c3588575085e185a724c31f00fa005c0408021040e0a2a720c81f06be388e18f88638c8a17c4346483d9c92388c17f8e4e903f0c7c03e808105120a0c2f88e408fdb1e1439a436385f21ff441e864d06c61f24778880686c71f9c40f8efd1d7a0be43fe883d1d961fb418f864d00fa0204010807f0f2e089440385cb1de21f3c38b86b106c6079c431828906ae08dc7118e4f058e3bac0b981791d61218e2f888631c4a217a1b1cecb0fda020c03e808105060d5c7248e4f10c60d8c2e58eff8bce185277ececb1c693be615482be906701f403f81908fcf0be43fe87e7107a201c32688331def07ac1548ef705793b5e399913c9c9f01f403f8e4f1c4522b612e8ed68fd7030c060808300fe14c428047e785f21ff476588ad0fd61f843f3864d03d644f477bc7370fa63bc2456cecb1c6a22b2763c55b0aed22b67248241115939260408e491d8e05d40bc8ef89d8f392403e80811d3205cc7634ef38182020c1a580b89de3172c3304eed8b8215da420c7eb0a2a2102775ceeb1d1e05d477647fd9d961ff428a888c9d970c847194eaf802e00841004e4f9c9e0b1c7758f1302fa3aba75ec0c1003e04aa727c07d00fe3c9c778817d1d69392e6ab828a9c9301f4040807f1d6e3ca40be8ef29c87390c1444e258ab63892721c0bb0549390600b8021040d38962de85769c4701f403f8e231c49) (q (ReplayFast.packedGroup 6 0x20c05d80c31c71024604883a309ca49342bf92771066078c19d83590c3d078e1d383a10bde0c743bc81e323e9187e30f807f0182030c6b5461f874e0e8c1d085ef063a078c9319265205e00946e38d89029249648e587c28aff02441d184cb09ca49342f786450afe2bc493686950a5219e47e28d0d1f6115fe2d780910746132c27283a70742493418e927724f620cc80b857f06b21de494186330c8e0c440c1861e8ef301fc93344cb98022fe48cc84ca8c3f187c94085290bde1434928844d08ea448230fc833020a02441c28cb50cc61f243bc8c6f097a187c3f7465b8a0e32722bfc3a707420c742bf865b24e6499232dc31d0572409432d816b1a8e05246e392668cb70cf41848d6a8aff16042bf83a707460c7401082b724ba196c2cf81e519d205ac86f8d47029133a618e833d061633a481d922e906717bc04883a7063a20cc0f1927b24ee493493e8359061e18f415b82010b0d49f618e927c83c7078c12952859fb23d2429e8fdc90670c74419927b01220e9c1d092830b3a196a93ec3a309ca49f2941d26524f30094256925ca3eb498c1874c01a4f247d460052818a1a49fe2828c62a4fb06346e38144a4f717bc93b80910746370446b921b0cb2094c2f081e2a4f3314463684cf17cd49de34a924ca4e701fc0109226a4b317bc18e9035030641642264fc58a522bc49368fc4980330042638c8aa1bf371c81e4091a49a024434a85ef21be46c492c865b0bde4724939807d012e497493244cb98ae132c5f65275a0b6162a939c31d0c7618fc256858b02be40d2048c5ef0122437e014801d0ad2437a048d24d0d2a13942f7831d239201f404b809124b249cc2248497018a49949319187004a15ac187902f025616142c5835903061c3c0a352738bde472492c809700fa493418e91cf24ca498c0628025230e04ac187902f06b2060c8878146a4e3157c2fc85eaa4df11ac298526d95d21474570526b863a0632934c5c90b9625f255dc5c91575499e18883130102498a932c31d24c600ac0af9226a4c70adc15c802aa4c30a5468f51c9a392113a92fc10f211206fa92ec6450cf20adc2b58640a19b016c866521b8676486a92dc1eb057947e62c291f90b1949668c38dc0a4af16b492ac4710775494e0da903ca4a3452c637924f8a0a31928d8c5ef2361493632285ef2021316e62d85091831408e8118200a463195c158831d2461492e18e87290ea20d3c192830f032608f40428260a49309940428192a48f097c922c40b0ea60d3a921c10503190b060fc923709760b02920ccb30a1a31ea91fc1eb23cd452e8a591e50bde47ea918c30f11ae48c291ec50d0a0a31828f7cdc1067647ba91dc375200548e63268b588e633fcc3e4861d0e6148de0fc85bd1bce41dc91ac61b20d948ce025809ca4630bdc89b522f80e20522916c1f903e625c2539ca7323d22d1a915c1f903e625d2914c8d7061d489e129902ea44b0aa43f742c98c9632120dcc1b90591488e7f8865ea44307ac4fc4c5f98be142460e521f98ca14246115187a30e094a90ecb2d0a0a2cba90dc2f3226d486652d850514b9485e0f5825ea42b4854282850b126d485662d8511126941268248660a4270ac418b4de59bca3c4a908c1f317f925a60fc81f312d1253628a894c9857141c2898c2aa30f15ac8c3494d8a0e14344a650118cf24042619c5070a2630ca6c2c2a90dce3612614c5070a261434614520f8a0e143464f520d89923232905c1eb13bd48261588dc10676195c17a88d705d5481e0f98976a40b0d046ec48f98a1a23e2901c2a90ca218826c4c58d0b0e0e9c6c4520183e625b28ddd1bb18cd47fe3f682c2a3fb17144f351fb863a058c27f863b0c7e40d42c5843d031d47e631e9034a3ef196417751f5899213545f951f383f247468e88fe4a3e307e483ec2a920fa198a8f1c679063a058c8f151ef91ae44da8f6c5c31e4d47a60fc91e785520af28a5c31d2295401e1c09006990f13242698c86a3cb451c18e8163031d478e27f86290d19478618c82b106760c42655c53d195524a649491e1124a143c49b51e18a22145c60c49298a26143428a8928a3bf2e8c28b890ca3bb13344994c15899a305256ec4c915b9251e2648946a3b319e41588dcca3af0dec234841ea3a713244a251d1855241f28e6c5bf0765472e05f91cea32f465c33151c9a39e11842284d9d863e36728e3c7ad0f023c4a8e2d0930b1946ce06291b2a387037c03851c1820a45328dfc14d1aed123624680c6a37b190c347868ca327464c33151bb899a314a8dcc383239d46de23691b283c7078c0ea8586a367096401491ce9ae719246b98eea97ef132426a8bf6a3630e8c40f51af835603e40b451aba0fa19928d3c5bd0c29469608582c2a18b174c862519f8e5e0af28ccc4cd09ae2f8a8cbd08b0f910ece2ad83b31e4d0b261a982c90cc1465600e8206a31f07cc1605111a22205228c5c29b051936763218d9c87670ecc2f651898bf231da8c3c1d50b1546162d685d70775460e1d1858aa2ff1cdc15f50a1a1423f928bec3a703fe162a8bac3a708a145be0a283f3028145b62df8f26a2d711fc30b516983b609625fcc4d109a613145fc51658c9a2a5a839c5b120e523ae06988eaa02719e48094d49819a35228b1c1b302552c060ce8b00822300fc08850c7819a431a725c6871c95) (ReplayFast.packedGroup 6 0xc740b1927d062247c61a08c62a3cb1a3c6cf84e10a66121c2aa513781221a3c18e8679237a063c22284e10aa943ae2ad81f90552499a83ec68f09ba365e2eb866c8fcb1a3c26e87e4991b1a3c2708d968fa30c740b187d098c70c74939809102c640ec06384190a4a453a618cc310a0e14246104c3198c6144c6184bdfa10a368a5a3c38d17bd29ce5a3925314e52d1609e855491170c7404886790bea46f23f7c48b160d15fe2478487018d02462bf91370a1a15fc0488c748aff15fc875920e8e932d148f98a708aff41f4646863f0afe1d24269888b247a143c0b185030fde307a3a4cc8d056215fc83e92390e92143459a91f114c541f63a48c8d0c7e4a542bf855b056241f4921849d893a299a83ec50525464a9c83e47498e9243ae94f8c8ca0db48d42bb456d8ada43aa646d1e5241e15fc94591e5063a058c646920d18dd323653d8c8d03f2192c836528ba3ca2bc2861d0c30aed41f60fc907d25154aa628689daa54f13342698c4ea48713342698a58a0db490c8cb457ba0da15ea952c6170a860d4a951c64b0c9a2cea24eca75093a4a8650f8d8514554a760f789e6a3cb45d42bf850d063a058c817823d14ce31ec56c81f923c915fe2bf8cb50a1a4a7294fc63f25294a762bf8c7c995b32b42868c72a537445424151e58b7a479412f52298eae1b12861c78521852d062838b409b0b19346c2520988ba103a205cbfd08160af27f8c64b1fe5102e19287350626102c11e825e9933197c7f88ec68f5f141c64c457f8f5e15fc89bc091195d1ebe2bf87af196539061589229226d2d4e2e08e411d8d1ebe3d7929b2412156c2bf8c9f16a629ea94dc57f0f5e4a6c918832517962bc42ad834f0e9e1e5c77689fea53729ec64f855b16a72d4c6468af1113307e415484a10ca622648f352678c421e547634a6d8a0e29b2929c6530552226289fc09703251fbe0b1831d0836499c93147d18fa249cc188833d227d1ebe0b1831d252a1fbc31f927320761ebc89fd29b018d1ebe0b1831d252a18fc817823d24e64a742bf9253031e140404284011ae21ebc396913f14f54a762bf8af0a40f07e4903457fa2ea15fc04892950c7e0c740b1902f06220cf432186911e5a17d43e88dd925371064237914ea53305340c65207a40e287a94bc5c10c294a2e286921ca51314142868a5a8aff15fc8ba52818ab617aa93cc1f324f1098e0fc826323cb4a2c7634e138bf22be22bfc57f0fdd33a633c8e13244d15fe8f2816301220c7494086310c7e12a4913902f0036235c1d78ce90c3e14c4932857f05ee4a3c1778131031933a618e8163250218fc817823d01224a4c0b185010a1a100456c8c7b1ae21ebc3968ce8a3cb4a243f7c163063a4a5431f902f0fde058c8f28500a52b058c18e8d8b0a06187c9375289a5120244949c50d18e94a460f58a00a51f18fc318868324fa19c617b8670a5130c740b192810c7e40bc2718631207608f49399283251249946ec848505ee10643398671229e16bc341857f089a0e140429077251b1434533507783f241dc131928b8e5a1e7a944c163063a4a0431f902f11ae18c4254863b0c8619e4062860b230a3f124b6c50d12d94a1e2868ad0a507143456c527d82c60c74939926524a649f2940c163063a140c6c584190c3e14c293ec501087f10fc0c7527b8a1a141462e5279a3ce1fb47635277855249660fc91f9a0da3b1a274c4e90c2d1d4e30b8753069d1ee63dc8616a333157c32885f9042a1652246c12f03191216242848ca06f07cc15490729de719e4913902f004a3bca7e2c37f07853bce01484ad03c11d4e3588752931f172c4c74ae388d634e2566c4611a711ed62e5912086b30d643a4c50d0a0a2b321accacf0a0e2b8a15bc4e305f21d22048c091056e1a4492691990f690ade18e835923f2058c779861f1f8a40dc932863f0a06020c15b503782c60c747798fc50562496481b526d83d627da927ce490b0930f617b866e86b30c741ac924f02c63bcc61e861f24ca18fc9378502a49f30a41acc09123f2493c1ac5267812e063a932c3490621493e2e985d919b547e63da91758a1a493a61ec31d02c63bcc04885d9056249648ba4c01874a16223dac09118021a449268c3c8eeb1dd43da4c01a3f230f215cc02924f10ade92c8c01056e0ae292ec5f9196147e6048924d24ba32cc7e285d30cd20a7c3038cb10bf23e8a7e2c5ef063a47e41d183a703c63f1292ec163241f483c637522f8a1a48ba92cc31d0c3e3bd405f8530a45f143c5614ac5959e144c5624c3b987614349175251869240f2917c50f184130ee6368513187547ee235841ea2eb45d481740918122472e61e91998a1a452e2878c22987b31bc2898c3c9de7058c8a5850085733bcc3bb8502856f40dc8fc82b7057239228c3c1cd0d3e1c7c8bd4c5b8ace1622612c4c9184930a66148c5aa2eb461c12990df803600a41d54c5b98b6143c2828c16a06f300481a85869b9719142b38dcaa02f2f5c2878be69f8b0c7460085ef0b0a161c1d0903724c93ec62f7809722e938e62f7801d012e0e9c8e44d6ba33231ba674c9e7242e299a64ecb5109a22c72359c6b30979300631e856b244d196e286865a97f32cbc26a8b1a9067443c0a04091863a02440b183590fdf187c23785308c3f0304929457f88ca106422443598bde47ec8a741e380fa)))) (q (q (ReplayFast.packedGroup 6 0xdd42c5501393ba08546344ff180160cc27ddc0e7023d09262f3824897f300a401286770e7a42540628b1da3aa02e226bcbf909ae2c7277fc46f07793bf625581611dfa47ec2814efd89fa13fc20f816120493bce0ae84fe963b2c6458d84d31639366e32c8bf70c812e5e1938b969ad700c40314d61933a26b419389ba994b07ac11b4c9d83d644f2631d175241d30be1758bf785662fda3ebc04f0fad300e0d9814897fb049c0a14bf7856a00aa5e9cbd31ad52fc65c3913d15b12fae04d844c97cb39ec3e08ede97ab327459b4bd389aa134c6014b479eda419c7354ae781ea03dc3204ad59eda08cc7354a859d121e6c7734a7185ee0baa535c66b1f75299625584fe932319246494899850a023c1524787864e2ff230fc97f0a262602279c9930a26264221fc313036a33d2160cc33243d025e13184c3087e024434985510f2a1554243848f063a14cc0b182c1031e18ac04b8445202512f623a8554887f098c261878709e6024425e8a71087e2a14591848b0fde353434187950a6611ac22483850c3e48dc44c461fa46e2b5225ec2630f0e130c27984bd0c3e296653384c914d5187e30f85070ce31324642461f8ab616f456c8c5903f23fc225ec2630f0e130c27984bd0c3e32a42838a648c3f130c33844bd8f0e10fc25e44f38562024418e81630c3e40ec8178311090e481225ecc7d09e60ac425e461f82c6187c631467181221a3c32b8670882f11346b0841720391e1e131878714b22b9a538ca7114c52b9e5ea8a6694b3130c57347878f0e098c2618ae722e629645a385bd09aa2b0493b8b1e95cf024418e867902c6063c5738445087617d48a786290a912966048865d0986122c5738a58968f47f46524a5981221fbc341848b1a9a1e5418e8e330a6611ac928844d0892371c0c182fb22dd291652c84cf14892c8e5fb8beb099e3152539cb9d099e2eba445c88b09aa13245f8488b989e133c5f2478784c610fc2618091063a19e444587870d061a045738549164618fc6c5478791160c7433c8b470f0e18fc31585f508721a323c3c091246a1e1a445ccc50ab6222c5398c7c95cf0c740b1861f24ca18fc57385f48c3f024418e861f0a9d2d1e2618555012110fe048868f063a19e48de82630986367c3ca91e5251e10fa591c091063a19e40b1927d031e152421d914e8f3b42bc15e477b8ab63bf23a4cac90a122ba22f4c23d0bd117d60b185028bd310042f644a1817a0d2224ec55b0bd1098e1318a25093a0244131869309420c7433c879d0ef618fc315868d0bea10fc3a4477b8f3a0b043a4c5070e91127633c809104c61a4c18e8b470c561a34158863f0ab612842fa843f0ef62c8c24e4b4784c60b042508a250ef62f541608a250ef62c8e2838b4923e62ba23bdc55b0ef61272512c0910fa31a4c18e833b22a11dee59c91f315b10b060b187d10ef5098e2508263056228946cd87491646141c1604b238a0e2b52547c5070a262c8a512cb4704c60ac415384a117a628942838a8e944b30bc283855b144a16f43268d85095e3792617c5bd24b12a3e2ad8a8f0b7a19347f28de50f9212bc3734bd39b36098a5a3cb4709412b962838513185d1d263a48ae48f3b2b54160ca6323e62cd2131c26309422f4c3ce82c094e3141c538479d8f3a2f562838a748f3b156c2de879d0a0e2ba25e9cc7b168f299c2ad85bd0f3a2b62160c50715ca0b04538479d83f2430a131c31d0942058c1888325205e08f45e980850f3a144c2de8b4704c6325c325904884c716f418e81630622156c1318a5714d6318c24d83412541098e18e8163205e08f413184bd15912d1e5a38bd4990719642d64b478b7a2ac41318a408f3b31ec2de8ad904c6299a329c38f168d128625086530c560c7433c879d0bea1a3461880910d260ac431f8c828f3b18ac31f8091063a19e477986930d1a1e7421fc31d087d3bce1588afd18fa366c539855b1989366e158863f0122320e18e81631b16140c2938ae781064942539c5071906126c539488b95ce141c56b46538ca6222a5a2c1f924012b6e23a85bf0c2d194e3298c7b1de6141c65348998a0e2b92329c09105620a9c44c8d9b0a0e194c3f28a7503f22d145ff46538fca156c56d8a8f1572126c329908522d9226604882b10c663bcc5338c6515b21a3c65285af0cda13742df889897c717e42c948998ab62f8c44c8b189de702446cdc31d0cf246f431f843f82c610fc2814ca595b249dc59c4bd3863a063a5a2c38d0af51dee0488693063a489c817926b031e006c6fe8d93168a0daa250c4a1111631f42898c4c894312843bd4795863a056c30f477b8f2a1f443bd8a8598f2141c652479d89e631f23cac77b18f22f4c2838ca5150a0c740b18311205e0c9411e818f010a4914130477b8ef631f23c3c31d02c6478c817903b0a4a149c6ec477b951212f4279c507195112f6048831d02c640bc11e8c630a4e453c0c78401010a366c6b844a1812212843e8913702b64792250c4bd0a0e31ec2838091063a19e48de92350d1e190c9398a6718b212843f28bef0b7e1dec59c865724620d04779857f029a154c28d929d1d8e1e543cf87970f0e1cb43db84f31dfe097a3bdc5bf0ca643ac56c44bd81220c7433c91bd246a32146538a7518ca2f0c24d87e517fe0e348b6879d0f021dec25e8105249541f632a907ca46b) (ReplayFast.packedGroup 6 0x13245fa497d92fa26fa81fc45f0f513d8602792d69cbf397c7b08f85045e39f272fd03f046608c472f503f9e9e08d4732502d89c219b27f0ca91144e07e45a54e61846208cc7304ebd8a1a144445d4c8981fe059a43cd02d10f24c0472e4c3d8ae62fa2458cb39170e0c9c5de488592f625a44d94879a05a08d41188e6290ef195c61e415181da1b2436286cb21920554381876921f60542424c0dd104f012403848138a2a145c60e40c39912030a3fdcfe5207e3f823fcc879110a142443b4799810601f41d1844a8ce7008c00f84ac8187030c45888268187030c01183c30186008c1dd85af056e1e6432a80c3018202ec2d784e30cda19cc97b83470d0a0bdc75e87fb0b5a204c2b388490b821fe2424c07d003e005c03f818f022d1e6697b85af1092030c011868509c61e62424c6550186008c040802100fe2124817863d044a4612458c0c3004622c41dd907d07853fde2f98ff6a607008c1e15301846608d47a651758c8a217e2f88f2890930ac48ba483d810201fc15883148ff301f403f818b10921fe441e885ea5ff3a542b98ea0a5fb05d40df52fb810201fc189c31906254be61528282a5ef030c3054d898bde362297ac5ef0b0945fe7898de50f3e186c8bf52b38a064acc27e4d63a4463c4a2e1c5c31ac54bce2e292c6a5e314442868938a5df106429284fca5db0a2c06c809e820f0ab408382be8feb19143fa8df0a5d70e3c7894ac795ae0e3c56352e981a637da0e8c1cb03a20af210ec1cb045e0872916c95d03e6232a910c64d21ee479a4c2c98515d607bc50c4a77a45a488453b4c57896e315a972c61d0579323e0319107038d315e64792e51596191462986430e62315a973c6450c86178a972c64513b2314c0f98acaa5c7058c8f052e1852e381a96fd0f321a14b762218d64a5b7034c9184abf8c862fb455f810b12414b6602487d4a5af19143ea4c8f8c8a190c64789ed25ab16f44f54c8f8c8a190c2e585c1191d25f64be810b116d4b4e34084910aa94b4632c82f0a59f0aac1208304a59b459c65244f5864e0d3a1c0c38109ea473a965c1f90e6129ae5358fcea593093c18a52c783e61cc292fc5f10b0d479623d86168f731ee42be516d835e45b25f1c5b717c540b673b8f75045e3d6a795c68b031d3bc60e98d5e9d93039c0cc925e872b0dbc208902d072928ce02191e4942301346c94967946628440f98966963b2c741ba80b89ac747b426a9222945319347784a079ac6281c5144ebb8bde16326b1c17d1451340614a821e8f1b0974216878c8ca3066c06a86da8597194410a82ca99fb118c1e0473f9fc20c9c39f417982f2358c0be8cfc82f305e40b98d009c6338c442b4ddf987e32e600e807094533b240b98eba940f05e4795498b945232e450185b1140d25d6501898b03f225d257ac1eb03de2bd2549cddf0c2d28a62e585bd0b6a2802507ca0f152607ac5144a0f83e607bc5075023808e408a65cc5c10b7232e2670c0cd02fa434467081c68ff71fec06352c58066018a961c0ed023d4b060768152a57f0c840c752bd88d613e480f504d899e192c2e7865f209a496a84fd09f0b354aee1ed90eea57300bc03152b7817a031424a52b5855e0c0a959c1af02cd433e0cc90cf02391b3e3b086cea563011c1038201255f17c42c24b8981aa2e22836c5670ba6161a52ac1db0449294e234837b078521860708860948734c4306496b86ea47ea167c05b00ba0b3a398c7310c3241b2398c7310cc11e363c68a550b9625aa3c6c96b0f1a290c2d78a532545290e2e68a4294a719542dc8a52a55b088c100478d949e143452543838c7613fc281838323f514862908153216e1e32955c33f02d54a9e179816aa5471a3c26e866ca5432b547d0529f89e23cc281ec31d062218ac1898081202217cc81e52958be60a7a077c05901dd4a3e8298228900b020403e8283100945e601880e902e603440a9917900c54a2e21388cca25344a41e18fc500520b7c1144fbb834e12fc7dd527d87b6334a939c0e9032e054a935c53b033a4582933c0f922bd1b7e01886dea4cb067c08f525989720e4a6add0d11ab60822839c1f320e5494e0b19251863a0c42925c10b1df1491615583029bbf377c330469b8d360192165c2af064e0b2a91ec5a9044d48e604d8d4ea42b1a4c2a9494d929a48528bec5f322f943f60da90fc9b3f1a3c6cf523787ca37ca6acc0cd1ab144262f8910897f319e45fc47e78cae1a3c17b87e6952b0a6454a46a580b61a92822c197208948d60cc8fbaa4630f2c01a8062a43f0a6c063520f80a634a2902c0530755480612c828aa317023c8c551fd80fa020c22751f380fe020c2814cf5824e0bba3bcc31d00fe02040608cf50ef1479606b80a090f3141c2898878a3c716342c38569075545e685b86baa02f0c840c94bd5a02e14342898bdc89af135c5ea5003a00602e2884c56b03fa161a7afc2b50e792f966a38e7b1ebe2f941178f80932344244c84b9f8482097a539ca73099213545cf497f8a2625fa8bac07f010240ba8b7c685032542160419084a2db06d41884f918a1a279a76dcf911db609747ac499f933e144c4d0514f8a1a143c5d14a65864e2a5a0b0c16114c944de3469179031d331e01d8cc6a1d706b439e4d6d804a35b2857c18f032601fc5fc80f3224a014c05c908586ea00aa833d0030ad2)) (q (ReplayFast.packedGroup 6 0x1744643839a843f139c0ca825904a60bf40b28e9109fe055c31f80ed203606c474741e183c20962091c1291d2e08cc06280bd015a1c6c754845b1d46087c1e283d10245087e056821f0d7201a238dc1291d2e06540d981b51d1e424474f42e5a3223a7a10fc69902aa42f405b81291d2e0b942c790ab0436087c74c81c9001e1c6c74782c71d3e06d47498ea90f26116c25f8ea30e760f8c753471b832a03140d581b31d223aa422d8ea306f609648e782fd19f50b9605681291d2e065438d8e9f05ca3aa40d990911d1d1c6e0da8ea905cb116c9a142b787ae2a520dbc1b1035a4c747474129856e04a472893231b9d04a609482b71d2603440d58e9103623a7c0db80bd00c21ae438d902126460ada094c2b7018233e467b8033006a3a5475081d3044e089432c82e502522d5a6f7d31f1d3d1c762d08226856f1c747498e8f056e050a54ac45701dd0ade15b889d913a3ab215bce5101a206dc0ca8ff1056e386c000800300661a9474a8293152a3a6c6f78e989c3706dc15b80d1032a3874030800b1c35387602c81b7032a034415b87c5215a3a4414c81ad1d3d1c7638e8dcf836e4cb411241b79b9e1c740db4dcf844a00a400d822b017a06dc038933d0b520f9c75582811d591c7674e871d1d3506de72881b71c1e08ac74a8dcf1d1e3a7416b8e1c836f06dc7f35021844a29540e48e990f4a096c1508e9a9c3b387474941b79ca208d474a8e9d0f760b7416b8e8f036e3a4a7f8c45908ba3a947518d1387c61cea15bc2c5017a089452a822b03a63a6474a807905263fc468982b71ca13fc6162822504564cb40db8fe78b423aaa70ec1b71d56031467c8cf71d3a16848944a95836e408475541b79ca206dc7568a95046a3f9c74a4a95836e3ab454a82c50b5208aa54ac1b71d5a39440688195018a2a5474a80330f8a018474886b90d7606bc85e87071d52048408e84bf00223a9c2d48df51ad2294c1f18ea11d464a2c7524a95836e3f9c75641b79d36394406881b71d2206bc754845f26ae0654060805919f233dc54a82351d2a3a740e987bb1c1e0b1416f82d30b4a19040808b571d42476c70e8ff10d712a56754845f152a0b143dd8e951bd71ea452a80791d312a5674f80d1032a37ac0fa8a949fcf16a4707438184ce0a820dbc119029a06dc03b9357018a394467c8cf71fce00a40e98e95078608d42d587a920a611741c08ea29fcf03b49ab8e511fce116422e8ea51d464d541bd8195018a39443dd82c51c3a3a841ed83ba9fcf03b403b81951fcd4d5e72880ab05260a6474c8e9f1d36076c0d881ad1d1e3a446f793559d2a00cc11a87c526570b141124def8f760d046f7503f804a0b9c9a84d13836a3a4c81f8ea8856f074c2b780290042006c03885a126560ee41f08d150b12051415b8d131d354cd699a8ea4a6a74c5c728534185263ab474d85a926814d460d8812aa69f0a6474d8ead22570384895534d94aa3a629a5c455262b0dbc20842818c223a92091d315092900360d2805b058e003486e81232216003c110400d8016003414053499ca24cec74d53478c223aaa9a2c1cd051e08bc10d470b8e1601929a0c0c901ba39440708ea51d264d0474b8227005202fc1e1534394a63a8a9a0c07903320a3c1178d1f0f52424416284571d3a3a7c754915386ae454a99fce9d231a3a5299ec3ed0b4237241de533b81ba031a99cce9300de0b1402c805f0192052c16e82f305b23a5c74f829503360cc468f80791d2a4cde74c933384ce0a7a680c07905224372037c06f1a0230be09b8e9c80df04d467c8cf700de3a949998e9f05c60ba41bf8ffa80df04cc22a84591d463ab4041837b14a61cec03786590b5201b46174d0188a633e467b8e5102960b7417082d505b23a5c74f8d01266608cc7528eab08b23ab42cc8fc49a03394416280ad08a63a9c67c8cf702960b8416a82d91d3e4ccc75283d500d23f1435c858f1a014cd60708e9aa6670b14056845319f233dc9868e5102960b7417082d51d2e3f141bf858f187e0f6c1f28ea11d56476c11986b91a031a6468041c383863a8a997c37b1ff501be229808308ae11647548ead06f60eec0378cec9b9f08bc74e82dd1d2d2d5e1bc8dce8a5714ac814486186ae3a7215bc01b03b6074c14180dd00e23a64014932b16ae21847538ea51d3a04cc7498e8f0a8a016c0cc932f1d260354755834d056e071437e83571d26035403c8e9f0522262c2d4833126631164756532f83b6074c3668282a65b074c996801b00e20fb475581df07c2162497f8a04a65b037474d532b87d64ca61dd80bf00e14c9e0698064a64b066c749532385ba3a72832d06500e14c862358380a63f0b5c74e531d8ed23a4298dc3e1104d42ee03c90baa6330b141a1ce9906863a4298bc13f1d394c5621b8ea0a62713e462253018b224c04446c001001a2232988c73b1d4546468c88e8ea61f3a4c0cb8dc71d214c360998e9ca6170f7c4734a078646023c0c947e1940e1f82984cb55179e0c9c5ca5243948228ac1938a349e1b2a2455fd24314f525f64be8f0d085a3a924bec431084e3a8a1cac4270729210e32288428f23032c3c8491f8096045a2e2c645157e247c2e2897ca60f1dbc23c8410a60b014c08b5301852e08cc8f54d21833e40ac37c8703023e34840a952f793be280c96bc4c913d543ee23883c297eb) (q (ReplayFast.packedGroup 6 0x73c17f81570f4a093474e825b0bce04cc7518e510e4242ec1178d6d1d291c86013801f001a114c22c841f1d4a121461f415780ee1db4072872121da1be48cd815708ba139c6228ea28f27096480d825287f34c8c1fc45a58b4a16ac320476d8eda0094112876d0f263ab414c8dee8f271db4012923c8edb3a5c14b8ead0c163a5c14b875b88e23ab215bc1a9261e0b6474f421780b2115c091821683bf00a41e18a5321f60efc229846f1d463ab4754807b0eb63a5c0ed8e990bce077c1f483ed07be3a9c7288ea11bc214e41b793070f41077e0ed8e990526074c74a81df1d52048c755876d1ca208d401982b7034e06a4747903f1d3d1db67558ea908ea0f841f58e930a9e162497f8caa8eb711bc7548453268e0f141f483ed07be3a9c7288ea11bc214e41b780350f4223ac3b7822f08f23a5420881d50bce3a620e4c5f7039200a400d858f0ade1d6c1628659044616b474b88a9052e088472886990d721da475281232462343c7508e950b021f6a3b4c3e5187d1d6e012800d02551d2e22c845d1d4a432c751471b834a441402d81231a023a6435c800b06620a5474b85a91c3d17460d2805b0246000c26c86b9220a42f408e800b08be227226cc12319f233dc9188ea106f2018c1e283d71d5616841df4003834a016c0918001000600cc08e8e952192383c2d48ead08bf116414c90dc88134c9474f435d88e20bf6006933b002e030c4548eaa85cb0fec0708dde84930344031421f833a3a4a094c2930491030666880c11d5600744548e9a818333441bd8ea306e63a841b681291d4a25f422a93171d4a0f240918e931d4e151424187710eba2334060412999a2037c65c40c19d2a1cac74d400d8252394400683c501823a9405e8e9d027e3a9c41383c71d4104a600680c11d4a03141ea83cb01631e4c753400d81823a9409181291d2e003422c845708aa3ab47548ea3036606d40d7837b1d1e3a7c74882c70162394438d8769046640ac75586bf2616084e9188ea081630304752800d08aa3a8c0588ea701df0fac39d40b182523a5c0608ea5001a115c75481b51d3e06cc74782c71d2606bc6ea81230a8a087c867400d81823a9409181951d26003474f81b1035a06d47478dd51d5214f40588ea7097e2c0408f86f10e96145426c40b184264d4a006c0c11d4a048c07782131ca2003474981291d2e01740ca829510a61c0c0588e8f03663aa429e81c5043f02f41a682a51d3502c60948e9700ba03047528123001a065414a90dd22160b1c110800f0d4900360608ea5024604a474b80c500f601dc0588ea31d220dec0d581ad035e3a3c74f8ea9001a12fc1dd83eb1d4d084e0608ea5024604a474b821300ee00040058e91035606b47478e9f2236350a109ce9301823a9409180ef02523a5c0ca82131d5608cc38d91eb1d520a5474f81b1035a3a3c7488dd500d21afc0bb8d2084273a4c0608ea5024604a474b80c504263ab42cc8d191d42087c14a8e9f036a1824754923112fa14f466a42318ed6120a10fc0c504263ab42cc8d191d420304752812302523a5c02e8195042f4374882923084270304752812302523a5c02e8195018a0a5c0dbd0dd220a48c4750837316c9048e06a8e9281df163c0608ea501de394474981b707da0f841f58eab1d423a9c2a2812314a6030475281291d2e01740ca8ea312fa0dbc24187710eda1d74198928b051e3a5474c8e9b041b07541338252836f03141e040ef8b1e03140db80ef077a0dcc1068ea0836f04a474b8295042e084c74f821f036d03be2c781291d2e03140778ea7041a3a8468c8eab04660bf400082e4841b030475281291d2e01740ca803524620b9435c8215217a0cc403b800b1d2204740d58e8e81df04a474b819507d20f747558ea1046600d4077812380f64d0a060c1291d2e02f40918e51041a3aac06082311d2a0f9c3e140c18182048c1f38e508183048c72880bd00e2007400c87c3041a3aac82c92ff1d4203140608497256e36244e183cd22021384753420d8246394467c8cf71d360fec06280bd0542346c24b8361256d048e0918e9f1d3a34b474d412382463aac0948e97032a031405e8295041a3a3c0d581b31d223aa4749807701a23a6c204845f0dfa0d7222fc1291d2e01740ca8e0b06623a8c22f8ead07ca0dec4734409869a346a1aec1c50a6a14ec24b83f71d4d08360948e97058e0a540ca80c5017a33e467b8409041a04847488e93035e03447548d1f1d3612fc74e8e951a820d74753827907c6436a204c1291d2e0b1c14a81950dde07d474d84091a35048e09180d11d25087e84680688247174410f8ea300f604a474b82330e363aa409180c505fa3a9c3ad91db0f2735a4750475b80f604a474b805d032a031405e86b90d7e441485e81551c161c0c704828f1d3e06c40d681b71d263a3c74884971baa13c429a81570e7e071217ec1291d2e08cc38d8ea907b20bf22e8c21f1d4601ec0948e9704661c6c7548123078a0f8c75382fd80d21ae488290bd1c123a7c0d881ad1d1e3a4425f8dd524c9087e0948e9704661c6c09181950e760f141ed8ea100d200d435c86bb0d820554383875b05fa3ab4172828f1d32087c6a942e582523a5c02e8195215a01dc74881ab035a0b9217ec233052e4c0210fc58f07b63a841f18ea7078a475c6228425091646c410f81d525fe) (ReplayFast.packedGroup 6 0x3a420d3ce9b034e06940378e8f00ae03240608e511d2606648478e9d058a0d5c058807900ee0d0a058c06f1d1e015c749819901c23a9406480bf0182394402c8331215a1ae401a8b0b0161069e0d2806f1d1e015c06480bf0176030472880590f4a08bc74d8eab1d2a3a7407083571d4a3a4c0cc81b700de3a3c749819900f201dc98c81a6834b01bc7478057019202fc0608e5100b23a7c0d28e9b01c23a9410b8e97058e42441198d1f1d56072474a421780de3a3c0608e511d363a4c10b8e9f0f763a546f581dd818239443dd8e950066015c185806f1d1e038475281a50192016411a822514aa3aac0ee8e990b3e340488284d8842f085c74b821904eb4cd402b421f83a62d5a10cc0c105fe394210bc2c500de3a3c74f81a500ae032405f80c11ca201648488d1f04663a547558e9b01c23a940e4c1a70662437435286b92216003c91882211d42163c68c41a780ae0384752806f1d1e03240608e5100f2002c74c811d21ea40ac75086bf246101be6178057266a3a9c002800d025601bc1628057019202fc0608e5119f233dc1ea81a71d5a3a4c0a582df05b20b8416a8e971d3e3f1414a819b0b1e16641d68eaa838713342698bae834f3a6c0608e511d4e0f54002800d0256015c06480bf017633e467b814b05c20b5499c8fc506fe1ae40e4802b005a018a091c3c50e75015e0608e511d360a0475582171d4a015c74b85a107f1015e10b8ea5001a069c02b84550385015e10f81a704323a6414780790182394474e82171d4a048c74d805700b2003486e910b1ffa0b1415280c706c60d5c97d421f9d3a3a6c8d48408834f086474c81cf051e03047288e9d042e3a940918e9b00b2114c237846908e23aa47518ead043e0adc0d38e8e843f01e48aa872305f908660608e51043208bc2e84219842e3a940918e9b00ae003474e821f1bb20864229846f08d211c474a8ea91d463ab40e5807b20c60a5c35482750db1087e74e82171d4a048c74d805705023aac0608e5100b2003474c8079051e42ac354821f018e114c23791551d5209d615b900b1d1d087e74c8083101a3a8c2cc8ead0bce203a10cc3811d35085e74d800d05023aac231821f1d2e085c6ec8e99039e0f9424b82191d5a48dc02b829f252a096c13a870d21da04a49884275853e03047288cf9268a3ff474a82c504ea3a748de82fa843f16847f4421785023aac23183e519ee33e40fac2a1092a0d8424b41df94aa1eec1454057854a0a843638e970b1e0a04755800d0dde3a940fa80571d3201e414781df1d5211bc98180c683bf0f7c75080c11ca2087c10b405785023aac1ef80c1000a00341338dd900ae0ed40ef9024866f08bc0e58033264e07ec38486c083eb0a042c786c71d2e1bbc752800d1b2a0ef4237875b1d523a8c22a807b02460d340608e5100b20a5c4308e9f035245540fa8337042a17e450543bd877a031a377c58f1d560034231885b07ca0ef601183bc8d8f163c0068fe9018239441fc872086bb0874019870a85030d7475680c3001a216c140435d8186003414340c181823ab41ae8e9a8ba33a6c1c08e9485fb0a8412d812881830bf42318ea501824d1a17ec2fd1d3503060608e9a85cb0fb42d08dc90781030674e83ed1a8e3a849868e8f027e3a9c17284bf01823aa2172c2e51d4a3a9c1e38e930a8a2fcc060854e85cb0b9474d43f987f211c4756934703be1c721fcc30b001a3fa21a4c00d08de3a6c7f4830b8456038475282ff9d3a0b7e16282dd05ae0b7c1698e8f0ba23a7a10cc2191d3509361b9930a84333aac2338cf919ee03841f284951d3a038468d8d0d0be60a82109c19d1c15055e0ab8ea908b63a8c1bd84530d8e04640a1415788a600342988119213102b627c853280cb0c2c8b4400582ae3a3c00280651d2e3a741638e9f058a003474d8357069101961268004803f02fc1dd4005800a11bc75481571d1e114c0d384631d4a048c072876d08d23a8c03d86a4800b009c1dd80051d2e3a6c012800d05fe007a002c0651ca20fe481586bf0dde1aa40028e9b015a007a032c3e71d4a3a6c00f835d266100161e2876d000a08cc75583e507be084c752400580ca001410c43f987f202d400f8e9a87f3055c74780e502390eb6119888d0759007e0ab8e8f0eda0394013801f001a33e467b80c710b64cec0648ea51ca23a4c0cc811d0d4a40ac03b80010d7e3a4403180ff02020f141eb90271d550bfe3a5923d1d590936012932a82af007c006824d018e055c74f8e9b1d3a0b641ab84a0849b02fc0ab8e9f1d362184152415781f23a4407d80e5004a0c940ab83f90df21da4239846d1d523a8c80782ff04991da60ab80fd01f633e467b85a30ed11e96006823326911da6306815687f3055c3b480f91d2206841fc8e9700ba01dc07e80fb0eda33e467b88530f4a115475185a314a51e960ab80f91d22068403b876d07f23a5c02e876910a6007c0068453018e1e947548ea510963a6a3d2c45726691da600f800d0192048c06384671d49055e00f800d02ae032409180c70e43118c752424d8f263a620abcead049a03e474880770eda06841fc8e9700ba1c8436d8405004e1e9475481570b223aac52983bf0ed23a8c1ef8ea509e240a475047a5804e3372390c45d26850936756858f02af03e474881a1064a0fe474b805d01f61db401287931d32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x295417988d70d121a1c691c0470d9a0a323c6c62b0d121cec95984fd22da4512001cd271a7634d40018d330f1a348a34ec3af075617bc84b401f80920f84038837307c2007a023c04703a61a7403880bf1c1e0b946bc8dac9bf301d403d8ec09bdf01dc8664deb9e6a3efc7a18ee1033e00ec0ba8d66957b192c55e408d88aa10ac24191150119378603c807500f63b4a6ebc9d71b8b144c4f3469d9c1e37140e9869d044d375625c803f072d1a76023869c9b9f19dc3208dc9895612a40154dc587c2074c6d6c047040e159c95841599e3e3c8c7598f151dde3c940ac8f208d3b074c34e4da38be609726cac19902392496493892493d3132426989e89b1703dc6e5820683b7076c05c4d5ba21a4c142c54d53809a081a6a1c0bf017a14c2644c08120310c260d68309191134b68d0865e9a4334847a385392509348629d92849a3f3c447ee8fd51e963ba47ed85450862338268cd207131a343e0f781f3143d340e28b8513122d33ee57084c915b1266e4ca899b09a6264a67cc6830aa933de8b3823a99bb06bc2359055004e475266ac1f30b821022236c46d203d0b2e1938d030595330e326904e8b7719242dd86609973175484b4cab85f60512636c9e7141a13544e44c2f8d0a1ade23186b69817250426a8922980b079c84b4c01a212493a5f9caa11212042c5c34b0d80aa2c325f5d039260929965328aa0975f0c9c95a4b659282144463748e58a1a23925abc2ab03e647e2462c51511892d0e34583830b152cfe14a82911ed52c9663a851512b92c06319862b16012c2e07d9350960318e431f81e0957b193459f480f832e203a54ac19722f10d8e01a836282430664090485b804a216a503c3212315214e33c8852812f15c404b42638ae2098a4f8c42726951f161eb87c485bf189c16f446781c2119a4e1c6930aa126462488d4c853b038414e497d81964ae2483c4df25a523de0b9927291cf0bcc955477980461de2466c65d132122a606d92dc913b0f942f1488d863e4802430c6552309216e00c8efc90a719fc8574779802e1de2425c73b21de1132407c0cd25f920360cf92c28fdb155434184488fb701fc0d58fea8f8b00cc11a932686b706b46ec435586aa0d6c34647c389f2407216fc62f0c7a18d416f47a58bde122c3cec3a308910fd61fd83f52101180630086148edb11d430b476981221d6e2f990108e970a5c110472191ee0ffa38ec32122a1079611181e48e37138486947138fce04aa10bc693064236b410b470d8802122c224470b8d5e1982384c10525311be62f98d7e8ddf330c2fc8cc4883717bc20d83a1089d119e23384968db32ef408589128d9f01e488b46c780a60eba360c5b923311aae18e8163244d1a968ff8da28cb70abc37345d18c2e1ac439a459f80760e4c367808a8af307e43cb904b25ca15da26ccf031e723b3c78c8f651ece10ac6ad44a196ee11ec5b64471833206fa204c2ab0f390fe61d18eba877b059c0b681af09f90ed61bf83ba875b1a4c7964381864e2e821b1c3cf24d6441c1244361971242244fa434981d21b7a1a1c45b1bad0c2e0c7804b03190bfe028804d03210bf6079816885c3012c04f42df86fe0efa016cabd00590b6e6c0858885a30b447c58f69045e3a32168ce611cce08d47a842c78ace175460042b786460632147c7ed0af10a06245908084eb0144023814684d3118421d8d3880af015c76e425d89161142122c31906c908760d7873c84330ac47af42178d260c841b241dd8be612520edd12d048907262f8858a836f277428389f081c70c7407141a781da241a0d2c1131b75055e5928513165d038e6c585f522da49ba060c1b50a6102ce32d927f18d902c62f98bea80df10f491d406586420d9a02bcf9304ba3d6a016cc0b1809003606c826b0541001621e8e188007000c16280b11d2e01bc747806500ae1eec74a93412699000e74d80b11d2e01940378e8f00ae000c74f80051d324d0499f400580063a7c0588e97001a01bc74780c11ca2015c064800503b6038c74887c5005a00cc74a82670401000e02b80e11d4a02c474b800d00de3a3c0608e5100ca02dc05980c90532000c75680610d721c6c84140e39bf2281c6e240b19d3a01bc74780c11ca2015c06480b11d2a00cc03282951d3e3a6c1ab828f1d320034002829f04d2038c0ab82c50f8a3a440c98df882af0bec335814281c703047288057019202c474a8d0f0d761aac0328e9b052a3a7c1ab829f04b6072c006803303f63aac97f84a10182394402b80c901623a5468786b90d32019414a8e9f017e33e467b82c505b60b4410e83790e2502c603282951d3e3a6c1ab828f266d003603280c11ca2003474b8295051e08bc74d8e9f1d323a5474e83572665003603280b700ae02ec0608e51001a02c474f934f1d363a9417f81dc80cb019406081a500ae038c03781571d1d06960d38065016a01bc7478057019202fc05d80c11ca20034070874b1d4a3ab422b8455034a3aa47518e9706f63a748a98e9f036e42420d3c065016a01bc7478057019202fc05d80c11ca20b140d38e9704ea116422a8ead1d460dec84781b78f4a2d0c75541a780ae4cd40d2c0c11ca2115c22c8ea91d5a16a41a44065834a069c74b806501634c7c0608e5104561eec74a82351fcd01960d281a71d2e01940588e9a80cb01e403b8e9900ca) (ReplayFast.packedGroup 6 0x14474684870b06051c2c48bd509be1a0c33e82d51b9612645ea85510a36130216ac2d5028522f676e80511d1a121c2c181470b122f5426f814a890f030c0a38e8d103e0e7c76e805517ee16bc2b38bd5090e442460084df07c201545fe8d8b07b64002243cedd028e121c74648b78992145445e44c1898227ba243c81f00aa159c2d782e59a06080215ac67710c5051e7468ecf1dba3a342b385af0b0a015410885af1d1a3b7415a9109028e159c2c2805501860e845fb802b138216bc746910905ca36ec2e488b685cb362c09c813d0de50ad62d782e4828f3b7474685af0ace16141729109137a015474680c307422fdc01582b50986051a15ac0c300aa3a341d08bf70cb200ac09382b5008e159c5ea86451d4e05041d080551b1619ec8a183bb090e154a76ece8d0b5e2f5476e8ee989be3ba24e6c4c90a26273245cc8b91396145c45d48b98a2a144c45c4ee9a12e1a0c62d83db0aa927062e489c09a07088c6814edd9d1a16bc84b8ecf8bde26f62e489bf0a2626f25eacbd513f528262f88c0093c316d44f049fb8b9616d44fd850d13c127a62da8a08938b17244e249d993d227625eace8d17aa3b3c2d78ed38cb2159c5f34ecf81863a345ea8ecf074a0e7c5fb91b10ace196432282231b9e30a22c4c5af0ace162432c804717cd3b3e74685af0ace2f5432c83b91d9e182c2d64ecf97aa16bc74685670b1216142f8868b2362088c1009123009a3b3a5eacbd51d1a16bc2b385f10b0a0dcc32e84e509963a342d7856717aa17c42c2925f03fe442432c86450186495c01583ab17ee011c6e78ea70de60bcc6cd86951ff225325eaced31d1a17bc2e48bd49da73a342d7909705cb159c2c280550cb2080482d82e49d9f064c4944ec193ce3ace28a88ca9d5b149c2a942e585ca495a612c4d318493aae06185af0b0a0ffc0368d8096f32de42668b7c9d53192c62c4c6f98de133462c41c383862efc2648bb2828f049c32c82ef008e051c1258d8a9d4f049c17780470de63a9657381469d47474c49b48b7916e14544df4c7f98a6141c63f492d8a2624b260ec50d0a1e3072750d1c117293a7e28b8c1a9d3b144c6334e9b828a052402291c2939f143428989ce9d33429c1234945928a145462849d993b213344ee43418682031a68ac2eb1a2a0bba74bc37324a914c629881af0a05354e1428d53051127064e084c9137d24d628489349d2b14cc2a94e9388c60ed2472c51511c93a460da80c69d1b16f47464e8f9fd61552122c33b048933d62aa85510a4e3faa15ac2b519e93a362e58a049ccf0bcc26f82169cc314344ef4e518a1e143460d4d038cb22f9e2d68bd78772182a4a9d2f10a2a254a58dc5cb13bd230e28a88c296332c6c2868b188d6b1ad45f38916923b24746818bd69c3b33cc8fa4e0f9c1e30225fac1051df22bea5f3c6b50a222f9a5f4cbf517d1386e1918e198136063a707cac11c174bcc4e44e098d2601926f5c10b209d36be349836a9233145448c4dad8a2a23ba5adcbef0a2a248a588cbef0a0e2ffa10bcecb042e270a48cc919122d0e066d68b111b5a0e045ad4dad96da0c9c58f4d9d8e7a4afa3b6c76d210134d677c8d33820a36ea661c3231985248631f83b49233248426489188f471eac3d14c078df2025a5edc5070a262f6a5efc5131735247628a8c068d6b1454286891c8a3315643278bde86a34adc2a94177855e2ebc19386b5208a0d44076817702a6055428c4d27864e348e32690489a4307cc2ac82a92406467a68fc5f31b39330e2f9809b0515036e06d8494980f144c48a4ab797f613245f7465397da194c6034ab5956e132455a4c838bde11421e1c65907852f8e1118c8294ef157c5f1479d8552041482741c78bde1e720e0c1c7015207024e3cf77045e39e24c2c14d175d22ce2fc8614911b0c7485248778b6a19243a3478d8f2e412c9728eec8e8f17e438546cd8552330a309c323013617cc14645c5864617c48de45b1833a06fa2d5c5f90c2516962ac85b10ae915ae6a8921b1b8d13667a9866b1eb10c3e1d192f485ef1b043ba861485db17ec23b861285cb15ac0e985868507134c50a415994ee2612035cd5500af0954893401f8bce3e72001c0030b56011c00f82e518b6443c02b822300d6037436682a100e20d3444f825b063e00640228179050604d41dd80c508c611a423782ed0676064c0b38deb02b10bb618f836505da1a0c158888c8507000c1dd82e5113e0d3400f846308de347c0a2854f1a420b9c2658fd91f9a3d247738fd31e1e10c40d490c682db05e470a406b80ae443c00f82e50e760eec7fd844b017e01c4022806b0fce21dc8b7892880d7011c00f82e50006316c0bc8fa080af0eec05f906480074ca400d8225027e04cc09c82c505e60bdc001910f008e007c1728c5b0d9a05e41418057221e1cec1dd8ffb08de3ed426c854f1a4229dc50c4003800618a403588d70d0a1a2c6bf916880d7000c994801b05e64274887813f027201ac0b688d682f305e42de910282f3440488185c1138d05b6341910f1a4501ae8b48629032618fc18887470aa2235c37c892880071cec00193290036427405c85a505a60892001d329003642740358019002e443c09f8139008e007c1728c5b0d0e1a2431581930f1a349c145830f188a05b48e4800302f222cc6d48db31b5e0f342e24d27a21e)) (q (ReplayFast.packedGroup 6 0x1dec32f87c90f2e26ce82589b28ef736ec53992230ef62ed251cc4df1956371c0c6818b0d0a1fbc2a885550366383400c812a935f193408290a9154913b62f790931d75070e0e1864d05ca197c3e4904b09da2ecc4d78a3b155248fc4d849af8a262e946dd810521422aa2276c4ed0a1a070c172864d0cbe1f3c3588b9d05ca45aa32dcccd0db913b627682e50c9a070c32f87c70cb62ecc5df849b0a262e948d88bc70abe480c554465b89da0b9432681c30cbe1f3c3c4914f0a1a46c45db86c1135d13b6276865a93272ed42898ba68ef72e8c3bd8b9c8cb70b9432681c30cbe1f243d5879717662efc5e285130936156c7898ec7174a196c1c281e716c217a413144ed8386453c1728b2f0c9a197c3e487ab20962cf428684ec8f3b1e7457d48fb95164bcc4c944a7954e28e493b8bc0802b193433087c920963be4910803d0f8e1ce415482cf0f56156c6ba8de503d223ec28a86e7020e145c28583710d4600542538761099e0e4a47dc03d0cc21f243d5855b1aea37940f486e701d60dc447d89f4932f0aa454c497983e6479a4b2c99712ca4b2c4bc4bfd88ea1ed25f1c9950a1a264a5edd23f11b521c61978afe846321c45f786510a2608c24d8c9b10a1a26ba5cbc5e11f8d284e8409085016126ce50989b3147a48fc5554a139d8e25a64b4888503de284a5c0caa30a262a925a5c50d1fc12d0660f850f18d524c62858509126116ae23f85aa95330abc54c4a61855e12ba51bcfe50f8e193415484ae8e4729848608b808d4f47a427544ed976a28dc8f48aa489d701046ba855b0c9a0aa477c81e91b0a0b3c1b880eb0d4e1a8c39184a709d613b424e8d71175e0a4c8bd44299dd610a42d54b3195162cc49658a20967b32642ad8d63166b079c1c285e894472cf49658a22963705fc1a94b0b937a3622580c56f17c5216e013885a937b15a44de4aed80ee37e2183c30716010b8e1718b0a95a719fc021804503252ade02c90ac8d37016434d41a18d1e40b20a8c1a102a114860d1852086bb08bc1ae4a778c9e29da2f4ccc30bd248e24fdcea309a647724fcc631124127ce00e809900a64722257c55b1bca12bc31049e9956e133c26a8c5893c331d42868cae926724cc2858c4e93a32cc42868b4a939b2e5c1a74999a43a14345a045b5a4f6319a27ad01701e64afa172c1470b6a172c1728999028e0b9427a85cb1d1a46c427948c3966a2a2c51092cf16050b9617285bd1636230c26482e50b964b52461c2e50b9616f44c088c305ca172c2de84f509be051c32e8b1b1b62141c28990a113e62744082906b12aa0bec4f449819cc227e230fc51318490b962e584f505ca187c8d888e492ff2bb42868ad28c3f0b944fd458398f62e1c5de90c114cd0b9627a82e52362172c2c189cd13cd160e0a388c309ea137c2d782e52362159c2e5897f03ce316c84b925f0b060414850861e92ff47444bf898085cb230c2e585b509ea278417284df0b5e122c1d183f90bde320c04d8d6d1d552c860da834a958709dc6e148c589be277a461c8c30b9627842e585b51189230e27a88c323622f6a4efc6930aa9230e2e585bd1186277a4aac6930fdd24ee4938925924a145c2858c16926b2a442698a8a925b24b4286851512a924b663485111275204e59088131259238649a88e30a26238249ac5150a2e2b0a492c927126a249256ec4d315b92f6e2e588b897b331bc269920c97ab30ac60d850918b92f2e5bf851316e52cbe5e2850d1769246648c8b2e96d3321c8dd4b4f966231c452f90c117692d367288e9d18692cbe74f89389643204c49d4ac592be145463b4abb969a134c59949dd93ba2d52559d22f158929b65948513167126fe621851318e9055e4df8156938b2d3c2868b34937f143c2868b20931f2f2c2868bbc92a7254c4a085131261254e28a8517184524ae8ef85150a26242a47cc8f9165e144447949198a2a144c49548f18632387246fc8df1642145c47948df8a2a144c4784663a5e2254c63344f5938a13d42e485cb137d13d627a85cb0cba31b22c1c68b19f21f5c0c944f5a4d229b42c185c911be16bc289898f0c9a4744912866303ce04143e990970eaa1a2c2f7818d17b62e6c0b184f516d1237e32e81470b5e2464559851511bd2ace28a891d11de17bc60291d08b07160c53685670b5e2acc26a84c90986144c5e986930aaa2f6432285ef25ea2ae622188530b11263e0a3898e9567160c26a865d1231160e5ea8a6d0ace19142d785c917fa307455985830a0e2ae433b85890a1a2aea559d2f5156530760f3814723a2263a5fec14703ce49a48e88dac9567144c5594bd594da16bc84b85ef0b92144c5f04b2d965a14245904981930247444c948c18a2a143446049598a2a14344ac48f98a2a23e2536c65d02f1284626784d518a527a61a293091f6d27765e78cbd15022e543fdc2410ff5274e289850914b5273e191886293834a245369218937b0e8497a48e5939e277428789ca917b0bcc1754051809a01440c948b791ca238c2888ace8d570ac435545898d263fd2260cdc909f9126660e8c370a2631a20a3c5cb028d121e62287a4828f051c4f442e58a26274a16ac3651b4e15420a3cedd1d1a121c2f881470ace16bc1728edd1d1a121c2f88bd5028e46c426f85830b12014416a85af07fe28443458193116e279a16ac8bd1dba) (q (ReplayFast.packedGroup 6 0xa4c8c340eb956a13542678aca802b005467d80ea802b03ac00a81c305ca04240ef81b903f627a20dcc64d0cc21f248258ef90fa61d544fd924b03720b320efc10912a5046e60a8c18821319340e182e50cc21f248258ef9020a03ac32e8171021234d40ef8535147212dc172811a83bf2afc91f89d8821305c432681c305ca19843e4904b1df2041407580150cba042429a8a3903be12dc08dc4a51489042632682e50cc21f243a081090122187c55f90c116f10426172922103ce193433087cf0f1219742f884cb1972126436089d881d7046c0bb811b002a03ac29a81c305ca04241678515094a236a167c2e50c9a19843e4904b038d07ee8d88a530f49042632686610f92412c77c9221007a1f1c39c82a9059e14d42b887d30eaa096c1768515021212c46c285630aca07ec69183530f6a0cbc196870b01aa17ec4008afe83f71f7c0fd42ed8c9a19843e4904b1df21f4c3aa8b1b1281071e533923f13cd046e0758535002a19340e182e50cc21f4c3aa87cf0d6219740b8811b038e20e441d8ac106a6185430b82ed0bfa0d3c06a8870838f137c2518582823703ac0b883710a6a19340e182e50cc21f4c3aa87c70e721f3c35887c92096197415492211df234d4167803d020a28e40e381090962141c6c285630aca12942f2896f14d220a45238d2306a61ed408d869f05da0cb406a90dc8bcb193433087c920963be40828d3520d6490c69144eb8cba17820e3c65d01d619340e182e50cc21f248258ef9020a28e41b88d350dce071a1b8c95306e21b62251c5f1064638cc26f8a39022604546c08c0105f617543038af90bf23f221b8c0eb02e214d40e182e506e21294251851314ad129632686610f8e1ce415482cf0fa61d543e786b10f921c9c6c683530c2a185c06a85fd0bf621c482444a38c9a19843e4904b1df204142518a4b20d6274a1b8c65d0c9a19843e4904b1df204140efca390cc5071e32686610f92412c2518d27247e2682075c1df116e077c8e5801503860b94910864d0cc21f248258ef9007a079c3e3873905520b3c3e987550f9e1ac432e82fb01d61ad417681c7059a251428a88c102361fdc69183530f6a0cb406a8afe859b2c6c49b41c7859a3af2075c5ef084a46c41d183f9125a03ac6b983f70802071a0efd1cb002a070c32682e506e2077c04884ea83bf05c42f786610f9e1ac432e825b013621dc4bf91b109ca0bec7e38edf03be160484084750e1e1ed43e08e7a83bf3f1c04d832304b605c4309876d03be2f921b8c015239619340e182e50cc21f24825865d1df234d40488371094a13942c1c2fb053e3e7a2abc96d12e1129632682e50cc21f243a0865d23620e8c39182fb053e12ec7cd43998a1a144c52743718c9a1d1a075ce111df219142b8858b094a3ef431d85570c5e361494780eb06e23e041cc81d120261d6434b85110fe113ae35387fb099b28542868a18894b162c7de855709663612251cd27145d07ee69b81fa855f443c6a3828c820f143c5b7401583860b94083801519f507a656e8acb099a2b3a00ac64d0cc21f24825865d002a3be45b4810503d228e4157924b128d0abe32686610f92412c77c87d30eaa2c6c49c41e994222fa2083c1c3055e160c083817795b21454474410785ca14d4592864d0cc21f248258ef9244200f43e3873905520b3c3e987550f561d042ad8d631aea129493b81e9146e361428b81070a1605fc27584a302ee35f434f832d0e3e1d9c8bd9281241235c22c1c5e515ee179432682e50cc21f243a087c70ef6098c2c18a6115411dee32686610f921eac59e86d995b2144c564466386461b6415b45e58cba0abc32681c305ca19843e4904b1df2041451c8171094a0aa429a87cf0d621c9c70786631a6a1dec28384b11b0a277418e906b03261794537477b8c9a19843e38739059e1f4c3aa87cf0d62221c629811b06a6185430b82ed01aa17f457f46638c9a070c17286610f921d045ea866320d60adc4c28bca8dcf0c740c686d98326371c41946638c9a070c17286610f921d045ea906b17961fec5a7851314a10abe15788b7055e070c17286630c9a19843e4904b1df212940bf9192855f0abc36c928715d51b660e182af0c9a0b9433087c920962d3469a80910db10abe0b881c305ca129432682e50cc21f243d587c715662cf404b86a7055e1fec2578a148d4f2a6c2868a9c894b193464c8d63008219843e487ab1aea156c3e387390e82412c1548ef903d2361451b82cf0d4e128c25289048bcb021430a85e504c10b3623f87b482370cbc08d82cc8db31b6450d87fb153d1b6632686610f92412c9108d2712ce48fc4d344a78a0e243a0e1c1c305ca193433087c92096244c28a8aa50db23be20e1c2e50386129c5de86e714e61dec4bd8993132e2904558864d0cbe1f24825925b137520ce17d8832932741ac2838bc292f736ec2898bac8ef7193432f87c92096041477c8ab08dcf2ef4326865d1472198408287c90f9e412c3c48ef90a262a8c8d8897b0d822ab2253c77b05ca070c253865d14721934539865f0f921e5c3738dbb13651b9e4c98f2717bd129e082864d05ca19843e4904b135e3be42538aab0992126c2ad8263132e1b9a4d7c64d20961eac77c8aab154e2e042648b3c8ef70b940e189af0c9a197451c877b094e28ec2678e0e947719344d7865d1472) (ReplayFast.packedGroup 6 0x13c1bbd0df075609641bb91d8856724a4303892509d6159c2c58beb09d6181c49a88df0d26239c95382b30092209c82c88dd017e3a52159c60702820b9c46c41e58566079249ac65905620cec6e091e111ae15ac96845878c8a161c31a868c8e8f419c05c42db82761d1a012c01b004a437c16d492d86760962275c8df0cba13ac27282e5172d1dde27a8d9c89d7181c492877709d616323bbc6070eee249e19088e08eef181c3bb89258d1623861798dae8eef24ec81c86450cba240418c85e10eed237681c90df075642141bb92b28eef478c2c38777003a237246fc2f30c0d23665a388b891ab1754774460794da181c6eb48d18a26275a303c6070c8a23442f888d5002a419c50388d90b1230a246cc6350172072492f8d450496457412348d591a2472c33b85f10c8a3ca400a439987322352468c6d90c9a3bdc45dca570a26299a42fc50714cd1f7e3ef8a4a8e3f298c2868a78859b1934166460791be005417288e10c9a0aa433087c9209624a4349885f0c0e145c45c892524b619dc7118a4a8c0f217c00a89290d260b9432686610f92412c32288bb0c0e0c7c2f8871f1249217e49482e50c9a19843e4904b11c20aa400a924b0c8a144c45c892724b619dc42f88d08ac7158c28a88d89227175462d490f8d261544889816a91e72b0423d8ac8845b0a5c11648e3835e031a469c9d70a1227da303c8e311a648fc47942d18c0e1ce416889e6921b308c8f28bee920b311c4598c4a92031a4c38f48fb8a2e24021bcc5ef06f123e668d84fb016123d66c08dce91df020403e80bb25f123761c192b302ce031420f48d991a6144c46844ed874213b246aca5d0a1e292a461c5c113a923064f285c118e522de4d08507134521c60268ac2909b272c28489da908f0f7c2f1484592ae24fc2628948906715fc226437986f2162a329c4d70ca50de61bc90d68ff7317c283851318591f064ac8b648acb159428a87c08fef1ce430a47f18fe214542858a5a8fe3234c28388d48fd3144c5be47df8a0e29321cec09b073a368a3e0c50712a11ebe61783c08f3b141c28a89428ef7300c888476d8e72143492e92408e8f28cc0c94739a31231ea391d2ed0509135e391873918e50cbe19784d68e730e241c68c408e470e2c1c68c208e3f19dc346470da3023282373c5f91975196e33b867d01722c7432d46b58bc61ad2360c1970332166c83886ac8d6b05e429643d381c2119424a4087810e09921e4c6b507920f641e683d31cfd1ad61e486b5079e0f1c74346b59d060f547e843c98d6a1b041e483cb1d111b0674283d11fb11ad67e98fcf07ae3a0234bc5a91be9007e7c6801f1f45198e5918c9518f2131c607465b88a234e22fac59d076917961bf9025076916d606881c48b0744b4898854e8adb0dac1b29177069515964a0850b18c9158e469851714950c2e0b1831d0bea0c2c6e444d7921a142c5d844b1922614545de44af9b9a0c062b68d9a808307846614015802a2d6400a849d0082005417284d7095e2af417286610fa61d543e786b10f921c9c18081710a6a005458b8a2b1b1a185430b8353069e17f42fd80d50336213457f44af813636ec191818f020a044c08a8e331b022af433087c920962ce428384af151a2cec8a68163160912be264849b0d660e140e481e7232e2a5a24ecb390a2a23f2020c041002a2d52167ca8f1659010600a82e5008212743e4879709623b1a020c4d7002a0b9416780410c962cac28a88f480830054172830109ae0b3c2f9825b0ab619846f28ff30f921f1c1c2804120961eac47d851509760e341c384af11ba1fa48a688ef055a1c3408442cf957a0b3a26bc01514d90c062b28563002a197418084d7236221dc55d43018aca158c00a82e50cca1f2482588f90bca024418085830a1a16d22c1ca8b227a2c0a180c0150ac6159447c82e50bca02444cc84e702e219943e4874120960c042868a91144e07ac4ca430194422c4c5458b03118607dc155914d04820c0407485828bcb23e40b886650fa61d543e786b10eda0e8c8908615163211dc24085fd08fe2c54423884506a60d3c0cd8afe8b6b2a4489e8b088acb005417285650b6a274449a8b3116961cc22dac565002a0b944e88b310ab62d2c8614583821e0cac32d45658ac60054172865d0aca274449a92f31335159633287c90f561e5c47c89d10ab6430c59a8f128ac700540ab44b1941e259224ec6610c96288c8b24015802a19341728afb0cc20aa482787c90fa6412c3aa849d0962158c92589608ac72c6c49e44b185ca0aa4326904f020a19843e98755139a41ac8b9449d802a2bec15482e50c9a19843e4904b093a28fc92d89b6894f23640858a6289472d0428984a2894b020403e8e42893b127400a864d05ca2bec154904f2146258224ec0150c9a0b9433087c92096127469a8afa893b0054252849d0c9a0b9433087c920962fd415b8741029a2ebc5ba816315ca307a252c015093a193417286610f92412c5fa82b70c9a0b9433087c90e8205345d780150a12144c5c1816318c1128e2868c38893b005432682e5093a1e746dd449d802a2eac2898bb88933443c732437183ce4882197c515094d0b3e33087c90f561e5c16742ed870a368a167c55b1bca2cd476342cd855237aa0efc02f1acd070e63a84c9192106e62da927b0f5d04266ba849d1ae2)))) (q (q (ReplayFast.packedGroup 6 0x19dc6c1494981a22bfa4a3c0d1191d2516322858b0cfa19020b6c5e302d9250e1b7842d068648a4045493980f233fa496c92d12e924de0288200926b0034070844c925b24b457a922b143924b65018af514fd089600e80df005208941bd8e9881bf19e48878071017e037c830865a89db1974276802492530b9430b457f836a376217ac24f1c7215fc50942458d220bd4122466f8caa19ba3ddc5670ba619543dd9256924f16e410a92cd247d24962bc8e34924319642b389bd25ea0e9c92b92ad0d39246617292208f0307cc12f87290e661e0492d861d1dd9104e0f58b9f08263272487cac1227a2db2486c1ff03fa00aa422c9fb10890c5e9318316910b0344034435786ae221455581eb1479207e1f0881e920b174c92f48ff94be482c56848f580fa020c226470d8e1a3242473cd250791237e5a8850d166d23762e691e491b317bc8c148d1868a02e2466c32111931a4c6c143f78b3237d20fac0c5017a346c1fb81f4885f10bc25a839a918f115421387a08ffb01e43fe48b9806a018c96d80d11e79229e13c829e913302047ca88a68cdf174c337485b9a36393a363c24f03c91aae19280b8834b26f40d29109005607fc585416b863e4aac0b586c70d55211e33b8d1e9067336c52983bf06fa13f23d1ca5319fa417422445eb8f4617aa269c5b709a50b7e16f905d0b091f7e2f791368fa325743bac77515ed1ef61d083a717ed1dd60858c748e47262c2ed8f5a8e3b0a7c0bc85e31eb51c262e088c88a0b27f428689e4836f06dc28292a88d8f024c06346b58ae20564286929d0aae07cc26646ab85120a340ea892c8c0f32d42868c7c867f0c8419f83648b872bbc2868ad68b572eec2868bc88b37026c058854f09f2063a28cc49b0a31132e19084ca89a7134c2d545958e76212c22744d38eea29da250cc4d071e31f208dcc2502350fd67c889fe87e34a3453d43afa5062bc21abc57112d102b60d780ac869708349534285a3e64bbc0634263875e1b1c89f4227802a06b62de81ac83d3110455c41df877630fc2379214835b0b342ca822701364afc6dd85f30cba15c40ef81ad1ade44947278cc306ae0d2c1aa858702c6385442391c883bf0b342ca82271b760414131865d0ae2077c4ec918f03d10a0e88e912b066a02c20efcdbb0136096c1a6817103be178c1fa83c5050a1bcc14183f10be63434727861303aa357a1f8ce7b0f363b7a142c3f107ee4202141cceb0f36345a0efc1df1f8e3d0c7dc8ee10276066c6b3802f1cf9077e09c813d1e923f347738e890336077a113c2630942197414182270f920a1478642278ae21e5c7638159044e134c4f342838ab615c48618d0f050512862508afa8997045489f4263859a3b2c2ca865d0ae2098c04d85f3257e132c0d7859b0afe105a2cdc09b257e06bc2f98ecb09f220ca265cdbb0d2648544e1848b0276178c35a8ff7027a3852131c5950ae2098c26189df0916383c26a8ad92596299a131c2cd099619943e4904b0af2098c51a92072279132e2ca857122ca2bec56c85c30995165618c81e70b2a166c55e8ff28b37186430e90f88b2b0c640f391651fe6156c57d4587805246522b7d14d0e1249121a8c1af06a113ae10183188997255470742cd8b7a0b340bb44c193c6145446344a1a5962a1a084c4010211101e2ff859483cb15bc0f243d38d263ab21d5c67b0cee14a42aa848b159a02e424491128707067c6f74113822623921bbc51318f50c6618c86d906ee4bcc6e24377a5e6275a166d2f3133a232c16689e6863300944df430386320c0c36c4319804a2462181d2f311710a1633092cb22c90a0e4bb8a0525962632113c15903de07cc1414113969a4bcc5594025850a044c2b38227039217c465c80250c0e1914181832312a50c0e86f9201009e0ddc44c872285b71abc33242d196de145447f42b586460ad2142c1130ace089c0e485f11972181c32c86450cf20ac418d920f0cf219641588d29009e064c4a9422782260a1411388d517b10a164f482278226089c46a91ca844f044c30389530ace0b94142858b0582089c33e86590c8a0ac40b18dcb1dea0ace05f8920850b181c4a982e505090a6e4e987de850b437c16086ab044f19943e4904b0f9e1ac448685131592275c5bb8c9d14ad057e84284c082270b9446686610f9e1ac411387f682070c74158815f0226049c7f68102811b033c04642278a262412012c60712a6009473391ca804b0094261822717a6277c1e989c2844f0094303865d044e249c26542278cba0094265865d0c0e009411384c30d260bcc470868b0aaa154474d84651aa2049c48783831ab62d0c82c814a844f0c6447084ca804b19744a982850c0e0b1401285f10536471441390df2072472c2f8825b0642191434985891202161c6bf86d310a6101c03786d701721bac85381cd212a108c8ad859b0dea1ab43de8128804b472c30380250ace0a1432289530cb235043e8907f03ca485434991b51c5e0c84172871d064a0cfc150853301b2216c0c992bf022a053447a82a70cca1f243e787410d620c0c2508616804b472c142865d12a6350434985550c0e38bc2f0802506420bcc16d82271cbe23441684285850a0c8432e82b3238a1a0c46f836a85670a14159804f04210ace190819306e64812142c60709d6159c32282b30be20c7c142828d0392) (ReplayFast.packedGroup 6 0x6dc73282f51f0200bc12282490d861dac35d90f303223dfc2a28289017a10c466388c721a20a0a0aec15d1e0d0d660968f1a868f0bf479843279e620c1695e8f7c85eb0a2c6df8dbd017e0a241828f85228606447bf8f6d01ba399417a86111f0e18347bd81911efe10c41448245019236f46df85a326423df422a84830a6a350a182c3e90bea336a144c1911efe3e0c144853d1e750a267c182891da206e40c88f7f08ae091406482af0ee210cc24142f58ee20abe122910512f90a2e768828981b23db2122c1911efe02fc1e282451f020f1c6bc8f7a85073c1c123c15d1ef9091605f82451ad23dea122c1911efe0f2c0dcce65036f03747b641a5826a3c6a0c8c0e11ed905ae1e783d91ef609347c2415d82e205d479880f321c1055e69e8d3b0d19046e82d8d6d095900a601487c104b60244014924107ea0ebc2098b930a1a2e1a089c1eb0f92091c3e94107863a0ac40b1888d205e0c9411e924681671ef46e7907f03c901065cf8ed70e5100a60838113016600a43e0804107e206940db81b882271f041f880410be6026c3f58113018a1064242859482271f0401483f10082044c17987eb0be60c8470c816b02ba487a089c0290f8201041f881a5020e27840d68606820f041c02080290d22190c3e08321138219dc28f90410ed20a2438f85570b82133415586b523f1041e0208029108e318a020c0290732041c0ab8c290cee1f0419080410d22218c5a684a311ca17041454107985219dc3e0832100821a444318b4d0946091444f81070b5e2acc15591f903e62392020cc3b0236051c08987c9209606440208106832330a43e092e3023706b40ab8b4d004a079c48c8ab2805300a48e5411398761984332864b0236187c2878c5081c7064411e91be80832acc89e81e7004a044a014c0290506038c28683f10b860c9c02082ab05ea0c1428281f323f231e2141c0e300520fc418282f50a1a0d1c55292f31361038e01483f105ea038c11387c10b56237c157828281c700a4303802907e20ff43e082b10d2a3fe40718c62836f0d6497981b687fb00a41f882f507fa1a9c97989a487fb00a41f887c1060a2f642068af085eb1f040588305195a0ff417a8b8f08362baa17ac7c101620bd40dc441b8f8202c45b4840d9a6641e21fec7c1016232b400a850d0f8202c46568b2f03720c141b490e5064a22346dd8b7f020a41e4568436996d232b21a3c3470a8614fc86a4347a242150427443058f820b9461d80b1195a0b942e08504829b453439790ff05560c8c661823d060a053470c432798760abe05982f50f810a0e02085c304c70c9c4ac4041970a14345c8402987e2318c3e091cb05ea1f0463191cb0fd600a4058912f0b0e0104015832300a101063e091cb01621fac014858703ce01040ea81d903a6075c7278d3122b20d1c14188610eda098c4e88be316a62712131c65714e100a633b86431fee026c2f980b1064600a2020c7c123961fac33b86431fee026c2f980b106460bd415780299986184c9008e191a6245646ec80291a364cec828893504c613ec27180410cce195439042af8f820bd415781e71726263c3c383ae85eb0c8c0b18e18855f143416287c111620ebc4c78959170d0a2e93c8ab2820f041c3f48b70820f143408342838506184c8588e4e851328bc2868a3084cf07ac3db87bf048f1c9c825875504ca496c161834f06a60ab40cd8cd70a1a431a116c5790e9e1edc95241e18caa19b20e4c3d511d5029631a80b10be2029492f858507460724302910f048d072633f81c9109242ca0e4c677188a02e474c918d049502962f880a50392099c2c0826f05ea11420e4c679014a45a4058867f0cee18e431a862d0c6e10942f8825b128a0e8c1d082af213e1b4c36a805d03920a3431290a7007210dc8db878f0dda1bd40d1822c839309ac12340a58c6a45f433f86770cf202c42f8825b03920a2c052836900de110c6a380b9214e1b5c37586d3081a0ff4192915b0846073435e8db50d5a179c149805b0d9d072633f85f10b0247f40e481e10512353c713845083c302c42f881e10cee1604622844887fb1b0436841e18c0a0bd20e4c0b1039218140f082f58e1e091a0f0c60503c219dc4a641e1817a15541fe8246839316042f88d4f08a21004387874481631914191809b034a36ec70c80f301621d6c7fb82b50fbe43ac5fc80c50cb6096442d40b19b760c8c70c80f3034a02c46618e4f03fe132a058c0b10cf636ec1918e1901e601fc04d8645039224341d0841b2472401c18691b31ba507266dd83231c3203cc03f81a50c26078471c8d8103920e84015824f0e79078630983231c3202c433d81a50c8a058c47c81e0816319ec6dd83231c3203cc03f86450c6218cc31782f50c262c2c0e483a312ca1e9c058842109f925964b283231c3201fc6dd80f30c5e45f417a81c9074200ac1278613034a1cf68ac873c85eb25946dd83231c3203cc03f809b121a0e8420d923905ea46cc39e42f59b760c8c70c80f300fe24344de86670136106c4b281a502b60bd434a49658c5e45f46dd83231c3203cc0d28cc31c9e132e0fe8d1b142506962658ecb1b760c8c70c80f3121a06942c0837b2471132e765809b064617c46dd8e1901e6132c6c0858b074616520d2cecb03492576127809692b336ec0828b8b2299121624280b092af)) (q (ReplayFast.packedGroup 6 0x36fc38081f5a20a476c7c280c703ea3db212ac175128506a6076873a81ff03b409d8e65016a11540d4408d83223b4409d8e6504b609547bf808d078a0f743c884311ef502360d482551efe096c014803b027639940c88ed1005e14d422a808d016a0f141eb8f7b1f0a03fc982425584b602f4014803b027639940c88ed1005e14d46de85470a96118c1f18f3b1f0607740ce8d491afe05d4798873b187e03cc1be83bc832302f4014803b1b7a36fc91982e10be606447bf90d904f63db20c8c475005202f401d82e12466064412a828389be1cea0c8c1910076012c1b983dd260a417407f869c832300ec18440ed89be00a205ac03b005214d415792db1fc61e8201dc0290a6a05c401d8ed103063cec7988197016a3dec0768f7f01aa06fc380910525b639940c8813b1f010646014803b1da2064405a8f7b01da3dfc79d81831e62065c29a817101aa06fc382876b078e0b8c14190310906109c7be42e3816a3dec0768f7f00763b4479d81831e62065c014853502e203540df8701220a4b6c73286ff216e139c9608358850711548eb8f7c832302d47bd80ed1efe00ec7688f3b03063cc40cb80290a6a05c406a81bf0e0a1dac21281911f021fb41e3848308b20cd47c34191816a3dec0768f7f00763b4479d81831e62065c014853502e203540df8701220a4b6c0c840ed816a3dec01d8ed11e76060c7988197031200a40b88535017a36f46df80ed1cca00d406881bf0e02441403183c5079e3e042318495088a4362076c03b1da2060c798818902e200a405e813b1f02118c1f3812d1e36125407685351b7a36fc21d84451efa15247c184f1097e116c29040b5a57602d2123d0591cc902d605e80b52636399205ac03b1da23cec0c18f31032e00a429a81711efe03540df87050ed61c048828189017a36fc02f80b5110a4b147a787cd237a069c43892a107be34420d3c425087a0a0c24140b586e600ec768818303120f149028e19051100ee01481710a6a021401d8f7b016a399479d82471efe0b8c1e281a70d060dcc425920485c7032c4be83270d7e3e0c38185b0848f00ec95d8f7a834f15548a185528263067c01783d7068e25f4212842b0d723df40aa92c109ce11b40ae40b5816a00a401d8f7b0276153c08ac3e119a502d601d8f7b017a04ec1f7812d048d00ee01d80cd1e7500ee01480b51f02045478d813b007605c429a80bd1cca341c7bf8f3b08e21c0437f910521e6476c0458f85084a118c3a64115816a04c47c040b5834e3c6c05a81151e6200a429a83cf12fa1afc3818167901e3cea08ac12d1cc902d679d807f034e3c6c078803b02e200a429a80bd1b7a36fc05a842501161b2c38181bf033a066c7c18f7908de371c17182e9068204547e2837f09ee0c0205acf3b00fe00ec0b880290a6a02f40b3808b0d8a1b2c3ab8703037e02d40ce819b1f063de42378fff06b633b47be8d2f2629059e218842d1efe059c7be41a7807605c40148535034e12fc7c183991e7611c437f90f3011610942168fff1ef90e6601d8171005214d41d7842501160e6436543af9e6203b40cf803b02e210d404586c502aa054c273903109de3df20d3c03b02e20ebc3658cc701163dfc212842d1efa40c427381671e62067c0d3416788c605c405e8fff1f063cec1b1816709290ebe0b880290a6a0e6638184711e750d1e4be80cb1a09019e732806712fa4a8472f86051da10c9e06a802f12fa1aec35f90f30e06022c6ee880f084a0c9a186c0d50ee244144be92c51da23d3c184c6051ed90bd623788b5035e14ac7be42af817a109421882e11da10a2e88c8e5e81ff03dc07a83731b7a36fc07f4289817a0a847b64247904e0522122c4bf19a23e0a0dcc0bd078e0f547bd8e6500a601c202bc057089506a639d8f7c832304ec732416787ce39920aec6111f0d03fe2cb83be817f10c42cf40bd851605747c18f3b033a06447bf853d08ae091406480bf09061dcc38181bf02ce3c1c79d80ff017a05c40ba8346817f06447bf8431017e3dea0b3c1911efe05747c18f3b0a7a115c12280c9006e05f41448f7b017e4a6c04540bf81fe06447bf80bf084a10ac80f8f7c81ff0574123863f09ce13fc1458247037205c41848f7901fe02f40b3830d1ed605747c181a903223dfc22b80c91eda03747328059055e34020dcc1b91e750a26218929b198d06e60ae8f83033a06447bf853d019206fc0ae8f83033a06447bf853d08ae1bf40dbc78b0a45057612281911efe06e47bd81b71cca22e435d90f302ba331c145415d82ba3b4479d82891e6205cc783824701ea0bd448f428983723dec1228191036e399445c86b90eae0bd41238f7f017a03fc0b4915f051105760dc8f7b048a06440db8e6511721ae43ab82f51e76091c7bf80bd02ea05747988f7d01fe05a42739028808b011408b42f582e206e47bd81911efe06dc7328d07051506e60dc805f05ea450c0a4415d82fa0572182ca951e610bd602f82f52286052a17ac24701f60b8c7bc8f3b02623e0417a817126090bd60cd81911efe2e243808f6d055e0364768428989ce40a47be4247848e0a2a141c4551ef9091e79d81b71cca00bc17a8f81051209140c88f7f0a8a092435d86bf0d8643cc381876b101e3cc41418f7b048e10942158304848f09140c88f7f019202f4868808b09063c1c22a82468507) (q (ReplayFast.packedGroup 6 0x3cea046c067017e3b4405e808d013d014e0038f071f02019c79880e9032e0d840298f7e811b001c15b4067810602f40338f8308d6238a033c0671efe3e0420080071e0e14e40678f3b033a03540df870121923eec78d81ab011a020c05e80c6819f02fc76880671efe01240218f810a72115c04180071e0e02f40b88d55084a10f47bd803f09720f1c06784830ee21d743b183930736136c1b682cd08d20f0c5fb8d14819f019c7bf80d51e75019e05f8ed1017a118421d806702e2027c00e841e80cf039427d80bf1da2033c7c1843b1f02019c7798d5511523cec73283631ef5039605f82691da1033e27c8268817f02fc79d405380a606cc03340bf8092001c783817d265e00da05ac46f06f6473a046c4691ef9022e0038f0703560c1479d4049800e052a01bc08d016a3db40458e65000e3c1c01b80e71e3603a4798808d010a1e6c1e28373077e0eec6e38659236a34c42b58323032500de01b8123009239943cd808b84b60a22024c0b5011900de024808d000e3c1c01b8f7f1f023df4215808b1cca02d605e931a81170f541a34049811a3dfc06780071e0e00dc0248e6501163df42158ddd068e1b241e283d7220a1b841b991431f0a01840868f83003e2c341df83bb09ca3d3c7b685d303e646d4698870d108e0ea2045c06b011901260468f7f000e3c1c02483f31e7604d478d80b51efa0dd4045819921c6431a045c0831efe033c29a853d1f0611ac45a8f3108fa001c7838037017a022c0a88e911ef102d60cc842b0a86431a046cf7f000e3c1c01b8f7b1a0e331c73286c90dc202341e38f81016a12ec087408d9efe3dec66386c50eae341c7328431000e3c1c042808d1f020fac00f873b17f63df4225902917ba245428e818b05ea3e0a05ac0071e0e039c0d2408d998e1b2437080cf097227d400880be80d70f7439d4067817a42d2029c0070986051200fc0bd003e4c6c00f837300a60eec23780bd1eda485415240539efe399406980071e0e00c41e283df07ba018c7c286bf0e06014c06180bd0c220a1c7c340538a6a153c022c0071e0e06cc0d78f1b1e763cc40b98470803f14d47bf80071e0e3dec00f8045032a019c73292db01a61afc381805308ae3e0c0d78f3b1e6205cc0df40539efe399496d86c30ed614d402b8f7d0f4210947b680532061019e0ca8f7b0a6a3dfc0038f0707d61cec7be807b08aa109c79d813501aa431c78d8ed100b601ac0b8847115fe1bfc23c89f10bfa44747c340459ef6001c78384bb1efe3cec06a801f000e3c1c7bd803f0a6a01147c1819d00ce39941f5873b1efa109c8638ed1026a3c6c764817100d5019e29a8066808b007c7bd85351efe011478d81351cca019e02b82831ef9015e96d8fe3118d01162378f7f1e7603540038f071ef600fc05e8ec902e638f4063403b80f611542139004803f001c7838f7b007e3dfc7c084b9078e007c78d80e71e76153c0cc846f06c205cc79881af0075007e7bd8f7f1f020f1c0038f07097200fc2a7846f0366007c2aa8685031a00ee29984e709f2410c7be401f8a9e3cec7bd8f7f1f020f1c0038f070972052c00f891707da3e1433a82e5127d007e0038f07017a05f40b98ed11e62010c04f926700ad001e01d80071ef6011478d80f100ce3dfc157812d1cca007c072406780ce011478d80f1000e3dec0468f81025a39941e7811e80cf118c03383bb00761eca033c0bd007600a424582e11da21afc38180451e3614d479d880f0fb63cc2022c0071ef602347c0803b005214d405e8dbd1b7e011401380f501ee03cc79880ff0232399401a80b51efe04c403386b90d7e42f4381880d048a122c1708f3b101e3b42098c46307ca409a05ac1191cca01140038f7b1b7a36fc05a84590b4e3e1a08cc0451b7a36fc08c8f7f02620fb47c285a702b904c6014808d0a9e11bc6734119808a009c7fd40ff81ee03d401380071ef602347c08dbd1b7e0f141e383cd01fd011608c803b026201147324131811a017c0a4411f807625f4072c91f1da1032e01a8248800f02347c08373000e39941f0812d1e3609140658f7f03722fea065c247000f001c95d8f7e800f001c76880e50052007c212842b1efa020c234903108ea02f47b680c700a70f4c8ac401f811a3e041ea897d0d861dac35f8703019600ec01485350906115c22a8f831efa457c0b38f30800f02347c0803b017a48cc17088a9087a10947bf8f7d08aa014c73280d307aa05d43b8876f220a11e4962806300d23d3c003860504de1044950824d003d014e02980bd07c201c2072c373011a3e0401d80290a6a02f407280f101e63c6c798819f02623b4417088a91efe04ec122811f0de21dac0ba88271cc905d601d88a91efe02f4170808d1f0200a429a80d307aa069a09dc3c507c20f7c7328f8501a6069c3b8910500d20a2c56a413181e23c6c0798f3106e604ec1f083df07b639947c28f7f026205d479d413b81e23c6c0798f31033e03940468f81005214d4122811f21921c040b340ff9efe3e142319026811b0644076808d1ef6014c1b987d5240a17bc2ca408d811a02f4014813b1cca0644768802f019614d46de8dbf01fe3dfc2a384631e763e0c0ce81a91efa116c1b7842d04aa3cc403f82e30b6a0ba40fa876685d30d347be803b081e139c17e909b1ed90b8e065802f04aa3cc403f80bd1b7a) (ReplayFast.packedGroup 6 0x3de41838f6a8047017c0038009017a118c61f8023018e0504033c0491efa06ac94f808a80a740ac35f90c90e0202ac0038f0725763dec01f8009033a02f403183c508c6125c29a81c5069a346c7b64031826a399200fc031001f09248839160801301247be8f83001211547bf800f24fa3dea007cf83003e01247be800908ba3e1c0078f81000e3c1c0298e650062092435d870708a602f425c836f072610b42018ed1152a01f405a40539f06007c0248f7d001211547bf845d1f0e003c7c080071e0e0f9c6698f7b097201140d98cdb187e0fdc3b280271f0a2fb40a3812a808b001c0a2400f9f020f1466980451ef5002600f8f830012003c0298f7e801f003c7c3801f1f0200240b58e6500ce41647bd4067801e3e1c00f8f8100120f14022c3cd07ee3e12004c00f1f0e019c7bc819b003e3e047c180491efa01ec0038f07017a0024732803101a2092404186bb0d7e2cfc87987031eda32240548045035e3b442a28f3104d63dfc0b983490fae3dea004c00f1f0e019c7bc801f1f06001c05e80c5001201fc59f80bf1911002600f8f811f0601247be80071e0e016c0048f1b019e3dfc08a8f7b0972109c05140cf9f02001c783927d07ce3dec25c886a818b3e0c00f800701aa03347bf8ed11eda01f489580bf8366051203fcf83001e3e1c23980671ef2066c00f8f8100923df403d80071e0e02f48cd833121e61bf40548ed100fa01fc0b980b591c63cc203fc19b00923df403d919b21e60cc437e80a91da243743ae8aff171214d47b68f7f08ce415c1f78f8500fe3dea054c19b000e3c1c0be80371ab206f412d8f6d069a0a72041c0590169003e0418ed1006e003c7bd927d1f05020e0078f7b003e3e0c05e8dbd1b7e02a41e280531efe11943eb88a90886020a054c0671ef20a640cd80491efa01ec0038f070152399402c803101a202d683782488153003c7bd81151f05020e19181dd0a92124a007c0671ef20a640cd801f1f0201247be807b000e3c1c25c806b1cca003c02d80091e36023476880830146109c7bf83e710d5028e0248f7d06de001c783803f07261d643af87570d42103c08784e702e205cc8d78f30811b10b466b400f80923df403d801f1f02019c7bc819b053201ac73280071e0e003c0418ed1019a10b496f919a81070f14887400f80923df403d801f1f02019c7bc819b053201ac73280071e0e12e41c2800f01aa03347bf8ed11eda010c82b883f1f0a0f9c3958f4f0b1a30f203fc0491efa0dbc0038f07097200fc6ea83930ae610944388f4e801f01247be807b03360a640358e6506de001c78384b9007e43748cd86e10eba43b41c98425085a3b440218d55146605c412d89f51eda003c6fe81291ed501ae02c83cf01a241bc0654067803e001c0a580071e0e007c7c0806b1ef612e47c180491efa02f40338f8721fa33b4768807f085a335c0748f3080cf001c783806b1ef600fc7c181b5017a019c2328dd91ed601247be82931eda33bc03f807d1e62062c3f08ed10fba10b43d8406ba576019e01b8ed11f0602f403e81b52289014e7c083c5078e334c7bd401f803e3e0a01bc0071e0e05f401b401f80923df403d80071e0e02f48a18f7b007e0dbc0298f7f01aa1154213801f078a0fac1f48e651f0a015c96d90750a6a1ae42b981550eae3d3c17a8f310b823db410680e9032e105455b869b04863daa00fc0bd00a6007c23783bb06fa0124298852880a711bc2a383328093001c78380491e76014c768817d1a2600da029cf3b00d63e0c0ce805308763dfc035806702e2014c21d8f7f1e7601ac7c1853d08ae0354212804902461cec24183eb061a3992035cf3b0092001c783873b26260f141f58f311cca2a5427380b480cf3cec06a8f8300d614f40df40539e76014c7bd80071e0e02f40338f7f01aa020c062845308d63e0c035819d0a7a06fc0b881731aaa027c7988e6500324b6c0b486b909ce06da041c08d000e020c7328d5514663ffc15b408380ce3dfc79d854300ce3dfc0298f7b25b61afc381808d1e76035404180bd008a031a046cf3b00ce3dfc06a80071e0e3e0c0ce853d21ce01ae0298f7b00921c0488292db01de3992033cd130091014e0358049817e3b44024804300a63dec21e83e11b21014e046817106f611a40338f3100a63e0c0d180071e0e03a405f8ed11f0227d436e815502a6139c20e843b1efe0d8479d408d817e3b44024804300a63e0c0338f311f02001c78380bd013e10ec21e8f7f1ef60f1c29c84b9011a136c32e801f01522112046c0071e0e03a43bf9087015227d2029c0071e0e019c79880e9017e3b447c0808d087610f47bf8f7b00a6399406980a90dbd014e04680bf1da2014c04d80071e0e3e0421e8f7b097200fc21d8f7f078e10940338f3101d2028c7a780cf13ea245c37283ed0ec23e142b9839a819f001c78380a982e63cea051c08d017e3b44029809b0611014e00380bf1da2023421e8f7b017a3c1c0338f3101d2109421d8f7f014602740b880531e75028e0038f071f0212e401f83c7008601347328f4f25b61aec383908707362d14088408d88d6001c78380671e6203a405f8ed11f0202f44b58f7b011a028c0508a3302e2007473289f50692107436e80a909ce3332046c0071e0e25ac7bd846b00ce3cc405f8ed11f02023400e8043083a399427383cf152a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c17d803b1cba012c12486b90d761a6438380111e2e0b7409782d91e9a3c047aa82950442004c6ea803080230f1412486bb0e0e1ae485e8d950242004426483df072e3d5a025c035006100ee1ab803b03e225cc0fb898680770f14003858f098600ec0a182dd05b2014c068824906ba1afc7828f6f0e06066c02583e51ee5014e72b8e631cda072c0cd829504421c4438183e51ce6012e3ba8b88807700ec06480d5019a03440dd8e731ca60564025848b014100ee1e2803b0b1e16642d08e7906ba3dda01dc3c5000e04bc0298e5907be39bc0cc805b078a0f942d083b91ce6398c2a28459052e056401d83831a9a39c40568e5a80a70f142c7824906ba1aec38383df07ca16847b8842f1ee5001e2c782031ea639ac068835d0b42001a024c4c304060b1432682fb0cc23d4c0a58e6b0f9e1f4c1ab810500b200cc06882490d621d543669105069e20dc0cd870b08be185a022c03d07da178a01ec03f006e008c101829f1eb63e841ab82fb058a00f4024804500c23c74033813900a63c2a033c2031f42018478e8f5b03e239dc43c82d301a20b141018f5b00ce018c35c90bd0242132447f40678cb2381470183c507aa3a4c7d7406185ba04cc43c405383e2039c10486e9210e12dc0294045858a3e841018f5b098625cc4c381f7008a39dc09c81331e163c7407382090dd2421c4f584c900a705fc0874045858a3e8402f80d1008a01840a18f1d0d7204140cc90bd0242047432582ad209d012614f80371e8100f61018f5b007a0d4c3a887cb0cc2192453e929115e500f61628fa1009239dc09c81331e163c74104819921921c0401e8a010c922a4c0bf8b88807b080c7ad803d14fa07ac579403d9f4239dc09c8f0b02663c7410486e9210e40ac073805b04063d6c01e86490b761f3c3e387170472083c0298a1b105a0aec35185610c42127c47f405382fe3472024cfa104063d6c261805f00b200cc068804502863c7408281990092082c16b8e1f1f523e4c03c829100a6019c57986490e162a4c2ff83d50105019e0e681eb14fa19242dd8877209e1f3c367861d0f12101a029ca010f5219242ff870a8093017c43c8f7514021df43249048808b0b1416e82d91eea49847d4403f806e0a7c01f8fa11f3e03b42f1403f804600dc33287d30eaa01141ab8353053e0bec162803f0bc63ecc09e8137027e3c2c78e8e77041203448648701224205fc2a18470807f0f1433287d30eaa0d4c872819b0f9e1ac438b87c90e4e448430a854308b20a640248d8d007e017441a8ca5101500fe06a803e80930354415882d007f00fc36d404584060a7c38e80ed1eb100de0118179028e0bec14f85bd0b9626041018f5309be3e7c96b88fe804700dc01140438e12256a01bccbf0b822832011c29f040624b438e8723005232fc544829f1ea60bec16283c50b1e008c4dc8aaf0af200dc38a87b70d3208ec30b86b901a64b6c6b590b88047008c506403f95fe1dac28b84828047137c7ac8535058a0f142c780230a2a136c3c186a915ae00de2bc87810e2a3ff411b40238a6a00dc2bc87810e2a08ec03c8059004500de26f8f591eb62b5c25a803187be3d5a011c579124a1e0438a874f0f6e0a4c11d8353069e185c069819b08b22bfa004cd9b2029001e79d8023006e3b44018800700b21262003c00900463dfc29e80d500923df422d819d00f6001c783803f02fe2bfa01fcf6d00863e1c01f8f7b00623a5a021c023006e3b4401f8f7b009e02f46de8dbf05320a4c7bc8f6b1bfa09ac2238355054500fe0188023006e3b440048f7f0a7a01247be8057093100c600480231efe14f406a80491efa116c0038f07078a00c47bd803f06de109c02b84831cca1dc41f5875d24b23e02018c3c5004600dc76880091efe14f40ce80071e0e02f41f08e65003e04ec0b88d64804701141f1804500464aec7bd8009033a01247be80071e0e019c0218ed1019a10b4868808d0d921b1428e90c9042648d402c80311e35010e02180530089019e021804500923df495d8f7b000e3c1c004845b00ce3b44029c049017a36f46df805280cf0dbc21690d12452103a029cc3f06fa0074013846300a6436c3428187077a35fc04e4053888a07746c94043808601247be92bb1ef60dbc00480071e0e3cc427888f70df610141a18425085a0e247688a951cca355415b8a328087001c78392bb1ef600fc00480491efa010c79880e902e613c4029810e8087011495d8f7b001206740248f7d000e3c1c6de8dbf00d614d40468ed100fe03447328f6d008620fc86c827b00cd01fe035804500fe3c6c09a808a811b10b4863408b8a6a008c0248f7d0012116c0ce851b00f6399402c894902e246bc27e84a9187d01fe022806b0a9614d40038f0725763dec01f80491efa02f46de80e71d9202340b88ed1187e009c00e837d077a027c37c809c80d702f4231849680cf061c893404580923df403d92bb1ef6002422d819d00463e040358e6507ce3e040038f0700923df400492bb1ef6019c79880450356146c0248dbd1b7e371c2318c3f07820df46e684fd0431019e074817309e227d4029c6f711ed008e05e80231cca0f9c6ef40238012014c01183c5000e3c1c05e83e308c60f947c08f851f76030c78d8067018d008e95d8f7b1b7a36fc01183d11f0a118c1e085990b3a3e1c1da82990526) (ReplayFast.packedGroup 6 0x20b440c8049004a205441191490a2a141c40e87e3006e20a2024c7c92096079c8f38814801f219c00787c8803f1f243938d8c801f1d0441d914910ca0cec44785150a0e2004446889a801700c433240018002200428a888e800322bc014864302e2029c00580af00ee01ec03c85350d1e000419180191fee46f4024827301f23ccc0c18f091e7e036c0078f990aaa0f1400f81bf1cd21c041f786e113ea3e5a07cc6430d1e00647fb91d68093190c34780191fee01248eb8de08093012403d8075064600648de826d1db101261918019237a09b403b807500923ae206dc68f0032036a024c0190c861a3c7fb804902c62b8c56680db0a99012602484f91b3d036e26e8128809346cc30740198c062fe433c8259047d0006347807b00ea01e40008603227234246ed907b19ba154a007c68f21a61adc06d40018e3603e4024812d09221374347853502e2154477a8019030600041fd8139201900061e28fff000202bc03d80751d9a003c72a401989ba124477a868b032628cc6c980190d1e15440d78713028503e6096804909ba1a3c8de90d30aa204c40c281af01f20f9c0a140f981f21c4a098c68f09ba154418e907d026206245198d930032050c0d987128263229403b807500f23adc57682510c123ad4762859107ca3b0a096c7e5009320ec27081310d1e190c0968049026604d460388a2826b01d403c887b10ea2084434838d0b7e41da099c07700ea109428985090752208c443886d110607e41c581631e5e411c75f40498d1e360c02d88a5026620cc024413380ea01e4410887d04c21c94938404980f214244378891112e193c2fc85b7009104b62708131237a1c6c417812d00f601d442a884f10b2144c26388510872111477241318d1e01d403c831d105e04b442a884f0f5e195402d866d10ba16bc1c69076825b01d403c8743229104a632185c51fee04a44368889110e21d46ba838b0b7e471a094c07b00f2144c434887b239a21f2091c5710cba001a090c67911a1047e8d6828c823300ac93192c88223092c82f807081530be405440df8daa2b4c06f40f78a2a257a054c691015200a2018c11f18f6130c01480f705ca00c408f811118b2192c33087c90f5627a424587ef0d0a166c08c8cfb14b24b2c0e1411f822200c401480f709aa13245fd848b023e17bc1d187a50f32414420c8d4d0a4e031a08fc1c309920b9464b84b7096a45fc67d41118222070c08a84c919f6047697989e6822303dc01882e5004a079c67d922114da044408a84c90c9643dc5f8411598b2144c6134111863a058c1588103831e40bc13790348063130c01480f705ca00c408a82c91116044433087c90f9e412c3d586b1023a040c2458cf91a9a105c04d811f18fe132462e411f87461e94235901d237249d2081c88b0ff22f5401287490c8a079c89e82bd05860a9c25b8c1716f610a433c831d02061fec02884af076e12b208ec2e5002a25545ea8025059e0dc43a44115858200c44f4850705ca04547548660822b045428380290f921eac0e181198f4a46c42008c770e723ac208ac5090a0e03dc01482e50cba31c43318c55183e192c058895513c62bec3308a6302262ee2018c0f700520b9432e80310cc62bec96581110a0e14245318c1f0be6026c24584171a99044664084c918c100c61728031096a141c1648de4806300c43a492f3109900c62ad80f705ca044462c864b0cc200c47f987c9070a079c3d585e882230b9452c92cb19f5043e3ce8932821b3184285893c81ef27a407b864b099200a4172895318f619843e4810d18ea279c9798176821b1eac3d291b108023bac56240ff92aa005207bc94b0a2a316207ac2bf15f503ce7128afa81e319546cb40ef8a6e13a2074c61b01cb051c33040e385ca1982008c5b90021004e009906c816b18a405a405d80ba1ff2065c3cf0195033e2b38904813f21cc04f40c98c8a0de2062c35f1d1d02fe16a836a817b04e471d40b58c6e27e2056c81702bd02ae34780a99b5613843f390d30aa21dec1fd8c9b1d3600648b140a585f2138410b40a38cee089480140138ba61eec4de801320b5028633d80a4813f0354118408d81620092045c7e70051020e11e803c80ff07ac67b925a80d707cc11d878d0e29019e709861480c319e418e91bd0121016e2e981e080a741f4014404b99e60d0400a40498abe17ac2c940458ad2162a01fc33d20d100f61a09212807734645028a8103d62bda01bc5ef0cee191405880910b12005415891f1111900c61728de480470c8c04d80e31985004e2f890c520da015410840118bf20bda003c29f040600ec01e8023006e001c38e8f5b0e4600c496580110aba3fcc2bb864b0f3e1c643968983046e073c12f40119ea60bec1628f5b0026186432585770f3e1e5c38c87b7234e185c008803e80271c2c0098a92807f08ec4c1403d804600dc003803b0e6200f4101802300760a7c50a8f590992285a01ec03b000e00dc01182030986430c30c8de7053e1cc450a84bb1ea604f4780403b9a32001a009c6610f921e5c7a98f5b0afa3fcc17d855d058a00441f68e5c8023163c96d86b90b421a643a58f4c800f080c14f80071e6e008c01b803f000e0d5c1a9874f0ea21f2c330861b0c96004425b88fe8023412c15f8ade800f00f42f183c50bb6163c01f80370046080c14f80450092)) (q (ReplayFast.packedGroup 6 0x3943e48741209645340bf817b248a35dc192823d03ca00ac6e782c92326049c8ab8bb08177079c322807d0176215c40487f300e245340f58181104a00a43128f2911dd01fe28a880301ca00240a3851501f2141c03f850d0a2a1f4c3aa84b10ffe232c491834f06a61ed419583290d5e120422c800080ff17bc2b3802303ce162c1d38645028e01d4155807f0f7a03943e48741022a03f4087407f8cee01cc05087f100fe22fa08ac5ef0ace008c0f3858b0f7a00a403a82ab074e002432280e50f921d048ba80fd0fe2246c82688be81fb19646e7822303ca08f46648325117903e62f785670046079c2c58385028e1454481849b17e61aca011c07501ca1f24825913d17e60b0a004c0fd01f2159c0118009236201d408a86790562372c179905b1ada12b4094903502c624aa094c0750ace008c00491b101f20454179831d1255045607287c92096079c179913d16be144c5ae40fd81fa01d207cc07501f203f601484df0be2207c12d80e50f92412c2b3802303ce0b0c08282bd054e44f42ea83c5028e00c407e807d107a38c454240fd8baa051c32c85f1103e14b46e58567004607f407791b10c8a28246e78101056e24ea07cc031069a17540a3829f0052137c7d940eb943e2e7c550407580521b64075832500ea17bc07c40758cee01d207cc64501ca1f4c3aa8ad90a2a0d3c4748589156103ae36c80eb016205da075c07501d60ac4929817681d7287c8d880eb00ea19dc2f784250a6a191407287d30eaa1f243938ad90a2a2bec83f898d02ee2a843da858904822e7c14f8ab104c207b47c7835306562b042408ce480eb01d456c40e581ca192c57080e50c9603e40a3866513d20394324864b192646c408a40f999224bcc4f740ef83fe45f401240758a0e01d2076c83d106103a689e82c3020a144c0748dbb16ed03a689e89ad057a186c072913d16ce44f40898a3481c70c842c4818d17f224da06dc1e701b61ca44698049242e142411e8c4b1b82104c5bb40db8e661f2c07482bc8003000457f40c180021942057c0010d3d011e23980c0801302bc2b385d501b64abc07182570b0a1a0c3378009028e46c40768223008e475c2d490bf01de03e41739123028103e6345868306c903be4538f9b1f1a3e747d18ed5085a179c62440ed8baa3b4a071c5670baa036c2c2868b255e196472080e305ce2f9a071c5670baa036c0578659255e0ac41778223040203b413a40db8772002406185d50cb219142b383dd015e0f84125839f074a2fdc6e580db1c922c0410f82eb23ee06c4063912d132200a2057c009018617542b386450cb2244c65c82c7073e19f46cd83dd07c2036c7248223228100265eb80af0baa159c32c8b0100120f6c9578d411f4100262ea8fc3076e159c2d691b123ae038c1ee83e10011038e2ea8fc12362159c95785851f7e235c34184271f2a19bc62440098ace17542d68e170c8a1d941ff83a51132002472480db81fa3a92057c0af0bee00c416d40af8ace008c2ea91b1078a15c432c8fcb0b5a011c1dc83b7015e39f47e1845900623f1c1ee92af1f7e235c20f80351f2a0e547e040af87c600c47e340a7869e0cba043c2a9081501ee2f880a10e8d01e60f5808680ef2554618404980f22ffc6328049194200a424382c080eb01dc03a8ca90cae01e45ff85d9254600a203acae90aca01d403d81471692319433891d080eb01d49368a7480f701d453a82c90cc21f248258727058644f40828b8d063a492203ac0751942319407182c080f327dc03d8ca90b9e01e465092c715d101e64fb807b1952173c03c86650f92412c05380af03ce479c57440af814e27dc03d8ca90b9e01e433287c920960094574923f01dd029e03d8ca9014e328c4fb85cf00f219943e786b121e21852053cb490cb2163c4fb807b1952173c03c86650f92412c06d82f3015e2ba40128c650a2a25440588a7523de029a06dcbc315d227dc03d8ca90b9e01e433287d30eaa1f3c38b87c920960d4c1a7819b01b6079c0f5802501df29d463280e3816214544a840db846e44f40e88295067205bc11040af83ce27dc03d8ca90b9e01e433287c920962ba489e8b8d1b820cec1a5407b80f61384014407b80f602bc347805b00ed02be4fb807b0b9a01e40578fb30ba601de03b8ca0815f327c23f89f70b9a02a45e1807922b234c468d852f01de3f5a053cc9d1719023618e91bc80f727dc651807b193e1f9c5a48011194d01ee6518c8509a6329a03ccc65098e321203bcc65009301246548ae900eb4bcc4fb404995d201244fb81f300ea00a425d907d0d4a328a024cbff071a16fc02481e703f229d42b28c330be616fc32183231986184c11e850d193e1a3c8de8c07194e45a40a783b28093190c204804880eb190c66a8049971a00a42b282c10d1e301a01fc2710409008e46c8024803f0c8419e815b007e06340c7903d1c020c4a00cc693257e0d443bb400f8136405a005c10500450006007800105ca22ac0058d74801f22ac00082e5001e002e3d687cb0015003e000800f069a005403d807500f2228c2f686190c3a03943e487d30e4e412c3aa8261105e20ec15f8353057a05fc0f3808d1001003e000800f01c600043258892801f219c007801f063e00040d688a300321a4c450850f110202c4288880080330064431401f800206b43e48741003e) (q (ReplayFast.packedGroup 6 0xb6322912f000600b46f880031bf60b7416286450406096c0018d871b72032c35c86bb0d3243cc7fe8d591ba24674685402d80061a24340864305f64d441b340278c8a118c2c383ba803b015400186450d121a1c10185871aae0ec4221811e802f000c6f4400d93ca0e3c4ea400380ee005c0018697001a005c3138623004e01f492b8cf1003a4022013c003002e37d2001c00d002e191432180030bbe00b467880dd00e200741df400380fa003400b86450c4e188c32185ad000605e4678400381ba01c400e8002801b005c02b80e108c6125402b80e10542191400b8057187e161c97386430e76004c95d809d010e13940bc8db30d0e16540068de3039a366406885471c8e067471b845b01060db400e802708c6016434486812472045c0ab8de31c2a04dc6ae80e7015e24e43058e4c80af005c39d868700ae02042ca405780fa005c39d805f0026191432183a90792139429a81791c6e38fc02b8e2a813b0f641e78e2a810f38a41e88e44810700d40198da881033d84224407d802e4b9a03bc017004319143218178802f01dc00b8081004201f47258e2e80ef00a404380830d02190c26f8cf500ed020e04182a4810f020c01482a509be19143448681118a255405f84891b6e13ac0628527035e01fc95f893a8087191432180428107241c01440618bf232f2020c6e7196d004e0308c0d010e01040418013010619545f7809d0b5e021c58f8c091582272401480410106027c0858923011a32341c092111741027e6048ac1010e2c7c4e481f3005214d4845874f0f6e029c5d0834f06a64a5c30b832d013d027601481a1010501860538061162201040418677005246f41918b5a80c32e8404e8b6d158227242dc8a490082020c0308c11123a22cc2128266813b292456089c908263042046c6790119021e045808280832b040568c090bde029c0208b9b0a262ef2020c68b0cfa02b4604868310c6292402081eb1391010604e868b0cfa02b4604868310c629242f78be11822010428b8b6d1246021c28480bb82c6012204ec68b0cfa02b4604868310c629242f78be1163e27240f5809d0a2e248c08380b38a120122056c0ad1492029c5d080b3045a15e4492874f0f6e0d4c1a786170532027e22c809e816717044e440ad8be62f842898bee814f02a4041409d98222b045b684131491020e5608c1301062d6c6098029158214d41728c11013a00545d080e50f9e1f4c358875506a60d3c30a86170bfa17ec04f409d8d260c8404e922117de079c283802512ae012204ecb1f01ca27243e4904b013a079c0f580250162292204ec6930586243c082924d20d60b02041ce0b181101ee0508693056a273c704887100f501fe13b831880eb44bc18c404d931244f44d4403d88f62a4a01bc5d30caa0682011c0150013196407287c9209619142b38075004619e4158864100fe096c004802503ce0b0c082811b20d6254a004c659004601fc12d80b300120a7c2f780310cf219142b382b10c8200f42c584ed074e00dc0f2804d0956373c0f188f5015a01f42a38eda809b0ac407287d30eaa19cc2568101205e0c5c18e8325014d00de011807f04b6196401b82b904a500de01e802300fe096c004803701d100f6004802300fe096c49085ef0cf219142b386590562190482d8d6d1d5e16042568037013a373c026844f083213ec81986790cb20acc01e407f804603b403f800900ea02ec49085ef0cb2008c01886790c8a159c158864101ca1f243d5904b028e00a406487f101d2079c2c091ab05861874253809d1b9e0134228844f091e118420084fb010617b204ec6790cb2006c0ea82b3013a1144227846109f600f2074c6790c8a159c32c82b10c8217bc2c582b321d21652064c659004619e432285670562190418e803705723fb449b80c8817701fc03a802301ca1f24825802503ce0b0c082856320d60a6a059c2f323dd01fe32c856701de008c41e8645056202cc6e7807f01621592059c1fd0d8d01fe03f8075004a467432c856701de008c41e8645056207f46e781e701ca1f24825893b063644ec0c9407f8cb2159c01182b10c8a19e4077802503fa0024320831502021792011c031004605c400480750ace03943e987550f9e1ac43e4904b028e01fc2f780b3227a079c2c5802901d202ec0f589c9137614d41a98617069e035423b832b0652204400040bb804601fc058885f004601fc058800900ea03943e480b30bde159c825913d03ce162c01480e9053e02ec4028bfd108103a6825914d020a1d0419088c9202e10f4355856e817701fc2f7856700ea03943e4904b016644f40f3858b0f7a008c05883a70c8a196483f81e51b9e29d2059c07f004602c451a807f0bde159c05d81e70b160e9c03a80230162191432c81eb100e02cc45b40bb80ea008c03f80b101ca051c07480bb145d03a607287c920960b0c0828029016217bc32280e90642038c46482f31b4902ee01484250f9e1c5c4d0811304762d7c03988cc80ff01fc03a80e50f92412c01281e7227a2dda03fc07501ca1f24825802503ce44f4004851316d611ec3da899e804701d407287c92096008c01281e7227a0b4428988fa804700244f4807501ca1f2401180090bde159c0f3858b00fe412c1d380bb09da03e2050c0a122e903e62f7856703ce162c3de83a70c8a2e1c4a0850b0cb2) (ReplayFast.packedGroup 6 0x51c07287c90f2e00ac8258f1325d612ec8a68ac88057047456c40198056089c0a380e50f92412c3cb801d005e0e142ba861d057e04146dd8018805f00740178029007200ac11381470e62079c158831b107a00cc00980e50f9e1ac42f9803f049e0194309828d0132024c0348dc925de0a14025805c80d30124283810c80cb00742f9826b15b6114201fc5f300520204056402f805e00e611380e50f9200ac3cb8033002647b408e402f8056089c0a3873101ca1f24979874120960074260800b005d00ce01980198056089c0a3857100721cc44f38515003100e6979802a80670074014809b0646063c2f9848b1a9a0e743e1844c805f07cc4d5402b844e051c07287c90f2e2bec789838501e6079c3d5801d0ab617a40bb401d824606b407287c90f2e051c00e8d191d8d00765438123035a051c07287c90af21e5c68c80f2803348b4474400f95ee2a042098a04801b1a4c19080a5001a0064007802b0ca6007418c82f311c20cfc03f827900e100ae00c800d001e0ea434980a50a6a096c1908171069a05e42f18f451c5a070403486ff21e600ac80b8ee3019a022401c802f1ec602f4741402b84fa3eb200cc00d0d2617c48ba80b1056a020400c807b012a00ac11281de80570bcc088400d89be270c01580a512aa003417288c1197e144c461400d89be270c006802b875645d2006c03309be270c46289551cce122424880a51d960c84006806d044e01d418c858700a247ec01581d903ae074c01f81db0c5a160c030889d0b5a32ea01fc32100a23b2c349806900ca00fc4788f2b09ee018c3238031172a34b457b400d83ce0c6465f8ac703e60032036c4a1197d00ce0b88535069a23141e2869307b601b41f383e504b63d14741879b128e3b8c01980651ec501b63718e2d00da326a05cc4c7002502de349856c815f41ac02440ad863645c2053c679005217cc034400ba27a45340f3800a8007000c071409f8006162204ec003180d021e00187688107000c3ad408180060eb203ec003204501de0018ff680e3000c89b406f80062b9a035c00319d101a60018f2880cb000c13f40638006190202ec1650f25013e00e804f0052000c00a8321004a17bc1d68589120218dc31686350c72251442981e900de485459080b8809f127400e8013009e00a401282e509aa19943e4904b002a028428a88cb00ab2f6c474404f9672007417280250c9a19843e4904b002a2b640e380a10051007600a801d009e19740bc81ad007b2d5401d9220803b00f4014400f80061a4c18f85f3003a003c7fb809b1c3624044f98bf9040e480201ec05505ca1a4c02781ad00262d5432686610f92412c01e8c43003a3a84007403d835a2d5432682e50079015e2838c7480ab013c0d682e516aa0aa432687d1209d013e0d68af6808f2374009404388ea00d62e0801b1df500b62e0806a803f1a4c4e189df003e468a013cd33029900861c68012803b000c37c401b83e61e3200bc1ef0475000e001801b00520f9c00e40038036005c82c86450c864b9c0bc8021003604e400980030c8a1a2434086430d0e38ac0ab802d09ae443c2ca40178026000c3228643004e4b9c0bc8e2b078e38fa001c0170036000c09f8dfa805b133c62b40278036191496c40218c8a190c0b6401d8d022c1a00dc021003a000c3228643004e163c021801b19b237446dc92e921561a6435c8069078a4404016401b80861a1c00186890c8a008402382031aa6006c013801d0c8637dc66c8dd11b724ba403e8e030bc61fd401a83c50c8a44bc2c780030b32381c22c80630d721a6402e8ffd032a0b140958d4b0332361a021c01d00061914021820303aa467412d8d5700aa37dc66c8d0b1be210c41e587908087009c2c78021003a000c32286890c861a1c0238df719b236846dc80330396015c0218e0304b60a340bc91010f8a0cdc1db86b90b7a15cc34c88c113da37c410d804f07ba02dc1d88dfb084a13140e44057800636840108db90396336400e92e90c86011c013858f0c8a178c1e28d3f0d721a6410d859925c1011e0018cd91b4208bc6dc4043804e008400e80030c4e188c2d6887900ae190c322817900061a1c6d0892d09d616f419a8449008e0f746fd40278006191432180268043000c32286430042009e2ed898b1c05008601080030b42380a010c003003a37dc30885a91c0d00760018cd90086009c010801d000637ec6d08df1046a15cc023c6450c864bda010c3db0042009a021c0270c8a190c1f18178805b178c701402780ae1914321889c803b00740408077064a011c0388027002e000c32286810c860f8c01682fb00ca0b944608515008500b632186451316163c311862b028e0bc4460802d19c612e46754081808e01c400186450d12190c34381d31086080c6d88d5314aa051c460810b00a2010a03bc04700e2009c00b86450c8601dc040898b026e163c0164081826e030c34486810c86333c66f8ceb05b206c46e3848d19963a3c0b9884480fb000c1198cd880ef011c082802707c6050a023c0710c8a190c4c58071018616bc01380170006191431386230d02190c1f180770b5a01f40978cd91bf6352c6c38db901a208cc3be8ded008e15446ff83690a7612fc2de8c8a808f1a040da8e8f008d01f60018d2a80ef000c3228ef11a5501c6013800307ca380a02bc0031c05)))) (q (q (ReplayFast.packedGroup 6 0x3c400140ab8342000a054c0ab0005029e0678002814b1eec00140a1803a129204fc71b0005026e26c800281331714001409794d6000a04ac01d2611024e00e8a428123434c001408fa18a000a046cd8f0005022e88f80028113138400140878cd2000a042c68f0005020632a800280ff0074476407b803a244203cc01d16b901d600e8bbc80d700744854063803a2ea2030c01d119d017600e834480af007455840558ba6000a029c5d70005014600e829e809b176400140498cd6000a022c01d1481010600e8bce807f0074516403d803a2d8a01cc053000500c64f380310a1a27fa019c01d040600ec14f8f588063375c00184e113ce3acc001801d006226343f3899d0d1e26ec01c89ad04c60a7c0194039813a49345024033803a0d146b08fa7096a3e92018c003003a1f9c4ce898d0d1e26ec760871b088210dc221808d024226b41a28d6100ee25dc14f873f115a1e1a015c0290027279c0128ad900062ce40098c75006e009e63b801118f5004e00182a90b8225e40f9801b20e600b439a87b718ee1e1430b907d002615f2012c08b0005008e0108cd4803f01b440d401d8152000a00cc0bb24a1005664b8cc10a3232f2007cc47042a2ca2006c003226a1e5c3db868f097a185a002cfef00c5000e0158039000a0094006801d0162026c15580030052003c0f38026801f47e42bd82ed00990036002803d003e0094209801c800b00cc006803100090036341800d0045001e82d8018800b02ec006831d000a18ec31e862f00d50016007803f063a0034002804900c218fc0c78311205e40d42bf80d901ae44b400688d70cf2027c003800d00ea010401e89c71eb90016007803f0cf2027c18e800d000a00543ca818f00f20c748a3903b1bb10016007803f001a0c7431f8051205e40d4913841f12ba40ec001818f000a162a01fc31d001a015c00a80490c7e01748179147031d003e048800d801a00c405d400d9c3600fc18e818f008a00343bc8095011e003c02b8055018d003e007801500a20462022c045010e029c34a4079863a10fa03ac31d017618fc048903500ae235405a40498176012201fc5090a0e00fa031c0fb00c500c6283803080e30f1424140138796004a036c5c7002501a61ea801280cf134400940658b9a004a024c50100910186281804880bb106402440578a4a012202ac527009101462548048809f19dc024402b80561454018404d8b7e004a025c9b5155a2f345b18b5717a100be44a802e807300e428980308007000c65f4045800630ea020c0030ddd00fe0018c20807b000c506403980063132019c003173100c60018c7c8057000c4b1402580063312011c003012e493465f401f80062a2200ec00315f900662f783a10089005627f8048801f0584024400b80c20102004c1050a0e02ba001c0290032000c07f800b003217bc00183a304ba02148d8801f05ca007407287c90f9e1c9c3588023004a07ac13240038032002c00785ef00063ec471c84750cee027c00a80e50f9e1ac44944003801e007c00c800b0bde00c40048015009e1a4c04f80810642000c05e8201016e1bcc5fc8d7a8013002c00480190bde1e8a011c06715f5003e005801f00320074172800f0f920394330864d0939003e393904b00461454533800f02ed008e8258727084a0b9446d896110ee2b148d88c0b02ee01543328c9d242e23f40898909047a3704258401f8032002c17280b10142005407287cf0d62007c56287f70a2a21dc4b0401f8032002c05080228033002c00c80090032007c07287cf0d621f243d582e506ee10a42898c76804b2a1c43b8a828033002c01281e705ca006459492211591006600c800b0cee00548ba802503ce0b9400e8033005600c455e865f0f921c9c82591e711fa01e4515402b8032002c33b801522ea00940f382e5005600c455e8d2d24422c3a019c019001619dc00a9175004a079c00e8a9715f6145c51488e90f9200ac39380ea8033012400c8033002a0034498403380160024059801f989621dc62340198092007c00c850914ad007e49d800b004a005400f84df20b6077a00fc32100a2277c4e18d9309ea063c00f821c805f239c0094019803a002c01280e5009214243a4811301b62eb2007c1eb05860604132400b80160064592400b80160064007800d005e32ba007c01915ee32f400582e5001e00f45128b94805f0064949400b8cba001c01780190016015c024400b802a03943e987550f921d048258019179e2bdc1a7800b064a22345ca402f803226fa015c163006500767608019140a00ac00e83230162009401782b10072058c08140398092007405885090a0e272a017c01d016200940f3802b01ca1f24825899f227a263200ec02b001200bc0128039004a079c01580e50f92412c00e804c807300cc0b188d280670c7417f894e805f00a40fd802b001217bc32e85e105bd00ae00a80290d260b944c6802b0fde0c640f3922109e500ae009804f0b92079c910899c803b03943e786b1028e22cc5054019844e00ac283804901ca1f243cb8019028e00bc0198575097600742bb81e706060c8c1c383910a261eac8258e330646096c5bb8c4b10fe2b241588163057e40bc156824f02120c2a019c513003203943e4904b0c3a156c5ba8515125e2b94835810501e900be00c802b005e144c625402f8032) (ReplayFast.packedGroup 5 0x7e2898074802f022c0514011804a01fa002c01f004a001447e80050062007c0088960800b012c00b8031004a0014017858f064608ac013821501be218a013c017000a02c40128a6c800b0094018800501862d5200bc031002e00340f580510006009c0154017802e236c00fc5150055005e012804b006200140068017003e28ac02282cb146a493445d401f80620034001805103d6249c0138b38802f2a044938b54800b00340028031206e009459c4005804a000c043858f0ae2005c00280290a262c1c2458b28800b003401885590b6607cc0548d21042a07cc2d984b321160012006c00d0061005e2ee8002801b000c006805515f2009454b801115f5003657b80030b5e012400f801700a6287c57c800d0051005e0158021003e000c02485af0ae200cc01d8a1f0f7201a400b401f809a000c00f80530b5e015c56c883915f216943cf87970eaa1edc94b86010c2e17fc1a7835301aa03043b585130a1a01c2026c01f070a2b641c78ac900520a040bb401f803e008456c401f8ae205dc0128ad9003e02e4570401f8006021c024801f010601dc059805d1c41007e0018049075223cc04b8df31f55005e036801f2266005a017c04d0005009e0248015058612dc25d8f590fb23eaa00ac029009216bc39a86b10c2e11d4048400f8a26018a001c0250062000c54b8afb00222be404080ab0051000e0018028800b1c5411b40038156020405a8031004e02ac0408003016a00c400280c31975001601880b5000602ac04082a903e6170493c8014800702d40188089005e17c400280850156000c046862d0c5e079c04c801323ce1cd438b800f1fbe03da007c065016e144c0624005805e00c4002805b001e14342dc8c76801f00bc02d9109004a001411480890f8202c48a58031004a01bc2628f890a1e003a037c50f184d016e00280b5006232c40088cb2800b17c4044802500b6029c047868506e6028448680a50ace016c33d808100de009440f8143024a0012017c0290156000c044862d00fa00c4032802f013e03162dc8c46813f144c009407d80a202247028029000601f44de802f006d01f605a82a9006222ec04f925b08ea1742017c9bd016e0fe41d191b10c7618bc03e802e816b00a401280310156020431780c516aa02d401a40c594da17bc05b87a28187004465e40bf8052000c05f8513164d02fe0148003166502f601a80b5005102ee01087b881530a3c8f3408b811602a2043c0870151012602480a8816f01341874089811200a205ac475013d02a605480288167299402b404b810a00a201bc0851a4a3bfc2a6401d803a012a001c0370005016e02d8002815b)) (q (ReplayFast.packedGroup 4 0x1c007800300aa005c01480150132204a00ac019001e000c02a8005002a2a0a00cc007004a003c00280be802b003c0068031000e000c02a8005247e311c39a86b1008d001e0078029000601540248015000e00da00ac00f0006015400280b11589003e00f80030062012400e800f001200a42838513012211d4010804f0b5e00340048753002a185c192914d057e0b0c13382a70032259c0088b728043000c0248029012211d428385af020a02bc3a9802501290076006801d0061007e0018049001a00c401480430121007605e8c748027012c0564011809601da007cb25009600a40018049001a00c42aa8475002607cc00185af01750026018804b000616bc020800900ea0014007802100a6004404e801c8023000c0208075001e008402980050a2a01ea007c04b001a01040f980030b5e002403a800519aa15f43cf8737001e014c01e809d234a01ea007c00d0082002400185af03e615f43cf8737001e07cc03a8979058604140858dbb0021003e0258041000616bc00681f30afa1e7c39b872d19aa0024212807500a2080c161810b001e00fc04e8060801f000c03a826501363cdc0338ce08013010403a800f0042003401881f30046007c03c851500d6000c2d7857d0f3e1cdc00482c2801f000c03a800500a6003a00bc025002d) (q (ReplayFast.packedGroup 2 0x1cc0018049006600442898c468003003c65d800b0062003c00681f318ee002402c80030b5e006c01a87150e9e1edc0698237069e0d4c94b82970336151422c85150001002e003800b0986004c0068005002b003c018802d1975002e0448031001a00b4003800f002639d4049800b1d15003e0178007800a) (ReplayFast.packedGroup 1 0xe00e40028001002a0032000c05f000e00e40028c7701ee003c0008c770016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34436 : (runProg 6 (evenMask 217) (s34436,get4 s34436 0) p34436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h56 h63 h64 h76 h80 h84 h87 h90 h99 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s34436 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4119 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5178 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,Z5691,Z1871,Z1871⟩,⟨(R u56 Z2832 56),(R Z6524 u24 24),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4551 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R (R Z5302 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u56 Z2049 56),(R (R Z5792 u107 107) u117 117),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3200 126),Z6859,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4969 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5420,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2345 u110 110),(R Z6042 u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3471,(R Z7084 u24 24),Z3471,Z3471⟩⟩,⟨⟨(R u46 Z670 46),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u65 Z1703 65),(R Z5546 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,(R Z6296 u80 80),Z2602,Z2602⟩,⟨Z3727,(R Z7593 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4211,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,(R Z5212 u106 106),Z943,Z943⟩,⟨(R Z1921 u117 117),(R Z5715 u106 106),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6588,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z296,(R (R Z4671 u63 63) u127 127),Z296,Z296⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z5339 u63 63) u90 90) u127 127),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2095 57),(R (R Z5827 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3322,Z6893,Z3322,Z3322⟩⟩,⟨⟨(R Z518 u12 12),Z5000,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u126 Z1542 126),(R Z5454 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2423,(R Z6112 u80 80),Z2423,Z2423⟩,⟨Z3522,Z7281,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5105 u84 84) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R (R Z5597 u63 63) u127 127),Z1744,Z1744⟩,⟨(R u99 Z2649 99),(R Z6358 u24 24),(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3784,(R (R Z7695 u24 24) u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4332 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,(R (R Z5246 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1962,Z5741,Z1962,Z1962⟩,⟨(R u121 Z2964 121),Z6688,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4914 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5362 u63 63) u90 90) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2210 u35 35),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3357,Z6926,Z3357,Z3357⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z5020 u63 63) u106 106) u127 127),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1591,Z5481,Z1591,Z1591⟩,⟨(R u46 Z2467 46),Z6172,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3591,(R (R Z7442 u24 24) u80 80),Z3591,Z3591⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5129 u84 84) u107 107),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R Z5619 u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨(R u56 Z2679 56),Z6416,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3833,(R Z7757 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4405 u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5272 u106 106),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R (R Z5764 u106 106) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6805,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4941 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1377,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1377,Z1377⟩,⟨(R u76 Z2287 76),Z5996,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3415,(R Z6999 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z632,(R (R (R Z5053 u63 63) u117 117) u127 127),Z632,Z632⟩,⟨(R Z1653 u80 80),Z5514,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2521 57),Z6232,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3641,(R Z7529 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5152 u84 84) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1848 99),(R (R Z5662 u63 63) u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6484,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4152 u84 84) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5186 u63 63) u84 84) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1879,(R (R Z5697 u63 63) u127 127),Z1879,Z1879⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6532 u24 24),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨Z268,(R (R Z4575 u106 106) u117 117),Z268,Z268⟩,⟨Z1126,(R (R Z5312 u63 63) u127 127),Z1126,Z1126⟩,⟨Z2061,(R (R Z5798 u107 107) u117 117),Z2061,Z2061⟩,⟨(R u126 Z3206 126),Z6879,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z450,(R (R Z4978 u63 63) u127 127),Z450,Z450⟩,⟨Z1485,Z5424,Z1485,Z1485⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6056,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3495,Z7112,Z3495,Z3495⟩⟩,⟨⟨Z695,(R (R Z5083 u84 84) u90 90),Z695,Z695⟩,⟨Z1723,Z5559,Z1723,Z1723⟩,⟨Z2610,(R (R Z6308 u24 24) u80 80),Z2610,Z2610⟩,⟨Z3742,Z7628,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4223,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z5216,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u46 Z1926 46),Z5725,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2952 121),Z6614,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4717 u63 63) u117 117) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1239 57),(R Z5345 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),(R (R Z5837 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,Z6898,Z3326,Z3326⟩⟩,⟨⟨Z531,Z5005,Z531,Z531⟩,⟨Z1555,(R (R Z5463 u63 63) u127 127),Z1555,Z1555⟩,⟨(R (R Z2448 u107 107) u127 127),Z6124,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3530,(R Z7295 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z725 7),(R Z5110 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1759 u106 106),Z5603,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u99 Z2658 99),Z6370,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3801,(R Z7703 u24 24),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4348,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,(R (R Z5257 u63 63) u127 127),Z1046,Z1046⟩,⟨(R Z1971 u110 110),(R Z5748 u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3020 57),Z6704,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z334,(R Z4919 u84 84),Z334,Z334⟩,⟨Z1360,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1360,Z1360⟩,⟨Z2245,Z5964,Z2245,Z2245⟩,⟨Z3375,(R (R Z6936 u28 28) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5027 u107 107),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5487 u63 63) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2488,Z6188,Z2488,Z2488⟩,⟨Z3611,(R Z7484 u80 80),Z3611,Z3611⟩⟩,⟨⟨Z811,(R (R (R Z5137 u63 63) u84 84) u127 127),Z811,Z811⟩,⟨Z1830,Z5636,Z1830,Z1830⟩,⟨(R u56 Z2683 56),Z6436,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3859,(R Z7765 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4471,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1104,(R Z5277 u107 107),Z1104,Z1104⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5769 u106 106),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z3115,Z6823,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1386,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1386,Z1386⟩,⟨(R u46 Z2299 46),Z6012,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3424,Z7034,Z3424,Z3424⟩⟩,⟨⟨Z647,(R Z5060 u84 84),Z647,Z647⟩,⟨(R Z1657 u80 80),Z5521,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2541 121),Z6244,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3666,Z7566,Z3666,Z3666⟩⟩,⟨⟨Z873,(R (R Z5158 u84 84) u107 107),Z873,Z873⟩,⟨(R u99 Z1852 99),(R Z5666 u106 106),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6494 u24 24) u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4185 u63 63) u84 84) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z922,(R Z5194 u90 90),Z922,Z922⟩,⟨Z1894,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1894,Z1894⟩,⟨(R u56 Z2884 56),(R Z6556 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z288,(R Z4591 u107 107),Z288,Z288⟩,⟨(R u7 Z1143 7),(R Z5320 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2074,(R (R (R Z5806 u63 63) u107 107) u127 127),Z2074,Z2074⟩,⟨(R u126 Z3303 126),Z6885,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z464 u12 12),Z4986,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1496,Z5431,Z1496,Z1496⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6068,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3503,Z7170,Z3503,Z3503⟩⟩,⟨⟨(R Z703 u110 110),(R Z5091 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1732,Z5570,Z1732,Z1732⟩,⟨Z2620,(R Z6328 u80 80),Z2620,Z2620⟩,⟨Z3756,(R Z7639 u24 24),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4252 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z974,Z5228,Z974,Z974⟩,⟨Z1937,Z5730,Z1937,Z1937⟩,⟨(R u121 Z2956 121),Z6656,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4732 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2143 46),(R (R Z5846 u63 63) u127 127),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3335,(R Z6902 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5011 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1564,(R Z5467 u106 106),Z1564,Z1564⟩,⟨(R (R Z2452 u107 107) u127 127),Z6136,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3564,(R Z7322 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z748 71),(R Z5120 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1763 u106 106),(R Z5609 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2667 56),Z6392,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3820,(R Z7727 u24 24),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4379,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1070 u87 87),Z5262,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z1976 u110 110),(R (R Z5754 u106 106) u107 107),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3033 57),Z6713,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4926,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1368,(R (R Z5376 u90 90) u106 106),Z1368,Z1368⟩,⟨Z2253,(R Z5972 u80 80),Z2253,Z2253⟩,⟨Z3382,(R Z6961 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z620,(R (R Z5035 u63 63) u127 127),Z620,Z620⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5492,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6200,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3616,Z7500,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z825 1),(R Z5142 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1834,(R Z5643 u117 117),Z1834,Z1834⟩,⟨Z2690,(R Z6450 u24 24),Z2690,Z2690⟩,⟨Z3863,Z7810,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4509 u63 63) u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1109,(R Z5288 u117 117),Z1109,Z1109⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z5775 u106 106) u117 117),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z3120,(R Z6833 u24 24),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z415 65),Z4955,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1393,Z1393⟩,⟨Z2310,Z6022,Z2310,Z2310⟩,⟨Z3430,Z7055,Z3430,Z3430⟩⟩,⟨⟨Z652,(R Z5066 u84 84),Z652,Z652⟩,⟨(R u1 Z1668 1),Z5535,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2560,Z6260,Z2560,Z2560⟩,⟨Z3691,(R Z7580 u24 24),Z3691,Z3691⟩⟩,⟨⟨Z878,(R Z5165 u84 84),Z878,Z878⟩,⟨Z1858,(R Z5672 u107 107),Z1858,Z1858⟩,⟨(R u126 Z2816 126),(R Z6502 u24 24),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4195,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R Z5201 u90 90),Z938,Z938⟩,⟨Z1899,(R Z5710 u106 106),Z1899,Z1899⟩,⟨(R u57 Z2939 57),(R Z6568 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z292,(R Z4636 u117 117),Z292,Z292⟩,⟨(R u7 Z1149 7),(R Z5327 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z5817,Z2083,Z2083⟩,⟨Z3318,Z6889,Z3318,Z3318⟩⟩,⟨⟨Z493,(R Z4993 u107 107),Z493,Z493⟩,⟨(R u126 Z1530 126),(R Z5444 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u46 Z2370 46),Z6092,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3515,Z7213,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z710 7),(R Z5097 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1737,(R (R Z5586 u63 63) u127 127),Z1737,Z1737⟩,⟨(R u99 Z2645 99),(R Z6342 u80 80),(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3778,Z7674,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4309 u63 63) u90 90) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z995 u24 24) u28 28),(R Z5238 u107 107),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z1953,(R Z5734 u117 117),Z1953,Z1953⟩,⟨(R u121 Z2960 121),Z6668,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4910 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1280 121),(R Z5355 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,Z5855,Z2151,Z2151⟩,⟨Z3351,(R Z6921 u24 24),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z586 76),(R Z5015 u106 106),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1579 u63 63),(R (R (R Z5472 u63 63) u106 106) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2459,Z6160,Z2459,Z2459⟩,⟨Z3572,(R Z7409 u80 80),Z3572,Z3572⟩⟩,⟨⟨Z774,(R Z5125 u84 84),Z774,Z774⟩,⟨(R u99 Z1797 99),(R (R Z5613 u106 106) u117 117),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u56 Z2673 56),(R Z6406 u24 24),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3828,(R Z7739 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4387 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5268 u106 106) u107 107),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u7 Z1987 7),(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3059 121),(R Z6753 u24 24),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4933 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),Z1373,Z1373⟩,⟨(R Z2264 u12 12),(R Z5986 u24 24),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3388,(R Z6986 u24 24),Z3388,Z3388⟩⟩,⟨⟨Z626,(R (R Z5041 u63 63) u127 127),Z626,Z626⟩,⟨Z1639,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1639,Z1639⟩,⟨(R u57 Z2509 57),Z6220,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3632,(R Z7518 u24 24),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1838,(R Z5654 u107 107),Z1838,Z1838⟩,⟨Z2706,Z6464,Z2706,Z2706⟩,⟨Z3875,Z7844,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4524,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1115,(R Z5294 u117 117),Z1115,Z1115⟩,⟨Z2041,(R (R Z5784 u106 106) u117 117),Z2041,Z2041⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6838 u24 24),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4959,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1439 76),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2336,Z6032,Z2336,Z2336⟩,⟨Z3446,(R Z7070 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z657,(R (R Z5073 u84 84) u90 90),Z657,Z657⟩,⟨(R u65 Z1695 65),(R (R Z5542 u106 106) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2584 u58 58),Z6280,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3708,(R Z7588 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z882,(R Z5172 u84 84),Z882,Z882⟩,⟨Z1862,(R Z5678 u107 107),Z1862,Z1862⟩,⟨(R u56 Z2826 56),(R Z6516 u24 24),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4120 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5181 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1873,(R (R Z5692 u63 63) u127 127),Z1873,Z1873⟩,⟨Z2837,(R Z6526 u24 24),Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4559 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1123,(R (R Z5306 u63 63) u127 127),Z1123,Z1123⟩,⟨Z2052,(R Z5794 u107 107),Z2052,Z2052⟩,⟨(R u126 Z3201 126),Z6861,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z436,(R Z4970 u107 107),Z436,Z436⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5421 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2346 u110 110),(R Z6044 u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3472,Z7093,Z3472,Z3472⟩⟩,⟨⟨Z683,(R (R (R Z5079 u84 84) u90 90) u107 107),Z683,Z683⟩,⟨(R u65 Z1704 65),(R (R Z5547 u106 106) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,(R Z6300 u80 80),Z2605,Z2605⟩,⟨Z3730,(R Z7594 u28 28),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4215 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,(R Z5213 u107 107),Z958,Z958⟩,⟨(R Z1923 u117 117),(R (R (R Z5716 u63 63) u106 106) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2949 121),Z6592,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z297,(R (R Z4691 u63 63) u127 127),Z297,Z297⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5341 u90 90),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u57 Z2097 57),(R (R Z5831 u63 63) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3323,Z6895,Z3323,Z3323⟩⟩,⟨⟨Z519,(R (R Z5001 u63 63) u127 127),Z519,Z519⟩,⟨(R u126 Z1546 126),Z5456,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2425 u63 63),Z6114,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3524,Z7285,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),(R Z5107 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1750,(R Z5598 u106 106),Z1750,Z1750⟩,⟨(R u99 Z2651 99),(R Z6360 u24 24),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3786,(R (R Z7696 u24 24) u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4340,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1034,Z5247,Z1034,Z1034⟩,⟨Z1963,(R (R Z5742 u63 63) u127 127),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6692,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4915 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5363 u90 90) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2242,(R (R Z5868 u63 63) u127 127),Z2242,Z2242⟩,⟨Z3359,Z6930,Z3359,Z3359⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5021 u107 107),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1600 u87 87),Z5483,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u46 Z2469 46),(R Z6176 u80 80),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3594,(R (R Z7451 u28 28) u80 80),Z3594,Z3594⟩⟩,⟨⟨Z782,(R Z5132 u84 84),Z782,Z782⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R Z5631 u63 63) u127 127),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨Z2680,Z6420,Z2680,Z2680⟩,⟨Z3835,(R Z7761 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4408 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5273 u106 106) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5766 u106 106),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6807 u24 24),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4942 u90 90) u106 106),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1379,(R Z5390 u90 90),Z1379,Z1379⟩,⟨(R u76 Z2288 76),Z5998,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3417,Z7014,Z3417,Z3417⟩⟩,⟨⟨Z635,(R (R Z5056 u63 63) u127 127),Z635,Z635⟩,⟨Z1654,Z5516,Z1654,Z1654⟩,⟨(R u57 Z2524 57),(R Z6234 u80 80),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3661,Z7544,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5153 u84 84) u106 106) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1849 99),(R (R Z5663 u106 106) u107 107),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6486,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4165 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z917,Z917⟩,⟨Z1885,Z5700,Z1885,Z1885⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6536 u28 28),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z269,(R (R Z4576 u106 106) u117 117),Z269,Z269⟩,⟨Z1127,(R (R Z5317 u90 90) u106 106),Z1127,Z1127⟩,⟨Z2067,(R Z5800 u107 107),Z2067,Z2067⟩,⟨(R u126 Z3208 126),Z6880,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z459,Z4980,Z459,Z459⟩,⟨Z1487,Z5426,Z1487,Z1487⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6058 u24 24),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3498,(R Z7126 u24 24),Z3498,Z3498⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5086 u84 84) u90 90),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1724,(R Z5562 u117 117),Z1724,Z1724⟩,⟨Z2611,(R (R Z6312 u28 28) u80 80),Z2611,Z2611⟩,⟨Z3750,Z7632,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4229,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5221 u63 63) u127 127),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1928,Z5726,Z1928,Z1928⟩,⟨(R u121 Z2953 121),Z6622,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1242 57),(R Z5346 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R Z5839 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3327,Z6899,Z3327,Z3327⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z5006,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1556,(R (R Z5464 u106 106) u107 107),Z1556,Z1556⟩,⟨(R Z2449 u107 107),(R Z6126 u24 24),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3531,(R (R Z7297 u28 28) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5111 u84 84) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1760 u106 106),(R Z5604 u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u99 Z2659 99),Z6380,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3803,(R Z7708 u24 24),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4356 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1047,(R Z5258 u106 106),Z1047,Z1047⟩,⟨(R Z1972 u110 110),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3021 57),Z6708,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2247,Z5966,Z2247,Z2247⟩,⟨Z3376,(R Z6937 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R (R Z5028 u63 63) u107 107) u127 127),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1605 u87 87) u127 127),Z5488,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2497,(R Z6190 u24 24),Z2497,Z2497⟩,⟨Z3613,(R Z7486 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5138 u84 84) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,(R (R Z5637 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u56 Z2684 56),Z6440,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3860,(R Z7768 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4473 u106 106),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1105,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R (R Z5770 u106 106) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3117,(R (R Z6829 u24 24) u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u1 Z396 1),Z4952,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1389,(R Z5397 u90 90),Z1389,Z1389⟩,⟨(R u46 Z2300 46),Z6014,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3425,Z7037,Z3425,Z3425⟩⟩,⟨⟨Z649,(R Z5062 u84 84),Z649,Z649⟩,⟨(R Z1658 u80 80),(R Z5522 u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2542 121),Z6248,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,(R Z7568 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z875,(R (R Z5159 u84 84) u107 107),Z875,Z875⟩,⟨(R u99 Z1853 99),(R (R Z5668 u106 106) u117 117),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6496 u24 24) u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z924,(R Z5195 u90 90),Z924,Z924⟩,⟨Z1895,(R (R Z5707 u63 63) u127 127),Z1895,Z1895⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z6560 u28 28),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨Z289,(R (R (R Z4619 u63 63) u107 107) u127 127),Z289,Z289⟩,⟨(R u7 Z1145 7),(R Z5321 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2078,(R (R (R Z5810 u63 63) u107 107) u127 127),Z2078,Z2078⟩,⟨(R u126 Z3306 126),(R Z6886 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4990 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1497,(R Z5433 u106 106),Z1497,Z1497⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6080,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3505,(R Z7173 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5092 u84 84) u106 106),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1734,(R (R Z5571 u63 63) u127 127),Z1734,Z1734⟩,⟨(R Z2634 u35 35),(R Z6332 u80 80),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3763,(R Z7641 u24 24),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4260 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,Z5229,Z980,Z980⟩,⟨(R u46 Z1939 46),(R (R Z5731 u63 63) u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2957 121),Z6660,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4904 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1276 121),(R Z5352 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2145,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2145,Z2145⟩,⟨Z3337,Z6915,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5012 u106 106) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1574,(R Z5468 u106 106),Z1574,Z1574⟩,⟨(R (R Z2453 u107 107) u127 127),Z6138,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3566,Z7337,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z749 71),(R Z5121 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1764 u106 106),(R Z5610 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2670,Z6394,Z2670,Z2670⟩,⟨Z3823,(R Z7728 u24 24),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4380,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5263,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1977,(R (R Z5755 u106 106) u107 107),Z1977,Z1977⟩,⟨(R u57 Z3034 57),(R Z6720 u24 24),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4927 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1369,(R (R Z5377 u90 90) u106 106),Z1369,Z1369⟩,⟨Z2254,Z5976,Z2254,Z2254⟩,⟨Z3384,Z6976,Z3384,Z3384⟩⟩,⟨⟨Z621,Z5036,Z621,Z621⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5493 u63 63) u127 127),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6204,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3617,(R (R Z7512 u24 24) u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z840 65),(R Z5143 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,(R Z5648 u117 117),Z1835,Z1835⟩,⟨Z2694,(R Z6452 u24 24),Z2694,Z2694⟩,⟨Z3864,Z7813,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4511 u63 63) u127 127),Z194,Z194⟩,⟨Z1112,Z5290,Z1112,Z1112⟩,⟨(R u71 Z2023 71),(R Z5777 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3121,(R Z6834 u24 24),Z3121,Z3121⟩⟩,⟨⟨(R u65 Z418 65),(R Z4956 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1426 76),(R Z5403 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2321 u61 61),Z6024,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3441,Z7056,Z3441,Z3441⟩⟩,⟨⟨Z653,(R Z5067 u84 84),Z653,Z653⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5536,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2576,Z6264,Z2576,Z2576⟩,⟨Z3692,(R Z7583 u24 24),Z3692,Z3692⟩⟩,⟨⟨Z879,(R Z5166 u84 84),Z879,Z879⟩,⟨Z1859,(R Z5673 u107 107),Z1859,Z1859⟩,⟨(R u126 Z2818 126),(R Z6504 u24 24),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4196,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R Z5202 u90 90),Z940,Z940⟩,⟨Z1902,(R Z5711 u106 106),Z1902,Z1902⟩,⟨(R u57 Z2941 57),Z6572,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z293,(R (R Z4647 u63 63) u127 127),Z293,Z293⟩,⟨Z1222,(R (R Z5330 u90 90) u106 106),Z1222,Z1222⟩,⟨(R u57 Z2086 57),(R Z5819 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,(R Z6890 u24 24),Z3319,Z3319⟩⟩,⟨⟨Z512,Z4994,Z512,Z512⟩,⟨(R u126 Z1535 126),Z5447,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2401,Z6100,Z2401,Z2401⟩,⟨Z3517,(R Z7217 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z713 7),(R Z5100 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1738,Z5587,Z1738,Z1738⟩,⟨Z2646,(R Z6348 u80 80),Z2646,Z2646⟩,⟨Z3780,(R (R Z7689 u24 24) u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z996 u24 24) u28 28),Z5240,(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z1954,Z5736,Z1954,Z1954⟩,⟨(R u121 Z2961 121),Z6672,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4911 u84 84) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1296,(R Z5356 u90 90),Z1296,Z1296⟩,⟨(R u46 Z2154 46),(R (R Z5856 u63 63) u127 127),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3352,(R Z6922 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z587 76),(R Z5016 u106 106),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1580,(R Z5473 u107 107),Z1580,Z1580⟩,⟨Z2461,Z6162,Z2461,Z2461⟩,⟨Z3574,(R (R Z7413 u28 28) u80 80),Z3574,Z3574⟩⟩,⟨⟨Z778,(R (R (R Z5126 u63 63) u84 84) u127 127),Z778,Z778⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),(R Z5615 u106 106),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨Z2675,(R Z6408 u24 24),Z2675,Z2675⟩,⟨Z3829,(R Z7743 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4392,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z5269 u106 106),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z5761 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6768 u24 24),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4936 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1374,(R (R Z5382 u90 90) u107 107),Z1374,Z1374⟩,⟨(R Z2268 u12 12),(R Z5988 u24 24),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3390,(R Z6988 u24 24),Z3390,Z3390⟩⟩,⟨⟨Z628,Z5045,Z628,Z628⟩,⟨Z1641,Z5509,Z1641,Z1641⟩,⟨(R u57 Z2512 57),Z6224,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3633,(R Z7520 u24 24),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5149 u84 84) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1845 99),Z5655,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6472,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3881,Z7846,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4531,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1116,(R (R Z5297 u63 63) u127 127),Z1116,Z1116⟩,⟨(R u56 Z2042 56),(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3195 126),(R Z6844 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4962 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2339,Z6036,Z2339,Z2339⟩,⟨Z3449,(R (R Z7072 u28 28) u80 80),Z3449,Z3449⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z5075 u84 84) u90 90),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5543 u106 106),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6284,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3713,(R Z7589 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z887,(R Z5173 u84 84),Z887,Z887⟩,⟨Z1863,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1863,Z1863⟩,⟨(R u56 Z2828 56),(R Z6518 u24 24),(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4124 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1876,Z5693,Z1876,Z1876⟩,⟨(R Z2851 u63 63),(R Z6528 u24 24),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z247,(R Z4560 u106 106),Z247,Z247⟩,⟨Z1124,(R Z5308 u117 117),Z1124,Z1124⟩,⟨Z2057,(R (R (R Z5795 u63 63) u107 107) u127 127),Z2057,Z2057⟩,⟨(R u126 Z3203 126),Z6874,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z440,Z4971,Z440,Z440⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5422 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6048,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3475,(R Z7096 u24 24),Z3475,Z3475⟩⟩,⟨⟨Z684,(R (R Z5081 u84 84) u90 90),Z684,Z684⟩,⟨Z1712,(R Z5549 u106 106),Z1712,Z1712⟩,⟨Z2607,(R Z6304 u80 80),Z2607,Z2607⟩,⟨Z3732,(R Z7595 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4216 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5214,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1924,(R Z5718 u107 107),Z1924,Z1924⟩,⟨(R u121 Z2950 121),Z6596,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z298,(R (R Z4707 u63 63) u127 127),Z298,Z298⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5342 u90 90) u106 106),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2099 57),(R Z5833 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3324,Z6896,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z520 76),(R Z5002 u106 106),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1553,Z5457,Z1553,Z1553⟩,⟨Z2429,Z6120,Z2429,Z2429⟩,⟨Z3527,Z7290,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z722 7),(R Z5108 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1754,Z5601,Z1754,Z1754⟩,⟨(R u99 Z2655 99),(R Z6364 u28 28),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3789,(R Z7697 u24 24),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4341,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1038,(R Z5248 u106 106),Z1038,Z1038⟩,⟨Z1966,Z5745,Z1966,Z1966⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6694,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4916 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,(R Z5366 u90 90),Z1341,Z1341⟩,⟨Z2243,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2243,Z2243⟩,⟨Z3372,Z6931,Z3372,Z3372⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5022 u107 107),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5484 u117 117),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2472,Z6180,Z2472,Z2472⟩,⟨Z3609,(R Z7466 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R Z783 u12 12),(R Z5133 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1818,Z5632,Z1818,Z1818⟩,⟨Z2681,Z6428,Z2681,Z2681⟩,⟨Z3854,(R Z7763 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4419 u63 63) u127 127),Z164,Z164⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5275 u106 106),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R (R (R Z5767 u63 63) u106 106) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6808 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R Z4945 u90 90),Z387,Z387⟩,⟨Z1381,(R (R Z5393 u90 90) u117 117),Z1381,Z1381⟩,⟨(R (R Z2289 u106 106) u107 107),Z6000,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3420,Z7023,Z3420,Z3420⟩⟩,⟨⟨Z641,(R Z5058 u84 84),Z641,Z641⟩,⟨(R Z1655 u80 80),(R Z5517 u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2525 57),(R Z6236 u80 80),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3663,Z7555,Z3663,Z3663⟩⟩,⟨⟨Z859,(R (R Z5155 u84 84) u106 106),Z859,Z859⟩,⟨(R u99 Z1850 99),(R Z5664 u106 106),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2732,Z6488,Z2732,Z2732⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4172 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z919,(R (R (R Z5192 u63 63) u84 84) u127 127),Z919,Z919⟩,⟨Z1888,(R (R Z5701 u63 63) u127 127),Z1888,Z1888⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6548 u28 28),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z270,(R Z4584 u106 106),Z270,Z270⟩,⟨Z1128,(R (R Z5318 u90 90) u107 107),Z1128,Z1128⟩,⟨Z2069,(R (R (R Z5801 u63 63) u107 107) u127 127),Z2069,Z2069⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6883,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4981 u106 106),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1490,(R Z5427 u117 117),Z1490,Z1490⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6060 u24 24),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3500,Z7158,Z3500,Z3500⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1726,(R (R Z5565 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2612,(R Z6316 u80 80),Z2612,Z2612⟩,⟨Z3752,(R (R Z7633 u24 24) u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z35,Z4231,Z35,Z35⟩,⟨(R (R Z969 u67 67) u87 87),Z5222,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1931,Z5727,Z1931,Z1931⟩,⟨(R u121 Z2954 121),Z6624,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1245 57),(R Z5347 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5841,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3331,Z6900,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z574 76),Z5007,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1558,(R Z5465 u106 106),Z1558,Z1558⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6128 u24 24),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3534,(R Z7298 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1761,(R (R Z5607 u63 63) u127 127),Z1761,Z1761⟩,⟨Z2661,Z6384,Z2661,Z2661⟩,⟨Z3805,(R Z7710 u24 24),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4365 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,Z5260,Z1049,Z1049⟩,⟨(R Z1974 u110 110),(R (R Z5752 u63 63) u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3022 57),Z6710,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4921 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),(R (R Z5374 u90 90) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2248,Z5968,Z2248,Z2248⟩,⟨Z3378,(R Z6940 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z599,Z5029,Z599,Z599⟩,⟨Z1606,Z5489,Z1606,Z1606⟩,⟨(R Z2501 u110 110),(R Z6192 u24 24),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3614,(R Z7490 u24 24),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5139 u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1832,Z5638,Z1832,Z1832⟩,⟨(R u56 Z2685 56),Z6444,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3861,Z7792,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4475 u106 106),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1106,Z5285,Z1106,Z1106⟩,⟨(R u71 Z2019 71),(R Z5772 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3118,(R Z6830 u24 24),Z3118,Z3118⟩⟩,⟨⟨(R u1 Z398 1),Z4953,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,(R Z5398 u90 90),Z1390,Z1390⟩,⟨(R u46 Z2302 46),Z6016,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3427,(R Z7038 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z650,(R (R Z5063 u84 84) u106 106),Z650,Z650⟩,⟨Z1659,(R (R Z5531 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R Z6252 u24 24),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3689,(R (R Z7578 u24 24) u28 28),Z3689,Z3689⟩⟩,⟨⟨Z876,(R (R Z5163 u84 84) u107 107),Z876,Z876⟩,⟨(R u99 Z1854 99),(R Z5670 u106 106),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6498 u24 24),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4191 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,(R (R Z5198 u90 90) u106 106),Z926,Z926⟩,⟨Z1897,(R (R Z5708 u106 106) u107 107),Z1897,Z1897⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R Z6562 u28 28),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z290,Z4624,Z290,Z290⟩,⟨(R u7 Z1146 7),(R (R Z5323 u90 90) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u120 120),(R (R Z5812 u107 107) u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6887,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z477 76),Z4991,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1498,Z5436,Z1498,Z1498⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6084,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3509,Z7186,Z3509,Z3509⟩⟩,⟨⟨Z705,(R Z5095 u84 84),Z705,Z705⟩,⟨Z1735,(R (R Z5576 u63 63) u127 127),Z1735,Z1735⟩,⟨Z2635,(R Z6336 u80 80),Z2635,Z2635⟩,⟨Z3775,(R Z7650 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4289 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,(R (R Z5234 u63 63) u127 127),Z986,Z986⟩,⟨(R u46 Z1942 46),Z5732,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z2958 121),Z6664,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4905 u84 84) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1277 121),(R (R Z5353 u90 90) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2147 46),(R (R Z5852 u63 63) u127 127),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3339,Z6919,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z581 76),(R Z5013 u106 106),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1577 u63 63),(R (R Z5469 u106 106) u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2454,Z6146,Z2454,Z2454⟩,⟨Z3568,(R Z7360 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z751 71),(R Z5122 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 Z1792 99),(R Z5611 u106 106),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u56 Z2671 56),Z6400,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3826,(R Z7730 u24 24),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4383 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1073 u87 87) u117 117),Z5266,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u7 Z1981 7),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),Z6725,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4929,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1370,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1370,Z1370⟩,⟨Z2256,Z5980,Z2256,Z2256⟩,⟨Z3385,(R (R Z6982 u24 24) u28 28),Z3385,Z3385⟩⟩,⟨⟨Z623,Z5037,Z623,Z623⟩,⟨Z1634,(R (R Z5498 u63 63) u127 127),Z1634,Z1634⟩,⟨(R (R Z2506 u80 80) u110 110),Z6212,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3619,(R Z7513 u24 24),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z843 65),(R Z5146 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1836,Z1836⟩,⟨Z2695,(R Z6456 u28 28),Z2695,Z2695⟩,⟨Z3866,Z7815,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4515 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1113,(R (R Z5291 u63 63) u127 127),Z1113,Z1113⟩,⟨Z2030,(R (R (R Z5778 u63 63) u106 106) u127 127),Z2030,Z2030⟩,⟨Z3123,(R Z6835 u24 24),Z3123,Z3123⟩⟩,⟨⟨(R u65 Z421 65),(R Z4957 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1427,(R Z5406 u90 90),Z1427,Z1427⟩,⟨Z2332,Z6028,Z2332,Z2332⟩,⟨Z3443,(R Z7058 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z654,(R Z5071 u84 84),Z654,Z654⟩,⟨(R u65 Z1692 65),(R Z5538 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6272,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3696,(R Z7586 u24 24),Z3696,Z3696⟩⟩,⟨⟨Z880,(R (R Z5168 u84 84) u117 117),Z880,Z880⟩,⟨Z1860,(R Z5674 u107 107),Z1860,Z1860⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6512 u24 24),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4199,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,(R Z5206 u90 90),Z941,Z941⟩,⟨Z1919,(R Z5712 u106 106),Z1919,Z1919⟩,⟨(R u57 Z2946 57),Z6580,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z294,(R (R Z4648 u63 63) u127 127),Z294,Z294⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5333 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u57 Z2089 57),Z5821,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3320,(R Z6891 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z514 u12 12),Z4995,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1536 126),Z5452,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2402,Z6104,Z2402,Z2402⟩,⟨Z3519,(R Z7246 u24 24),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1739,(R Z5588 u106 106),Z1739,Z1739⟩,⟨(R u99 Z2647 99),Z6352,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3782,(R (R Z7691 u24 24) u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4316,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,Z5241,Z1023,Z1023⟩,⟨Z1957,(R (R Z5737 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z6680,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4912 u84 84) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5357 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2160 u58 58),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3353,Z6923,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5017 u106 106) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1582,(R Z5475 u107 107),Z1582,Z1582⟩,⟨Z2463,Z6164,Z2463,Z2463⟩,⟨Z3579,(R Z7418 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R Z779 u12 12),(R Z5127 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R (R Z5616 u63 63) u106 106) u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u56 Z2677 56),(R Z6410 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3830,(R Z7744 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4399,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R Z5270 u106 106),Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R Z5762 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R Z6795 u24 24),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),(R Z4937 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1375,(R (R Z5383 u90 90) u107 107),Z1375,Z1375⟩,⟨Z2285,(R Z5992 u28 28),Z2285,Z2285⟩,⟨Z3412,(R Z6990 u24 24),Z3412,Z3412⟩⟩,⟨⟨Z629,(R (R Z5046 u63 63) u127 127),Z629,Z629⟩,⟨Z1643,Z5510,Z1643,Z1643⟩,⟨(R u57 Z2516 57),Z6226,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3635,(R Z7521 u24 24),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5150 u84 84) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1846 99),Z5656,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6476,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3898,Z7849,Z3898,Z3898⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4539 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,Z5298,Z1118,Z1118⟩,⟨(R u56 Z2044 56),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3197 126),(R Z6846 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4965 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1447,Z1447⟩,⟨(R Z2342 u110 110),Z6038,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3469,(R Z7073 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z663,(R (R Z5076 u84 84) u90 90),Z663,Z663⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5544 u106 106),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6288,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3716,(R Z7591 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z897,(R Z5176 u84 84),Z897,Z897⟩,⟨Z1864,(R Z5683 u117 117),Z1864,Z1864⟩,⟨(R u56 Z2829 56),(R Z6520 u24 24),(R u56 Z2829 56),(R u56 Z2829 56)⟩,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4136 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5185 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1877,Z5696,Z1877,Z1877⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6530 u24 24),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z267,(R Z4567 u106 106),Z267,Z267⟩,⟨Z1125,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1125,Z1125⟩,⟨Z2058,(R Z5796 u107 107),Z2058,Z2058⟩,⟨(R u126 Z3204 126),Z6876,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z446,(R Z4975 u117 117),Z446,Z446⟩,⟨Z1484,Z5423,Z1484,Z1484⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6052,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3489,(R Z7097 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z686,(R (R Z5082 u84 84) u90 90),Z686,Z686⟩,⟨Z1720,(R (R (R Z5550 u63 63) u106 106) u127 127),Z1720,Z1720⟩,⟨Z2608,(R (R Z6306 u24 24) u80 80),Z2608,Z2608⟩,⟨Z3733,(R Z7596 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4220 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5215,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1925,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1925,Z1925⟩,⟨(R u121 Z2951 121),Z6600,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4716 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1235,(R (R Z5343 u90 90) u107 107),Z1235,Z1235⟩,⟨Z2105,(R (R (R Z5834 u63 63) u117 117) u127 127),Z2105,Z2105⟩,⟨Z3325,Z6897,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z522 76),Z5004,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1554,Z5459,Z1554,Z1554⟩,⟨Z2431,Z6122,Z2431,Z2431⟩,⟨Z3528,(R Z7294 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z723 7),(R Z5109 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,Z5602,Z1757,Z1757⟩,⟨(R u99 Z2656 99),Z6368,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3799,(R Z7701 u24 24),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4343,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,Z5250,Z1044,Z1044⟩,⟨Z1969,(R (R Z5746 u63 63) u127 127),Z1969,Z1969⟩,⟨Z3018,Z6702,Z3018,Z3018⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R Z4917 u84 84) u117 117),(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨Z1358,(R Z5371 u90 90),Z1358,Z1358⟩,⟨Z2244,Z5956,Z2244,Z2244⟩,⟨Z3373,(R Z6934 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z596 76),(R Z5023 u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5486,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2485,Z6184,Z2485,Z2485⟩,⟨Z3610,(R Z7481 u80 80),Z3610,Z3610⟩⟩,⟨⟨(R Z784 u12 12),(R Z5136 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1829,Z5633,Z1829,Z1829⟩,⟨Z2682,Z6432,Z2682,Z2682⟩,⟨Z3858,(R Z7764 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4467 u63 63) u127 127),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1103,(R (R (R Z5276 u63 63) u106 106) u127 127),Z1103,Z1103⟩,⟨(R u71 Z2013 71),(R Z5768 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3102,Z6817,Z3102,Z3102⟩⟩,⟨⟨(R u1 Z389 1),(R Z4946 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R Z5395 u90 90),Z1384,Z1384⟩,⟨Z2295,Z6008,Z2295,Z2295⟩,⟨Z3422,Z7032,Z3422,Z3422⟩⟩,⟨⟨Z646,(R Z5059 u84 84),Z646,Z646⟩,⟨(R Z1656 u80 80),(R (R Z5520 u63 63) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2535 121),Z6240,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3665,Z7559,Z3665,Z3665⟩⟩,⟨⟨Z864,(R (R (R (R Z5156 u63 63) u84 84) u106 106) u127 127),Z864,Z864⟩,⟨(R u99 Z1851 99),(R Z5665 u106 106),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2735,Z6492,Z2735,Z2735⟩,(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4176 u84 84) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,(R Z5193 u90 90),Z921,Z921⟩,⟨Z1893,(R Z5703 u117 117),Z1893,Z1893⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6552 u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z287,(R (R (R Z4587 u63 63) u106 106) u127 127),Z287,Z287⟩,⟨(R u7 Z1141 7),(R Z5319 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,(R Z5805 u107 107),Z2071,Z2071⟩,⟨(R u126 Z3302 126),Z6884,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4983,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1495,(R (R Z5430 u63 63) u127 127),Z1495,Z1495⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6064 u28 28),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3501,Z7168,Z3501,Z3501⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5090 u84 84),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1729,Z5566,Z1729,Z1729⟩,⟨Z2613,(R Z6320 u80 80),Z2613,Z2613⟩,⟨Z3754,(R Z7634 u24 24),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4251 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,(R Z5225 u106 106),Z973,Z973⟩,⟨(R u46 Z1935 46),(R Z5728 u117 117),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2955 121),Z6628,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4731 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1248 57),(R Z5350 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2141 46),(R (R Z5842 u63 63) u127 127),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3333,Z6901,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z575 76),(R Z5008 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1559,(R Z5466 u106 106),Z1559,Z1559⟩,⟨(R Z2451 u127 127),(R Z6132 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3563,Z7312,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5117 u84 84) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1762 u106 106),(R (R Z5608 u106 106) u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2666,Z6386,Z2666,Z2666⟩,⟨Z3809,(R Z7725 u24 24),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4375,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1054,Z5261,Z1054,Z1054⟩,⟨(R Z1975 u110 110),(R (R Z5753 u106 106) u107 107),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3032 57),Z6712,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4924,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),(R (R Z5375 u90 90) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2250,(R Z5970 u80 80),Z2250,Z2250⟩,⟨Z3380,Z6957,Z3380,Z3380⟩⟩,⟨⟨Z609,(R Z5032 u117 117),Z609,Z609⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5490 u117 117),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z6196 u28 28),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3615,(R Z7491 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z823 1),(R Z5141 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,(R (R Z5642 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2686,Z6448,Z2686,Z2686⟩,⟨Z3862,Z7808,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4483,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1108,Z5286,Z1108,Z1108⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z3119,(R Z6831 u24 24),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z401 1),Z4954,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1391,(R Z5401 u90 90),Z1391,Z1391⟩,⟨(R u46 Z2304 46),Z6020,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3428,Z7051,Z3428,Z3428⟩⟩,⟨⟨Z651,(R Z5065 u84 84),Z651,Z651⟩,⟨(R u1 Z1666 1),(R Z5532 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),(R Z6256 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3690,(R Z7579 u24 24),Z3690,Z3690⟩⟩,⟨⟨Z877,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z877,Z877⟩,⟨Z1857,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1857,Z1857⟩,⟨(R u126 Z2815 126),(R Z6500 u24 24),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4192 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R (R Z5199 u90 90) u107 107),Z935,Z935⟩,⟨Z1898,(R Z5709 u106 106),Z1898,Z1898⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R Z6564 u28 28),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z291,(R Z4635 u117 117),Z291,Z291⟩,⟨(R u7 Z1148 7),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2081 u120 120),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3317,Z6888,Z3317,Z3317⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4992 u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1499,(R (R Z5442 u63 63) u127 127),Z1499,Z1499⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6086,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3512,(R Z7204 u24 24),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z707 7),(R Z5096 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1736,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1736,Z1736⟩,⟨(R u99 Z2642 99),(R Z6340 u80 80),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3776,Z7661,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4291 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z5237 u106 106),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z1951,Z5733,Z1951,Z1951⟩,⟨(R u121 Z2959 121),Z6666,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4909 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1279 121),(R (R Z5354 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2149 46),(R Z5853 u117 117),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3341,Z6920,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z582 76),(R Z5014 u106 106),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1578 u63 63),(R Z5471 u106 106),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u46 Z2458 46),Z6148,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3570,(R (R Z7400 u24 24) u80 80),Z3570,Z3570⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5123 u84 84) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u99 Z1794 99),(R Z5612 u106 106),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u56 Z2672 56),Z6404,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3827,(R Z7737 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z87,(R Z4384 u106 106),Z87,Z87⟩,⟨(R Z1074 u117 117),(R (R Z5267 u63 63) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1986 7),(R (R Z5759 u106 106) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),(R Z6737 u24 24),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4931,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1372,(R (R Z5380 u90 90) u106 106),Z1372,Z1372⟩,⟨Z2259,Z5984,Z2259,Z2259⟩,⟨Z3386,(R Z6983 u24 24),Z3386,Z3386⟩⟩,⟨⟨Z625,Z5040,Z625,Z625⟩,⟨Z1637,(R Z5499 u117 117),Z1637,Z1637⟩,⟨Z2507,Z6216,Z2507,Z2507⟩,⟨Z3620,(R Z7514 u24 24),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1837,(R Z5653 u106 106),Z1837,Z1837⟩,⟨Z2700,Z6460,Z2700,Z2700⟩,⟨Z3868,Z7843,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4516 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,Z5292,Z1114,Z1114⟩,⟨(R u56 Z2036 56),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6837 u24 24),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4958,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u76 Z1430 76),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2334,Z6030,Z2334,Z2334⟩,⟨Z3445,Z7059,Z3445,Z3445⟩⟩,⟨⟨(R u46 Z656 46),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u65 Z1694 65),(R (R Z5541 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6276,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3703,(R Z7587 u24 24),Z3703,Z3703⟩⟩,⟨⟨Z881,(R (R (R Z5171 u63 63) u84 84) u127 127),Z881,Z881⟩,⟨Z1861,(R (R Z5676 u107 107) u117 117),Z1861,Z1861⟩,⟨Z2825,(R Z6514 u24 24),Z2825,Z2825⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4200,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z942,(R (R (R Z5207 u63 63) u90 90) u127 127),Z942,Z942⟩,⟨(R Z1920 u117 117),(R (R Z5713 u106 106) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2947 57),Z6584,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z295,Z4668,Z295,Z295⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5334 u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2091 57),(R (R Z5822 u63 63) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3321,Z6892,Z3321,Z3321⟩⟩,⟨⟨(R Z515 u12 12),Z4996,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1541 126),(R (R Z5453 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2412,Z6108,Z2412,Z2412⟩,⟨Z3521,Z7270,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z716 7),(R Z5104 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,(R Z5589 u107 107),Z1741,Z1741⟩,⟨Z2648,Z6356,Z2648,Z2648⟩,⟨Z3783,(R (R Z7693 u24 24) u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4328,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1027,(R Z5243 u117 117),Z1027,Z1027⟩,⟨Z1960,Z5738,Z1960,Z1960⟩,⟨(R u121 Z2963 121),Z6682,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4913 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5361 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2196,(R (R Z5862 u63 63) u127 127),Z2196,Z2196⟩,⟨Z3355,Z6924,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z592 76),(R Z5019 u106 106),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1585,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1585,Z1585⟩,⟨(R u46 Z2465 46),Z6168,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3589,(R Z7428 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5128 u84 84) u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R Z5618 u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨(R u56 Z2678 56),(R Z6412 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3832,(R Z7746 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z141,Z4400,Z141,Z141⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5271 u106 106),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z5763 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6796 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4940 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1376,(R (R Z5384 u90 90) u107 107),Z1376,Z1376⟩,⟨(R u76 Z2286 76),Z5994,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3413,(R Z6997 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z631,(R (R Z5050 u63 63) u127 127),Z631,Z631⟩,⟨Z1650,(R Z5511 u106 106),Z1650,Z1650⟩,⟨(R u57 Z2518 57),Z6228,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3637,(R Z7527 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5151 u84 84) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1847 99),Z5661,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2716 u84 84),Z6480,(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4549 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1119,Z5301,Z1119,Z1119⟩,⟨(R u56 Z2047 56),(R Z5790 u107 107),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3199 126),Z6858,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4968,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,Z5419,Z1461,Z1461⟩,⟨(R Z2344 u110 110),Z6040,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3470,(R Z7076 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z5077 u84 84) u90 90),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5545 u106 106),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2589,Z6292,Z2589,Z2589⟩,⟨Z3726,(R Z7592 u28 28),Z3726,Z3726⟩⟩,⟨⟨Z909,(R (R (R Z5177 u63 63) u84 84) u127 127),Z909,Z909⟩,⟨Z1870,(R (R Z5686 u63 63) u127 127),Z1870,Z1870⟩,⟨(R u56 Z2831 56),(R Z6522 u24 24),(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R (R Z4117 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34436 ok34436)
