import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s20415 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 134699302060040) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12550856883) (lf 7969786163542802956324) (lf 12550856883) (lf 12550856883)) (lf 761941) (lf 3375457)) (node (node (lf 1812111379) (lf 16443179112) (lf 1812111379) (lf 1812111379)) (node (lf 140200686117051) (lf 972886383511928902) (lf 140200686117051) (lf 140200686117051)) (lf 1108016365720846534) (lf 9371765730346996776988)) (node (node (lf 1302683) (lf 7305703361494888349704) (lf 1302683) (lf 1302683)) (lf 113812943986883) (lf 958565) (lf 1736788)) (node (node (lf 7046832137) (lf 6125057704176870785044) (lf 7046832137) (lf 7046832137)) (lf 1513254010252492816) (lf 3449251) (lf 9150485886046581620800))) (node (node (node (lf 11074084997) (lf 1130514567211335702) (lf 11074084997) (lf 11074084997)) (node (lf 101717107859607) (lf 999889284209819684) (lf 101717107859607) (lf 101717107859607)) (lf 139653010940110) (lf 3441003)) (node (node (lf 85771907383428) (lf 1130525565817438282) (lf 85771907383428) (lf 85771907383428)) (node (lf 9371810785588483047582) (lf 972881980096708670) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 13282196222757368004680) (lf 105564659515436)) (node (node (lf 15101075601) (lf 882780299124572168) (lf 15101075601) (lf 15101075601)) (lf 44535120453641) (lf 17114800375) (lf 136354743648356)) (node (node (lf 24741897609229) (lf 999900282278887444) (lf 24741897609229) (lf 24741897609229)) (lf 121510330671253) (lf 3195163) (lf 9371954905720602493000))) (node (node (node (lf 1155085) (lf 1130525563267301412) (lf 1155085) (lf 1155085)) (node (lf 136352328261814) (lf 8191246172719034187814) (lf 136352328261814) (lf 136352328261814)) (lf 15504023779) (lf 3506553)) (node (node (lf 5972860937) (lf 7231790284410349322248) (lf 5972860937) (lf 5972860937)) (node (lf 4765294659) (lf 972886378143219782) (lf 4765294659) (lf 4765294659)) (lf 8523735143) (lf 136350985551916)) (node (node (lf 12013887651) (lf 5682263784414951669772) (lf 12013887651) (lf 12013887651)) (lf 110514274869385) (lf 136905573990584) (lf 7822320307239519846454)) (node (node (lf 8707709974640019669132) (lf 7231871356900223533078) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 8120967257) (lf 3375425) (lf 8412724220483030745172))) (node (node (node (lf 1695903) (lf 1130534359763107882) (lf 1695903) (lf 1695903)) (node (lf 12953559197) (lf 8191327243009885143088) (lf 12953559197) (lf 12953559197)) (lf 9003074083391570215076) (lf 3539327)) (node (node (lf 10537361557) (lf 6272631650169745866760) (lf 10537361557) (lf 10537361557)) (lf 11953940565910847266820) (lf 1666396741098553394) (lf 126456320278586)) (node (node (lf 127005875298467) (lf 6272568601973985820684) (lf 127005875298467) (lf 127005875298467)) (lf 6376005711) (lf 1720444884563640414) (lf 8486367067296275890234)) (node (node (lf 12819226791) (lf 101165405372442) (lf 12819226791) (lf 12819226791)) (lf 136903762026697) (lf 3244369) (lf 1130485978969063432)))) (node (node (node (node (lf 1335443) (lf 1130484879725854732) (lf 1335443) (lf 1335443)) (node (lf 12550824083) (lf 882806693040783396) (lf 12550824083) (lf 12550824083)) (lf 6241820701) (lf 3514795)) (node (node (lf 12013707411) (lf 1130514569895690302) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117023) (lf 111063023091786) (lf 140200686117023) (lf 140200686117023)) (lf 1108016365720617126) (lf 109961632350236)) (node (node (lf 10671579287) (lf 882806691161735176) (lf 10671579287) (lf 10671579287)) (lf 113263121064130) (lf 2007253) (lf 2031736)) (node (node (lf 3959791659) (lf 7305649324896429572116) (lf 3959791659) (lf 3959791659)) (lf 116562394103954) (lf 3178765) (lf 139650862661696))) (node (node (node (lf 13221601413) (lf 1130493676758532122) (lf 13221601413) (lf 13221601413)) (node (lf 105015642742935) (lf 7969786164642314584102) (lf 105015642742935) (lf 105015642742935)) (lf 139652943691934) (lf 3342703)) (node (node (lf 116558702747780) (lf 16845176912) (lf 116558702747780) (lf 116558702747780)) (node (lf 21475369022) (lf 891820485338775620) (lf 21475369022) (lf 21475369022)) (lf 1630363545496207434) (lf 126455380754476)) (node (node (lf 1008911880251736208) (lf 891787498379329544) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 48933703852101) (lf 17114783927) (lf 7379535399074901999670)) (node (node (lf 97318390292621) (lf 882786896194338836) (lf 97318390292621) (lf 97318390292621)) (lf 9003002017000365523092) (lf 3408169) (lf 125358553464916))) (node (node (node (lf 1206988891270283277) (lf 138001058676774) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1414164371814629418) (lf 999890383721447462) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 15504007331) (lf 3375485)) (node (node (lf 3959660571) (lf 6051207670890045292552) (lf 3959660571) (lf 3959660571)) (node (lf 13624713411) (lf 111057654382666) (lf 13624713411) (lf 13624713411)) (lf 16040911023) (lf 109963377180726)) (node (node (lf 55528357404707) (lf 6493920523659648335884) (lf 55528357404707) (lf 55528357404707)) (lf 972888033719779464) (lf 208914994790492) (lf 123157516910646)) (node (node (lf 3154468903) (lf 6494019608349008805910) (lf 3154468903) (lf 3154468903)) (lf 991321) (lf 3522881) (lf 9371972926716181774420))) (node (node (node (lf 1140957193) (lf 1130525564072607792) (lf 1140957193) (lf 1140957193)) (node (lf 35738356244535) (lf 972881985465417790) (lf 35738356244535) (lf 35738356244535)) (lf 61029942616103) (lf 9371720694350722990108)) (node (node (lf 10537312397) (lf 7305649318299359805448) (lf 10537312397) (lf 10537312397)) (lf 125908377215173) (lf 2056439) (lf 116561118134336)) (node (node (lf 126456052375714) (lf 828753600296828940) (lf 126456052375714) (lf 126456052375714)) (lf 7449731147) (lf 140204310388927) (lf 8486403096093294919738)) (node (node (lf 4362477613) (lf 6494001601647080685604) (lf 4362477613) (lf 4362477613)) (lf 136354476007636) (lf 3424597) (lf 1130496974085505032)))) (node (node (node (node (lf 1089541) (lf 134702523645972) (lf 1089541) (lf 1089541)) (node (lf 34638307581975) (lf 972878685588357156) (lf 34638307581975) (lf 34638307581975)) (lf 123160135106716) (lf 3457381)) (node (node (lf 14161207443) (lf 134703328395332) (lf 14161207443) (lf 14161207443)) (node (lf 140200551866543) (lf 122058139484240) (lf 140200551866543) (lf 140200551866543)) (lf 7047274597) (lf 123155772080156)) (node (node (lf 14966579351) (lf 972878683709308936) (lf 14966579351) (lf 14966579351)) (lf 126457663250626) (lf 991351) (lf 126458065109076)) (node (node (lf 837765199746654370) (lf 7969741118750436147220) (lf 837765199746654370) (lf 837765199746654370)) (lf 12544308438262711230484) (lf 3162383) (lf 9372062987713613070400))) (node (node (node (lf 7231862348606289805445) (lf 1130512368456482842) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9076626847213796245654) (lf 891813892429758502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1585320401457348696) (lf 3424627)) (node (node (lf 100066162565266) (lf 6051162634893771505672) (lf 100066162565266) (lf 100066162565266)) (node (lf 12953575609) (lf 999906875724660804) (lf 12953575609) (lf 12953575609)) (lf 1941613) (lf 102266124582956)) (node (node (lf 2886000675) (lf 909801898499457032) (lf 2886000675) (lf 2886000675)) (lf 48933166948361) (lf 1693419988264583272) (lf 9150422830154240180278)) (node (node (lf 97318390243469) (lf 81370840432660) (lf 97318390243469) (lf 97318390243469)) (lf 6375923735) (lf 3359031) (lf 125359358771296))) (node (node (node (lf 94567664820356) (lf 1130525563401519142) (lf 94567664820356) (lf 94567664820356)) (node (lf 9224227824150620029082) (lf 101166479114282) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 107598678076773038304280644) (lf 3473789)) (node (node (lf 102814874558611) (lf 7010438362724686807048) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161600707) (lf 999917871512141912) (lf 14161600707) (lf 14161600707)) (lf 1144045712428351662) (lf 126456051843126)) (node (node (lf 94569074278532) (lf 7305577262904345001996) (lf 94569074278532) (lf 94569074278532)) (lf 1663051) (lf 2007277) (lf 8486457137089800208438)) (node (node (lf 7449600047) (lf 999900282413105174) (lf 7449600047) (lf 7449600047)) (lf 66526426865737) (lf 3227973) (lf 9371972933313251541088))) (node (node (node (lf 5435957257) (lf 134703329247300) (lf 5435957257) (lf 5435957257)) (node (lf 69823216672815) (lf 891820490707484740) (lf 69823216672815) (lf 69823216672815)) (lf 108203214782563847118798886) (lf 109961632350236)) (node (node (lf 14832345229) (lf 6494001586253917896712) (lf 14832345229) (lf 14832345229)) (lf 1026937276696404162) (lf 2056419) (lf 139650862661696)) (node (node (lf 2617548809) (lf 972878683977744396) (lf 2617548809) (lf 2617548809)) (lf 13893198023) (lf 1148555360443678910) (lf 139650460008506)) (node (node (lf 106114751766673) (lf 747687705076613156) (lf 106114751766673) (lf 106114751766673)) (lf 6376104011) (lf 3490135) (lf 1130507969201946632)))) (node (node (node (node (lf 4630618117) (lf 134702523662358) (lf 4630618117) (lf 4630618117)) (node (lf 105015777091763) (lf 855774096133701668) (lf 105015777091763) (lf 105015777091763)) (lf 8523620447) (lf 3178857)) (node (node (lf 1220629) (lf 138001997496390) (lf 1220629) (lf 1220629)) (node (lf 7084410014100092207262) (lf 1071975470918910040) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 66527500738633) (lf 139648446742556)) (node (node (lf 15101075615) (lf 8191210127429340741640) (lf 15101075615) (lf 15101075615)) (lf 57729259987013) (lf 8523800631) (lf 126458870415456)) (node (node (lf 102266259726498) (lf 7969786154746709934100) (lf 102266259726498) (lf 102266259726498)) (lf 117112149942421) (lf 3293455) (lf 8486457146985404858440))) (node (node (node (lf 9664798852) (lf 137999044902938) (lf 9664798852) (lf 9664798852)) (node (lf 12886417590) (lf 999900283486847014) (lf 12886417590) (lf 12886417590)) (lf 123709958095064) (lf 3408249)) (node (node (lf 100066162565266) (lf 6124985639985762959368) (lf 100066162565266) (lf 100066162565266)) (node (lf 12953559217) (lf 909835981749305414) (lf 12953559217) (lf 12953559217)) (lf 1941733) (lf 116559775957036)) (node (node (lf 15235063971) (lf 8191327221019652587528) (lf 15235063971) (lf 15235063971)) (lf 57729796874249) (lf 136905708437720) (lf 8412580088802280210486)) (node (node (lf 6936768500368374268044) (lf 6493992586751244533782) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1777753) (lf 3391803) (lf 126459138850916))) (node (node (node (lf 1302673) (lf 1130514568553513002) (lf 1302673) (lf 1302673)) (node (lf 12953559227) (lf 972878686393663536) (lf 12953559227) (lf 12953559227)) (lf 130307497435301) (lf 3383707)) (node (node (lf 102265185861787) (lf 7231817306008113594376) (lf 102265185861787) (lf 102265185861787)) (lf 1613893) (lf 15973843120) (lf 109963645616186)) (node (node (lf 125355869642884) (lf 666609717644263436) (lf 125355869642884) (lf 125355869642884)) (lf 13826089154) (lf 1810621) (lf 9371981917422762115126)) (node (node (lf 16040468655) (lf 828753601236353050) (lf 16040468655) (lf 16040468655)) (lf 8120967257) (lf 3342663) (lf 9372063008604333998182))) (node (node (node (lf 11879456909) (lf 16845832272) (lf 11879456909) (lf 11879456909)) (node (lf 96114251522628260181950494) (lf 999906881764573252) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 135805726941383) (lf 136349911810076)) (node (node (lf 4228112411) (lf 747672311913824264) (lf 4228112411) (lf 4228112411)) (lf 1026937276696404100) (lf 1859763) (lf 125357748158536)) (node (node (lf 7046750217) (lf 6493929535256949604372) (lf 7046750217) (lf 7046750217)) (lf 16040714439) (lf 3187075) (lf 9371981919621785370682)) (node (node (lf 864788446912544912) (lf 7969759141945038684196) (lf 864788446912544912) (lf 864788446912544912)) (lf 1558297154291318810) (lf 3440987) (lf 1130514566271811592))))) (node (node (node (node (node (lf 1204357) (lf 137997836943368) (lf 1204357) (lf 1204357)) (node (lf 12282388643) (lf 8191147092427720228900) (lf 12282388643) (lf 12282388643)) (lf 761885) (lf 3408225)) (node (node (lf 1812127763) (lf 16845832296) (lf 1812127763) (lf 1812127763)) (node (lf 106115691372703) (lf 999907981276201030) (lf 106115691372703) (lf 106115691372703)) (lf 1108016365720846502) (lf 7084387479601361141788)) (node (node (lf 1302679) (lf 7969786148149640167432) (lf 1302679) (lf 1302679)) (lf 127007083520195) (lf 958549) (lf 1835104)) (node (node (lf 1333122666856742920) (lf 6272631656766815633428) (lf 1333122666856742920) (lf 1333122666856742920)) (lf 12396644407632502259728) (lf 3514795) (lf 9371846814931498893376))) (node (node (node (lf 13221568645) (lf 137998776270870) (lf 13221568645) (lf 13221568645)) (node (lf 135802102669479) (lf 828755801064947750) (lf 135802102669479) (lf 135802102669479)) (lf 123160269275294) (lf 3457387)) (node (node (lf 954848892909928580) (lf 138002266128458) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9371806279240076607646) (lf 999903577860980798) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 7449976875) (lf 109962706092076)) (node (node (lf 105563720745104) (lf 7969876220142187741192) (lf 105563720745104) (lf 105563720745104)) (lf 57730333745223) (lf 16712130791) (lf 139653278580836)) (node (node (lf 26941055082509) (lf 101165002719252) (lf 26941055082509) (lf 26941055082509)) (lf 9003002018649834406084) (lf 3277083) (lf 9371981927318366765128))) (node (node (node (lf 9887652997286160605188) (lf 137999715991588) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16644571321) (lf 891803992664358950) (lf 16644571321) (lf 16644571321)) (lf 15369789635) (lf 3539321)) (node (node (lf 1261056275651919880) (lf 666607517010395144) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 5033730115) (lf 999907975907491910) (lf 5033730115) (lf 5033730115)) (lf 13503584176538181550126) (lf 139649520484396)) (node (node (lf 15235113123) (lf 6051198665889813790732) (lf 15235113123) (lf 15235113123)) (lf 119310502125705) (lf 2089211) (lf 9150485880549023481910)) (node (node (lf 8707709976289488437388) (lf 7305658333195195957270) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 794713) (lf 3408193) (lf 8486511196778003169364))) (node (node (node (lf 1695919) (lf 1130507971886301232) (lf 1695919) (lf 1695919)) (node (lf 12684992669) (lf 882809992917844030) (lf 12684992669) (lf 12684992669)) (lf 1099008066820014244) (lf 94568469331996)) (node (node (lf 10537361549) (lf 6493992579054663139336) (lf 10537361549) (lf 10537361549)) (lf 117111478853827) (lf 2023669) (lf 139650460008506)) (node (node (lf 127005875364007) (lf 6493929530858903093260) (lf 127005875364007) (lf 127005875364007)) (lf 7449747535) (lf 1720444884563640382) (lf 9150449853951027707962)) (node (node (lf 16040452263) (lf 882790194729222170) (lf 16040452263) (lf 16040452263)) (lf 136904298930377) (lf 3342673) (lf 1130488177992351752)))) (node (node (node (node (lf 1597587) (lf 1130496974353940492) (lf 1597587) (lf 1597587)) (node (lf 837769598262853778) (lf 891813892295540772) (lf 837769598262853778) (lf 837769598262853778)) (lf 15101305045) (lf 3375461)) (node (node (lf 14161191059) (lf 1130525565012131902) (lf 14161191059) (lf 14161191059)) (node (lf 105015911309487) (lf 972888582535184458) (lf 105015911309487) (lf 105015911309487)) (lf 9076870067985174806694) (lf 7822320292945868685340)) (node (node (lf 12819095707) (lf 891813890416492552) (lf 12819095707) (lf 12819095707)) (lf 1035941177416278210) (lf 2023543) (lf 2080894)) (node (node (lf 3959808043) (lf 7969732111551181389844) (lf 3959808043) (lf 3959808043)) (lf 1744981) (lf 3195149) (lf 9150539929242110165056))) (node (node (node (lf 11074183301) (lf 1130494776270176282) (lf 11074183301) (lf 11074183301)) (node (lf 7010591510958326464662) (lf 792724800862027814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1843297) (lf 3482023)) (node (node (lf 1237015) (lf 138003608305758) (lf 1237015) (lf 1237015)) (node (lf 21475369008) (lf 909834882237677636) (lf 21475369008) (lf 21475369008)) (lf 1630363545496207402) (lf 136350985551916)) (node (node (lf 123158188507280) (lf 7969885227341442498568) (lf 123158188507280) (lf 123158188507280)) (lf 57729796874309) (lf 16577781943) (lf 102266795671606)) (node (node (lf 130304007577771) (lf 882786897804951572) (lf 130304007577771) (lf 130304007577771)) (lf 9003002018649834291348) (lf 3195179) (lf 126458065109076))) (node (node (node (lf 95118293082253) (lf 1130507971215212582) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015911276715) (lf 8781650069469870669862) (lf 105015911276715) (lf 105015911276715)) (lf 1035953273856082082) (lf 3391869)) (node (node (lf 10404224882845128286226) (lf 6124994647185017716744) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 14161584323) (lf 972888577166475338) (lf 14161584323) (lf 14161584323)) (lf 17114718415) (lf 1490998)) (node (node (lf 6778363941) (lf 828743704692031500) (lf 6778363941) (lf 6778363941)) (lf 110514207752328) (lf 2056429) (lf 126456051843126)) (node (node (lf 4228243499) (lf 7969786155846221561878) (lf 4228243499) (lf 4228243499)) (lf 53332287332425) (lf 3547567) (lf 9371981933915436531796))) (node (node (node (lf 3288473613) (lf 138000521297968) (lf 3288473613) (lf 3288473613)) (node (lf 69823350956091) (lf 999903583229689918) (lf 69823350956091) (lf 69823350956091)) (lf 57731273252903) (lf 100066027552796)) (node (node (lf 12684861589) (lf 7969732104954111623176) (lf 12684861589) (lf 12684861589)) (lf 117111478853765) (lf 2023651) (lf 125357211287616)) (node (node (lf 126456052433063) (lf 7969759128750899150860) (lf 126456052433063) (lf 126456052433063)) (lf 6375989319) (lf 140204310257855) (lf 9371846811632964010042)) (node (node (lf 11215908654132681342992) (lf 828753601907441700) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 136354006204616) (lf 3490133) (lf 1130500272620437512)))) (node (node (node (node (lf 872488965) (lf 1130512368053829652) (lf 872488965) (lf 872488965)) (node (lf 65425170161687) (lf 101166076461092) (lf 65425170161687) (lf 65425170161687)) (lf 1826911) (lf 3506533)) (node (node (lf 12013756563) (lf 1130525565414785092) (lf 12013756563) (lf 12013756563)) (node (lf 140200551866527) (lf 12348883024) (lf 140200551866527) (lf 140200551866527)) (lf 66527500755017) (lf 125354795368476)) (node (node (lf 14966841503) (lf 999900281473581064) (lf 14966841503) (lf 14966841503)) (lf 1646665) (lf 8121147447) (lf 136353669906516)) (node (node (lf 95669055742114) (lf 747678908983590932) (lf 95669055742114) (lf 95669055742114)) (lf 102762974726248130400518164) (lf 3211535) (lf 116561655005256))) (node (node (node (lf 1122313) (lf 1130514567479771162) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651826838) (lf 909828290939273254) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101321437) (lf 3506547)) (node (node (lf 10604437650) (lf 6272523563778688778248) (lf 10604437650) (lf 10604437650)) (node (lf 12953575601) (lf 107759119499332) (lf 12953575601) (lf 12953575601)) (lf 893029) (lf 109962706092076)) (node (node (lf 11208532131) (lf 972852292208951304) (lf 11208532131) (lf 11208532131)) (lf 57729259970569) (lf 1693419988264583256) (lf 9371783759039157452854)) (node (node (lf 130304007577741) (lf 972858890352525332) (lf 130304007577741) (lf 130304007577741)) (lf 1540295950055702598) (lf 3424567) (lf 126458870415456))) (node (node (node (lf 94568470151309) (lf 1130500274902138922) (lf 94568470151309) (lf 94568470151309)) (node (lf 9224227824150619963546) (lf 972870984980430890) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 107598678076773038304280612) (lf 3506557)) (node (node (lf 102815008776339) (lf 7969669054559328321544) (lf 102815008776339) (lf 102815008776339)) (node (lf 15235342531) (lf 1071975465952804952) (lf 15235342531) (lf 15235342531)) (lf 16040960177) (lf 136351656640566)) (node (node (lf 125355869642914) (lf 666609716033650700) (lf 125355869642914) (lf 125355869642914)) (lf 614467) (lf 2007261) (lf 9150539923744552026166)) (node (node (lf 11879702699) (lf 101165136936982) (lf 11879702699) (lf 11879702699)) (lf 5973385289) (lf 3162439) (lf 9150621011627589025888))) (node (node (node (lf 5436219409) (lf 134703463465030) (lf 5436219409) (lf 5436219409)) (node (lf 69823216672799) (lf 909834889216999492) (lf 69823216672799) (lf 69823216672799)) (lf 131407143526599) (lf 1277980)) (node (node (lf 8117414155484147122316) (lf 828753600028393480) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 954873085387358340) (lf 2056403) (lf 1638472)) (node (node (lf 7046750245) (lf 101164465848332) (lf 7046750245) (lf 7046750245)) (lf 14966972619) (lf 1148555360443547838) (lf 8265096210403906191418)) (node (node (lf 12953460909) (lf 6494019616045590200356) (lf 12953460909) (lf 12953460909)) (lf 6375956507) (lf 3539287) (lf 1103489669972656136)))) (node (node (node (node (lf 4630814725) (lf 138001058545686) (lf 4630814725) (lf 4630814725)) (node (lf 101717107957927) (lf 882795693897973796) (lf 101717107957927) (lf 101717107957927)) (lf 1040479) (lf 3309929)) (node (node (lf 5704491029) (lf 1130525565549002822) (lf 5704491029) (lf 5704491029)) (node (lf 9371810785588751548590) (lf 122058139566174) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 8121032805) (lf 9371972895929856196636)) (node (node (lf 12953297041) (lf 855758702970912776) (lf 12953297041) (lf 12953297041)) (lf 40136939708425) (lf 974951) (lf 136354475212896)) (node (node (lf 1417261) (lf 792714905257377812) (lf 1417261) (lf 1417261)) (lf 121510599237829) (lf 3326223) (lf 9371900862525073948744))) (node (node (node (lf 109960827576452) (lf 1130534358689366042) (lf 109960827576452) (lf 109960827576452)) (node (lf 136352328261814) (lf 101166210678822) (lf 136352328261814) (lf 136352328261814)) (lf 6913040483) (lf 3424633)) (node (node (lf 1543675913) (lf 6493920521460625080328) (lf 1543675913) (lf 1543675913)) (node (lf 12953526449) (lf 8191264204709729747014) (lf 12953526449) (lf 12953526449)) (lf 1941677) (lf 123156845821996)) (node (node (lf 11476983971) (lf 972852293282758664) (lf 11476983971) (lf 11476983971)) (lf 57730333745161) (lf 136905708437688) (lf 8486367065097252634678)) (node (node (lf 8707709976289488486564) (lf 7969732112650693017622) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6510288981) (lf 3277119) (lf 139653278580836))) (node (node (node (lf 1433745) (lf 138000118448170) (lf 1433745) (lf 1433745)) (node (lf 12685107373) (lf 101166881767472) (lf 12685107373) (lf 12685107373)) (lf 1099008066820260036) (lf 3408255)) (node (node (lf 102265185853586) (lf 693629114774667272) (lf 102265185853586) (lf 102265185853586)) (lf 55531042054213) (lf 1949872) (lf 1523770)) (node (node (lf 1368103) (lf 8781316788803793485836) (lf 1368103) (lf 1368103)) (lf 1695823) (lf 1126034063100707004) (lf 9372062982216054931510)) (node (node (lf 11745452199) (lf 882806692369694746) (lf 11745452199) (lf 11745452199)) (lf 8120901705) (lf 3457353) (lf 138002266234954))) (node (node (node (lf 1187977) (lf 134704671424600) (lf 1187977) (lf 1187977)) (node (lf 106115691405495) (lf 107764488405060) (lf 106115691405495) (lf 106115691405495)) (lf 135805726941351) (lf 139648446742556)) (node (node (lf 6375596059) (lf 6494019600652427411464) (lf 6375596059) (lf 6375596059)) (lf 1630279) (lf 1728691) (lf 126457259802696)) (node (node (lf 3288637449) (lf 828744804740546580) (lf 3288637449) (lf 3288637449)) (lf 16040845519) (lf 3260675) (lf 9372062984415078187066)) (node (node (lf 1466419) (lf 828759099465662500) (lf 1466419) (lf 1466419)) (lf 190221686226970) (lf 3473755) (lf 137997836746760))))) (node (node (node (node (node (lf 1335429) (lf 1130534357481406472) (lf 1335429) (lf 1335429)) (node (lf 12282388627) (lf 792723701350400036) (lf 12282388627) (lf 12282388627)) (lf 6510321749) (lf 3440993)) (node (node (lf 10134659219) (lf 1130511271360757822) (lf 10134659219) (lf 10134659219)) (node (lf 140200686117047) (lf 108864000032838) (lf 140200686117047) (lf 140200686117047)) (lf 1071983720075411622) (lf 9371783744745506291740)) (node (node (lf 1564831) (lf 792708308187611144) (lf 1564831) (lf 1564831)) (lf 127007486189767) (lf 2040053) (lf 1867876)) (node (node (lf 1333122667527831560) (lf 6493992585651732906004) (lf 1333122667527831560) (lf 1333122667527831560)) (lf 14295916739) (lf 3547567) (lf 123158187999296))) (node (node (node (lf 10000375941) (lf 1130525562327777302) (lf 10000375941) (lf 10000375941)) (node (lf 105015642841255) (lf 828759099599880230) (lf 105015642841255) (lf 105015642841255)) (lf 139653010940062) (lf 3285391)) (node (node (lf 116558702747794) (lf 1130534361910591562) (lf 116558702747794) (lf 116558702747794)) (node (lf 1581121) (lf 891820483728162884) (lf 1581121) (lf 1581121)) (lf 7449894955) (lf 1409068)) (node (node (lf 123155906789520) (lf 8191237149027105013768) (lf 123155906789520) (lf 123155906789520)) (lf 48933166964745) (lf 16712130743) (lf 136354877866086)) (node (node (lf 11068532859376786292772) (lf 7969849205141493235732) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 9003002018649834406036) (lf 3293467) (lf 9372062992111659581512))) (node (node (node (lf 1206980094371930116) (lf 1130496976098770982) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1531963) (lf 8191327237512327004198) (lf 1531963) (lf 1531963)) (lf 15369789603) (lf 3187075)) (node (node (lf 153937533648904) (lf 7969660047360073564168) (lf 153937533648904) (lf 153937533648904)) (node (lf 5033746499) (lf 8781650087062056714310) (lf 5033746499) (lf 5033746499)) (lf 17114718439) (lf 9371900847131911159852)) (node (node (lf 8338730055520019054755) (lf 6124985642184786214924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 119310502109321) (lf 2056379) (lf 9371846809433940754486)) (node (node (lf 3288719403) (lf 747680006884605974) (lf 3288719403) (lf 3288719403)) (lf 8120901705) (lf 3440961) (lf 9150593983432754987092))) (node (node (node (lf 113261375897744) (lf 1130512369932877872) (lf 113261375897744) (lf 113261375897744)) (node (lf 864795044787617948) (lf 891817192172601406) (lf 864795044787617948) (lf 864795044787617948)) (lf 1892455) (lf 8264916049926136627228)) (node (node (lf 14832345243) (lf 828752500516749320) (lf 14832345243) (lf 14832345243)) (lf 125907571876035) (lf 2007267) (lf 109964048269376)) (node (node (lf 100067236438178) (lf 828752500785184780) (lf 100067236438178) (lf 100067236438178)) (lf 5302214727) (lf 1720444884563509310) (lf 109963645616186)) (node (node (lf 16040583343) (lf 882790196339834906) (lf 16040583343) (lf 16040583343)) (lf 1117015867454554312) (lf 3375445) (lf 1130493675550572552)))) (node (node (node (node (lf 1597603) (lf 134702523580428) (lf 1597603) (lf 1597603)) (node (lf 1499191) (lf 909828290805055524) (lf 1499191) (lf 1499191)) (lf 15101304989) (lf 3391845)) (node (node (lf 10403111059) (lf 138001460822078) (lf 10403111059) (lf 10403111059)) (node (lf 105015911309471) (lf 111063023288394) (lf 105015911309471) (lf 105015911309471)) (lf 66527500755045) (lf 8486403079600620503068)) (node (node (lf 14966579355) (lf 909828288926007304) (lf 14966579355) (lf 14966579355)) (lf 126457260597442) (lf 8523817079) (lf 123159530176596)) (node (node (lf 10994520702001000833058) (lf 6494001592850987663380) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 48933972254741) (lf 3244301) (lf 9371972915721065496640))) (node (node (node (lf 13221666949) (lf 1130496975293464602) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925158) (lf 855785095410728998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332690051161) (lf 3359091)) (node (node (lf 450583) (lf 1130534363252768862) (lf 450583) (lf 450583)) (node (lf 106115691421873) (lf 909834883848290372) (lf 106115691421873) (lf 106115691421873)) (lf 1630362445313294378) (lf 139649520484396)) (node (node (lf 123158188490896) (lf 891787499989942280) (lf 123158188490896) (lf 123158188490896)) (lf 44535120437257) (lf 2039929) (lf 8412553067204515938358)) (node (node (lf 130303739125901) (lf 891794095449096212) (lf 130303739125901) (lf 130303739125901)) (lf 6376071191) (lf 3457325) (lf 136353669906516))) (node (node (node (lf 774704907479523460) (lf 1130512369261789222) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 105015911211163) (lf 7969786166841337839658) (lf 105015911211163) (lf 105015911211163)) (lf 1876069) (lf 3416479)) (node (node (lf 87421711769747) (lf 6493929528659879837704) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235326147) (lf 118754235842640) (lf 15235326147) (lf 15235326147)) (lf 17114718383) (lf 116560447045686)) (node (node (lf 125905692565667) (lf 7010429357724455305228) (lf 125905692565667) (lf 125905692565667)) (lf 118760746303624) (lf 2056413) (lf 136351656640566)) (node (node (lf 7449468971) (lf 101165136740374) (lf 7449468971) (lf 7449468971)) (lf 66526963769429) (lf 3178821) (lf 9372062998708729348180))) (node (node (node (lf 5435957261) (lf 1130534360165761072) (lf 5435957261) (lf 5435957261)) (node (lf 69823350956087) (lf 104465953521726) (lf 69823350956087) (lf 69823350956087)) (lf 61029808136231) (lf 102265050841116)) (node (node (lf 14832345237) (lf 8191093033839028895752) (lf 14832345237) (lf 14832345237)) (lf 125907571875973) (lf 2023635) (lf 126456722931776)) (node (node (lf 1035927981531652258) (lf 7969786150348663422988) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 7449731143) (lf 140203773386943) (lf 123157785346106)) (node (node (lf 11879702701) (lf 7305658340891777351716) (lf 11879702701) (lf 11879702701)) (lf 136354476007624) (lf 3359063) (lf 134702523547656)))) (node (node (node (node (lf 1409392645) (lf 1130488178931875862) (lf 1409392645) (lf 1409392645)) (node (lf 11437512784544503578646) (lf 1071957877390688292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 794719) (lf 3424615)) (node (node (lf 14161240211) (lf 134703328591940) (lf 14161240211) (lf 14161240211)) (node (lf 140200551833775) (lf 999917876880851032) (lf 140200551833775) (lf 140200551833775)) (lf 8121032807) (lf 126454307012636)) (node (node (lf 12953313437) (lf 101164197412872) (lf 12953313437) (lf 12953313437)) (lf 44535120453701) (lf 8523800679) (lf 139652204838996)) (node (node (lf 102266259734699) (lf 6494019607249497178132) (lf 102266259734699) (lf 102266259734699)) (lf 119311307530437) (lf 3244303) (lf 123158724870216))) (node (node (node (lf 598025) (lf 137999044706330) (lf 598025) (lf 598025)) (node (lf 9076653868811560468630) (lf 101166210482214) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101321433) (lf 3252619)) (node (node (lf 12215050386) (lf 6493884492663606050824) (lf 12215050386) (lf 12215050386)) (node (lf 106115557171377) (lf 972885278631592004) (lf 106115557171377) (lf 106115557171377)) (lf 892973) (lf 7822320301741961707564)) (node (node (lf 11476967587) (lf 999873890375827464) (lf 11476967587) (lf 11476967587)) (lf 57730333810761) (lf 1693419988130267224) (lf 7379562420672666271798)) (node (node (lf 103915460010125) (lf 6125057705276382412822) (lf 103915460010125) (lf 103915460010125)) (lf 1540295950055702550) (lf 3522871) (lf 136354475212896))) (node (node (node (lf 94568470126724) (lf 1130507971483648042) (lf 94568470126724) (lf 94568470126724)) (node (lf 9224218816401005428890) (lf 855785096081817648) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 107598678076773038304034852) (lf 3539325)) (node (node (lf 837756402579759250) (lf 675614717875765256) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 14161633475) (lf 1071978764487688286) (lf 14161633475) (lf 14161633475)) (lf 1949932) (lf 139650191573046)) (node (node (lf 125355399856260) (lf 7969660049559096819724) (lf 125355399856260) (lf 125355399856260)) (lf 1687755) (lf 1941725) (lf 9150593966940080570422)) (node (node (lf 11879702695) (lf 7969849206241004863510) (lf 11879702695) (lf 11879702695)) (lf 8120901717) (lf 3227975) (lf 9371981940512506298464))) (node (node (node (lf 9731940489) (lf 138002266783818) (lf 9731940489) (lf 9731940489)) (node (lf 96111964126363120197550110) (lf 107764488208452) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 131407143526567) (lf 125354795368476)) (node (node (lf 1302559) (lf 7305658325498614562824) (lf 1302559) (lf 1302559)) (lf 1026930679425286276) (lf 2056371) (lf 116561655005256)) (node (node (lf 3288653833) (lf 6051207677487115059220) (lf 3288653833) (lf 3288653833)) (lf 16040714443) (lf 1148555359906676926) (lf 8486457139288823463994)) (node (node (lf 11879686289) (lf 828755800930730020) (lf 11879686289) (lf 11879686289)) (lf 190221820592202) (lf 3359067) (lf 1130511267736879112)))) (node (node (node (node (lf 9463472261) (lf 1130507970141470742) (lf 9463472261) (lf 9463472261)) (node (lf 105015777091751) (lf 8191327236412815376420) (lf 105015777091751) (lf 105015777091751)) (lf 140202833862863) (lf 3359083)) (node (node (lf 117108525670547) (lf 1130534361642156102) (lf 117108525670547) (lf 117108525670547)) (node (lf 9371810785588751548574) (lf 130854232637544) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 7047258185) (lf 100067101294636)) (node (node (lf 15100780689) (lf 7305793433487435923464) (lf 15100780689) (lf 15100780689)) (lf 48933703852103) (lf 7986798647) (lf 139653010145376)) (node (node (lf 26941055131685) (lf 101165002522644) (lf 26941055131685) (lf 26941055131685)) (lf 121510599237781) (lf 3490073) (lf 8486511190180933402696))) (node (node (node (lf 109960827576452) (lf 134702523777060) (lf 109960827576452) (lf 109960827576452)) (node (lf 136352328261814) (lf 1071957877524906022) (lf 136352328261814) (lf 136352328261814)) (lf 827491) (lf 3449251)) (node (node (lf 5972877333) (lf 828743704423596040) (lf 5972877333) (lf 5972877333)) (node (lf 869299194305118384) (lf 972886377069412422) (lf 869299194305118384) (lf 869299194305118384)) (lf 15906676909) (lf 125355869110316)) (node (node (lf 12013854883) (lf 999873891047030792) (lf 12013854883) (lf 12013854883)) (lf 99135754527523827993837576) (lf 1121531563521802424) (lf 9150449851752004452406)) (node (node (lf 8707655931444491223180) (lf 6494001593950499291158) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 8120901717) (lf 3309887) (lf 136354877866086))) (node (node (node (lf 1695889) (lf 1130525563669954602) (lf 1695889) (lf 1695889)) (node (lf 12685107357) (lf 855780693203468336) (lf 12685107357) (lf 12685107357)) (lf 1099008066820260004) (lf 3441023)) (node (node (lf 1286173) (lf 693629116385280008) (lf 1286173) (lf 1286173)) (lf 11953868501719538221060) (lf 1933488) (lf 116560715481146)) (node (node (lf 6912663591) (lf 6051207673089068548108) (lf 6912663591) (lf 6912663591)) (lf 5436465227) (lf 2089087) (lf 7379562422871689527354)) (node (node (lf 12819226795) (lf 101165405175834) (lf 12819226795) (lf 12819226795)) (lf 123709622493385) (lf 3178833) (lf 1130480481410842632))) (node (node (node (lf 11879456905) (lf 134705074077790) (lf 11879456905) (lf 11879456905)) (node (lf 106115691405487) (lf 1071964475802632260) (lf 106115691405487) (lf 106115691405487)) (lf 131407143297191) (lf 6863008536317934354460)) (node (node (lf 4228112407) (lf 828759097586614280) (lf 4228112407) (lf 4228112407)) (lf 6912811079) (lf 9224480056518695862450) (lf 136352864600136)) (node (node (lf 7046832165) (lf 7010438369321756573716) (lf 7046832165) (lf 7046832165)) (lf 1071978770998051014) (lf 3318163) (lf 109964048269376)) (node (node (lf 3959873587) (lf 7010555471708161441828) (lf 3959873587) (lf 3959873587)) (lf 1810525) (lf 3490139) (lf 1130522262853320712))))) (node (node (node (node (node (lf 1597573) (lf 1103463281961631756) (lf 1597573) (lf 1597573)) (node (lf 12550824099) (lf 855785095276511268) (lf 12550824099) (lf 12550824099)) (lf 6510321693) (lf 3490145)) (node (node (lf 10403094675) (lf 1130512370872401982) (lf 10403094675) (lf 10403094675)) (node (lf 140200686117039) (lf 1071965575314260038) (lf 140200686117039) (lf 140200686117039)) (lf 1108012517094375590) (lf 9371810766343270563868)) (node (node (lf 1826975) (lf 855785093397463048) (lf 1826975) (lf 1826975)) (lf 127007486173379) (lf 2007269) (lf 1884262)) (node (node (lf 1400875) (lf 828752501322055700) (lf 1400875) (lf 1400875)) (lf 14295916691) (lf 3383707) (lf 126456722931776))) (node (node (node (lf 11074117765) (lf 137998776467478) (lf 11074117765) (lf 11074117765)) (node (lf 100617327796375) (lf 7305703377987562766374) (lf 100617327796375) (lf 100617327796375)) (lf 1144037465621381278) (lf 3309935)) (node (node (lf 116558232961156) (lf 138003608223824) (lf 116558232961156) (lf 116558232961156)) (node (lf 175926223028272) (lf 7969885260326791331908) (lf 175926223028272) (lf 175926223028272)) (lf 7449698347) (lf 116559775957036)) (node (node (lf 123158188507292) (lf 882780300735184904) (lf 123158188507292) (lf 123158188507292)) (lf 57729259986953) (lf 17114783975) (lf 139653412798566)) (node (node (lf 97318390292645) (lf 7305793440084505690132) (lf 97318390292645) (lf 97318390292645)) (lf 9002984002601856041108) (lf 3162407) (lf 123159530176596))) (node (node (node (lf 1206988890464952324) (lf 134702523793446) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 34638576050203) (lf 972868785957175334) (lf 34638576050203) (lf 34638576050203)) (lf 15504007363) (lf 3219847)) (node (node (lf 1269787) (lf 666607518621007880) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 999910174259544138) (lf 13356277955) (lf 13356277955)) (lf 16040911055) (lf 105565330604086)) (node (node (lf 1351717) (lf 6272559594774731063308) (lf 1351717) (lf 1351717)) (lf 118760746303684) (lf 893021) (lf 116560447045686)) (node (node (lf 4228259887) (lf 7969741119849947774998) (lf 4228259887) (lf 4228259887)) (lf 729161) (lf 3506497) (lf 9371954912317672259668))) (node (node (node (lf 1187857) (lf 1130514568956166192) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 104465953325118) (lf 1564735) (lf 1564735)) (lf 61029942616135) (lf 8486276978811053899804)) (node (node (lf 121506572230797) (lf 7010501413119470108680) (lf 121506572230797) (lf 121506572230797)) (lf 125908377182403) (lf 2007219) (lf 1572928)) (node (node (lf 126455515504802) (lf 7969732107153134878732) (lf 126455515504802) (lf 126455515504802)) (lf 6375989323) (lf 140204310388959) (lf 7822320309438543102010)) (node (node (lf 1450033) (lf 84669375315994) (lf 1450033) (lf 1450033)) (lf 123159866671304) (lf 3391829) (lf 1130494775062216712)))) (node (node (node (node (lf 106663500726404) (lf 137998105182220) (lf 106663500726404) (lf 106663500726404)) (node (lf 34638307680279) (lf 101166076264484) (lf 34638307680279) (lf 34638307680279)) (lf 14832803997) (lf 3424613)) (node (node (lf 12013723795) (lf 1130534361105285182) (lf 12013723795) (lf 12013723795)) (node (lf 140200551866551) (lf 118759604551760) (lf 140200551866551) (lf 140200551866551)) (lf 57731273498697) (lf 116558702215196)) (node (node (lf 12819095703) (lf 101164197216264) (lf 12819095703) (lf 12819095703)) (lf 126457663258823) (lf 8121147495) (lf 125358553464916)) (node (node (lf 102816082665643) (lf 828753600833699860) (lf 102816082665643) (lf 102816082665643)) (lf 12544308438262711230532) (lf 3326221) (lf 9371981922920320254016))) (node (node (node (lf 13221798021) (lf 1130507970409906202) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651925142) (lf 882806693175001126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12986944728738600517712) (lf 3391859)) (node (node (lf 100615985488019) (lf 5460866824533992112136) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115691389105) (lf 972885277557784644) (lf 106115691389105) (lf 106115691389105)) (lf 1630363544824922154) (lf 100067101294636)) (node (node (lf 1335331) (lf 909801896888844296) (lf 1335331) (lf 1335331)) (lf 57730333745221) (lf 13872496543863466164312) (lf 8486340043499488362550)) (node (node (lf 103915728511141) (lf 891794097059708948) (lf 103915728511141) (lf 103915728511141)) (lf 5973270551) (lf 3309873) (lf 139652204838996))) (node (node (node (lf 85771571798148) (lf 1130514568285077542) (lf 85771571798148) (lf 85771571798148)) (node (lf 9224227824150620029098) (lf 972878685991010346) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 57731139018789) (lf 3441021)) (node (node (lf 102815008792731) (lf 828744803935240200) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624729795) (lf 122052770775120) (lf 13624729795) (lf 13624729795)) (lf 140203773452495) (lf 125356540198966)) (node (node (lf 125905692565637) (lf 7231790286609372577804) (lf 125905692565637) (lf 125905692565637)) (lf 118760746287240) (lf 2056381) (lf 139650191573046)) (node (node (lf 4228243495) (lf 972878684648833046) (lf 4228243495) (lf 4228243495)) (lf 6510288981) (lf 3195205) (lf 8486529217773582450784))) (node (node (node (lf 3288473609) (lf 138001461477438) (lf 3288473609) (lf 3288473609)) (node (lf 69823216705591) (lf 1071961177267748926) (lf 69823216705591) (lf 69823216705591)) (lf 108203214782563847118798918) (lf 105563585773596)) (node (node (lf 12684861581) (lf 738665112659066888) (lf 12684861581) (lf 12684861581)) (lf 125908377182341) (lf 2023603) (lf 136352327729216)) (node (node (lf 3288653861) (lf 855785093665898508) (lf 3288653861) (lf 3288653861)) (lf 7449862223) (lf 1148555360443678942) (lf 126456320278586)) (node (node (lf 12953460911) (lf 7969741127546529169444) (lf 12953460911) (lf 12953460911)) (lf 1117015867454554312) (lf 3408215) (lf 138001058430984)))) (node (node (node (node (lf 2483134469) (lf 1130496975025029142) (lf 2483134469) (lf 2483134469)) (node (lf 11437512780695877238806) (lf 7969849213937586257956) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 8523620447) (lf 3457383)) (node (node (lf 7748434236364146507923) (lf 1130514570432561222) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551833759) (lf 118759604682840) (lf 140200551833759) (lf 140200551833759)) (lf 7047274569) (lf 136349911810076)) (node (node (lf 15100797085) (lf 7969849198544423469064) (lf 15100797085) (lf 15100797085)) (lf 48933166964805) (lf 1040503) (lf 125359358771296)) (node (node (lf 102266125508770) (lf 828759098391920660) (lf 102266125508770) (lf 102266125508770)) (lf 119311307530389) (lf 3260687) (lf 126457259802696))) (node (node (node (lf 110510650499205) (lf 1130525562596212762) (lf 110510650499205) (lf 110510650499205)) (node (lf 136902151184567) (lf 972878685722574886) (lf 136902151184567) (lf 136902151184567)) (lf 15101305049) (lf 3375481)) (node (node (lf 12215107735) (lf 6051198663690790535176) (lf 12215107735) (lf 12215107735)) (node (lf 12953559225) (lf 999906876395864132) (lf 12953559225) (lf 12953559225)) (lf 7315693613) (lf 8486403088396713525292)) (node (node (lf 12013838499) (lf 74773770665992) (lf 12013838499) (lf 12013838499)) (lf 48933703852041) (lf 136905775325369) (lf 105565330604086)) (node (node (lf 130303739076749) (lf 6272631657866327261206) (lf 130303739076749) (lf 130303739076749)) (lf 1540295949652901910) (lf 3359035) (lf 139653010145376))) (node (node (node (lf 1216014783430770704) (lf 1130512369530224682) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 9224227823600260169882) (lf 101166881570864) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 125909316706469) (lf 3359103)) (node (node (lf 86871888846994) (lf 828747002958528520) (lf 86871888846994) (lf 86871888846994)) (lf 15235375299) (lf 15973843120) (lf 105565599039546)) (node (node (lf 1026915284114751620) (lf 8191020978444014092300) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1663170) (lf 1941693) (lf 9371972910223507357750)) (node (node (lf 12819243183) (lf 972859989864153110) (lf 12819243183) (lf 12819243183)) (lf 66526963769417) (lf 3293511) (lf 9372063005305799114848))) (node (node (node (lf 1187981) (lf 16443179088) (lf 1187981) (lf 1187981)) (node (lf 96114251527134608588390430) (lf 972885284000301124) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 127008828350631) (lf 126454307012636)) (node (node (lf 2080595991) (lf 7969741112153366380552) (lf 2080595991) (lf 2080595991)) (lf 1026937276495052932) (lf 1859795) (lf 123158724870216)) (node (node (lf 7046832167) (lf 6124994653782087483412) (lf 7046832167) (lf 7046832167)) (lf 14966972615) (lf 3162371) (lf 9371972912422530613306)) (node (node (lf 12953460881) (lf 7010528450110397169700) (lf 12953460881) (lf 12953460881)) (lf 190221820592154) (lf 3391835) (lf 1130512367248523272)))) (node (node (node (node (lf 10000343173) (lf 1130512368188047382) (lf 10000343173) (lf 10000343173)) (node (lf 105015777091735) (lf 972867686445547556) (lf 105015777091735) (lf 105015777091735)) (lf 140202833862815) (lf 3391851)) (node (node (lf 117108525670533) (lf 138002265931850) (lf 117108525670533) (lf 117108525670533)) (node (lf 9371810785588751483038) (lf 7969876249829001691198) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 8121032777) (lf 102266124582956)) (node (node (lf 15101075613) (lf 7453367386077380771848) (lf 15101075613) (lf 15101075613)) (lf 57729796874311) (lf 974903) (lf 126459138850916)) (node (node (lf 26941055131661) (lf 972878684514615316) (lf 26941055131661) (lf 26941055131661)) (lf 119311307415701) (lf 3522841) (lf 9150593976835685220424))) (node (node (node (lf 13422952585) (lf 1130514568150859812) (lf 13422952585) (lf 13422952585)) (node (lf 16644513974) (lf 8191210143922015158310) (lf 16644513974) (lf 16644513974)) (lf 843875) (lf 3473785)) (node (node (lf 5972877321) (lf 7010429355525432049672) (lf 5972877321) (lf 5972877321)) (node (lf 1597507) (lf 108858631127110) (lf 1597507) (lf 1597507)) (lf 1957999) (lf 126455380754476)) (node (node (lf 15235080355) (lf 5534689831825006821388) (lf 15235080355) (lf 15235080355)) (lf 119310502125765) (lf 1121531563521802424) (lf 109963377180726)) (node (node (lf 8707709976289488486540) (lf 828753600967917590) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 729173) (lf 3350935) (lf 139653412798566))) (node (node (node (lf 1433759) (lf 138000118644778) (lf 1433759) (lf 1433759)) (node (lf 12953559213) (lf 891809490222497840) (lf 12953559213) (lf 12953559213)) (lf 1099004218327990436) (lf 3506559)) (node (node (lf 15944730714125) (lf 6125057697579801018376) (lf 15944730714125) (lf 15944730714125)) (lf 11953940559313576148996) (lf 974947) (lf 123157785346106)) (node (node (lf 10847144912193109418018) (lf 6124994649384040972300) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 5436465223) (lf 69826438225983) (lf 8412580091001303466042)) (node (node (lf 16040452267) (lf 972878684917268506) (lf 16040452267) (lf 16040452267)) (lf 136904298930389) (lf 3211601) (lf 1130484879457419272))) (node (node (node (lf 1450129) (lf 138003608961118) (lf 1450129) (lf 1450129)) (node (lf 106115691405471) (lf 108863999836230) (lf 106115691405471) (lf 106115691405471)) (lf 135805189808295) (lf 7084369465202851627036)) (node (node (lf 6375858207) (lf 7010555456314998652936) (lf 6375858207) (lf 6375858207)) (lf 12027736546106405347394) (lf 991349) (lf 139651399532616)) (node (node (lf 7046733833) (lf 7969669061156398088212) (lf 7046733833) (lf 7046733833)) (lf 12396644407632502259728) (lf 3350935) (lf 8486403099391829803072)) (node (node (lf 3959840787) (lf 7305703376888051138596) (lf 3959840787) (lf 3959840787)) (lf 794717) (lf 3318163) (lf 1130525561388253192))))))
set_option maxRecDepth 524288 in
private def p20415 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18402f886b10ca2c9c4338bef094e21b25f7c54317fd21ae4268bd1104e214c0e580f500ae165431a85d500c221ac1938c0505fe0afc1628bee980b018402f854308ca119c6024c07801a0592413c84d00c2017c2a18b6309a211f40818107180e060445583b1104d301e080806110622ff644d83f317f9224e40e862d910e0ec4445421380c22284593835911360afc1648892841f084c107862c97f32c9c4504b9b8b22015a426c1031099224e5fc8892909b2134083882502022054601888d87e62082426cc07109a02ac02f817917362232317c64d0c5e1382603c84d015613d42748267046a301c0838c0982f222aa603c2110836150c3a7473388361cca426c1011056041c42883f3109e2c9c1d8884c980b13444364c0380c20d52600c06100be150c1b28369113622b45ffc47d09a12ff61aa889697f707444304bf986360bfa5fbc46502cd2db61b78b6c97eb18942dd4bf383b213425efc13517bd2fc608880b297df0d6443345a581f216925f6c08517d1174631a85d097d704d40df4be9820602ca2ecc5bf0bb12f9e2a281a90329169613a80cb0b7a17fc2d245898b12015a5bfc24700ae2dfc0654be58576090a5f1c1d909a92f862e282aa97bf15140d3819697bb078c26b4b8982662e225aec07f16b92f6e0eb829e96bb04045ae800916de13d42748b7d046a07540328bd902cd2ede27f8bb697b3131c5b14bd783d20aaa5eac26b054d2f4e0e9819897a315145e345b98c9a16e25e7c01f16092f362f185bf0b1d2f2e03c81b103f12f260108b048b8b18ec2e24bc78276076c0cc4bc583aa05925e1c5311783152431c864d0c952efe02c857c977b021405a453389fe0f5420085328b07160c2f54bbb83aa2d92302c60508612ee62a18545055e0a6a5dbc50d0a6117de32685f6976b12fc26b463b8c7a18ea5d9c59900ad2ec64178b6f103917c62f886090cbd179e32685e6975f145c20c8564975b15140cb81950012017c5ae4bab891a2bc25b7c10916dd013603b804c8caf196432b8b4a906720b42538832884b10943f14ba983ce2e9a10fc5430a8a043c10f82a2974f152c26e406f90b22c9c42b406b80de01ac3ee4ba582de05d43f24ba38ff22c9c3fb407380e6015a5d0c06105452e7e214885c973b007c58b4b9b8a8a150c27a84e9020a2ddc11882a295ef191c2c5462d89c2152457b862c8b0f161c2b24b9989fe161c5a54b9786ee2e5a2c4c5910c8a16222bfc5d900ae15fc2cd4b978a8610a25cac00903312e4e1b4836d10ce2c9c43245af8a9613622bec01f007107ae02b859903d615f42d74b9181ee03ec4124b8f80e601bc3fd4b8d89821aa2026c0e900992e2e18184809713078410e81648b4718942d14b8781c62dea2d3c6450b4d2e165be8b838a9e152c2a281bf038607745c0c1350331174e32285d296ff1684323859296fb04142a2854303ae0acc14f4b7b8a8a03625bcc05903f12dde2a28543020a0ac414f4b7580ea00e25b9c01d00712dc632d861f8c9a187a5b7c54516dd05660ee819482a7054c002815896df023406d404d804a01325b6c36b06ce229644e8b2711492dae2a2854316d3016402d82a296cf07845b2c13302c92d8e2a584d496c30b1c1864b5f800e192600681508b0f195c2c386490a912d762a280da95df0ddc214429d8a1a2bba14dc29d00be0a6a2dac4c50ae116162c285b4827f04f409f84fc8a7314141f085388a670e442f585330b07160c3204b5b880e10c25a5c50d0ac916de5a585b68b0318ec2c085c5054d15e62bc85dd07010ece28d82fd07652d662928505046e14f25abc139001d2d5628c85648b8317042d8c6590b612d4e2f3864d0c052d4627f8532969f02b410a46318c6213822f4c63d0bd12d362a185210ae116762c1859c91a700d41e388d28beb19642fa4b4b8cb218da5a4c07f03f12d1e28285388b6716042d98214968b13842fc863d0c6117962f285ed8cb217b25a1c54504a2094c1038192968307dc0f78064967f050c59ec1df03252cee28f83c3015a0ed259cc2610ab52cde0ed81928aef0b7400085cd0c8a15da302c63b0c7a181259ac50708b615541d14b338006002c1794b31826e04d45904b2f84a22c8409a8b2d83ba064a595c28104a12ca603e8038964f0dc41678358964b021405047a98f5a126c3d44323864624cc18f892a86472c6449b832312512c8e050800902a909562a2825b04a92c862a28254963f016402e8422963b097c2ad4b1b80ba01840924b19866a0c744964b1780f600ea307c5490c1e18f43274139826e04e427e4b1586e20c22589c37306b12c462908420961f14e42918310961b135426e81d916170dec0324b09820e108a29fc5230a7d2c1e0818124960b01ec01c412d80f60d1401d4127825a016409345418a0a1502581c5050a4214f2580c05f02512bfe03e803c884b1fe41f987fe88431094030842095fb1524153864b0c9a170a57dc51307b214ca57cc2630ab52bde32c864895eb077c0ca4af382760642578c4ff0a62114c306c6390b5b193430641a5834a15242d6862b0ca12bbe2988aed8ac62bae31b8ae98cb2195a573c4ff0a220f242994ae5812a035a571c4f709da121c2408ae183c6059256fc4ff0a2614ca56ec385070e003a56dc1fd04d2092256cc13b03b605b256bc3ff082a0fd2297c4ff0a5d) (ReplayFast.packedGroup 6 0x165603e806486d313d42748235094a224c252824710760b1444b83b111410b162a2883b07e62144108872a842701bc212418d83b201bc3f4807d031a07361bc8064831b205c252886b10ad00ee01d818d039a01bc3fc84a7100906360ec807f00ca01bc10981cd0fc502c60c680b084270dec037821307e607343ff421380de1fe40e6c0b3031b000c582403b905a084c01d8543173e21641f9882c807701bc3f4885910c20da40c6803b00ae189c42d403b80de1fa4430836900fa165431a85d507e61dc416281cd05fe0c4c01d80030165084e03787e900fa0764032837b0425189e036880b0af300745ba421390b2084c416418d831a072c0e4884a831b063442a44a586f60e0a037cba716fa2e9c0378b62839b21842368844831b073c422406f83b206340378627039a2ec41bd83790c5901be252806f03b2063431344a5839a06340348071101e2e1c41a406f839a0dec412837906b601bc0e587db039a06342a2883116de036c40f80870176204a037c1d9031a01bc5e884a500fe1662252c1cd105a2dbc40b837b06f221741d8882680df12940ec81cd031a20741c182fb0c4a01bc42d884510be0d740e78339172e20942bc481d894a07640e6837b06f220cc4138825039e2072252c06900e2129240ec35b039a1f6e40e88350fb62dbc1d88822904f07340c685451062209c42b4833839a06342a2882b108a209e5ca80da904b03f407f882516de20da40ec3210af1164642c8bdf107d15fe2bf85908fb70dec453477190ba0ddc42b40fb81f203ec445462780fe0192312c545032a17660fa80648b7701fc09245a187062d8a0e6c1cd0a8606342d084288b5701e42cc45a1839a0dec5b1459b89821dba2ccc1d500c9129640782bf10b50e0e27884e90a860764252437386e60d521a9c353112e0d7444c435386ca0d7c44f42bf83a62f9a151c013008d087e02b85990bfe189c26141cd96c60afc0e6821f03b2078c2cd421f839a229c0c685430a8a087c1c1885d06a603e45c8888b05462df4114859b90d205d442843538a86134423281cd11420d4c445859b0b4216461ae82c50b210d4e2a184d108ca0d7403881cb00ae165431a85d506a616442d0c89b17de3024428459186420bfa1c1c1cd0705087e0e688a1114e0de444d859111160e0c42e85a1043e2e422d0c545031a150c14f8321039a228403885a1038a21a4157887e8b430d742bc459b91420d7403885d50c6a165402b81c50bb116460e6837911360c841ae807101f20e0c42e81cb0af3015c2bc8590870715145e885aa839b07340f181d900c60fcc1aa886702ea213a0e6c38306aa07341f9888916fa2e9a1c1c1cd07e60de41ba88970b420ec441d41cd8b3607340e582bf07e603ec44f807106c2015c2c886450bba16ec1c1889717de213c0bc88a287070d840388321082a0e0a2ddc3f3113e01c407d836100ae164432285dd06f2225c190889f06c2150c2a28771082e0dfa2cdc59b0c4a07942dd888a8c4b16ec4458b7710fd166e15f859b07e622240f28b7710e9087e10f887e8bb32df443445bb8a8a091c42e8bd103be16ae0cc8851026a05c442045a19112079410f88748b37091c0e6c3f3057e151442c8bd103be0732252c48709a10afe1ba8354839b0664427813502e220fa0c6c101031a01c441a818d00c2041c03888a707e617620c6c84d0202018402f818d039a20c45938bef1065083e2cd8056839b06344268bd101ea018402f8103020a041c15f81cd04ea129412380570b26165c32386250b4216ec2d5881d164e209c41d820f0197020c065420f848e100c25388a10fb6157c1078278907722344124827915a0fcc452481d97a209d4123889d11360fcc2af889704f20d641068c068b57213402f8061031a041c5f78bfc839b16ac0e581cd110e2fbc44745ab97a2215442b8bef10c91296030805f094a2db444d8c0117f112965f7889b06c2226215fc88711162c9c1f9888884eb01bc109c3f310b90636109818d020a20744294213831a084c4268bd1021e21544478275094e222213ac84d17a2218c07a818d0426223c42a81cd00ae018402f8359057e0b24442420f89461294107418d909a2f444368213180620cc4268bd110c603d443280570b26191c2d58247104e06340cd8274904f084c42682fb00be04bc27884e90902059a13ac213180620cc123884d17a2218c07a886500ae165c31285bb05f6209c02c805f09e213a4240816b03f208341528274906721345e88101106620ea436c103020e205c435c3b110b921960e58bfa857f165431a85d5057e003418d8bf705fd218e109836d06d6041c456421380c2084c1b2835f0bb30d5444f421380c2150c02f84d108ca21345e880f510c6084c42f88a903960c8402b85950c6a17541aa82ff058a228a109c86300c2150c02f84d108ca21345e883270426176417f83b1057e0b141ac81031041176607a85d50c6a165402b81cb02060ec440b421380c203d44268bd100be150c268846510c60c9c432810710ba229c0e5838300ae10ac2cd85d90a860bfc1628421042521962f085e30c6a16fc2ea859b05fe015c15f82c503960d6442c486390a60414081881d87622072429c107020a222a413c82710a604144314853909a209c030805f10a62e4c4368bef10ca0d941aa886690a721345e8882710a6)) (q (ReplayFast.packedGroup 6 0x195c31b4b2f8c1a14c2595c4ff16472f0456f4b19847214f2009c013008903de01580a6819703dc0654b158c0e193a587c1e102c92bfe017800e958f111c1b6c52b09f90bfe1b6846705fd2aee084808d01712ae625588ad84ce061c12748ab80f20142454c0ed0ab5229e13d8201049d22965748560914710ec22948a187760e4244fc4310c0e197a44ec40b0ab5226e20583a29133149429d40a58152000c052489789ee116a449c1dd0541223e25c84dc911b12e42ad488b8a0a0be613184bb0ab50bc6178800705f12226278855a910f0b241794885968e13ac22e487f8bd6193a436c41710d70ffc21844ad8c661874256486989ee117422d802f05960bca433c26704a121961748b3487f3105c1fc48638bd619045a845e98bd20e42430c50d16a1173e2e785de90bf027c1d4485d888a110c00745d983da176242dc25b0ab5216642b857487f710041fd4857899a132c08e4855899a0192429c5c50551047608e811700c921461de884a909f07cc26c484d8c761882425cbc116a121162fc863b16a1210621e84ac907f01dc032483b8006054241cc2c7067e0c2241bc029009d09e6123827881ab021c08080e101a920d60368019008d20ce01480509063134c2ad436b90620d841b58ab890632b1c1af8aba905f11cc23c84fc905b112c27e482b8aae1352414c40f0ab50b4e16982d109f9209e0e58b7e904b0b3417948238572156a410c4cb0add207e0eb807f056607e240ec10f00c9205e00480a0902b0ad42ad4803853e0a8412e880290270ffc2bd480f83b207e2405c05f02450096012804e900b0a84401c201164109fe13f80648ff3044c3fc47ff805e0bca3fec0b300160c223fdc37706211fe60f28b0a8fef0ddc18741b7858e0ddc18441b5836e06d42ad47f5858e0bca3f8c00d05e91fbe282855a8fd7155c26e47e39662054214cc7e305311fa616383108fcf009c02747e5804200e23f1c1e50add06f616082fe803b007402741b9837a155c0dc46598ada109a32ac56d03ca0a82329c07700a119462e482a88c9b03bc078855a859b0b3416584fc8b17009c2c5464b810a2efc059457f810a02ca119c02501d2162a115c22b09de08ca1b2c3650afd191e2828b0e8c8b00ac591463d8a8a2cba318c02b02a118ae19b8b188c53151459543938a060e4a1c8c503072114c627f85308a6b13fc29a438f8a060e3a22ac50108a91146280845088a7140422946238c7a18c230ac63d0c291826326864a8b9719145cd45c98b9617222cfc5cb0b3d181e30486068bfb18242fe45eb8c1217aa30ec62b0c45185e31586168bb718ac2ed46118c56184230dc6590c3916fe2df86288bc716fc2f145ff8bfe186a2e7c6470b9d152632a85488c9f194c2a4464b8c961522319c6510a9115ee327854889c318cc27040018af600022dac5430b6914fe282853e88bb141c22e45758a8615d22b8c5430ae109462a282508adf150c2b745738a8615ca1d2c5090749116e283845a88c7141c231445f8a0e117a230c50708c10eae28483aa874f14241d343a38a120e8a1d4c509075114ee282853a8a7b141429e42578a8a095a129c54504a5093e2a2824e8fc30d4403547df81f22092037c06f17451f762918b468fb70b3c58a477180422bfa096c02302591d3e03787fe8e6f01bc3fe473380de1fea341c06f0ff119f603787f68c6b01bc3fa462d80de1faa313c06f0fd1189603787e68bab01bc3f245bd80de1f822d0c06f0fb9166603787f08b2f01bc401459384be06ea2c8c103016d02c608180b08b1701dc027454f820e10d409244a5820e10a2212c43501f7041c21340738bfe16f2035cb7d002f03ec00b806f0a8a040406d8003160a1fe43f8810116f6038406e8b8716de01bc3f587e100d61f743ef81c701fa005421280430b16191c2c980730ff51096037819b033e2eb43f440fb81f6005c2a2810101b600245ae8bc48707002c17b43698a8a2f4a07dc545002e040406d800300fe2dbc27a84e9046a01bc07d80390fe103ee2a2810101b6000c03f8b6f01f600e4162c06f0fdd03ee03f82bb007201bc3f387e1042203ec39b4017974e2d8c00b807f058a2dcc03f81d517a2153c2a5836905762f240e081f886d301fc0ea84f509d22ca40028bc502ce08bc5ec835382060192162c06f00fe1094083837b0b310afe02c805d085109d60ef84d0839b008401e40fb8a860734135874e802f005c5d340578b2e015a039c35d00e5005e00b8839105601bc3f18173039e20a200bc0fb002e13d42748103046a21bc109c2bb0471073e0108b2881f7005c27a84e901f6213c4518103046a208410981cf020e2282109c1730b21073e10885430a8a091c39940fb802e03ec5ef810707e621044288173115503ee00b810709ea13a40e7823501f60bec13a82470589073e0818016839b151439540fb802e01842d04017802e2d8a01dc07d0399005e01d80fb06f201742a281d3033201bc00b81cd0fe103ee0e98624802f03ec01d81d30a8a06540cd8199057e2f7c1c1835300ba005c0e6c0050071005e03787e70ff61f943ee81cf002e01b42c48046807700ec5b180fb81f620bc0e6882481f703ec0e6cb97094900ee01d8b62831b19f41368682807700ec03781d9031a1f8c03e81cd102a129441883b1106d063601d818d06d20de45cb81d90426) (q (ReplayFast.packedGroup 6 0x12d43524cf386ea0192678c259040209ec12846bd896a1af2677c19303a63272676c1f91959319e1ba84d48d230b5c1648c668d1f1a4434784070f4d1a4620284090d2133ae259870499d307cc26e4ce7897e1352672c4b30d25338e164800e99c313bc3144cdf851e3376294857299b715141008ac699b3106458a4cd7868e008c1a6480581ae201266ac4b30c11334e283885a99a310f42598ccf8c1e114a5ffc4b317fd333656e83a3074a0b2404e800e90b7151442d45878a2e106c2c34ccb95f61b5264ac00f01423252659ccc51965332603082a0998f097c3f74cc589fe14043904ca584d23292661c26d19492eb62888bac992300240058c910331323602f806119193306085829e98c331841554cbf81ee036c0794be197c22d42256c187095921062598840997b090c41e45198a3209b42b14c8d991a0662422c50d079a21141fa41098212023406b4c878a1a321c3104cbb888232e6291848091a702b4469462b8a42208203ac0750c5532de6578820996b00e41a54cb3895a1c5c5c387209963001c0aa4caf89c6156a656c37509b107c60f881c29957017c09546578cae2d42654c2fd08dd12be21f84c1095d329e09a8460994b214c56f4ca389fe140c3894ca182020192603c6090c722eda5ffc6090c722ffa426c84d180d327e0ef84da993b077c26b4c9b8a4215ca256c4b3087a12b264cc50d10952f065e08534992f143428986d4992712cc3904c8f87b2304a413c0f9104d313e03d803e97ef12545fb4279839609e21b2c07106c9309e0ea8c26988f0c9c6234c49989e3122602c4b3180931e6036804496df075c5b743f987fe0fe214ec4ff05392e7e2058b9e827b04f463c4c1d811a3072450c26d16a91956089865485471014450406980d20a8a314c2590c512bee27f8afa95e7076c57941ad835a323a028c4bb06aa0174028800706ad323e6478c9300a1325616483a89927001400381931923018c1ac4c8f80b601740c98c8d801a0d62645c37b03be0192573c3771071160e2c18ae699130f7421c4c878c7614c2642c2010459320e2768b4699030a1460b4c7f8922052c25b88a298fb07540b541838306228c2d4c5ad0b5131ee004800302a931e610d816898ef04cc0b44c758a5608c427c848698e713ec11846598576265a0afc37b02261962098c13102bd31c65468a9d094e29423ecc40b0749146e28d85110a2e1f62626c32118b10c8e2958441090101d603a832295832c840d3863c8c5701d449b862b127501d66268ac0803b01d400e4c5d8892003a59bc13b166d27b64f6817518b931be331814b0ce931b625d81f8932f01fc091812b03f20be620682f8930f07540b345cf932e22f40e7898685bb0d7c1608329003201b41df83c305ba173c1bf47c5877e0f0c1e487c4963b2c740914c6b807e2c5c02e8007061131a6200838e98cb10046324aeb8ac22bac5a84c6782a21182632c5e7071d318e1c484fc98c3181c2e34c5f858a156a62ccc59065a0ccc55f4c5d82e227fa62dc4f70751311e18f8c468b7b0ec42de4c59954a0ce45544c5789722ff262ac5c9054d314e12e80d698a314445a84c4998922a9c19d8aa898930cc46244c4f86360c9c1928ab4989b0c9419383211599312e32b8bb68d071f843414c49865a2af2560cc49066e0ce45604c49957a0cec55f4c4786322482622c43d0966114a482c44108b923e648288f8856b156c15a8242891310ec2284485891213ac2424c43863629d2620c507111930fe1358b4a987b30d448545ef8b5a17ba61dc405086130e625c845a88ab12dc22a4c3787fe161a61ac321065a29c2619c525046e14ea56ac4bd0ab52b162928b46936b0ebc4da49ed93da05ec5134ac382de05c44814a4b84ce08d2524c17501822612520c8cd017a22ea4d0c91313a202ec4d048a5914a29245208467149522964528ac308d22b12452c46b08da2b52300c8a50c0130c615386618b921982482c16f120930a66148b3a985f156c20782f29337266c45d8179131930b60ba817113f530ae2208486985317b43004c278072309600281648b8317041544c238332064c610c201183f096c1284c1d821202ca60dc37906153066030805d0255305e2948570982b04fc0b241c985620adc127415f8392057a609c8530a6930460598234914f096445349898cea026c38749759312262c1d78974981f14845a34c0d8a8a09642ad4c0b898a3026293856e980f143c2974c0585b6300e21e8450980314a4142857297ff14342974bfd8882116a443c45d08b600bc44343f587fe105c1fa4bfb85ca0bb4007438380060e0a5fcc26d05512fde0ae8a3a97df131426a45b58a4e16d222ac14b08a92f9e290853a97bf148c29d4b15962a10c2270c4e117a717ac1c74bb1884615d25d6c6090c720f045a84ba3897e099c2b84b9f87ba0e8a5cdc4ff04de0a725cbc43d08a52d3e28f8b4e8bcb0efc1c845b38812147c05683bf01360ed42f283908b0b16cc32e4215842a16143214b95882e0fda2f4c5e90af521fe43f838e9727076c09d8166828707545bf41418282050c27e4b9189fa050c5904b8795ae0f0420a85f70c0610c25bfc13302cd2dee03f82bb03f12dd60c08a3a96e714542b14b6f80fe2db6082806496c701fc083806496bb0de4187419183a6069c09a8190966325cc00a89a28caf) (ReplayFast.packedGroup 6 0x21fc68ac2d918712e564468ca319ea1c043d3864f0bd617f45ca4d13911a1e9c3868cf510a1343e26584d490a314444284ccb84ba332a684c4b912091e9e20087a699db2c8c36545a38972118a000c5a30001338625a86b8972b33d412e8b9510fe0e4406382d9013232dc31e8b2d08c200142aa8652972b2e5438546538ca603ca666c005001a0bca665c5f5019e0a3c66f8c170f8f132c21147a787fe1e9a1b6c50708820db235dc4b50d751e6624a849f0f311e6e3e383d70f3532de27c8445165932ce37e871b07961c4a656cbff049d325628685130a1e1d62643c0b30455319e1f683a2978313fc5e04c3197fe0942584c37b161130460688b2c97ff081c104800e973333845a14b8781e601dc0954b4583be15c259fc24f167e13f25a1c2810ae51b0e25a86c2957310fc2608ab916e52bee25a86c0911b103c12e85070a8a2232426c4b90fdd200e06382508f6b13b41ca8b468ac330c42b1449388b6342423143f189262edc603863715d20fc42b0471f890e120c38cc3790611146628c826d1861196e09c81508c57149410083f984ba0fe22fac201051e09422e1c201051e093a237c6090b860aaa1fcc251049e033c0688b3718210d4620c8b5a85ab12ec42d405180a20fe416a840b07be10e216ac35505aa155463342d580a20fe41aa835705aa0b241d183e106ea2cbc284871909620b5c5938cb90c560d4432d870b08de105c2fa870688df1ecc23787948e33303442d8cec8cb71c8c38b865b0e3d1a460ea84d68cb710642fa43f987f21c22311c3ff0f6912a620b8560891714ac22484fc87f301442a2835506ae0dd400682d505920fe4410857509de142c13382810916102c24783a901c2097459684bb196d122e1ab8007001600341aa848b096612a42078ccd07722d54307c3ff0e0512a61ba806109fe0d442fc80d7095220ac596448b8a1215141a8848b081e09742ad84b90e2e32545c3448b85920b5c005837500c20d442fc80d7091612ec12a8cad030e069c2308cb2891713fc67a8691109a1baa1fcc35705ae0b54003800b001a0d541ba8063164e01441a8880304b2213c4568c8719d6064c453848b081e33341dc83f90c1e196c31184ff194e126c5ff460f8e3a183c66543f98e2e1c8c367841715f617d431d83f90e3d122e1aa806306ae00341ba88ad0326229c4278ceb04b20b5c0058061164e0d442fc80d71686122c1338d0f1a262d1438c84171731344e35687271a2312345e94d0f8e462d1438f480386ae0b2416a800d06aa018403180510a1215144018d0e8c47188c26d4d0f98320d5267cc4bb08b5330e030805d0251329e1ff87188c472f14242448b965a13bc2458623166e07841294b2d96422cb41284c9587fe1c5a643c40b023e32521fcc62309de0fe23dbc3ff0f6d2d5627f884a9007102c24783a901c209742ad84bb0326200a310ca3502ea243a256c3ff0f0912a62568254891f01845aa446f8a2e10f426084a905fa123c310861508dd301632084190c0e10c25e9c4ff029633425b8c493190e12a25aac05d02451ec61368cc3085a0aa43308b548d271ec4203869296971edc20386988bf31c0c203867287f3105c2fc865d07f2219e5a580c710cd1a4625c8690968b13042548b7116e52cbe25c84d495af14142a282010a4a13f230dc61b0325213e25c835506ae0dd44278690915b12ec427484d99f22bf2422c4d518da136a402c20104ad197e2598b2f1805196e25984a9091a2132307c6390bee2b5a028c0510e0117d62548b710ac114ce6018bd30c25014602883fb89723442028c05106aa0dd4410857509de0a041ab800d06aa018c200850306a233ac29981930c9e17f467685571642031c1fd453386ea0fd625d84d480a334441fa8050895f183c60143f586aa0d5c59382d706ea32e425d8063001a064c1a884b10e16155c32d405186a23444258855709760d541ba835700c600340c9855507ea014425c870b0aa20b540058061095e047c06b8b430566136a257c439077212bc21e80070016140c402865b19b61c2405382a10a1a03cc12780c703f62d141fd44af8e421434257871f19b61b3c66186eb023e262429943f59a220d5c16b835506ea2c9c1fa8cb90976018c0068193000e12e4164805d0aae12c41a8870b196a1c142fa84af093a1bea32dc4af0e0d0fd61a88d110aae12e41fa870a8c47059424543f58c461c241fa87028c472114390461b888a329a257c503087e130428a84a9095e188432d86231a2a158a2facceb0e161c142fa860b180a1bca2fac5f50c36343a2fdc4b50c9d12be21f85030bee187c31783fb1a2612ba2b0c4c10a2a15821fac43d0a1a140c1fa84170bf217ec2fe86230c3a197c0fd8841115a2d2a578c14b15e1211642287169007200c5a14d1584ce07ec1274d13830e031c0fd8b209a23319c1aa480581ae2012687c4a907ea1c62402c80504a5309e03e8c269a1b11245e24d0b883215825d5c43b0a1e2eaa654c43f098232a23e0c3c10f812f8e5f184dc97e72fcc26e4d0989f218f2683c52b046134162e48bd69a071494680c3e7168d202e03f880b03f121fe281887e99ff14146064b8d971a1ab267ec5210add33ee1f18b4699f3079c26d4cf7920a121426d832317751af625986bc8d230034003869099db018c02e8cec895310fc26084a899eb)))) (q (q (ReplayFast.packedGroup 6 0x9841b5890519462b141e58cb3018612d46038aeb877a1e62562c4b9153200fc1f78905165e117423184dd088a2ccc1598763190e02e605c89cf939e244405d899e953312e453bc2bb09b91d9e1e6876686d707cc0e1436786ce0daa50ac1dd0331283667a8c9893eb1f1439b49d586b2005a4d2c40f18cd245e56e8c66912713cc2ad45a58396169242cc1e102cd00a642c80290972224c0138151088a116a2d2c2470b491dee0f284d08cbf197c38e475b8ef609a43ad48fd84d60aa242cc0290972216423148ab863224aa449c0290b450856286821510c118ae31589a490b306c426e46c18a561e6c27e43c5878a1b02425c26b0e5115ae2b588e5185a27aa3b3c3d70ecd1f4e11887cd812213f231ec05b00b20a7a014c0290c7a22ac44747bd863e0ce448547af89fe3254425479b84061e6a3d0c7b716a9195602d805d09a1030e0618cb28ad719542b5479b840a003a31ec63d0362223a3c5c4d109b51d8e0f181668e7b143457646f7882a1bda398c50d15d51b063b1826f0e7918f6014863c8d6b043c14f465f880a1eba32ac17b02de23ca31ec2630972141c22e84f1088630ba097c3c9025d18be48a8a5b02ea28ea1e8c40f15ba003c04e83a487970f2c1e8879a87971e943e683cb0fad0f461e883cd0f4118ae4ea80bb122d15ae5128c2d11f915a610582cc87f300b405343c584da09ac398415f82be044411540898112022c27e43b7840a08b21dac105053d092e1258a2502f223f21a4c2fd150509fe0ae87d284fb090c643424d8a2214c2125c177030223ca11ec40d0ab5081e02581be81cf098c06780e700ca07640df41fb84fa09fa097c3bf0f15030e1de83c50d6900062b280c303f60004288850116a218e421e862e822f0d3466b803881870ed400080c30e16143430686a4818714b41fc80c3047a126c54b40c389260f7424d840d0a2214bc31b85ed0cbe030c16c809907521b2c27680ad16e2215a061c5110a5e19042ce86370bda197c36586f3015a0edc18d80c280030ed4249840d025e000427d84ef040e08041d2809f1632055c11e8569142100063848493000204bc1da840d022e1f643da83aa822f124c562825d022e03844494245979e0d22097c3b509260f7c38440cb848608aa028c05b00b20a82000c3b50926103412e80510002032c27d84ef040e0e94319819301c2094a065c493081a09740008251019613b407083a48197124c319862b0ae50006249840d051e3484000824b0872107432a8355025d0006249840d0a1200041d280e10926103412e8b910ad610e2000c001092610341478d21070a0e6421c83570caa032c126812f847a2a6454584a7149d032e249840d04ba2cb400286528003124c206828f0526304405c83a3075613b41c28357163208f44e78a8b14ee0b0c070825d01ba091431e8b2d13be284409780cb0106006c000462b883a0472028c0510c56124a028c49300a210d442c4051876a124c3de80508ad3052c360453393ea28542538a0c80a30a441ee840d0a6610d408e84ed0a4e15a4028837d16c20ea23dec49307ba0a4412e84930a66038421a811d0a4e15a4596805106fa003418640ab8a2e02aa2b2c11f09250ed6380856504021ef41da4b45815a273a2b2cb450e0212cc280825d080215943854b45876a1c041fc87bd8a0212cc2008cec87f314a414783f88b0314ac24144e18b022b7a1dac3b509c21c2235cc2390a75138624984ef19f61ae40fd8501087a1c04200870b0a2e348c27046b98926303c315c4ef0a6710d442b43b5876a1af4280825d0e1614cc38045ef8a4a33ea299c4010ac9012657b80488a3f148c67d43b58a660ed420087ac876b124c2908cfb0c56151c20086b90e8e1e4c28f8857082602b40a5849d076a17bc5cb4633852213342b845fb883a15d2299c6bd0a66148436085210a4e14043de86330c2231fa299c709092633ec2fd86bd0d4e1acc16d85328bf7124c12e85051a32031c28085fb0826215a2fdc5fb07ed215e42b856e94970a445a2824e9007103c1d2456588361592327c4ff1759169604085a48bfb111c62e45658c9e161c2fe826710060fda055c5ed15d2106c1da85650156292a433c41b10cd17c62f883b490cf18e431b85f715d2219c1fb4af1887a12cc57846578a1a195a578c49b15e11836259814b093614bc3068b968927124c3814c1184ba00246084d279936349c2114d2b87ce303a58ac23917cd124e249870509261af428083ff082a2c524e5c0bb139518063008430962b0f0c58a44ab887a12aa5c8c54517222cb2299c49d0a6534a60ae84708bf717f42fd4d27969a0dec64d4d25815a0312691c2db0de534862908b189a3315145968b210012346268fc4dd1a3b073c1a54d1b85a60c4268cc00d07120502668c50119a134160f18c149853116c5d8c02f02a12cfe2a28b3e96e3104c1da4aed95da2d42446c06303be2ec2217cc29085d213627f8c988927223412e8545109a039424945499a0a15221f8c3f116e1345e1f385409a27194c665c02901e532de5fd845a8c9300bc32482f2972b2cdc10e824e96470414449cb21112609423f1c009001a0e22315c28f0c55124e65b84b90926117401787e2911b1c244468ca3172a344c4468701079a33d444687a71646332c3654b95911a328c6898cf50f4e1c041e68b9509f2) (ReplayFast.packedGroup 6 0x2b7c2db8ada912f0ba444b8b9e91430f743ec46618cc222826a3c1790302263262cc1a1033e26124f4c4ef09f2120245ac32718b122ce0bc818102fe27a2458c8b31a8e22c40ce88b49a8f067c0d088e29a8b250c227894e91f731b426a48e18a720bda459c8b311c2068c47d4d4389761fba6a0c5430ab5174e20386088b9b174c2e644af896612ba429c51310a534fe47c84d49a7b132426b4d298a5608d228ec51d1a5134ee6448c7d09ad34e608085ba9733041c0808b989a6f012c0e14d358a12098c4144d3382963112698c5090fa708b4118810f0fa602ca697c28105791fc600287f0949f12f422e4a2b80f60492502c4c5165d23e61bd8a4e8c9b141c32684bd106523be50288f911dd2816515817502e22812515c9f102f628aa370c6a903121b82696c00d000a097465645f18a2e2ebc20c83bb0be134862aa8559037d34664ea82c9002d299601683a2849309bc0fe82488f1f103c1d4476194ca11ac516473b8f1e1d84137873a83bf077c0cc49fb93f6284c52d816f147527ee4fd817d02e628924fdc9fb02ee27aa5fcc99f0ae519863308bf899db0f7c5a34cdb82961c82669c6cf02961a7232dc0210cb533060b58167044604fa65fc2f5001602822b4c0030ad132ce08880b682af00bc00782e702ad15a600582f483b700340058568827704ec0ed8164970f040c5c340a7803e029a655c07b02550dc61b882cf062132761648b128b2712ec2c94c8983c605aa435c41510d5055e017815698bf00bc38f861d82c20542308c40b1911114e2018608887b10f4308861d18be114a606c4bb18190236618808d001d11b623684691509326609e83111a36003411181688b0b145c2c28bae95032a5c540846b146d3246133827c991b09741284c8786362aca63cc40f1671319e1748c3898cb0ec451c40c580e2031262fc4ab028e061c0dd4c5b897a312662d8460985312e4608c2e917f9300e23e876284f303e413c436788260d9a255c4b309552fce2a18c40977712cc6014365897a0d92454c261115129260b88a48972f00845ab4b9194c6124a051c02d1666028a5c2c4470611032606483f6949715c40ef8a4b04a6024c06b4b838242267a429c8530a612156265885495f310744104a4f83b22d8a4cfc289050e019248bcbf309a907c602581f09157312449188ab12751dfe27684ef012d11ee22182e708b508f613586d8838313043bf418b88f613f2073c63918ca338205cc52b090d00a6073823d18ae0b9c4cf8263005212e42838a4f0382267c25c823d120a05340738c5705de0b9c20780b90052062c1cf83d08317098c0798101025607d426d818b037d0fbe1c380da847b07044cf8263017200a425c850707de2e0c0a78243122e08f458b82c4922f267c014826303820fbc5c1814d01ce053c2078916949f08f45c2876586ae005a1f7c3ef0172267c13180e7097200a420782e706ca0bbc0e0800f013a03cc04682430eca018c0f681bf04ea136a3b2ccc102ce08aa1f7c0b901ce08ec0f482c5081e141c25c8af9133d0d96222814d08b90706073840f185106465e38483031713240cc40e7933e12e40e08905029a053c2208c5704c602e4014850710d2221c1218b17058a156c1318b1704860b1411e83ef05e60b1c23280e703222e4460c87c50bb2293c5458a8f1502244407a807506ca062c3b240e799b6137413181f5034e2eec243848509de131c0738ac0838302e4121899f04c600a425c850703822e5c608814f162e317a62ec05b195530be08080da972f30a40e0c0b9133e00a420681c1185e053413184b918322e440f68b96985f098c60841c1933e10341f780b9048600a425c81c1029e2c5c26e81430f8a28dc4888179152d070613181c1031e103460c8b968f23081406d475b8eb61e420c8c191193e0662616c355002d304625c8c109853267c25c8cd298232de45d6c4450b412ea600780d118612e5e26884d4972306fc64e8198970712e40e081c308c207b42228198948f287c49d8171148d2de60e081c303da06625b8cbb7163309ac4294a7d88021c0219ec0350679298e2a2825d047929360ce82a68edb0ffc3b649f9820a18f4095496d94c629e42af8a7c92d7195426d496792ce29344b681a11401259e4b3819d034625aa4b3c967033e27e2576c021162d2b1624f86fe81cb018c0724a0d89fe28324fac1890491277e25c89de933f267c44749df98ae1924482499f817212e43b9cbe3169107a60118b16830b07a40c2477180be2de23b3c655101d168625c845c81cb01740fc40b9823e02e428384b904c2103c2ad811b022a00fc07283cb975218b2072c4b903de2df400b8cf309a9030e00c8c788173098401484b90a0e0f2c05c8c0d0ab6030c0f98b83037e005c6468c91197d030e1f780e517921cdc31685a10186067c31385a5826a065a072c77113e902e605c84b919d102e625c84dd158a0f2c5e480e501da04541fe80dd05760acc2d282a5017116960618cb3077a1dcc3b340b9907606441f780b9041a169209bc4f9026e30a22d2c9df149e267c2d28a68958b12e467484928ee713fc0a381e719c206240d247678ece1dca41dc00910751756017845a8797098401484b90a0e0dac1e58c0d0ab6046c1f7803f0e6e16842ea80c303460684316862703de06521e5c0ed022a046c1fe84b90052)) (q (ReplayFast.packedGroup 6 0x13e41028cb689c715a41d443c58486253a0c8c3c509c5050627c84ef09ea13ec0a081909633145c6854aff863e35220f8c26103e100062268000850f017c143489582ea2dd2272c4e51129164e0f985928a3714b428d436b89760daa525c54b17b20d5403584d687e313fc1f842918522292a428c50310a1097612e8ba8911b12ec5bc4287850e22321b5c25f06d5122e101848a95ab0b1c16883a8954f0964618480582a6055409a8d208e5b00ac5ab432589da31ca10fc0ff0abe087a18ec4b9098e0c1467b4317900a1cb4192831d062e2482402c805154e0cc41948928954f2a9419b891c900b20145534abd987a29fa44ac4eb09f213c444a48fd813e02742fe41e183c205aa1ecc8fd0b8a0f62515ccf50c1127de27b8d15071d27ce25d8d3493c309a44ad49cf82ce050c222845c939307dc44749b797be0ac42da497b898a32022c2c0ad0b0918163028c5092c712ec0f9894106d525862918cbb185624140f18b648fd30d3c3f4834c8b0b09bc0fe8584879f0f3c61d495d82c205124adc1fd169d256627f8c0692af141c56a495587922d122c1c4090136160c1c8489d8a1222724a9ccf516a920164028abc900f097c403494d929a2b64127419f9a7e1372020c041033e25824a8c07f0255253e117823103c21d624a6c1e102d9252e1ef85408bd3140c2f4494989fe2f0a4a3c2591a5d251658c886087b30f6443049438eb6120a4a0c15302aa12ec5f5493f89f208141018bfb18710106020819f136e068c4e4492b85a60c22478c67701361c42029c07700a50a6614c85728f0709a41378782919f00ac01380f2917b09d43bd824e810f021c06b48af8202035a44ac2d30619224643e81268c03105c30047d788361f5a16bc2d706ad214e134885290fb12ec674424794da294412389e090f7314c127487789761372439c00b000e0282438c1e319e520a62ab82bc903327344ce80bb121d20460808a2a8f2308043c8480d939e20344bd80c1119d203605f80bd1179202627684fb045d201e0f982bc900b1cb4196892a8fe7307411747ed85d20e9c27b8c388fa312f4230421584de07f405683c904291f360e784dc8ef3126c3e847778226109a3afc25d0a8a1424414475b89f213ac1164659983a20120f2c1e516d917fe1a283d0898704cc0a181531762315a111c1330bfd015e02b8223098622ba02bc94912b2088c45780571012201c0bc89451296075432c4759827e059a39cc023007106f61af8315037915b62b682be8b7f024c04a847e898706044ac447f88ee11fc27e418b88ea062a17fcc1f166e095a13cc5950695015e02b89450e7222bc0bc89588443155426e405780ae24fc02c805f044222bc01c80050eb60592110c057127e017c4a5827904422d9202bc223115e015c4ad8279020e04cc4ab8c030762254213cc75f1285015e4ac8179128a015c038895280af04144a681d1020e255c2af836f0202250407a805f00ae083c5fa85bf098611940b58b93041a09e44a34223844625444ac8bc912860bfc4a942238e72256403d894b179200fc4a1834302fa252461382bb04462d1c1214739928a25643ac873912911d7e0bf89588e77023c3e645ff859a2bfa2ebc105132d0bfe0bf817d115e25244a582ff11f2255c0ec8809100e0aec4cb8103076224fa17fc77712aa04b44a782c10ebe256c39d846705fe25242eb81cf0bfe3514250852d17ca252a3bbc07b05f60ee43bb8347007d1dde0118b048ebf0c8418e8315115e2554096894e8eb708844a5475982ee256239dc18102fa22bc5e489428e7305cc0e789428e5f215426c472d8e5a248c1908aae8e5b0c5418d89328cc71cec3bc82690eb1138e3ab878d04d21dda1e2c3c50e7209bc3af43c584da09ac39643ad8e7609b4135872e86a70f143ad41a184b623c20cfc19f034206744b1419f92ba067c4dc41cb8cc6026c35341c5838a27cc0e389f6838b07140e589fc808701b41ae8801008501a60f980690fda14140f983530476309c5e48c7b112a05cc42343538a0a07cc121850703e6073c41e83ad10f604b41a98881089e1c121d6c89117d2138c2738819045e0ebc1d6810510e621f41bb85d88b1f0de4601847d001a0c42034c0690a0a07cc121817f110101a63f98cbd03e6203443b8d47112207d40f681f3033601a21a9c50510e101a603885050a1201a42c7824301ee20442f180bb070220641ad8352901b1414121880c90ef07cc43b4871848621c243bc505048621da6a6c02f05ed351e0f98c7a997b07cc0d88c7b8a0a32f2408c50504862042448c8910a0e31ec28281f3048622040bf883c9123000c0fa81f31121266e1bc8310912300e43f64801979a0e023f9c8010fe60c4c283850905e22242400c50503e6090c4008333110120060f988010fdb141412187ec912b141411d888090030c4c56f47f386261fcc195832d15be20023f9c3130a0e14241788313112a0ce456f87f291cb23945098a3b132705c448a48e5932605e40b988e4932727ac0bf88f291e30954085824e8c5f092c31748ef813619ea471c13702a5237e4cd88df118e05d44c948df9a8e05dc45c48b391de23c445988df11de23c445988e2909709b442548f191de05f40bf817311e1237e0bb88de98c331842184d4b84c202926a4c321062a249a56fc07d007d0e461de83908b6f) (q (ReplayFast.packedGroup 6 0x14ac6aa80cb0a5a00c426388fb04fa090c2c78475098a144425f8429045e13d423b83b916a21904303837d10d61de22cac5d910ed11de284834719ae0b8c36044298a12089c0c5854d1a320b1432583a884fb14b4121852b04560edc13e42a785d61f041a7403181961424525803109b60a9c08981d7132d0a9e2968d550196090c018852b0b6a1cc415384810b9a0f7421042a79aaa032c2da8031060a1a6c21040319ab214b46aa80cb18161444121852b0eda099c42f84db11f6079c01884810b9a0ee45a886430b920a9c2a98656806314b426d8d550196090c42f822502c2058c5258509060611dc23f8c5108520bac2ca85d90b560d3c0a983970061217e295848316ea11241188c1d021e20ac26d8bdb0bb22cb23b6c52d1aaa032c6058511048614ac398882b09b6079c47d885f13d2120411785cd183a0bfc1dc8b510c8617245c3876d16aa12c426a476d96961db45ea84ac970f103c47e8b8690bf14b4121873102c6136c214885e98a3142456e86c096c70bac1a7801f0755217e2958d55019614b41218a4b0e620c0c23b885f02c623ec26d85110a1216542ec873b045e1e6c175834f0d7a0ee44a1c5f916a9217e284885f045e040c39d48fb98161a6a3e0c01f074d14ce349844f0a651dde093810310be08ba398c52b128510a602c88fa884f15b426d437d8aa61cc216bc4c7060a0df416b848086fb131c182837c857f0ef424d87c0854f0a9c3c640cb9aaa14ac29682bf0196131c1828d4909020fa42e640cb98a20afc0658427044a16d407d4427857e14b40658c5102c6109c3bb84c516c6136a213c52b0b6a10a2065cc51057e14b406581130845032e2da84270222032a2e6c47708ea0d3466b8b2909b509f6081827c85170a2c2e64c5198160afc29687c5184f0fa412187958aa62a522e6c28d00c915b65d3818b0aa3154426e42df8a9a0c0c417809105bd0afe6aa85cd098a15b42c78795086a0d3466b82bf00711e566aa85cd0ada163c3ca84371137354408b47958a2210e41dc879503ce2f8444d479590ee355c62842ff84020bfa2b6c5cd098a132429682430ada080410283b517d208aa2b6c52d0486173426484c7098a12fc295822d046220742b682671aa204741dc873d0b051e3624d878c8b07126c2c145cd89aa12ec26d87710b9a292c3ca8163132d226e24d86ea8f2b14b412184db0b9a292c29584830eb6309c2eb44998d2612643ca4429848608bc088842885eb102c27b844714ca0bd444d4d5b88361bfa3f9c201190a0bfe3f982fe970b121424183771709009e0dd8027037d3566031884580ba21126abc6bd0a5a13fc31c87a9080218226aac49b093e1be2532ca650749354e35e86089aa301fc6a7c22108711f2639683a88d37129430845838f92160c34d4d49898e351e18284848dff1bfc24c8722990330041bd8c808c0b0ffc302485f881e13ec3cd82eb10bd30de04e872c84af08041478cdf046a107c60e80b304ae00246114c278a56075c0ec89429097307411a478382c202e23b5c09d184d1d7614180648e8b10641e087308e6b100c344443d896610f220bc417186d1a2e20084030d1509a6134873504d21e0c3ae42698ed609a442587449a8b0804088810d05fe08d269fc1090469152625b85488533108c14c44e395ca035c04384e298f3142463c4d3593e6124a302c3c10c0934be0c484aa9083062442047958d12101c3ca4b0180b62c02690ca8515360ec44e94d1582961be2685c2b316f120b60ed820b1059341620f8572985f30bc079495b8ae62c242b845c184d217044ad4cf787821e7255dcabb170d17ee0fb81ef023221542fd8064955b0a045568b4299e714444a44ab789762fba556c7c70ae1181620a860490af14a442b41dd8332077c0ee857093cb2adc55683f313c933a608080e10245175e15985d68b0305842c0473b8e7602ca4c6c25f12ad261650e893902e2291245dc98d117605c44c24ccb8a1232f62058d409397026c4bb49999396266265bc8cb02de23224dec1711379321e67683df09da1f6256dc4bd1a6929361348a4d15b531ce13181ba98b30f043024c53881610e2626c17b11ed30f60168cca95ff2bfc49b8c87157d2f3627c84ef09ea13ec2438d0513d12bfe6268aff1259219620783aa881313ac27683e110c90e46204809b07211c76222813308b917362a884d48aa7105438e42df88160e22160c553087106f600c8315058206f42e682de8f231e4434280da86bb096c127404786ba0dfc5e6804698770f7420583aa984f2b741d44c07860616fc007409789ee025a024c0490bbd21ee0838438804f009c0aa468590f6095a33fc313070106360c6867f0d091c7620d871c97eb0a045f5c259049d28265048173145d2f0e0a586ac97632a742368a3a97530ef438a4753877e0f243a94b8398b2015a5bcc57111f215ca3cfc3c907861e7a414cb8310511a0625e868106ca2fea5bac4ef09f2120a5b6c4b70d492d6e2ab8d09035e13725abc061024512be28084ae8ed7212c3b5497d8ae6181c2098b5a91df125424f86fa917f10fc28e4713820a0a622e2c8bf017e25f2154c2a90b8a2eda340c68108b51a1e47787148d0321740a78462831b063433fc6810d0e09bc33f46dd81361b7233cc67901361c4a04bc0970bf91a0613582690d012d3e5748b72968b) (ReplayFast.packedGroup 6 0x21f429985bd0d1e173232bc1670ec61a42328cb9717f60d2a114c4b908c62eb45fd4143927e12e40a18229055e223a2dec3bd078216f2327c44502ce1d6a1c9cb510c72179c1c987008c97016c02745cd8a36254a2dec4950f8516ae3f088748b0f12543e5456390c60e3a299c031044a12e45fe852b1a122f242208c29127e141c29685330ac6090c162836d0fa60fa4111856d81120244406456389720c744e48115064914ce0938031044a12e418e893f13920c94141887d09722ff44e482ed1a12054438e8b071a511296341888e893314ac2648163090511fe35d83cd19c111de4cd84d488e712e461c87ff08b910a61ca84fc844b0894296803100522b14214850d16a2127c3208607092a1e741a8868c80570214050802b084d10a624f849519ed0bd63f381be8287050c61c802f0f360bd411a4143897213e40a1423189f208c2213c46308ba1006177885c826f13e409b437d95da07a423142f589721c743b188ad02a1050e22282350ec6050c26b423189d608a209bc13708b908a61188229045d0bce0ea8cc084531c7442c42258a5a00c4014812718ae342401784410a5612e4112847b0e3e05845e48c5108422f6468c874f061208a42de867c844b315c684802f0a5612e4179886907ca1f141638c2b17921cdc1b682250436201c09b42eb8a520a5c68242d784d6161a13ec4050f55029e24d80a70d26193a018c03104f7126c24a87b8828b14441e48b54819b126c34940a7892a1f3a04bc49b0e2d00c60668031014e025c08f80a4819b00c405380cd028a09ec08f82ea84f709ec629414584f61842066c031014e047c2958031012e029c4bd80cd05d6314c17a84a5098e0ddc24040cd90e6102c28483dd0c222d8c0908b25162602843cd81171a52005c1c3847e814f025c01880a7019a21f424980a4819b00c40538cf1020200c404b80a70a8a34d40438cf0814f00c44bd80a70dfe143443e81450792045413e40a7812e05145df852d019a0fa40538383069d03360188145022a00c443e8153028a025c06683b905ad0336141806110e6275443e8bbf069e00b406680a10f3617340428d2885af0514018887d012e25ec28886bd177e0a0c20087a1006225ec16b84bf06f90b5e04b814500c200c4439835912f610841cf828310fa14440a9805f032a1af415d896d0a662d520a2c145079200c44bd887d012e2e7429683ed02a610846ad893902fe28720a2c0970a5a05141f480a707062f3c1a740a787f2029c1a74145806225ec210803112f621f429586bd05ae2d0426d84bf0992019403d8145080300c426e854b09b612fc43e81530d7a25ec20083b9069e0d3423980cc880314441be87a0828b099c28883c902890c965a08d3d00c90a9e26d829f82322d0204bc03110fa1af404b897b0a5a0a9c1e4829e854f10043d4429f89362134391427d8d7a0a7a04bc27d0062025c43e832508160a9c21a83aa854f00c443e86bd12f61bfc286811f054e314a192c27d0d7a00c44bd80970dfe1434192886507920a7a1e5c25f12c50c9604b815885d700c443e86bd12f61bfc28682a787720a7a13ec3c9006221f435e809712f61bfc13e83fd109909f6018887d12f61bfc28686bd04fa047c14fcb55093e1cd213ec5690fe200c44bd86ff10c218dc574887d0a1a0a7c25f84c90ac6064c453827d04c230bc1338d13106601643c8427d8d7a09f214fc03110fa1af42b487f112f61bfc41584db03ee07bc4198193114e30bc13ec4991099056629683ec812f00c44bd809702b230ec2104159812e00c44bd887d02a60564210827b82420acc3fc84da82b3327400b8421019a13dc45040ab8a5608b41178163015e019204bc0310a5621f40a98097015609ec141827d05ae05645a084dd0aaa0e945b184fb12ba2b7213ecc0b006202ac43e851107720a0c13386110a560b5c35e8b4109b612fc0a2c73d0f4102ae04b803110fa054c308852b01560b5c1aa8017019a0e9c1a383ab10ca13ec2aa84dd09aa07dc2c78b070469033629582e305d61e6c62881610b02051411a8af5183a33c2055c611181600c443e86bd0a220ee43d083b9006221f435e860f1099025e018852b09ee025c14180ab05ae0e942aa80cc8157302c1dc8031012e0a0c27c84f710fa184429582d71682136c2b686bd09f202ac14f409789f213dc6058097074e0ea41dc85550e16135423a80aa812f13e427b80310a560bac2fe82d7012e17341d282350aaa02bc066cb4109b9025e175852b05ae18441dc839b006217f443e8097183a02bc5a087eb1a2609f204bc0310bfa13e427b887d1a52025c2138b41019a09f2055c861015618da13ec51104f90a7e28887a084fb1af44a140cb8b6a129403184c7108902ae29580aa806f1a0c1e540318062131401b84c7094900de6aa80cb0062131426484c70a5609f4153832502c211d411281050a120a7c032854509fa2b74175803706950c961538d55019614b401884c7099209f413384c50a2212fc12180b918ea13dc087881d0166021423b834d074a01f411042a78a563554065852d0062131c264827d04ce131428884bf04860c0c2c78473085218f440e8231064a1e6c153847787722d4439e86430ca21e32214c545040234c213ec52b1aaa032c2968031098e23ec121827d08ea142421484f3070a20243bb873a8853))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec015852d04fa160c43b84d503ce12fc14f812f0a321d4a14fc73d0dce09b42db41a18bb2069c0d0427d90fa00c2069c25b0016000c6568c31031e034c0324275806212ec48b40a7892a029a0efc6810016000c1b284bb04be07cc456804f037e09d40ef832503f6034c55340cd8976176439740a7875a198a04bc4e7179900c6018868b0222025c1e2827a812f044434580a7006203340938031014e1a2c0888097019b0f74205829f16c62c143f440978222029c018827d012e0f04066427d8972319c22289c91a1e13ac2a78bf8844f08fc4a38b990b75033606686bd0b9900c611384b909ba1dcc05382270972343c13e868b044e0a9c015836f0b7a141c25c8b91092a00c21b7c227054e029c2a186bb07fa1a2c2888692854f1a2c2de868f0a22254a13ec02b0a5a08fc13e429f883a132c1b7857484fb09f441484d3054d09f614f84dc814f1a2c053822709720dd408880a7044e0f1413e86c30cbe1a2c01585870f5d0f1625c81cd881e319c17481cd09ee0f1442e427d844e029c25c868b04fa0dd626a84dd023e1d9a13ec68b0b7a1a2c13e8a0c844f1a2c13d40a782221a2c053864f0972135448b8379044e223c25c84d5122e0de41ba837b0caa141c3b3889b0072129421b8822814f1a3434581110dfe0ee4053844598ce0ba43f684450c62168a053c6bd014d1bfe37f81110d1a0ba42d18c67088a00ac3458c950e2e0ff44a94717897207340a846ff8d1603340158c9512a51b163e583cd0fa91a36346802b0d16325434789528d1b1a2c2de45878d1a0f342c346bb8972141c59c46b3847e0af22b1c02b0ac50dbe40f84da843f0dbc10f41918056126c0c8469b860a108a345c1110c9e30a45028a7d0056325c4a983bd0e01193e24d87048b9b2cac2dbc02b09361b3a2b1c49b0ead00c63a586bf0f0e00c43b742f585ea06ea299cbf30051130e25a86b2893f131c26d44738052049a214c1b109b5109e45a8c47123a0cac49442df8f7a243c1938a7e8223127c3794031831216da015c111005600c416f82e90972281426a85a308f6266c68f42e78a0e115c214429593361fec2b74279812208ba0afc44118560b1c38f4111805600c425c84d509960b9c088815f04f22dbc26e42798a0e150c2948457127e13f41418a050ae609e40488bf084f32dfc11a415f85ce04440178031005612e426a84cb0a5233340a8815f0ae60a5c2ca415f85ce0444017802b006233340a884b909aa132c0af82eb0b29057e015811100620b9c5028427199a12e432b815f0f8e13520afc03109721354296824302bd04460158031097213542658283140a14a42a185070a5a30e427c84451a36195c16f8111052a0a5c13c84dc852b0a5461c442785062814142842708e62d7c54c8806884f2a6432742e780560a0c0188a05097214b42d084f9088a195c6878111052a0a5c032807f09b90446141852913920a146008065022208d216fc02b0062281447742958486193a141c295099a305a0e0c2e7038108a61008ab8821f018c188408589d613e427884f70a0e253c04280b300be043c32741c188820bbc62840a390fe1b12015c031097208a448b802b006212e405181c10a0e1a0400184dd03ea00e4296887d04860b1417c848e845300c425c80a309ba07040fa887d0d02135449f852d063a090c0f280aa838300c425c8be309ba2d2401884b90056028c26a89c9038208c41bd83791136141c26e8375044e00e425283b910460ff42e642278972137400182ed1a3a08a20e0c9c90972135426e893f0a0e2ff42958d09063a0c94172828313aa130c6158d29045a0b7c40a40a3805600c425c852d0052028c205847b039a1e6c0e0836515ba21f426e84d503ea00f41218b57058a22741b68763097217640d7822708b90706015803109722f8c26e80a3169212e426a84dd0816141c1be81c104620dd43418822846312e448b41cd80060bbc213847b0a0e116c27b84f109d61f220e0c4b908f614ac62b8d090882317a051c52d006200a4015868b01462b143cc85330a1a070416c856283831a2c01884b9005613740fa869b039a053c26a81e70a5a00a40518ac510fa0d9432b823106f2090c575803108b614b43ad826707d6070234dc02b006212e426a84bf0d1614b401480a3158a21f41b2865708c62ccc48b806115d6324439e456395d6158a118c4b908b613ac42e877b04860eda0e0c73d10c222ac3218c550381089e3ad810f0461028e01884b910d2315c22080a308e6221c447803118ae0b1c19184c71a122f240d78b6f0a5630ac00b836d12ae086c113843710191a2e018852d0052277c2998aeb0b9914ce24f868a878b02743c741938326074c64f422597f6217422d402b844a00c425c850700560f1429982e918ce11ec27b84f109d630dc3c745338a661a6c2de852d07d2090c21087948d3721f4299851b04fa1a4e2de89528d2311dc08b427d8d22125413e4691892a1eca346c4950fa90f16299852d0062089425c846305d216f42108c270972118c17489c907d2245c26a814386f2045a015c533044a00c425c852d0d1a0ba4633847b0b4613dc27884eb088a050c01583a707721c2c32b83c504861d6c1338ce70e790f16346822500620ba463384f7097214b4299847b0b4613c4275814313922c1a0a1c93f0a0e050c1e2468d824e) (ReplayFast.packedGroup 6 0x134e60c842487eb10541fa44a7942e2a7c2278aa0894b1404667443f88420cec54a43f588361f5219dc4150fad032e4d980cb12750cde56583f514a50cd61f98930865f01d43fa8329865210fc19d832f066a2482198c8b702de22e2194c43f066e0cc41948936866f249c19b8ab2887f10fc252832b065a24ea252c93306662b32222c44511e5128e1e3879e892b28dc05f89be88cf119c234846b150d119e5188467147911165188321146910fe55a8aaf0672248a21ec43d158623ac0ba8a00887b28a462689ee884f2874530817b1271107e20f81751331107e4c880bb138d10763ed8682842329ac4e8821114710fd62538ad2878b016c02f8124875b109c57f439d8e6618d418a867c868b0d141ce8339065624221cec915065a29ea16fc2df07390e4e55e83931886243a1cec91515260c845424393986a0c54484437580c62e821b7ca87147a11ac54e43459526243c1998a7485f31cd428882f91952100c34c42f988061a52122c40b07561844122887b15dd0afe201867285272b1c2fe86c08493143c28686c484830ffc3a442179736128c1244215887e130428e41fd8bb234dc03241b18ab2155c6244159877a0f04386412f89fe3352023c3c90d9605640978011008e06c40fe80110a2614bc32185c917ae1a920fec6e5006a144c29786410b3a34920d8c1270a5a09040d8852d07d60a4a0d8c1b10972141c205885b0a2614bc320859d10a61b6401a8d248363144c29786370b6218e42f383450972141c289840b10b61b5c0fe8215015a1bc410b8a0504f5011e0ac812f097214b41208011057e225c26e8be3014a2d2454984b909ba10ac189819b06de06c43408b3112e6002c036804706ae2a3215fc12702b304bc29682410022056415f84b909ba2f8c072811c857f141c44182f882b304bc296824106ea05641c984b90a0e2e442968241073a0fb415f439d8b4a00446148a5118ee2fdc37041598a5a09040ac839282e3027c04e885c82b304bc024852d1a1212e41208159142205c469d8a3682b304bc024815887270044296804286eb14b40978375002214b4120804286df34241b7836502d10dd6131840f0a66012434082e906ca053c3b5417182e205bc4888adf14b10dbe54b85a3142628ec096899284f70574376412f8e0a0044097827b002212cc53e8bc084f7144c29786390b5a31142598509024e102c13d82d506de31ba13dc5130a5e12cc31b85b104f60dbe2018bc0825f1b9c00885130a5e18dc2d8812f06ea0dbc297863f0a5a090413184bb11060be40348391976a10f21bac52d07d20afe2968241052504be00885130a5e18e42d68bbb05b21b9c31b85b10a5a090409782bf06df00044f0860d0d3d0afe207826309760afa097c0110dce144c29786430b9218dc2d8812f000227845eb869e825f103c296824104c604bc056881b13e50d1633783910dd10c960a586a0857f227427982c507522e7c5ce42a7895a252214fc4b50d5d0a4e2c88954852312d42e9427d8a8627ca13dc66f13c219b213ac28d1a89094e2a28d348283139c0a04209889216020efc0ed073a02920eac3ff0c0106a601185fe8323017c148418d83aa273a03bc0770c9904be5de8aba822312ec44e40d38f8a2a5a067c0110f4e2f02066c4c509b5032e05d89d6814f0674255404387d22a5a018c7130ae50046088801100620f1432740318086004401884bb0222029c687864f08f60ba402483111a3d029e018887d008612ec43b81f516ae245a024c2e90b45010e018887d002212ec0888c11156e1424015852d0476010c131840f01a613240538191053621bc02440a7802200c425d875f0085012641884bb0fd6295409781771459010e015803110fa2adc021829b002212ec0888c11032214b411d80cb0c22154c53540438062096c2a28011097622744484011819a037401884bb03360444189802b0a5a21f411d8011019e141c34083650006002c0b483570086018c030835b1a1e0a8412e801705f206340d48bcb014e299c4b7806d00920e020d4c02b00c6018415085a30b7a00ac0538a69145a281c1a28171120d010e06681110062033c340800b0a0e004425d852d0086150c17c859500b20fa434840cf802209ea021c275002314b4015803110fa08ec06681110022141c340831d06ca000c0058359031a07d45e285ab05f200e43e283e9122205e451b4011819a034c26384c90022047415f4011806206340f380d3097e2adc43e801103221cf42b184e10f190046018887d0a5a033425d818d00d2298c015811101a6131c2ec8355019e08ec5b7826301ba066c189802b0a5a32341298bcd03520c0c5ff801107d22a2c547804312e1063643b8030825f04ec0b281330375034e1fa8030819b00c4066805900ba1652066c031019a018443e8122819b00c425d8111025e150c5f780cd031a141c340800300160c4443e812710ee107c01c889b06960ee416c81df0ab60ff4104829301a50826015851116a218e431b85e70b620e3c24a86e70eea27843a841df835e168408284eb16f10636097803109762fbc13d412f806212ec088812f0d0206341048877122e0684684418d806204bc015811103be1a040058c9709760a6c4ea827518ae0b6426a8b5b188212fc1fe83c9031a1a1c1c9418d8e7a0e4c0c686dd013609bc366412f8062)) (q (ReplayFast.packedGroup 6 0x98c25d804b081e142444983a8813b02740a586a4813b11340a980cf0a5a090c509404b81d6027404f86630a121134296819907320674025824302aa292c2458ce30cc631c40a0822c82ab14b4226866303320e6402582430a12027c2078883091620c40aa8687013e06a458b404b813a027c28481fd0992131c02541998cc6103c226852d03320e8c279822f019e27cc0a9422f881e0e8c1c284f3013e142412185bd02c20f420ccc09d013e198c28483970332292c24588fd001e2e2c1cb8663033214b404f8a4b013a1424245800f11fa12642408307023a26920fec4a5019d06662848663013e02741cb819d089a14b426484c7009606620cec5450525066612184c5098e13242078509089a16ac006859303321a2402c863d03fa15fc262822f09ea20c45288a1314b629b41928bc3033a09ac34f4689813e103c2848039058a20c4343c915142605ec52d45ab872e027404f850911fa1e6c00786c102c2275435a8d068097033c0a985ab0b260f2c4ea804b0eb919be24981948cdb23f43c746638a36011a32fc90d12260fcc46b464f80560be223bc4770695101660d84d487770eec20c8405113e2c622c1c7e3027116060da858082ff05fc327865f02de160c1d788ca8cbf23a41d788c88c9f27b40bd8175136919360828107193518ae0608a49017e25da30eca1d14c205bc522460d85a60a520bfc60d075e26e44de88cc82fb05f450c8a5d02f6246a0bec17d11fe05fc4fe417d82fa060447345c58c56171406080bd11a1032e46f80cb0c3a02f406088cd02ee232a30ec41f11ee05dc48140cb819602f406088d4837304ec63e81b88c232c8c60f460f947e24640bc8aa2874f320c1d3460d8b0627fa305c1e119122d322b1c73f0d121e4c2b187968c03057405689768a7b149429e45ff8a520a141db8c008b7b13b42de45db90b21d8c5a645d797262164127427984f213f22e9c4b900d7141c035882289cb14ac62b8d0902be00bc30e440189ca2d8422d4171880205c2281c5030e1d16562dd82bc85470a8c5a985948b9b015c5c181a3132914ce4398ad48407002410185328b7b13dc27d87d285b70b6c380441b8a5216f2064c41b01910a4e1008292845b28545e3822c80bf017c03084d08b7b0a3c64245ab8b261cb22d1c4e9195d164e0068cb08a3711341eec87d07b9144e22683dd82a6033a122c3dd0489130e4518b4f0c15129645681528937126c3658513077b09240a385310c7216b4622424984920ef423fc4b308bf00ac15f8cf2881329f438084b310a10ef6067804687230e945328cbf074507c65be81f085c7150c63c4205881214e2055c2050155087e0e8821e83e3075c2eb41b184062d120d4c2e30351039e0e584b71311033e07380cf04c207c46408283036204540fe41f181ce033c29681b1097607cc0f880af05122154456425f823621520d8c1b10086004435e860f19e506c608f80cf819e039c1b5825f1802320414181b084bf033c0f9836b003a164c09d85bc819f1444067824881cf1c2c00880e704922edc31f825f097607cc1c840e781ce1c2a17cc4a51291039e07382490d4a00ac5db86390b5a34ca124c0430e09039e021870501ce1ab464b8af081cf010c382850d019f2bc435240af84c21aca042c00502d1010e684808501ce02bc02182e90ba5010e17c852d0f8a0be42ff80110a5a090c02140af81ce01242d185ab0492039c16c82f900222eb406783b90b4212e417686570972343c27c828310ba02bc032888f00fa1fa2124c2f905b200443d38249019d0d4658f8c8a81cf0f2429685ff04860be4008845e819f14d407380ce85f3021417c85ab067b14a457c828302390bfe100884b04a10be6042840d0bfe12e444781e709aa245c1bd84390772146c5f086e6847b18e427f8608810b17fc09385ab0bfe0ef404284b90a0e14b465e823d04ca14a457c82eb053b1764447423d850614a4147825704860bfa042c3c90e16004428d852f0c82181c1a8829d09e20ef425c85ff0b5614b411e889d0486021214ec0110a3614bc3208607097211841a8823d877a0b6417c85ff00220124283840b05aa146c297863f0c2e176c19e8707098232a411e829c85f300441de80490a3614bc31f861708fe0be44ac447f898612d465486be877b1c0453e83bd0022173429a43518e060d443394249849211fc4a4417189ee05c43c745ff911e0acc44785ab097234242ff406b909e01aa2ffc5a1031a0aec3ad445f87da2a5a0d8c107107d021622f8085036117f6283888908b90ede1db8bf10455097617682e504b90a1e14381948ba7103c3e8817118b516ae2d585d30e0116f629685bc8ba71b2c00885ab14fa0ef4289852f0b9b18e42f385a305b20e3a2dec23f0ad516de1cd88148b6317e44a445ab8092223c56f8d09111e14b463e823f11c9169669f8c1e867b1e1c3be82fd0679167625a86b08b2b0f0c1a840af8a5202ba2c3c3ad06961bca057c297015e08d22c1c9ed11ea05bc48044cf899e351a2c0c8cf0ca507f625d81fc8227149c60485710902044c34d440388061a5a2b1c15d015a272a299c529045e2fc42b9451d9706260a26fc2cd18c5034e1f480d2894b137c2524471887611c228cc1e71769143e12782a10217093c0858b2082db018c0b64041808202ec45844e796ba1352270c0631991) (q (ReplayFast.packedGroup 6 0x208c5f18b2f1a12023c445880e815309946204031911e2f94018408f891e048c17584d080632cbc447850703e212e4447808f08ba02a468484eb09e2076425c8507169206344cb82d50eb6041c018805e8153223c25c82b909aa023c2fe40a1886600bc26c408f886e10cc017401d84760072045c4671761020e09a8cee81032f0c391407182b620f200ec003003a1c92036c09b0d9901560a3864e809b304c29a826712fa1902022c28f04021a12016c15d0005009629186b8803f13ac35c40158e4a0d4c00a401d88da0dba00ac76114d9004e1af83150089002e05280a101160e8a001ca350026000c2bc88f28007000c00a80130582002c0928437146e009413440038582005400580030245002e0058a31020626fc0838c648007007c00a801302320074479802d009a01544c78003017602cc4df402d9092211c1608013002a007c08c801d036a2c740d9856a803f004c2bc82c1002a049408189bf020a049c00988f30176263c403804c802b004c16080e9131e005447980bb137e040c00f812b005a28e408180b70bfe154a016ccb30bfe108200fc01301c62764074898f002a23cc0608a37086a28e407c8849002603c442380ef0ab60054479807101d2263c07189d9010203740058a3106be06b42c08a230ad6209c0f88a2c802b15e4009400b802615e4009800b0466263a005c8f3017626fc5f48c1d0016276400a87fb06e2042200ac8f3017626fc08180b7011e2fa400a8847109216f41608305015620bc5b784da802b30744ec87db0ffa28cc1bb83f31471004e00f8a2f002a004c030808311e6125441c89690026041c51c8083002a26fc00f8a2f11e6125405d898f073e041451680c300da211c4248a3b005a029407580ed1061020e00f8a2f05821ce2009c015137e007c5178013146e125405e88f3131e2e741a083af146100b651e8467043d004e00f8a2f018600544df896900da0b044238849025a23cc05d898f005a07c451680130246254467480dd01d603b421a89d90ab628e4041836107e6209c5198a230592074c0d58c310329004e00f8a2f002a26fc09688f30176263c1cf802d0026047c0544013818600544df88470582007c517812d11e602ec4c781f1145a03f44b4806d1092049406e80e111522764041801314720d844138a2303a606ac337401380da0b045738a3106be209c5118c8b147a07442c4801281bf326c1f44015818606dc07a844517da263c4b48c1d13b2037c00a41b7820602cc0018324802b0cbc00a804481eb2fb44c78c1d13b2007c51781b7067e0d0407a8a36836f06dc3ed8109947203e61f98a3281eb030447940c394760b0400f8a2f0e72092a022c06d1002011200fc2c1003e0c4c196803f11e5007e4b4801f037a0cbc03680c30336200441a40c3865e01b407a80dd1002030a07ac84703e228b4197806d10160e042ef85dd0bc62bdc06180f505720cbc03688471092077c51e81d10b9603f407c89bf021227620efc8f9106210dc01740f590160ae442381f1145a23cc42485bb1a7203d408189d9041e125406f81d1131e28f40ef8830837b0a4c00fc969064a000c010801f13d6263c51d844f060e27ec00c832f037a0bec51885d106860b841c68a3685f701b42c685e101860dfc06e80df085620444ec41bd85f606f423388f914720ec45f489be865f0d8c1b08a3d11f228e2192c2c100710c1e160803e811f023c5f442c180f601fc149c8f3112a2892134c0c1131d08be38e8ae081a7090c069422b8056312a109c64d025507e629183ea82f308fc2ca4117831e06fa017c1170de610e408b840d02f209245768c5303f200bc19741f9822e10e4206817904922bb4194417f8ce2026c37a41798e1210e42aa84dd168e15042928212828705fc21e41178872155426e81f90872314c2068179022e0d1c0a180a50492079c03f81f3069e00cc01c8005000e300c32386790486173c4d18173131d07e621c81170286155426e81d900fe07e408c806482870de41a34117822e01740a141178872155426e8439081a314c05281d900fe045c16383410c8e019408c8103048620320bcc439081a156462982c11a9e01fc117802f014a073c1a68379058e353432381d906f232840e781f11862019408c81030ee2163c340824304561dfc0bc80470ae60d4a117cd4f039e0d3a116c4bb18e507f6280850283cb150c30640418082173428e4189800a205a0adccdb0d5501be1f68c6707d100f600385450a8600f4037815b002e1a0c5b5837503ca16ba0adc007001600345938ce3073901be003803d058a08b4003803d0a8a0034117862500de056c0fe406f800e00f4006822d045e189427884e90a8615145d38bb906d21a0c3f085990c4e2c9c0378269090e11ac0f981890d6d08be2a58bc517ba05920adc4f109d2056c0bb8487083a18b2116c007007a165a0fec72902ba1da201ec5430a8a00f402e8b691859078e22085230e3e2d9403181e3061232ea0e0c4b904b60d94292865705fd06a629585070a8a07041008824830328844768181140506762518c670f8906660a7814d001d062e11c8525048505e64838a2d02f229b20aac155031624b40bb88f4831706040ba8a4282ab297c4808179144d05060f18cc10316086c04b409d8022012e331852b0792012c16c85350c7216b45dd404b813a) (ReplayFast.packedGroup 6 0x21546508b99050e004412384150dbd02d620a80fc8153149c29485210372000c05a80a902ba1b4a05ac5270a5206e4054800302ba1c0c1208c588153148429387250c0a1c0a053ca9b08d62a0a050c02f1925027e19d88a50e49023e1588126810b00a433d407980560932036c02f0e050156042805500da19ec0428055011e1efc04e8078811f344404280550f6d021604280cf033611340a94085810a00ac047850d096e0a9a042c08f010a1b5c36384b709fe143413784170e05023e04284b7011e213404f83c10dbd027e27f84b705ad023e042808f0056027c1ec8702813f1b7c3d8872a811f1434298863715d212dc4a480850e061b6c4a2842d187d021628684b7010a126c01585b0810b066c249407980aa1c2c3d384b70a5a1f14426405580221c0c25b83c90a6a18e432185ad0b72187c2e4805517a61e9c042809d04a61b6c38388a3149a1b2c1558c8f04ce305c25f8078810b146c2564055896e126c2fc805480f3029c0ca406d80da051c06e824880db037424d802b096e0be4203870280af1d0c3c086610f49014e11d8725005a1d32020c543082202a2005c1071615001e3ee8041181e001c01f8adf12d5001e0368057181e15040208579036e0dac003800b00a62d6405881d10afa00e439c820f000a01e424888f10aca0ac415d8197094e259c0f14079808201b460781d116b2001c00580530af206dc1b580b10afa083c39c8989039a0d1a036c0410972303c0364057800e014c5ac80410162015c05689d680db22140e887e480af01040db800700a601042bc8b5906d6334c50f404196b2002c02084b9168e16442748d3b00ae352c05280ed1881014e1e187028083002c2a08b5900820bc40e9806d001a014a036c00b00820e0c1fc8b59016a0bdc002816900ad01065ac8591069e2d642828b47065221f427686f90d921bec0a9824b09220574061400b800e1504005804100da219404f82b1022a2c146938421016d01b600587b510062f3c036800b168e148c0e6834c80db2d642a08041168e13ac29185a10fe2014e0b481f08083002c20782610082320c1d184590b462d1a020c00b02a62d1c27489f280170104029857915da00840e78205100a191400587b50749014e0298041168e13a40368b590a4631dc43e883b016a015e02b854080db062432283a10c621164663405380822d1c1d384ed09d62cd432240418082001c0aa80b68083001c5888b46800f047c020840b000e00bc64183908083047c5ac85910fba001c5ac804118d605b4052856300a6234c0364041814a001c5ac804111e21bec1e3897f015a1b42029c035078e2312020c541014a001c5ac80410af201e418b817f0576162c0ba805280f315e40528ccd106e05a403c808e808302940038b59008233340b4854103d2015e15d80ca80831504052800716b2015c62781ad05620aec09d81ed0c1604c42e2804103c5015e2a080a516b22bb463b831700ae180415d8741077e08ca02bc06d11e2057405689c7138627044af82dd1389013e33987010b661b2a003c541000e155415d80a0800f00bc003811f0a820aec5ac851f179e062432281691165001e2a082b116b2164428f8505009e0dc400b8057000e087c21c40078a82001c2c98b050359015e0b580631931013e090811f0a820aec5ac85910a3e015c2bc87e7009e02140a14057990e015c1b58bc903a5015e08f854105762d642c8851f00a6321c0a9805712ea039c03688f1131202b40ae8183018226ea02bccd3015a072c02b820f12f20efc0d186a68497334c4698d150d45072e0e5814b131102de2a0870307860aec05b8553084d05562a0870307862d6415d83c5016e2f245828553184a1872047c155011e237a119c17f083e2312114c13b18fa06ea10fc3770c8d083e0a9897f131602b466941c9827607220dbc1b702a5060e248818283f700bc20841ad857606b20f8c2bb116505d60ba816902d604c4002864a83db2b6409e81e117d501b6036866a83c71a7434f826f0d5906b60d6843c83bf01d45b0832883a7164c6a6834e83a3016c02e81f70f1507362a0811b039a001c18080390fd107364cd82bb09b506f60dc802c82db0c34187800d02d906e60f08c7d057906de2bc8021079506d6299830883672dbc5bc403d807a2752086c52904b617d414785c319be04341a88570835f10dc4c641ad82ea18ac0d680bd196d05d645d833102f605d44c041ad8c5629020d5c64d195506960f684cd09ad067e1e1842e832b0044622400b80160eaa050c4370141015602a8248826b1444602852e803f007c22d413198ee06e2095c4490f05049629482568033047c58440138032004a091c03d0ec9046609881a4822f0d74084c1a709b903f613f875481f312e40e6802881eb0a3c1008b3f15ca17d2078c25b03da045a077cb9505fd03ae6978ba313e903a6292853881c71f7425c8c5712c20cfc16381e31209030e4f88a131086322417984da816f2c0c1588c9a8167096c11440ab83f60a2c023408f82fe0bf4478406b8baa1172018c2010b4900be01884b90a0e00bc21b84dd17c601ac5a481af05aa156c6a083b5011d01ae25c802f09ba10dc035408f87f6005a017c4b9033e12e401784d4806300c42d084f10972221421b84eb09ba141c41186b9097200c444284dd00fe141c2d084f1086e)))) (q (q (ReplayFast.packedGroup 6 0x21f403685070a4a340c5a382e5127e0ee4447835703ce07d401b84fd0426014c4fb86e90556171c303886d0e29014e2f386030aa610c2024c99b165d00c60178890802b21f400e823b008e008c017801505360d4c19d8a6a802b21f40118c0b00a621f400e823b008e008c1b2802f1a12293c392816909d6110c0018015052a029a00ac0030e4a0a6c1a9801514da266c2348a6e8047008c25e8d0f020e0a7200ec01d0286008e0178420803b050c12d887d097a007422e8cf900620124011815f09de148c2958057058e0c2438c806309b6069c28740578476121426381a115da18ba011c01d0062012425e845d04b621f4017840100ae011c02c802308f601ac084824f09de1ae2035c23b07ca1f14540872480b321f402b814309c21dec59740578062007467c814310fa00bc02b805905962b5c2394059851a080425e845d04b621f4017819900b20954068812903ea195421481be80b312f4084845c80af080425e801d022e1172024c25b06ca01240b482010bad012625e806b19f2096c1b28049161e04ec1278cad058e025a024c4bd00d633e41b281a8806312f400e806b19f2117412d854506ca0b940188049186232b43408bff012a2e4c1b6813a809321645b38b89012100c6018801d005e319c0ba4031803a33e4018804900a30c7429187dd1072121a024c4bd04b633e4172806b10fa050c5ff868101a22c840c7836504ba0c74017804900b20a34055823b033a01bc21f404990fa04ac1504031803a33e417284bd00d6117412d80310d022ffc0688109164100c600e8cf905ca319c25e806b0286096c1b2887d005e00c402484e100a20c4441b80f105422ffc0ac809e809312f400e845d005e21f40a1820104b6012402b81f502ed015e4b582f4809308040d384db0caa05da018ccf905ca008e25e806b08ba096c65681a7111d007625e84f9003a0d7408484eb003a05c42a28507088213dc27c835d031e008c3ac8031009205643844023828613e4220801d02e201b443e84eb0886151428384f706ba063c3ac80310046070435c403190fa00c4023402390fa0c341b2802f097a015c0a7846300460bbc1f287c5130a01d420c87a480af1c94186825b011a08d419d823b0692015a0b8c4f9003a307c2758143005e034434081711a0200a200ec87d003a00bc60c401d89f2110427585450a0e346c00e409f917a016414680ab129a027a00ec4410286096c27c88bd09d621f425e84d703ea063414580ab0d7200720a1c4bd17de12f40a181a506ca0594082c87d0209014e63b805282ef096c5808cc3194204a4308828d04a105d6283841105a905b635484b50a5a051401787030f4e101c33b808b01f1058e13e808a803f12e400f415984b615140fd8d42808302d450281630082041658a805281bf09ec36340418972022c01780410a422d1c68789c9133e037c5f1800b09a901060ac80410972343c50281750fd101060458105005e1f141f2804100221bf2020c04102ea058c045816c820b281405a808b005e0c4c69587c507ca08fc0828a9682db192452341058022125c3924041897205b422d84eb011600bc05a8d0f020a01043198b4909b90416249895b020a0a620b6c4b908b613ac0b64175897205dc22d84eb02e905de0118b29111d05d62a1850708c6116c27b865a816b14a405a416389721c74502865682b300bc04583e880a7011c029408b811602d659784cb0366223a045c52702b214a402384eb18ce00bc25c847b08ba101429385210e4a14a411d8c770116000c2b380a7816a029a0acc15905d205d4275816302ab12e40aa4163897205d42758527005e0b8c0ac85f905d2148428581630dfa01bc0ef4175897205b668584dc82b30564265816d05122d04447416d805e256c25c82e3005e056462b84eb0a1614846338b5d0bf2058c37e8155005e01bc18b41638792254a0accc3909d615bc2b88289005e12e458f8b0c8233110408c8c67140a0464021852b005600bc62b87030792057c5e484150842165c5688a9b04360b9a0aacaed03d2118208cca05005e1e9c03c863b09fe0464258857a823300ac03c802f0f4e056438186390bce046462b844100d61264283852b0c6e2ba45d7874504ce12fc1fd83230412120c00b87f5180e0cfc61183368257090c048411997521c541c782d917f902ee11e80788173054c1244091888230e4295853b01220bb40958d0902a234245e482c501220b94176879b06da11640958225012a02e412d8ac110ed02e617282ed0f3614ac2838441012204ac6848bc9058a0c8c05c816306da116411282790ada131417483e9035e0ed2048c0910a56141c220802b067e14fc6848bc9058a0b94176879b06da15b4111800305d2328c0cc814706261134232820d15f600bc25087a70c32169c35581770231024622085a101762f24048834a8177110405d833f187102ee62b82e9152e14fc01787c481232f2448a845903620ba444184410a0e14ac1b684df1106024404489d30176268a0a1c02f021904c663b822881fb0964471824e81cf0b6c37940cf8b6a2f7c067821d1629033e2908c0b098a2e1205bc237050a02da065c3df000d030e1c485070b06194205bc5210ae6080c2ed83b6815333b40c5894a80ff0af42fd88070a52149c29081b9000602a405a82bd082615d40ec807f0996) (ReplayFast.packedGroup 6 0x6633680488003000423f849a80031024000802b0036006425d80890096004401b87888057006420480010056012c37340378f0a12b401b404b81c627ca015c01b0db6126c03c86390bee1c2c33982bf0191006e0088409000209f428883bc8033102400080190e1612cc13e82bf0289006600c8011176e18e42d684090792006c62281470492012c4a2859b0e8a1b7a00dc011176e18e42d6855d081212cc5dd8c4505b2051c124824500961bcc1f8870680331024000854504b6044400882a5008e2edc31b8ae90c72187c2ae8409089a000400c822b00d2017c02583f48033102400082a5008e08045db863715d218e430f85f70b5a099c610835d018e061c62280690956051c2af82490096329c1fb40018a2602e40788001089a1af400c809d0716198c29480790c6e17b401580f50c3e16e42d6870709122eac352801b00aa052407588410792215c0ff82c308260ecc2bb400180021b6a07ac63900f2198a078c0f1013a1c2c37380010db61c1c2468b7081e3000437386db0e161c0413582a907aa00ac65286ca8003000405cc44d017103be027842481c7038c2a5826103e6070c2bc80e30a9609840f981bb17a218b45d2862481c72f2416282a50562166400b82bb033618b40e38b8f06aa0dcc1ad87df03d5035e1f1800681a329e453983f313b5030e6078435018614842b98be705621ae2061ccfd0a4215cc60783e30de6030c0688c4f0759034660783e307be02da061c5210a861c645f3821900e102de00e82f0816723641f9891e815f058c07c405380a603d2055c0530569029e02981e48143014c0a0409f80a6160a04dc0531255024602985be811b014c0ed408b80a63032044c05314c5021e0298088810b014c59f407f80a6265a03bc053027d01d60298c1480e3014c169405980a60b3202bc0530271012602984fc805314042a4401f868a1bca00ac04700b2007c02b80590a5a0054008801f00321bcc01783db09fe325429786390c7e185c381816d00520a445c68048805300a404282150cd5007e02c8071097201dc2208d0918ae011c008883b02ae04cc0aa815f09aa11e402985970de6137400f85b700e901de02c8071011614b464a8029005e1bcc2fc895307ae1c0a038c0590a5a005202cc6630d9e0f7402c406f87261bca036c05305a901ae0a5818480d312cc059405f8172096c2fc805f0492051c03c86390b5a08040158867188a1eea02fc047051e337460b852904ea132c1248423051e16d41418b7f02490166106804680af315c684887d0c9100ee01d898680a715442828be500a6004444040538a0a141c029806902b5014e034850702a6014c15d8c7a80a7141c282815300e1014604d82a2809b151c5b984c30ac219740b7861508e1010666c870280030f240004037878204d200cc051003200dc03c86390f4e04ba00cc019004702d401b4019806e01e431c802300a21e9c27f80570046014400c80410e060f3402940418082004402880190e1a1ba41e4804c80af33943044053808200443818675009a1baa011c03700b2014c021814d00a20064086802303ba337441082970bb2015a02cc0510f4e1c1403c812f0c71015e25d8263040e1cba029c4ff00a21e9c03c8639016a354a028c051067a00da028c037005e09240a380790c7216b40ca87048033006429480378082011a00cc5210e11002e14082590032047c0908037168615c40c8800a806f006408f804f0082028414081211732096427684ef17ea18a401b86790082100c3d683bf0bd100de06b8009010e332c20587d91142153c2718575097a2cf200cc04f0502096400c8c01168600dc5cc828100320964600804f02f100661408259003214a43f9820110fa03ba00cc04f0502096411380190ae200de01b80ae809f14840278b43000e10d43268aac809f007402889b7009e1fdc3798c4f075a148400385050a861fc41788569072a02dc416404f800e01441f08be7136e02dc1588b4d0826193412f804e80a3326c1588be6808321f40204049802205b445f869c808301041ee4037857601fa012c57306f615c200fcc4f05bd007600e8041005e108400f8c330b22007c44785d3004a007c00e8c3301c600da012c025003a007c44785a109d6012429d4025804a007c102801d107603dc4478b5f039e2cbc1bc854d005e001c02080c30a6e154c4d04025803e223c02b84b9005e014c0288c33003a0104364813706fa001c0f7850701c60f9c69d80250dee2054307839b0e16186c1378beb0db1015e25c802f111e007c0298c33003a010402886c903de2f7c0b5802d0b221e8c3ce84190421014e00382ad055e14ec68b84eb0b460e6c22d405180a212e400f8c3306fa038c27382de80a3007c00e888f009307bc5bd4025858a2ee4091401f804a223c00e84b9003e063438e84e517fa34241768150803f009400e84b9003e13945fe844100a100de0208230804b009400fc88f003a2cbc0208766803b007443e802f024e00dc25e801f08c613c41b2826300ee223200fc88f03ea00dc2208443029e115c00f80491969007e01b84f100622b6c22b887d005e340c00f403790fa00bc093801d097a21f4017803708f6058c56d835713f2005a01bc4bd08ba21f43e68507006e08e45f38bdf058a2cbc4478be300be265a01bc02f0f4e12f422e8cf90f9a)) (q (ReplayFast.packedGroup 6 0xf600386f0805701a400d4027803603a400d83e10a8200960038238802f0c2c03740078036005c01280d70e061c04000870b00a219cc130800717be009c3838525037a1b2a003c01b004a035c38180170e02000438583bb08321e9c00383b9046e1b2c056819f167617c41b185f304e209cc2cf80c50b96177433f40278a76006a012c01b002e02dc00d8007002e00f405283e7005600d401289ab118231ac4d380531351009600d8035000e005c01e80a507ce00ac01288c7004e230a012cc6b004a26bc01389ac804b009402a89b0807b006c00b8007023e0f9a00fc03108a9005e43e801b003e001c1f0804303d214dc11b8395002e032c04782bb16360f1401e804700ea22ca023c83b00ae055a021c01b0176007a01fcb6100c9007e00d8c33000e0f8400f8b9d162e00fc56f8c6b000a016c02e804307522b8c00440438036001c1f0801f15be088200fc01b000e0f840218537003d010e00d853b056e006c29d80430aaa29da021c01b0086001c619853b01960f8400b8019011e0aec58d83c50152011c04584db0012025c24384f70109011e09d80ab00e9010e00d80cb002e2c6c00d800707c2005c077804307520e141c38359115e0112021c87301aa0d640224017822a005a011c023004a24a2017c02f0086009c029891c805f011c49380551259007655f804f126d00662cb8635004e1cca00bc001003600bc61982b10236001c1f08c4f0a6e005c0658421003a012c04b8077003213dc2438cb9027621c45f583ef008901de03e85968097006c00e80cb0842001c1f08c4f002e1f6c022801b000e00bc29b8c33002e103c1f080e107522b5427b84fb07de072438f4045808a012c03b80790046020c46d407995560fcc4f140778086009c059404b8096010c0138924809724d40118ab0808b02744f280450111011e02280471551007600d802f056230cc00383e102460aec00d800707c2103c1308c4f186600746a184db02a63224459402f8036103c00b853b09da0ea45f3800707c2032c5ce842100360f8403787db01c2029c01740178036103c130804b05c61fbc67f800707c230cc627859700fa1f6c41c8375002d012e00d8007073e0e54207826107c2032c2a58c33019214dc025808d097a11040af80791a26124c02480770122082a046c01b0a96103c1308007073e0f840658d4304a6344c2b4811501b5012e00d801d0036001c1f087f10ad2032429b8c330a960e540658253011a012a064c01b0177001c1f08bdf16c2313c032c0c900ca02ec54240c980ca242a063cbdf0035030e4838a0702f6295205dc04314fd02e60708126816b1f7400d40af803a006a055c4fb02162b94590402f81c200ba054cb1b0369029e06880450cbd0196032803700a6243a032c0651229027e04f8909008e29c204fc055008a242a044c9e7159e0fcc5644083925e0fcc49a402f81062a22015c11f011200ac43e811f011200bc4c480310396054c4c482f101ce286a015c0d70055027649e833511b90226065801a81072a441f989dc80fb19f4029873280f3148c6158cbb0882025c117854b0f6a0122034c0cb015101960238a9280bf0fac0fc853a80ab0c543794053863e1bca027c31b0de5011e19086f2808b0cb4379404386721bca01bc3270de500d601a86f280631274379402786561bca012c3190de5008e19986f2802b0f4c37940098f1600060048023003630cc00e8283008e00045c08153004e049a000c02300360054294853b000230cc00e8047035622cc2ed813d004a029c2c340278046006c2948001097600742a1826304fa08b404f80268003008c05a800080171ba401486a68003000401185290976343c0d940018016000400a8037008e00c402183ff09223342005c023050630cc5a44009801212ec12d8015008e04340988104801300240058b1500350096006800511c21fc2004c047092614a405a828f19be305c13a80530aae15643f5804f0012009459b8044804b0a0c294828f004a337c13a8065001a001403e8c17002a150c20d899b0b0e1fc417b85390155013e294828f0506080400a81670326196411a404b8416112c02440238036013c58a4015819a00542da84c5008e008c14281f7133e044c68684ce804716d46058bef03ae011c58f8c6c802b2fbc25885b5140a079c13380470096033c0118cc50029012e2938d0a808f030c00d401595fa0052000c0010e41010e000871a806f000439240318002056a015c0010cf1008e000862280370004384401580021bba008c13b02d2078469640018002005408c80150002004400d80230e060e2c015852d07fe21f402380ba803700ac43e801500f218e400d84ff19ea114a00dc01500f218dc57480230036015402580790c7613fc25a88130e0500560008011002a010c01882e9005630e44e4844309721f9423b4031800200446148014802300ac43e80370062008c3d3801100be2edc4ac86390b72167410b829e80bf008c00d86c30f4e051202ac87d005500de01580010972010c04180fd0566223a018c02b10fa01e431c80230f4e13fc515402b800200ac01b803119e9012e33486650952199a01bc0010a5a00dc0578700808f02bc670403780460e2c296801101a500ae023852d0046000401580bb015e1e9a015c45f008d008e01780008037008c000c0010e09) (q (ReplayFast.packedGroup 5 0x45bd834b01f60b6461e8ca100ce00840fe87a70081008600087a702a60834040872302fa06040e280ff06ce2ecc03982770052028a00ec0a109b5004605a801900d20214054801d00ea103c62780110149007625d801909ba079c05781fd0f4e01bc675846e803302bc05a80790056023c21a8437189e00743ed802105e2006402281010046029406c4023816a10dc0368021816a007401080231071008605a8079011e00743ed8c4f086a022400c80450202008406c8023023a0c2422384988047022c24f4021811e0224100807101361c6404584da803b01e4015808f189e02bc00dc2f10009005e0238b9d0089004e04380230ca50046001801916ee3462006c0250005002e0058002800b00bc00e400380961644063803f006e1c0c002805700ca000c01685850022014a002c00d008601d400d8013000a1c42009c04300ea1d1a002c0050026005a00dc037000a003400d8703008601d43d383cf0c06179c2f2809913420004027401b806e1c0c20c8017802e000e055803d0036000a00bc03f002e0004393802d0b820044371401780021b52009c15d04da0124001400d806e00fc00280af058a00340a989f30139003600280af11ca05ac0b48063001a1fc400b4005807e00840008043006615e409680dd006e001401d8adf00060d0c2108d21141205cc505801312c9001601f8021007200140b489fa807300e402d805d0011008605785790042054c0e78263128101260f08c7d18ee030a01fc069006f010c0418c4f006e010c02a808300be00fa01bc03300860b1402a8083013e017c187803700c6018403f862e806f05a40b5800d021d008e04a80930091007601b8023003900de4908ab3006e2a92005c0a7011d001e003800a8157001c06f40a9800e3172053c0070315006e305801a814b222c00d409d9a2e006a04bcced003502460038caa811f33ec00d408d800e2d22045c00701c9022600d80070d7102160038c1880ff001c03f408387c6006a03ecb47003501ee292801a80f3148c00d407587c2006a037c0070dcd01a6003812680cb001c3764057800e1b1a02ac3df0035014e00386d680a317bc00d404f800e134a023c007017100ce00d8047121e22640194047808e012e44c801a808f006c003807b179e02c46278bc9007226744e68a0f000a02f454783e318ba2a4c0b28173000500ce00388790066011c0938c5d009e012c52b404f800e006c5a4807f1116040c0768818808f011c2c88818809700cc310817b16ca283a023c01b008e0f8c5ce8035121d011e00d8a8f0a7a011c4ce8bbd139a02fc5e7890e808f030405e890f01622732021c5410035) (ReplayFast.packedGroup 4 0x80af0e090006000870b00120014018800300de00d4003800d0d4e1c440058c7e801b001c00280350062000c0378d23002a0034354843b001e2db4228400f8c2617ac634400d8062007c005c5a900d5001e00187070012001401880070e02348c25740078982145403780050062001c135804c800f0ff403686da800b0034004800f000a000c03780510f4e1c0c00380290d5213041dd40058016001403e800f0a2e0ee4004806f0e061e9c25d841503aa1464630400f80021c2a004c0270012003403d80970e0500262158069000602141878c4f015201dc001800913e60232002c07b0019000e0018019000a02a40088b7b044100160018019015200445bd87eb00060064054801116f61374001801900d2003c00680790a960014009821b00e201642c34013888e000405a8019010a01e424380fb060620e416882cf07ce005c1d4400580060064034800f002202bc0a980a916f60014459400f8af22f3c048810101e50016008801900d2124c001800d02c2152c00c8069015200445bd8079000a003c26d847500250016001800d0436152c00880b5003202a45bd808500f2006c03a809b000a0e5400e401b8006004400c80a916f6136c0018011001a2bcc10e847d0962003400880b5003202140548069015e0ee41ac801b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20415 : (runProg 6 (evenMask 217) (s20415,get4 s20415 0) p20415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h43 h64 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4269 u26 26) u38 38) u90 90) u102 102)
  have u67 := (R (R (R (R Z4270 u26 26) u38 38) u90 90) u102 102)
  have u5 := (R (R (R (R Z4271 u26 26) u38 38) u90 90) u102 102)
  have u69 := (R (R (R (R Z4272 u26 26) u38 38) u90 90) u102 102)
  have u12 := (R (R (R (R (R Z4788 u26 26) u38 38) u76 76) u90 90) u102 102)
  have u20 := (R (R (R (R (R Z5077 u26 26) u38 38) u84 84) u90 90) u102 102)
  have u45 := (R (R (R (R (R Z5365 u26 26) u38 38) u90 90) u102 102) u109 109)
  have u53 := (R (R (R (R (R Z5369 u26 26) u38 38) u90 90) u102 102) u117 117)
  have u41 := (R u57 (R u45 (R u43 Z2095 43) 45) 57)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s20415 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6022 u116 116),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u121 Z1274 121),Z7518,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u62 (R u45 Z2354 45) 62),Z3758⟩,⟨⟨(R u1 Z392 1),(R (R Z6562 u28 28) u116 116),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1583,(R Z7750 u28 28),Z1583,Z1583⟩,(R Z2660 u116 116),Z4965⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z6832,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,Z1792,(R u62 (R u57 Z2970 57) 62),(R (R (R (R Z5363 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u20 Z989 20),Z7082,(R u20 Z989 20),(R u20 Z989 20)⟩,(R (R Z2053 u38 38) u56 56),Z3333,Z5596⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6212,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1375,(R Z7564 u116 116),Z1375,Z1375⟩,(R (R Z2448 u107 107) u109 109),Z3805⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6664,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1604,(R Z7792 u116 116),Z1604,Z1604⟩,(R Z2687 u56 56),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨(R u80 Z804 80),(R Z6858 u104 104),(R u80 Z804 80),(R u80 Z804 80)⟩,Z1825,(R u121 Z3045 121),(R (R Z5406 u26 26) u90 90)⟩,⟨⟨Z1082,(R Z7134 u28 28),Z1082,Z1082⟩,Z2180,Z3443,Z5692⟩⟩,⟨⟨⟨Z247,Z6392,Z247,Z247⟩,⟨(R (R Z1445 u76 76) u84 84),Z7615,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u121 Z2535 121),Z3863⟩,⟨⟨(R u12 Z561 12),Z6740,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u1 Z1663 1),(R Z7828 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2836 53),(R (R Z5266 u38 38) u102 102)⟩,⟨⟨(R u65 Z854 65),Z6885,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1848,(R (R Z3123 u116 116) u128 128),Z5444⟩,⟨⟨Z1127,Z7219,Z1127,Z1127⟩,(R u43 Z2248 43),Z3614,Z5768⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6492,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 Z1542 126),Z7727,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2611,Z3886⟩,⟨⟨(R u80 Z679 80),Z6794,(R u80 Z679 80),(R u80 Z679 80)⟩,(R Z1738 u38 38),(R (R u57 (R Z2948 u41 41) 57) u61 61),(R (R Z5335 u26 26) u90 90)⟩,⟨⟨Z958,Z6905,Z958,Z958⟩,(R u7 Z1986 7),(R (R Z3232 u61 61) u64 64),Z5516⟩,⟨⟨(R u71 Z1172 71),(R (R Z7360 u28 28) u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2282,Z3691,Z5964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6032,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1280 121),(R Z7523 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u62 Z2367 62),Z3763⟩,⟨⟨(R u65 Z421 65),Z6580,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1589,(R (R Z7754 u28 28) u104 104),Z1589,Z1589⟩,(R Z2664 u116 116),(R (R Z4991 u38 38) u102 102)⟩,⟨⟨(R u71 Z742 71),(R Z6840 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1813 u67 67) u107 107),(R u126 (R u121 Z2997 121) 126),(R (R (R (R Z5371 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u53 Z1032 53),Z7088,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R (R Z2131 u107 107) u109 109),Z3372,(R (R Z5607 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6240,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1384,Z7584,Z1384,Z1384⟩,(R (R Z2453 u107 107) u109 109),Z3825⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z6684 u104 104) u116 116),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z7801 u116 116),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R (R u53 Z2740 53) u61 61),(R (R Z5203 u26 26) u90 90)⟩,⟨⟨(R u80 Z808 80),(R Z6864 u104 104),(R u80 Z808 80),(R u80 Z808 80)⟩,Z1829,(R u121 Z3057 121),Z5419⟩,⟨⟨Z1105,(R Z7147 u104 104),Z1105,Z1105⟩,Z2187,Z3509,(R (R Z5711 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),(R Z6412 u28 28),(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7630 u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 Z2548 121),Z3873⟩,⟨⟨(R u45 Z609 45),Z6750,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u65 Z1692 65),(R (R Z7835 u104 104) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 Z2858 120),(R (R Z5315 u26 26) u90 90)⟩,⟨⟨Z871,Z6890,Z871,Z871⟩,(R Z1866 u104 104),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z5457 u38 38) u102 102)⟩,⟨⟨(R u7 Z1141 7),Z7227,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u43 (R u12 Z2252 12) 43),Z3619,Z5778⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6524,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1554,(R Z7737 u28 28),Z1554,Z1554⟩,Z2620,Z4936⟩,⟨⟨(R u80 Z689 80),Z6799,(R u80 Z689 80),(R u80 Z689 80)⟩,Z1752,(R u121 Z2954 121),(R (R Z5342 u26 26) u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6961 u28 28),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u7 Z1993 7),Z3255,Z5527⟩,⟨⟨(R u20 Z1193 20),Z7490,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R (R Z2291 u76 76) u107 107),Z3710,Z5984⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6130 u28 28),Z35,Z35⟩,⟨Z1358,(R Z7527 u28 28),Z1358,Z1358⟩,(R (R Z2396 u102 102) u109 109),Z3780⟩,⟨⟨(R u65 Z428 65),(R Z6610 u104 104),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1594,(R (R Z7760 u28 28) u104 104),Z1594,Z1594⟩,(R u20 Z2670 20),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨(R u71 Z749 71),(R Z6844 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1817 u67 67) u107 107),(R u57 (R u43 Z3021 43) 57),(R (R Z5377 u26 26) u90 90)⟩,⟨⟨(R Z1070 u69 69),Z7103,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R Z2159 u41 41),Z3382,Z5652⟩⟩,⟨⟨⟨Z87,Z6268,Z87,Z87⟩,⟨Z1391,(R Z7590 u28 28),Z1391,Z1391⟩,(R (R Z2477 u16 16) u64 64),Z3837⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z6717,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u80 Z1638 80),(R Z7809 u104 104),(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2772,(R (R Z5224 u38 38) u102 102)⟩,⟨⟨(R u1 Z823 1),(R Z6872 u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1833,(R (R Z3093 u28 28) u64 64),Z5429⟩,⟨⟨Z1114,(R (R Z7165 u104 104) u116 116),Z1114,Z1114⟩,(R u43 Z2207 43),Z3572,(R (R Z5732 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z6440,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1496,(R (R Z7650 u28 28) u116 116),Z1496,Z1496⟩,Z2581,Z3877⟩,⟨⟨Z631,Z6755,Z631,Z631⟩,⟨(R u65 Z1700 65),(R Z7849 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2877 u117 117),(R (R Z5322 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6894,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z1871,(R u126 Z3204 126),Z5468⟩,⟨⟨(R u7 Z1149 7),(R Z7254 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2256,Z3635,Z5842⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6538 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1571,(R Z7741 u28 28),Z1571,Z1571⟩,Z2635,(R (R Z4940 u26 26) u90 90)⟩,⟨⟨(R u80 Z693 80),Z6807,(R u80 Z693 80),(R u80 Z693 80)⟩,(R Z1759 u102 102),(R u121 Z2958 121),(R (R Z5351 u26 26) u90 90)⟩,⟨⟨(R u20 Z973 20),(R Z6997 u28 28),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u71 Z2016 71),(R Z3259 u128 128),(R (R Z5541 u38 38) u102 102)⟩,⟨⟨Z1222,(R Z7499 u116 116),Z1222,Z1222⟩,(R u45 Z2297 45),Z3722,Z5996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6194 u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1368,(R Z7537 u116 116),Z1368,Z1368⟩,(R u43 Z2407 43),Z3793⟩,⟨⟨Z440,(R Z6636 u104 104),Z440,Z440⟩,⟨Z1600,(R Z7765 u28 28),Z1600,Z1600⟩,Z2680,(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R u80 Z794 80),Z6853,(R u80 Z794 80),(R u80 Z794 80)⟩,Z1821,(R u57 Z3031 57),(R (R Z5398 u26 26) u90 90)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z7124,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,Z2171,Z3388,Z5667⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z6288 u116 116),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z7594 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R (R Z2501 u104 104) u128 128),Z3859⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6735,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u80 Z1646 80),(R Z7818 u104 104),(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z5258 u38 38) u102 102)⟩,⟨⟨(R u65 Z847 65),Z6878,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1837,(R (R Z3118 u116 116) u128 128),Z5437⟩,⟨⟨Z1123,Z7204,Z1123,Z1123⟩,Z2242,Z3591,(R (R Z5738 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6472,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u126 Z1530 126),(R Z7693 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2605,Z3881⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z6771,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,Z1712,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R Z5328 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6899 u116 116),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R (R Z1923 u69 69) u109 109) u117 117),(R u126 Z3209 126),Z5502⟩,⟨⟨(R u71 Z1165 71),(R Z7322 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u12 Z2261 12),Z3651,Z5868⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z6552 u28 28) u104 104),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1579,(R Z7745 u28 28),Z1579,Z1579⟩,Z2656,(R (R Z4950 u26 26) u90 90)⟩,⟨⟨(R u7 Z719 7),(R Z6816 u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1764 u102 102),(R u121 Z2962 121),(R (R Z5357 u26 26) u90 90)⟩,⟨⟨(R u20 Z980 20),Z7042,(R u20 Z980 20),(R u20 Z980 20)⟩,(R u71 Z2022 71),Z3318,Z5580⟩,⟨⟨(R Z1229 u84 84),Z7508,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R u45 Z2319 45) u61 61),Z3737,Z6008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6024 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1276 121),Z7519,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 (R u45 Z2358 45) 62),Z3759⟩,⟨⟨(R u1 Z398 1),(R (R Z6564 u28 28) u116 116),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1585,(R Z7751 u28 28),Z1585,Z1585⟩,(R Z2661 u116 116),Z4966⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6835,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,Z1794,(R u62 (R u57 Z2971 57) 62),(R (R (R (R Z5366 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z7083,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,(R Z2055 u56 56),Z3337,Z5597⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6216 u104 104),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1376,(R Z7568 u28 28),Z1376,Z1376⟩,(R (R Z2449 u107 107) u109 109),Z3806⟩,⟨⟨(R Z488 u76 76),(R Z6668 u116 116),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1605,(R Z7794 u116 116),Z1605,Z1605⟩,(R u53 Z2723 53),(R (R Z5196 u26 26) u90 90)⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z6859,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,Z1826,(R u121 Z3046 121),(R (R Z5407 u26 26) u90 90)⟩,⟨⟨Z1088,(R (R Z7135 u28 28) u116 116),Z1088,Z1088⟩,Z2183,Z3446,Z5701⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6396 u116 116),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7616 u116 116),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u121 Z2541 121),Z3864⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z6743 u104 104),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u1 Z1666 1),(R Z7830 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2850 u56 56),(R (R Z5267 u38 38) u102 102)⟩,⟨⟨(R u65 Z856 65),Z6887,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1853,(R u126 (R u121 Z3151 121) 126),Z5452⟩,⟨⟨Z1128,Z7220,Z1128,Z1128⟩,(R u43 (R u12 Z2249 12) 43),Z3615,Z5769⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6500,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 Z1546 126),(R Z7733 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2612 u116 116),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R u80 Z680 80),Z6795,(R u80 Z680 80),(R u80 Z680 80)⟩,Z1740,(R u121 Z2949 121),(R (R Z5339 u26 26) u90 90)⟩,⟨⟨Z961,Z6906,Z961,Z961⟩,(R u7 Z1987 7),(R (R Z3233 u61 61) u64 64),Z5519⟩,⟨⟨(R u71 Z1174 71),(R Z7372 u104 104),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2285,Z3696,Z5968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6056,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1282 u90 90),(R Z7524 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u126 Z2386 126),Z3775⟩,⟨⟨(R u65 Z422 65),Z6592,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1590,(R Z7755 u28 28),Z1590,Z1590⟩,Z2665,Z4992⟩,⟨⟨(R u71 Z745 71),(R Z6841 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1814 u67 67),Z3018,(R (R (R (R Z5372 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u53 Z1038 53),Z7091,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2136,Z3373,Z5615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6244,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1388,(R Z7586 u116 116),Z1388,Z1388⟩,Z2454,Z3830⟩,⟨⟨Z493,(R Z6704 u116 116),Z493,Z493⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z7803 u104 104),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R (R u53 Z2741 53) u61 61),(R (R Z5206 u26 26) u90 90)⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z6865,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,Z1830,(R u121 Z3059 121),(R (R Z5420 u38 38) u102 102)⟩,⟨⟨Z1106,(R Z7150 u116 116),Z1106,Z1106⟩,Z2188,Z3519,(R (R Z5712 u38 38) u102 102)⟩⟩,⟨⟨⟨Z287,Z6416,Z287,Z287⟩,⟨Z1484,Z7631,Z1484,Z1484⟩,(R Z2556 u117 117),Z3874⟩,⟨⟨(R Z620 u5 5),Z6751,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u65 Z1694 65),(R Z7838 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u120 Z2859 120),(R (R (R (R Z5316 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u20 Z877 20),(R Z6891 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,(R (R Z1867 u104 104) u116 116),(R u126 Z3197 126),(R (R Z5459 u38 38) u102 102)⟩,⟨⟨(R u7 Z1143 7),Z7244,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2253,Z3620,Z5782⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6528 u116 116),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1557,(R Z7738 u28 28),Z1557,Z1557⟩,Z2623,(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R u80 Z690 80),Z6802,(R u80 Z690 80),(R u80 Z690 80)⟩,Z1753,(R u121 Z2955 121),(R (R Z5346 u26 26) u90 90)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6978,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u7 Z1995 7),Z3256,Z5531⟩,⟨⟨(R Z1206 u56 56),(R Z7491 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R (R Z2292 u76 76) u107 107),Z3713,Z5988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6144,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1360,(R (R Z7529 u28 28) u116 116),Z1360,Z1360⟩,Z2401,Z3782⟩,⟨⟨(R u65 Z430 65),Z6620,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1595,(R (R (R Z7761 u28 28) u104 104) u116 116),Z1595,Z1595⟩,Z2674,(R (R Z5006 u38 38) u102 102)⟩,⟨⟨(R u71 Z751 71),(R Z6845 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1818,(R u57 Z3022 57),(R (R Z5380 u26 26) u90 90)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z7105 u116 116),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2162,Z3384,(R (R Z5653 u38 38) u102 102)⟩⟩,⟨⟨⟨Z141,Z6272,Z141,Z141⟩,⟨Z1392,(R Z7591 u28 28),Z1392,Z1392⟩,(R u80 Z2484 80),Z3840⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z6719,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u80 Z1640 80),(R (R Z7810 u104 104) u116 116),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u62 (R u53 Z2777 53) 62),(R (R Z5247 u38 38) u102 102)⟩,⟨⟨(R u65 Z840 65),(R Z6874 u104 104),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1834,(R (R Z3094 u28 28) u64 64),Z5430⟩,⟨⟨Z1118,(R Z7168 u116 116),Z1118,Z1118⟩,(R u43 (R Z2210 u41 41) 43),Z3575,(R (R Z5733 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z6452,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1497,(R Z7683 u116 116),Z1497,Z1497⟩,Z2582,Z3878⟩,⟨⟨Z637,Z6760,Z637,Z637⟩,⟨(R u65 Z1701 65),(R Z7851 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u120 Z2908 120),(R (R Z5325 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6896 u104 104),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u53 (R u45 Z1888 45) 53),(R u126 Z3205 126),Z5471⟩,⟨⟨(R u71 Z1158 71),(R (R Z7255 u28 28) u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u12 Z2257 12),Z3642,Z5845⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z6542 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1572,(R Z7742 u28 28),Z1572,Z1572⟩,Z2651,(R (R (R (R Z4941 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z703,(R Z6808 u28 28),Z703,Z703⟩,(R Z1760 u102 102),(R u121 Z2959 121),(R (R (R (R Z5352 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u20 Z974 20),(R (R Z6999 u28 28) u116 116),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u71 Z2018 71),(R Z3260 u128 128),Z5544⟩,⟨⟨(R u120 Z1223 120),Z7501,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u45 Z2310 45),Z3724,Z5998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6196 u28 28),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1369,(R Z7544 u116 116),Z1369,Z1369⟩,(R u45 (R u43 Z2413 43) 45),Z3799⟩,⟨⟨(R u12 Z453 12),Z6644,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1601,(R (R Z7766 u28 28) u116 116),Z1601,Z1601⟩,(R u20 Z2681 20),Z5046⟩,⟨⟨(R u80 Z798 80),(R Z6854 u116 116),(R u80 Z798 80),(R u80 Z798 80)⟩,Z1822,(R u57 (R u43 Z3032 43) 57),(R (R Z5401 u26 26) u90 90)⟩,⟨⟨Z1076,(R Z7126 u116 116),Z1076,Z1076⟩,Z2173,Z3390,Z5671⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z6292,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z7595 u28 28) u116 116),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u57 Z2509 57),Z3860⟩,⟨⟨(R u12 Z548 12),Z6737,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u80 Z1649 80),Z7820,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z5261 u38 38) u102 102)⟩,⟨⟨(R u65 Z849 65),(R Z6879 u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1838,(R (R Z3119 u116 116) u128 128),Z5438⟩,⟨⟨Z1124,Z7211,Z1124,Z1124⟩,(R u43 Z2243 43),Z3610,(R (R Z5742 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6476 u104 104),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u126 Z1535 126),(R (R Z7695 u28 28) u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2607 u116 116),Z3882⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z6774 u104 104),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,Z1726,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R (R (R Z5329 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z917,Z6900,Z917,Z917⟩,Z1977,(R (R u126 Z3210 126) u128 128),Z5508⟩,⟨⟨(R u71 Z1167 71),(R Z7354 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u12 Z2262 12),Z3656,Z5930⟩⟩,⟨⟨⟨(R u80 (R u71 Z365 71) 80),(R Z6554 u28 28),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1580,(R (R Z7746 u28 28) u116 116),Z1580,Z1580⟩,Z2657,(R (R Z4951 u26 26) u90 90)⟩,⟨⟨(R u7 Z720 7),Z6818,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1765,(R u121 Z2963 121),(R (R Z5358 u26 26) u90 90)⟩,⟨⟨(R u20 Z982 20),(R Z7043 u28 28),(R u20 Z982 20),(R u20 Z982 20)⟩,(R u71 Z2023 71),Z3323,Z5586⟩,⟨⟨Z1235,(R Z7512 u28 28),Z1235,Z1235⟩,(R (R u45 (R Z2320 u41 41) 45) u61 61),Z3738,(R Z6012 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z6028,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1277 121),(R Z7520 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 Z2360 62),Z3760⟩,⟨⟨(R u65 Z415 65),Z6572,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1586,(R (R Z7752 u28 28) u116 116),Z1586,Z1586⟩,(R Z2662 u116 116),Z4978⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z6837 u116 116),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,Z1797,(R u126 (R u121 Z2992 121) 126),(R (R (R (R Z5367 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z7084,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,(R u121 Z2117 121),Z3339,(R (R Z5601 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6224,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1378,(R Z7578 u28 28),Z1378,Z1378⟩,(R (R Z2450 u107 107) u109 109),Z3823⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6672,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1606,(R Z7798 u104 104),Z1606,Z1606⟩,(R u53 Z2732 53),(R (R (R (R Z5197 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z6860,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,Z1827,(R u121 Z3048 121),(R (R Z5410 u26 26) u90 90)⟩,⟨⟨(R Z1098 u30 30),Z7141,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2185,Z3447,Z5707⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z6404,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨Z1447,Z7627,Z1447,Z1447⟩,(R u121 Z2542 121),Z3866⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),Z6744,(R (R (R u12 Z571 12) u16 16) u28 28),(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨(R u1 Z1672 1),Z7831,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u120 Z2856 120),Z5276⟩,⟨⟨Z859,Z6888,Z859,Z859⟩,Z1859,(R u126 (R u121 Z3157 121) 126),Z5453⟩,⟨⟨(R u7 Z1132 7),(R Z7222 u104 104),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u43 Z2250 43),Z3616,Z5772⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6508,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1547 u90 90),(R Z7734 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2613,Z4930⟩,⟨⟨(R u80 Z682 80),(R Z6796 u28 28),(R u80 Z682 80),(R u80 Z682 80)⟩,Z1741,(R u121 Z2951 121),(R (R Z5340 u26 26) u90 90)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6949 u28 28),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u7 Z1990 7),(R (R Z3234 u61 61) u64 64),(R (R Z5521 u38 38) u102 102)⟩,⟨⟨(R u71 Z1175 71),(R Z7375 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2289 u107 107),Z3707,Z5976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6062 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1341,(R Z7525 u28 28),Z1341,Z1341⟩,(R u126 Z2390 126),Z3776⟩,⟨⟨(R u65 Z424 65),(R Z6596 u116 116),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1591,(R (R Z7757 u28 28) u116 116),Z1591,Z1591⟩,Z2668,Z4997⟩,⟨⟨(R u71 Z746 71),(R Z6842 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1815 u67 67) u107 107),(R u57 Z3019 57),(R (R Z5375 u26 26) u90 90)⟩,⟨⟨(R Z1044 u5 5),Z7096,(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2151,Z3375,Z5642⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6248,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1389,(R Z7588 u28 28),Z1389,Z1389⟩,Z2455,Z3833⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z6708,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1634,(R Z7806 u116 116),Z1634,Z1634⟩,(R (R u53 Z2744 53) u61 61),(R (R Z5207 u26 26) u90 90)⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z6867 u116 116),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,Z1831,Z3071,Z5425⟩,⟨⟨Z1112,(R Z7153 u104 104),Z1112,Z1112⟩,(R u43 Z2196 43),Z3531,(R (R Z5715 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6424,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1487,Z7639,Z1487,Z1487⟩,Z2560,Z3875⟩,⟨⟨Z626,Z6753,Z626,Z626⟩,⟨(R u65 Z1695 65),(R (R Z7844 u104 104) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u120 Z2860 120),(R (R Z5317 u26 26) u90 90)⟩,⟨⟨Z897,Z6892,Z897,Z897⟩,(R (R Z1869 u104 104) u116 116),(R u126 Z3198 126),(R (R Z5462 u38 38) u102 102)⟩,⟨⟨(R u7 Z1145 7),(R (R Z7252 u28 28) u104 104),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2254,Z3632,Z5788⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6532,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1560,(R (R Z7739 u28 28) u116 116),Z1560,Z1560⟩,Z2632,(R (R Z4938 u26 26) u90 90)⟩,⟨⟨(R u80 Z691 80),Z6803,(R u80 Z691 80),(R u80 Z691 80)⟩,Z1754,(R u121 Z2956 121),(R (R Z5347 u26 26) u90 90)⟩,⟨⟨(R Z969 u67 67),Z6988,(R Z969 u67 67),(R Z969 u67 67)⟩,(R u7 Z1996 7),Z3257,(R (R Z5535 u38 38) u102 102)⟩,⟨⟨(R u120 Z1212 120),Z7494,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R (R Z2293 u76 76) u107 107),Z3716,(R Z5990 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6172,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1364 u28 28),(R Z7530 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u45 (R u43 Z2402 43) 45),Z3787⟩,⟨⟨(R u65 Z431 65),(R Z6622 u116 116),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1597,(R Z7763 u28 28),Z1597,Z1597⟩,(R u20 Z2675 20),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨(R u80 Z787 80),(R (R Z6846 u28 28) u116 116),(R u80 Z787 80),(R u80 Z787 80)⟩,Z1819,(R u57 Z3029 57),(R (R Z5381 u26 26) u90 90)⟩,⟨⟨(R (R Z1073 u69 69) u117 117),Z7107,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,Z2164,Z3385,(R (R Z5656 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z6276 u104 104),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1393,(R (R Z7592 u28 28) u104 104),Z1393,Z1393⟩,(R u80 Z2487 80),Z3854⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z6720,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1643,(R Z7813 u116 116),Z1643,Z1643⟩,(R u62 (R u53 Z2781 53) 62),Z5248⟩,⟨⟨(R u65 Z843 65),(R Z6875 u104 104),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1835,(R (R Z3097 u28 28) u64 64),Z5431⟩,⟨⟨Z1119,Z7202,Z1119,Z1119⟩,(R u43 (R Z2212 u41 41) 43),Z3579,(R (R Z5736 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z6460,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1498,(R Z7688 u28 28),Z1498,Z1498⟩,Z2586,Z3879⟩,⟨⟨(R Z646 u69 69),(R Z6762 u116 116),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u65 Z1703 65),(R Z7852 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R Z5326 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6897,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117),(R u126 Z3207 126),Z5492⟩,⟨⟨(R u71 Z1161 71),Z7261,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u12 Z2258 12),Z3645,Z5846⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z6548 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1574,(R (R Z7743 u28 28) u104 104),Z1574,Z1574⟩,Z2652,(R (R Z4946 u26 26) u90 90)⟩,⟨⟨Z705,Z6811,Z705,Z705⟩,(R Z1761 u102 102),(R u121 Z2960 121),(R (R Z5353 u26 26) u90 90)⟩,⟨⟨(R u20 Z976 20),Z7039,(R u20 Z976 20),(R u20 Z976 20)⟩,(R u71 Z2019 71),(R Z3261 u128 128),Z5546⟩,⟨⟨(R u120 Z1224 120),(R Z7502 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R u45 (R Z2316 u41 41) 45) u61 61),Z3733,Z6000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6200,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1372,Z7561,Z1372,Z1372⟩,Z2435,Z3801⟩,⟨⟨Z473,Z6652,Z473,Z473⟩,⟨Z1602,(R (R Z7768 u28 28) u116 116),Z1602,Z1602⟩,(R u20 Z2682 20),(R (R Z5193 u26 26) u90 90)⟩,⟨⟨(R u80 Z799 80),Z6856,(R u80 Z799 80),(R u80 Z799 80)⟩,Z1823,(R u57 Z3033 57),(R (R Z5402 u26 26) u90 90)⟩,⟨⟨Z1077,(R (R Z7132 u28 28) u104 104),Z1077,Z1077⟩,Z2175,Z3437,Z5688⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z6362 u28 28),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z7596 u28 28),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u57 (R u53 Z2512 53) 57),Z3861⟩,⟨⟨(R u12 Z550 12),(R Z6738 u28 28),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1654 u128 128),(R Z7823 u104 104),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u126 Z2816 126),(R (R Z5262 u38 38) u102 102)⟩,⟨⟨(R u65 Z851 65),(R Z6881 u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1842,(R Z3120 u128 128),Z5441⟩,⟨⟨Z1125,Z7216,Z1125,Z1125⟩,(R u43 Z2245 43),Z3611,(R (R Z5745 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6484,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u126 Z1536 126),(R Z7703 u116 116),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2608 u116 116),Z3883⟩,⟨⟨Z652,(R Z6777 u116 116),Z652,Z652⟩,(R Z1734 u38 38),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R Z5330 u26 26) u90 90)⟩,⟨⟨(R u20 Z926 20),Z6903,(R u20 Z926 20),(R u20 Z926 20)⟩,(R u7 Z1981 7),Z3211,Z5509⟩,⟨⟨(R u71 Z1169 71),(R (R Z7357 u28 28) u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2279,Z3689,Z5956⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z6558 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1581,(R Z7747 u28 28),Z1581,Z1581⟩,Z2658,Z4952⟩,⟨⟨(R u7 Z722 7),(R Z6829 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u43 Z1773 43),(R u121 Z2964 121),(R (R Z5361 u26 26) u90 90)⟩,⟨⟨(R u20 Z983 20),Z7044,(R u20 Z983 20),(R u20 Z983 20)⟩,(R Z2024 u104 104),Z3326,(R (R Z5587 u38 38) u102 102)⟩,⟨⟨(R u57 Z1248 57),Z7513,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2348,Z3739,Z6016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z6030,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1279 121),(R Z7522 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u62 Z2364 62),Z3762⟩,⟨⟨(R u65 Z418 65),Z6576,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1588,(R Z7753 u28 28),Z1588,Z1588⟩,(R Z2663 u116 116),Z4990⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z6839 u28 28),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,Z1803,(R u126 (R u121 Z2996 121) 126),(R (R (R (R Z5368 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1023,(R Z7085 u28 28),Z1023,Z1023⟩,(R u121 Z2119 121),Z3341,(R (R Z5603 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6228 u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1381,Z7581,Z1381,Z1381⟩,(R Z2452 u107 107),Z3824⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z6680 u104 104),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7799,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u53 Z2735 53),(R (R Z5198 u26 26) u90 90)⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z6861 u116 116),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,Z1828,(R u121 Z3055 121),(R (R Z5411 u26 26) u90 90)⟩,⟨⟨Z1103,Z7145,Z1103,Z1103⟩,Z2186,Z3498,(R (R Z5710 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R Z6410 u28 28),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨Z1461,(R Z7628 u116 116),Z1461,Z1461⟩,(R u121 Z2547 121),Z3868⟩,⟨⟨Z599,(R Z6746 u116 116),Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z7834 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u120 Z2857 120),(R (R Z5314 u26 26) u90 90)⟩,⟨⟨Z864,Z6889,Z864,Z864⟩,(R (R Z1865 u104 104) u116 116),(R u62 Z3191 62),(R (R Z5454 u38 38) u102 102)⟩,⟨⟨(R u7 Z1137 7),Z7223,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u43 (R u12 Z2251 12) 43),Z3618,Z5773⟩⟩,⟨⟨⟨Z334,Z6512,Z334,Z334⟩,⟨Z1553,(R (R Z7736 u28 28) u104 104),Z1553,Z1553⟩,Z2619,Z4932⟩,⟨⟨Z687,Z6797,Z687,Z687⟩,Z1746,(R u121 Z2953 121),(R (R (R (R Z5341 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6955,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u7 Z1992 7),Z3254,Z5522⟩,⟨⟨Z1182,(R (R Z7390 u104 104) u116 116),Z1182,Z1182⟩,(R (R Z2290 u76 76) u107 107),Z3708,Z5980⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6084 u104 104),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1353,(R (R Z7526 u28 28) u104 104),Z1353,Z1353⟩,(R u126 Z2393 126),Z3778⟩,⟨⟨(R u65 Z427 65),Z6600,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1592,(R (R Z7759 u28 28) u104 104),Z1592,Z1592⟩,Z2669,(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R u71 Z748 71),(R (R Z6843 u28 28) u104 104),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1816 u67 67) u107 107),(R u57 Z3020 57),(R (R Z5376 u26 26) u90 90)⟩,⟨⟨Z1051,(R Z7097 u28 28),Z1051,Z1051⟩,(R Z2157 u41 41),Z3380,Z5646⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6260,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1390,(R Z7589 u28 28),Z1390,Z1390⟩,(R Z2475 u64 64),Z3835⟩,⟨⟨Z531,Z6713,Z531,Z531⟩,⟨Z1637,(R Z7808 u104 104),Z1637,Z1637⟩,(R (R u53 Z2745 53) u61 61),(R (R Z5211 u38 38) u102 102)⟩,⟨⟨Z811,(R Z6869 u104 104),Z811,Z811⟩,Z1832,(R Z3092 u64 64),Z5426⟩,⟨⟨Z1113,(R Z7156 u116 116),Z1113,Z1113⟩,(R u43 Z2198 43),Z3550,(R (R Z5716 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z6428,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1495,(R Z7648 u28 28),Z1495,Z1495⟩,Z2576,Z3876⟩,⟨⟨Z628,(R Z6754 u28 28),Z628,Z628⟩,⟨(R u65 Z1698 65),(R (R Z7846 u104 104) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2868,(R (R Z5321 u26 26) u90 90)⟩,⟨⟨Z909,Z6893,Z909,Z909⟩,(R (R Z1870 u104 104) u116 116),(R u126 Z3199 126),(R (R Z5463 u38 38) u102 102)⟩,⟨⟨(R u7 Z1146 7),(R Z7253 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u12 Z2255 12),Z3633,Z5838⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6536 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1566,(R Z7740 u28 28),Z1566,Z1566⟩,Z2634,(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R u80 Z692 80),(R Z6804 u116 116),(R u80 Z692 80),(R u80 Z692 80)⟩,Z1758,(R u121 Z2957 121),(R (R Z5350 u26 26) u90 90)⟩,⟨⟨(R u20 Z971 20),(R Z6992 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u7 Z1997 7),(R Z3258 u128 128),(R (R Z5537 u38 38) u102 102)⟩,⟨⟨(R u120 Z1217 120),Z7497,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R Z2294 u76 76),Z3718,(R Z5992 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6188,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1365 u28 28),Z7535,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u45 Z2404 45),Z3789⟩,⟨⟨Z436,Z6632,Z436,Z436⟩,⟨Z1598,(R (R Z7764 u28 28) u116 116),Z1598,Z1598⟩,(R u20 Z2676 20),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R u80 Z788 80),Z6852,(R u80 Z788 80),(R u80 Z788 80)⟩,Z1820,(R u57 (R u43 Z3030 43) 57),(R (R Z5397 u26 26) u90 90)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z7118 u28 28),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2166,Z3386,(R (R Z5658 u38 38) u102 102)⟩⟩,⟨⟨⟨Z180,Z6284,Z180,Z180⟩,⟨Z1427,(R Z7593 u28 28),Z1427,Z1427⟩,(R u80 Z2493 80),Z3858⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z6734,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R u80 Z1644 80),(R Z7815 u116 116),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u62 Z2790 62),Z5253⟩,⟨⟨(R u65 Z845 65),(R (R Z6876 u104 104) u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1836,Z3107,(R (R Z5432 u38 38) u102 102)⟩,⟨⟨Z1121,Z7203,Z1121,Z1121⟩,(R u43 (R Z2213 u41 41) 43),Z3589,(R (R Z5737 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6468,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1499,(R (R Z7692 u28 28) u104 104),Z1499,Z1499⟩,Z2596,Z3880⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z6769 u28 28),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,(R u65 Z1704 65),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z5327 u26 26) u90 90)⟩,⟨⟨(R Z915 u90 90),Z6898,(R Z915 u90 90),(R Z915 u90 90)⟩,(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117),(R u126 Z3208 126),Z5498⟩,⟨⟨(R u71 Z1163 71),(R Z7288 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2259,Z3649,Z5852⟩⟩,⟨⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z6550 u28 28) u104 104),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1578,(R Z7744 u28 28),Z1578,Z1578⟩,Z2655,(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R u7 Z716 7),Z6814,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1763 u102 102),(R u121 Z2961 121),(R (R Z5356 u26 26) u90 90)⟩,⟨⟨(R u20 Z977 20),Z7040,(R u20 Z977 20),(R u20 Z977 20)⟩,(R u71 Z2021 71),Z3317,Z5576⟩,⟨⟨(R u120 Z1228 120),Z7503,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R (R u45 (R Z2318 u41 41) 45) u61 61),Z3735,Z6004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z6208,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1373,(R Z7562 u116 116),Z1373,Z1373⟩,Z2437,Z3803⟩,⟨⟨Z484,(R Z6656 u104 104),Z484,Z484⟩,⟨Z1603,Z7772,Z1603,Z1603⟩,(R u20 Z2686 20),(R (R Z5194 u26 26) u90 90)⟩,⟨⟨(R u80 Z800 80),Z6857,(R u80 Z800 80),(R u80 Z800 80)⟩,Z1824,(R u57 (R u43 Z3034 43) 57),(R (R Z5403 u26 26) u90 90)⟩,⟨⟨Z1079,(R Z7133 u28 28),Z1079,Z1079⟩,Z2177,Z3439,Z5691⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z6380,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z7602,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u57 (R u53 Z2518 53) 57),Z3862⟩,⟨⟨(R u12 Z555 12),Z6739,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1659,(R (R Z7825 u104 104) u116 116),Z1659,Z1659⟩,Z2825,(R (R Z5263 u38 38) u102 102)⟩,⟨⟨(R u65 Z853 65),Z6884,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1846,(R Z3121 u116 116),(R (R Z5443 u38 38) u102 102)⟩,⟨⟨Z1126,(R Z7217 u28 28),Z1126,Z1126⟩,(R u43 (R u12 Z2246 12) 43),Z3613,(R (R Z5746 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6488 u116 116),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u126 Z1541 126),(R Z7716 u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2610 u116 116),Z3885⟩,⟨⟨Z657,Z6793,Z657,Z657⟩,(R Z1735 u38 38),(R u57 Z2939 57),(R (R Z5333 u26 26) u90 90)⟩,⟨⟨(R Z943 u3 3),Z6904,(R Z943 u3 3),(R Z943 u3 3)⟩,(R u7 Z1984 7),Z3231,Z5515⟩,⟨⟨(R u71 Z1171 71),(R Z7358 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2280,Z3690,Z5960⟩⟩,⟨⟨⟨(R u80 (R u71 Z368 71) 80),(R Z6560 u28 28),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1582,(R (R Z7749 u28 28) u104 104),Z1582,Z1582⟩,Z2659,Z4953⟩,⟨⟨(R u7 Z725 7),Z6830,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1788 u3 3),(R u62 (R u57 Z2966 57) 62),(R (R Z5362 u26 26) u90 90)⟩,⟨⟨(R u20 Z986 20),Z7049,(R u20 Z986 20),(R u20 Z986 20)⟩,(R Z2052 u38 38),Z3328,Z5593⟩,⟨⟨(R u57 Z1254 57),Z7515,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u62 (R u45 Z2351 45) 62),Z3756,Z6020⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20415 ok20415)
