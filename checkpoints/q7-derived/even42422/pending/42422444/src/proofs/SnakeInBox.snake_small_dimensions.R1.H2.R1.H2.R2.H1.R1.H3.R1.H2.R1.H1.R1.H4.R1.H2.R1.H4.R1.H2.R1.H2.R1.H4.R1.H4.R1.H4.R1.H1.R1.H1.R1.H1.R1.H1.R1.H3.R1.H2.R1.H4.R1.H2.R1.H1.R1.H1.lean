import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s33968 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375457) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 1008892084880998428) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 1071975466825269336) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 6493992588950267789338) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 774704907278172292) (lf 85767678558219) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59926672416781) (lf 16643981364) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449747535) (lf 91270202834976) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 7305793449980110340134) (lf 2023603) (lf 2023603))) (node (node (lf 14295474325) (lf 12214255627) (lf 14295474325) (lf 14295474325)) (node (lf 12550824099) (lf 954868679890862144) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 111063425695806) (lf 1777753) (lf 1777753)) (lf 140204243140798)) (node (node (lf 121506572230805) (lf 123151745466379) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738356244535) (lf 1144040757645852758) (lf 35738356244535) (lf 35738356244535)) (node (lf 105784551419033653416149022) (lf 8560036924712169029644) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3506477))) (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (node (lf 3557072901) (lf 9150593952646429409308) (lf 3557072901) (lf 3557072901)) (node (lf 56630687899719) (lf 122055186694156) (lf 56630687899719) (lf 56630687899719)) (node (lf 15235375275) (lf 7305766421785276301338) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695883) (lf 864785690750451723) (lf 1695883) (lf 1695883)) (node (lf 103915460010125) (lf 1144014369366540342) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 107763145932836) (lf 16040845519) (lf 16040845519)) (node (lf 8523800663) (lf 999903583229689918) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563860629) (lf 12483387450) (lf 14563860629) (lf 14563860629)) (node (lf 105015777091751) (lf 116554004594760) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950553) (lf 127556637229126) (lf 16711950553) (lf 16711950553)) (lf 3383707)) (node (node (lf 4228128799) (lf 1117012562409111563) (lf 4228128799) (lf 4228128799)) (node (lf 140200686117039) (lf 16442884116) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690018385) (lf 7453340366678639755276) (lf 53332690018385) (lf 53332690018385)) (lf 3506491))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652230) (lf 11543314476) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333745223) (lf 127553281785876) (lf 57730333745223) (lf 57730333745223)) (node (lf 1958063) (lf 7969849211738563002400) (lf 1958063) (lf 1958063))) (node (node (lf 11879456909) (lf 102258474123275) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 139650191573046) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 118758396592166) (lf 14295916739) (lf 14295916739)) (node (lf 136905775456473) (lf 8191291221909447508030) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 50031738707987) (lf 1035933476472012864) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526455) (lf 1144037459110920264) (lf 12953526455) (lf 12953526455)) (node (lf 122610245001371) (lf 6272559594774731063308) (lf 122610245001371) (lf 122610245001371)) (lf 3227927)) (node (node (lf 14966579351) (lf 16644104312) (lf 14966579351) (lf 14966579351)) (node (lf 35738356162593) (lf 16443375696) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709622460577) (lf 8191029990041315360788) (lf 123709622460577) (lf 123709622460577)) (lf 3424585))) (node (node (node (lf 1155211) (lf 123154362793995) (lf 1155211) (lf 1155211)) (node (lf 102816082665643) (lf 12885426228) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436432397) (lf 127553416003606) (lf 5436432397) (lf 5436432397)) (node (lf 1007735) (lf 7969786163542802956324) (lf 1007735) (lf 1007735))) (node (node (lf 12013723795) (lf 136347495333899) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 981886979388653626) (lf 12953460911) (lf 12953460911)) (node (lf 119311307415701) (lf 111062486171696) (lf 119311307415701) (lf 119311307415701)) (lf 2007261)) (node (node (lf 8043618172539877081226) (lf 116557292945492) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276699) (lf 9150593983432754987092) (lf 105015911276699) (lf 105015911276699)) (node (lf 761885) (lf 7453178237092054122508) (lf 761885) (lf 761885)) (lf 3277089)) (node (node (lf 123708011454623) (lf 7084369465202851627036) (lf 123708011454623) (lf 123708011454623)) (node (lf 869299194305052832) (lf 134702523777060) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61029942616135) (lf 7010501420816051503126) (lf 61029942616135) (lf 61029942616135)) (lf 3490133)))) (node (node (node (node (lf 286731) (lf 3514795) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 8265096193911231774748) (lf 11476967587) (lf 11476967587)) (node (lf 5704851525) (lf 87970325725196) (lf 5704851525) (lf 5704851525)) (node (lf 9076870068535266164902) (lf 8191102050933888303130) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 647185) (lf 1008892087766876188) (lf 647185) (lf 647185)) (node (lf 11068532859376786292748) (lf 7822257256844736544822) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6375989319) (lf 107762877497376) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 8560181054193896308774) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 47832446984211) (lf 1116992771199516683) (lf 47832446984211) (lf 47832446984211)) (node (lf 1387172460461703188) (lf 981890277923536960) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332287348809) (lf 127556100358206) (lf 53332287348809) (lf 53332287348809)) (lf 3195139)) (node (node (lf 103914654638221) (lf 1138774) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823350956079) (lf 139652607492186) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025195679) (lf 7453250294686092181516) (lf 123710025195679) (lf 123710025195679)) (lf 3424565))) (node (node (node (lf 1597579) (lf 3539315) (lf 1597579) (lf 1597579)) (node (lf 94569074278532) (lf 9371981903129110954012) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217821735768226848774) (lf 87970862596116) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15168258218) (lf 8560145018799807512602) (lf 15168258218) (lf 15168258218))) (node (node (lf 1433759) (lf 981879282806915083) (lf 1433759) (lf 1433759)) (node (lf 846771849111306380) (lf 981884780365398070) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223433) (lf 118758262374436) (lf 6510223433) (lf 6510223433)) (node (lf 7986667575) (lf 999907981276201030) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458901) (lf 1116994970222805003) (lf 12416458901) (lf 12416458901)) (node (lf 135802102669479) (lf 1144030862041055304) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961290) (lf 122059347443786) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3293453)) (node (node (lf 6375596059) (lf 15033491552) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866551) (lf 16442982432) (lf 140200551866551) (lf 140200551866551)) (node (lf 12986944728738600517712) (lf 8191237151226128269324) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375425))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 7046832167) (lf 11543429164) (lf 7046832167) (lf 7046832167)) (node (lf 57730333810761) (lf 90170020102166) (lf 57730333810761) (lf 57730333810761)) (node (lf 17114718439) (lf 828753601907441700) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027202705) (lf 9328721972) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 864793388808405050) (lf 11745452199) (lf 11745452199)) (node (lf 981901281160872082) (lf 96768432144426) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1121531563521933528) (lf 7674737355146901635140) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 85232590957989897410068490) (lf 9060401224) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136352328261814) (lf 1144040757645852744) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253801626) (lf 7010438364923710062604) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195163)) (node (node (lf 35736342732817) (lf 17046683659) (lf 35736342732817) (lf 35736342732817)) (node (lf 175926222913568) (lf 16443572328) (lf 175926222913568) (lf 175926222913568)) (node (lf 1013431976446263456) (lf 7010483405318030360596) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3260747))) (node (node (node (lf 1155085) (lf 85771235524636) (lf 1155085) (lf 1155085)) (node (lf 12550791339) (lf 589876) (lf 12550791339) (lf 12550791339)) (node (lf 5436383245) (lf 93468823470106) (lf 5436383245) (lf 5436383245)) (node (lf 1007699) (lf 8560145024297365651492) (lf 1007699) (lf 1007699))) (node (node (lf 7748434236364146507923) (lf 864791188308672523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 8265123232001670463546) (lf 12953460881) (lf 12953460881)) (node (lf 9002984002601856041108) (lf 127555160834096) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2089087)) (node (node (lf 15944730714125) (lf 981901276328181844) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844221082) (lf 9371981933915436531796) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101305045) (lf 8781343810401557757964) (lf 15101305045) (lf 15101305045)) (lf 3309863)) (node (node (lf 106113677893777) (lf 9371765730346996776988) (lf 106113677893777) (lf 106113677893777)) (node (lf 4765294659) (lf 972868787232243750) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365607) (lf 8560036930209727168534) (lf 61029808365607) (lf 61029808365607)) (lf 3490135)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 10469687324) (lf 12013854883) (lf 12013854883)) (node (lf 13222035588) (lf 96766418878476) (lf 13222035588) (lf 13222035588)) (node (lf 8121032807) (lf 7305676349792728727578) (lf 8121032807) (lf 8121032807))) (node (node (lf 81605370723245044590002182) (lf 1035913685262712860) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511147) (lf 8486340043499488362550) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448519) (lf 118757993938976) (lf 14027448519) (lf 14027448519)) (node (lf 2040053) (lf 828759099868315690) (lf 2040053) (lf 2040053))) (node (node (lf 10256777044238822162438) (lf 102263641669690) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638307581975) (lf 1144019866924793920) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 118760409858116) (lf 66526963769429) (lf 66526963769429)) (lf 3260675)) (node (node (lf 8117288054694580748428) (lf 139647037456470) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96111964126363120197550110) (lf 9371981940512506298464) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202699612319) (lf 8781415867995595816972) (lf 140202699612319) (lf 140202699612319)) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 100067101294636) (lf 1368103) (lf 1368103)) (node (lf 126457193447558) (lf 12349243412) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826438291535) (lf 8781650062872800903194) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187857) (lf 1008900883859898412) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 8265123229802647207990) (lf 4228259887) (lf 4228259887)) (node (lf 15101206735) (lf 93469628776486) (lf 15101206735) (lf 15101206735)) (node (lf 17114783975) (lf 999917876880851032) (lf 17114783975) (lf 17114783975))) (node (node (lf 118757994446996) (lf 954868679756480523) (lf 118757994446996) (lf 118757994446996)) (node (lf 135802505322663) (lf 136347495612488) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825607806998102042) (lf 122059750096976) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3260687)) (node (node (lf 10805829787) (lf 1117015861950873696) (lf 10805829787) (lf 10805829787)) (node (lf 140200551833759) (lf 16443113520) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944727638820388896) (lf 8781541968785162420236) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3506497))) (node (node (node (lf 1237127) (lf 3408255) (lf 1237127) (lf 1237127)) (node (lf 162734700625956) (lf 126455380754476) (lf 162734700625956) (lf 162734700625956)) (node (lf 1663051) (lf 12349259798) (lf 1663051) (lf 1663051)) (node (lf 16040927441) (lf 8560036937906308562980) (lf 16040927441) (lf 16040927441))) (node (node (lf 1812111379) (lf 5771788299) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 102260353335354) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632852) (lf 108863060230186) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1121530463204868280) (lf 8560289158177139441734) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 120407060603027) (lf 123154631229512) (lf 120407060603027) (lf 120407060603027)) (node (lf 11585104751532957909018) (lf 1035944469373567060) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869909) (lf 5903651734897633214476) (lf 6241869909) (lf 6241869909)) (lf 3375389)) (node (node (lf 10625612834976808796176) (lf 1144040758518464614) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691389089) (lf 101164466003980) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913024035) (lf 8191246162823429537812) (lf 6913024035) (lf 6913024035)) (lf 3457357))) (node (node (node (lf 3020136461) (lf 864776894657298443) (lf 3020136461) (lf 3020136461)) (node (lf 26941055131685) (lf 1144030862041055284) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124504285802479684) (lf 107762474844186) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 679987) (lf 7453277330577507614758) (lf 679987) (lf 679987))) (node (node (lf 46732801187861) (lf 100064618528822) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 136351925076026) (lf 3959857203) (lf 3959857203)) (node (lf 65427317923927) (lf 13557497930) (lf 65427317923927) (lf 65427317923927)) (lf 14093884496544902529086)) (node (node (lf 10478164982626875817996) (lf 14228217940) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953559227) (lf 1144034160575987798) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 6272631652368769122316) (lf 1826911) (lf 1826911)) (lf 3244331)) (node (node (lf 15100813457) (lf 8264979100320919928860) (lf 15100813457) (lf 15100813457)) (node (lf 13624713411) (lf 134704671424600) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118569510) (lf 8191210135125922136086) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 119857237147676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 108861046964236) (lf 1630279) (lf 1630279)) (node (lf 16644907238) (lf 8781415875692177211418) (lf 16644907238) (lf 16644907238))) (node (node (lf 1433745) (lf 1144000076588236828) (lf 1433745) (lf 1433745)) (node (lf 103915460059277) (lf 864791189785149494) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972619) (lf 93469494558756) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 936849888971980842) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282224791) (lf 102260353220619) (lf 12282224791) (lf 12282224791)) (node (lf 11437512780695877238806) (lf 126456722931776) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691900407449987498056) (lf 111063962566726) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3326211)) (node (node (lf 8117414157133615890572) (lf 1008926172627337306) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691405471) (lf 9372063008604333998182) (lf 106115691405471) (lf 106115691405471)) (node (lf 9371954918371161129118) (lf 882806691430170636) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3359035))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 127005875298467) (lf 864785692227010604) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964805) (lf 111060607123476) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503584176538181550126) (lf 828755800662294560) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3288604689) (lf 1035922481355735084) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 8486511180285328752694) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 107763280150566) (lf 5839167571) (lf 5839167571)) (node (lf 13872496543863466164312) (lf 8191246185913173721150) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 118759605141652) (lf 1008911876090232843) (lf 118759605141652) (lf 118759605141652)) (node (lf 9076653869361651925142) (lf 1144034160575987784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439131) (lf 127557845188696) (lf 121510733439131) (lf 121510733439131)) (lf 3195157)) (node (node (lf 10671579287) (lf 15436144742) (lf 10671579287) (lf 10671579287)) (node (lf 9371810785588751483038) (lf 16443293766) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025179297) (lf 8781559983183671934988) (lf 123710025179297) (lf 123710025179297)) (lf 3227975))) (node (node (node (lf 106507) (lf 100064618266635) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 100061329932340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698504387) (lf 111060741341206) (lf 14698504387) (lf 14698504387)) (node (lf 15973810384) (lf 7969759141945038684196) (lf 15973810384) (lf 15973810384))) (node (node (lf 10403094675) (lf 425991) (lf 10403094675) (lf 10403094675)) (node (lf 4362477585) (lf 8043735281518988918842) (lf 4362477585) (lf 4362477585)) (node (lf 119311307530437) (lf 122057199960106) (lf 119311307530437) (lf 119311307530437)) (lf 1007725)) (node (node (lf 6862900449933387776138) (lf 1138760) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105016045559963) (lf 119860995244116) (lf 105016045559963) (lf 105016045559963)) (node (lf 794717) (lf 6493947545257412608012) (lf 794717) (lf 794717)) (lf 3522845)) (node (node (lf 106113677910173) (lf 981870486713958428) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557105825) (lf 1103509461987557396) (lf 106115557105825) (lf 106115557105825)) (node (lf 1859779) (lf 7010456384819777716246) (lf 1859779) (lf 1859779)) (lf 3375445))) (node (node (node (lf 6346382602072256233604) (lf 954848891969896476) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926403964965) (lf 14630469684) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124504285802430476) (lf 118757591285786) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 2007251) (lf 7305766428382346068006) (lf 2007251) (lf 2007251))) (node (node (lf 10537312403) (lf 1008906381149601846) (lf 10537312403) (lf 10537312403)) (node (lf 3959840787) (lf 981890277923422272) (lf 3959840787) (lf 3959840787)) (node (lf 52232641372183) (lf 15570763880) (lf 52232641372183) (lf 52232641372183)) (lf 140204310257855)) (node (node (lf 103914654638235) (lf 119855827861590) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953559197) (lf 1144037459110920278) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701911) (lf 6272640659568023879692) (lf 69825498701911) (lf 69825498701911)) (lf 3375405)) (node (node (lf 1335331) (lf 105563585773596) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 972886379418288198) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 7010483408616565243930) (lf 131407277777063) (lf 131407277777063)) (lf 3244383))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 155653) (lf 155653)) (node (lf 3422871587) (lf 10469572636) (lf 3422871587) (lf 3422871587)) (node (lf 1613893) (lf 81373255860236) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 7010501423015074758682) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 139275) (lf 981870486713761803) (lf 139275) (lf 139275)) (node (lf 59926403915789) (lf 17046683700) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214727) (lf 93469226123296) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 7674728331454972461094) (lf 1859795) (lf 1859795))) (node (node (lf 14295408773) (lf 12214951990) (lf 14295408773) (lf 14295408773)) (node (lf 12550824083) (lf 8043735284817523802176) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 114361960628286) (lf 53332287348821) (lf 53332287348821)) (lf 140203706269886)) (node (node (lf 103914386186381) (lf 123154631229526) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823350956091) (lf 123159932829786) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658223678075989245982) (lf 828755799320117260) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3309873))) (node (node (node (lf 1597575) (lf 3391859) (lf 1597575) (lf 1597575)) (node (lf 29140078338053) (lf 126454307012636) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630687883331) (lf 127552744914956) (lf 56630687883331) (lf 56630687883331)) (node (lf 15973761226) (lf 7453340374375221149722) (lf 15973761226) (lf 15973761226))) (node (node (lf 1302663) (lf 954857684640038923) (lf 1302663) (lf 1302663)) (node (lf 846773498580123812) (lf 116560447045686) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1712209) (lf 108862657576996) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 909834889216999492) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416458903) (lf 1035930177937129530) (lf 12416458903) (lf 12416458903)) (node (lf 105015777091735) (lf 1008922871206674504) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354476007636) (lf 130855172161606) (lf 136354476007636) (lf 136354476007636)) (lf 3178765)) (node (node (lf 6375612447) (lf 1144034160575987723) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117023) (lf 9933119508) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690018337) (lf 8191210129628363997196) (lf 53332690018337) (lf 53332690018337)) (lf 3522875))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 954857684774584364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 130851816718356) (lf 48933703852101) (lf 48933703852101)) (node (lf 17114718439) (lf 8191210140623480274976) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940557) (lf 105557411659787) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 9371981917422762115126) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 122056931524646) (lf 14295916691) (lf 14295916691)) (node (lf 136905775456441) (lf 8191327250706466537534) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85231410240267290920763402) (lf 1035933476740448320) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184567) (lf 15435874376) (lf 136902151184567) (lf 136902151184567)) (node (lf 120410684874907) (lf 7010429357724455305228) (lf 120410684874907) (lf 120410684874907)) (lf 3277079)) (node (node (lf 14966841503) (lf 16643981323) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028272) (lf 16443441240) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714764496) (lf 6272586620770541846548) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3457353))) (node (node (node (lf 1269899) (lf 774704900767711243) (lf 1269899) (lf 1269899)) (node (lf 11745468587) (lf 1035933474257109044) (lf 11745468587) (lf 11745468587)) (node (lf 7315480645) (lf 87971265249306) (lf 7315480645) (lf 7315480645)) (node (lf 974947) (lf 891813892295540772) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 139646432870411) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 12482953274) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510330671253) (lf 114361021104176) (lf 121510330671253) (lf 121510330671253)) (lf 2007229)) (node (node (lf 1286173) (lf 116554004594699) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 126458065109076) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305051) (lf 7674539165976971395084) (lf 15101305051) (lf 15101305051)) (lf 3293473)) (node (node (lf 10805813393) (lf 7822239228152575868956) (lf 10805813393) (lf 10805813393)) (node (lf 869299194036617376) (lf 1103489671851704356) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029942616103) (lf 828753600967917590) (lf 61029942616103) (lf 61029942616103)) (lf 3539285)))) (node (node (node (node (lf 548875) (lf 3539297) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 116558702215196) (lf 12013838499) (lf 12013838499)) (node (lf 5704818693) (lf 90169349013516) (lf 5704818693) (lf 5704818693)) (node (lf 9076870067985174806694) (lf 6494019610548032061466) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253963) (lf 10469212167) (lf 253963) (lf 253963)) (node (lf 11068532857727317475340) (lf 837769592020877366) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731143) (lf 108862389141536) (lf 7449731143) (lf 7449731143)) (node (lf 991349) (lf 8191327237512327004198) (lf 991349) (lf 991349))) (node (node (lf 47832447049751) (lf 1144014369366392843) (lf 47832447049751) (lf 47832447049751)) (node (lf 11363716796102272647188) (lf 1008911876090413120) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769431) (lf 108864805060676) (lf 66526963769431) (lf 66526963769431)) (lf 3219847)) (node (node (lf 121506840682637) (lf 126452897726550) (lf 121506840682637) (lf 121506840682637)) (node (lf 69823350956063) (lf 126458870415456) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202833862863) (lf 7969759128750899150860) (lf 140202833862863) (lf 140202833862863)) (lf 3473717))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 11074289796) (lf 11543150636) (lf 11074289796) (lf 11074289796)) (node (lf 98531217821735768159698950) (lf 90169885884436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857051963562) (lf 7674728324857902694426) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695903) (lf 981879286095626284) (lf 1695903) (lf 1695903)) (node (lf 846773498580074636) (lf 12214517814) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436416017) (lf 122056797306916) (lf 5436416017) (lf 5436416017)) (node (lf 17114800375) (lf 1044943977549987910) (lf 17114800375) (lf 17114800375))) (node (node (lf 14564139157) (lf 1144016568389681163) (lf 14564139157) (lf 14564139157)) (node (lf 105015642841255) (lf 123151745466440) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357961242) (lf 127556905664586) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162383)) (node (node (lf 4228112407) (lf 15033171979) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866543) (lf 16443015204) (lf 140200551866543) (lf 140200551866543)) (node (lf 12986944728738600517664) (lf 7453376395475658784780) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3408193))) (node (node (node (lf 188423) (lf 3539325) (lf 188423) (lf 188423)) (node (lf 7046832165) (lf 1144008871808516140) (lf 7046832165) (lf 7046832165)) (node (lf 99135754527527676485877828) (lf 91269531746326) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911055) (lf 7305658340891777351716) (lf 16040911055) (lf 16040911055))) (node (node (lf 936845490254913676) (lf 116553870114827) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819226795) (lf 105565599039546) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 12349423658) (lf 1744981) (lf 1744981)) (node (lf 1121531563521933496) (lf 8781541999571487998020) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 102815008792731) (lf 119852807815179) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 981901273039814740) (lf 1531963) (lf 1531963)) (node (lf 990912328639266970) (lf 7453160222693544607756) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244315)) (node (node (lf 53328528777233) (lf 17046790270) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691421881) (lf 15570264168) (lf 106115691421881) (lf 106115691421881)) (node (lf 1013430876934635680) (lf 8560036929110215540756) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3293515))) (node (node (node (lf 24740957921293) (lf 819740897712504843) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550758563) (lf 116554004594740) (lf 12550758563) (lf 12550758563)) (node (lf 6241787917) (lf 96767358402586) (lf 6241787917) (lf 6241787917)) (node (lf 1007667) (lf 7969885242734605287460) (lf 1007667) (lf 1007667))) (node (node (lf 1220629) (lf 100064618414134) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 119859250413626) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002017000365523092) (lf 12752191550) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 69826975227999)) (node (node (lf 18143888187405) (lf 1008922874092453972) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844155546) (lf 1008926169741606998) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101304989) (lf 6272613637970259607564) (lf 15101304989) (lf 15101304989)) (lf 3375401)) (node (node (lf 123705863938193) (lf 7084387479601361141788) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033730115) (lf 1103509463195516966) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 7453277321781414592534) (lf 61029808136231) (lf 61029808136231)) (lf 3178841)))) (node (node (node (node (lf 1106053) (lf 3424615) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 1035913683047989276) (lf 15235080355) (lf 15235080355)) (node (lf 116561454579844) (lf 12349177868) (lf 116561454579844) (lf 116561454579844)) (node (lf 7047274569) (lf 7453250302382673575962) (lf 7047274569) (lf 7047274569))) (node (node (lf 1187979) (lf 1116978478555529244) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 9150422830154240180278) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 122056528871456) (lf 14966989007) (lf 14966989007)) (node (lf 2007253) (lf 7453277332776530870314) (lf 2007253) (lf 2007253))) (node (node (lf 10256777044239291965446) (lf 102259413696523) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11437260579116744491030) (lf 119859653066816) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426865737) (lf 122058944790596) (lf 66526426865737) (lf 66526426865737)) (lf 3285391)) (node (node (lf 8117414157133615939732) (lf 139646433148939) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96114251522628260181950494) (lf 136354877866086) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144037465621479630) (lf 828759097855049740) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3408183))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 3691307043) (lf 102266124582956) (lf 3691307043) (lf 3691307043)) (node (lf 126457663250566) (lf 104463537258516) (lf 126457663250566) (lf 126457663250566)) (node (lf 69826438291503) (lf 6272631663363885400096) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214731789) (lf 11543085063) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 119858981978166) (lf 7449485359) (lf 7449485359)) (node (lf 15101206673) (lf 96768163708966) (lf 15101206673) (lf 15101206673)) (node (lf 17114783927) (lf 1044957171689521246) (lf 17114783927) (lf 17114783927))) (node (node (lf 972878685320429716) (lf 105562176667712) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 135802505322647) (lf 139646433149000) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610379350227) (lf 127557308317776) (lf 122610379350227) (lf 122610379350227)) (lf 3293455)) (node (node (lf 10805829783) (lf 1117015860944044043) (lf 10805829783) (lf 10805829783)) (node (lf 7084410014100092207262) (lf 2007224) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025212113) (lf 7674755338759085572108) (lf 123710025212113) (lf 123710025212113)) (lf 3522881))) (node (node (node (lf 1368199) (lf 3441023) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 136350985551916) (lf 1400875) (lf 1400875)) (node (lf 12175256455500754599946) (lf 104463671476246) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040927409) (lf 8781397866791225835556) (lf 16040927409) (lf 16040927409))) (node (node (lf 1812127763) (lf 119852807651339) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 1008908577555415098) (lf 16040583343) (lf 16040583343)) (node (lf 102762974708232082422267924) (lf 111062083518506) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1040507)) (node (node (lf 120409073885339) (lf 589831) (lf 120409073885339) (lf 120409073885339)) (node (lf 11585104751532957843482) (lf 1117009263874195540) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 761947) (lf 6051225687487578062860) (lf 761947) (lf 761947)) (lf 3391773)) (node (node (lf 10625756950164884652048) (lf 1144050653250650123) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691323553) (lf 999876090942701580) (lf 106115691323553) (lf 106115691323553)) (node (lf 1594330349826490402) (lf 8191327227616722354196) (lf 1594330349826490402) (lf 1594330349826490402)) (lf 3490125))) (node (node (node (lf 80999653353768227677749252) (lf 85770967253020) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 119852807929908) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249052440094292082700) (lf 108861986488346) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 111830139851395718072385586) (lf 891813892429758502) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46732801122309) (lf 100061329932299) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187603) (lf 139650460008506) (lf 3557187603) (lf 3557187603)) (node (lf 52232775720983) (lf 13960151120) (lf 52232775720983) (lf 52232775720983)) (lf 14093884496544902398014)) (node (node (lf 10478164980977407000588) (lf 1035944471588290644) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685107373) (lf 15033172054) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 828752500785184780) (lf 53332690034775) (lf 53332690034775)) (lf 3260715)) (node (node (lf 15101075617) (lf 102265050841116) (lf 15101075617) (lf 15101075617)) (node (lf 14161584323) (lf 891820486613844036) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643271) (lf 8560145016600784257046) (lf 128108608643271) (lf 128108608643271)) (lf 3440987)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 9150566931048665137180) (lf 1351717) (lf 1351717)) (node (lf 47833655337027) (lf 111060070252556) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040878283) (lf 7453277323980437848090) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695889) (lf 94561490010123) (lf 1695889) (lf 1695889)) (node (lf 103915728511141) (lf 105565330604086) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714443) (lf 96768029491236) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 999900283755282474) (lf 8121147479) (lf 8121147479))) (node (node (lf 819742003734659206) (lf 981886979388424203) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437512784544503480342) (lf 136352327729216) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136904298930389) (lf 114362497499206) (lf 136904298930389) (lf 136904298930389)) (lf 3449251)) (node (node (lf 1302559) (lf 14630469643) (lf 1302559) (lf 1302559)) (node (lf 140200686117051) (lf 134704670924888) (lf 140200686117051) (lf 140200686117051)) (node (lf 1144037465621381278) (lf 909828289194442764) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3391803))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 819750800901554310) (lf 105564659515436) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 114359142055956) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958119) (lf 7453277327278972731424) (lf 1958119) (lf 1958119))) (node (node (lf 5436088337) (lf 1116987273641295883) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 9371954895824997842998) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 108862791794726) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583272) (lf 8560181067388035842110) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1269787) (lf 12885426183) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 15033172040) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733373595) (lf 130856380121176) (lf 121510733373595) (lf 121510733373595)) (lf 3227925)) (node (node (lf 12819095707) (lf 15435874315) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588483047582) (lf 13556949066) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025113761) (lf 8191327223218675843084) (lf 123710025113761) (lf 123710025113761)) (lf 3260743))) (node (node (node (lf 221195) (lf 105562176487435) (lf 221195) (lf 221195)) (node (lf 10994466657705893576714) (lf 12214255668) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 981897982089117834) (lf 114359276273686) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15973810352) (lf 828759099465662500) (lf 15973810352) (lf 15973810352))) (node (node (lf 12013707411) (lf 425995) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 8265096210403906191418) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510330785989) (lf 12349472816) (lf 121510330785989) (lf 121510330785989)) (lf 1007709)) (node (node (lf 8043492070650799079562) (lf 126452897726536) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103916399648923) (lf 9150566961834990714964) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321693) (lf 828747003226963980) (lf 6510321693) (lf 6510321693)) (lf 3178785)) (node (node (lf 123705863954589) (lf 10469408796) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115288670369) (lf 972862190162477082) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859747) (lf 8191048005539336503318) (lf 1859747) (lf 1859747)) (lf 3391829))) (node (node (node (lf 702640716170477700) (lf 954848888546885643) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 59926403964941) (lf 1117012562409111604) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 122056126218266) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 7969849215037097885734) (lf 2007219) (lf 2007219))) (node (node (lf 14295408787) (lf 1008906378532012043) (lf 14295408787) (lf 14295408787)) (node (lf 12550856883) (lf 1008911876090298432) (lf 12550856883) (lf 12550856883)) (node (lf 65426780905495) (lf 15973417070) (lf 65426780905495) (lf 65426780905495)) (lf 140203773386943)) (node (node (lf 121506840682651) (lf 119852807929867) (lf 121506840682651) (lf 121506840682651)) (node (lf 12684992669) (lf 15435874390) (lf 12684992669) (lf 12684992669)) (node (lf 52232909938767) (lf 828753600296828940) (lf 52232909938767) (lf 52232909938767)) (lf 3391789)) (node (node (lf 2617548835) (lf 8486367050803601473564) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 972888578441543754) (lf 15235342531) (lf 15235342531)) (node (lf 135805324288199) (lf 7453205266386399789082) (lf 135805324288199) (lf 135805324288199)) (lf 3277151))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 286725) (lf 286725)) (node (lf 6644097059) (lf 1035913683047874588) (lf 6644097059) (lf 6644097059)) (node (lf 46734143692867) (lf 82472767504396) (lf 46734143692867) (lf 46734143692867)) (node (lf 8781695141208057757862) (lf 6272640667264605274138) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 253969) (lf 1008892087498440732) (lf 253969) (lf 253969)) (node (lf 11068262641749675245580) (lf 1144040757645852724) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989323) (lf 96767761055776) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 7969885243834116915238) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670533) (lf 1035927978913873974) (lf 117108525670533) (lf 117108525670533)) (node (lf 837769598262853778) (lf 116561118134336) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106603593) (lf 118760007204926) (lf 48934106603593) (lf 48934106603593)) (lf 1148553160883421374)) (node (node (lf 121506572230797) (lf 704519) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356211759) (lf 126458467762266) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195727) (lf 7010528436916257636364) (lf 123710025195727) (lf 123710025195727)) (lf 3375413))) (node (node (node (lf 1204363) (lf 3424627) (lf 1204363) (lf 1204363)) (node (lf 94569074278532) (lf 136349911810076) (lf 94569074278532) (lf 94569074278532)) (node (lf 98530627489893313900199942) (lf 82473304375316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15973761194) (lf 7969849208440028119066) (lf 15973761194) (lf 15973761194))) (node (node (lf 1433735) (lf 94567060389932) (lf 1433735) (lf 1433735)) (node (lf 792728653582860428) (lf 8486457137089800208438) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510223439) (lf 111061680865316) (lf 6510223439) (lf 6510223439)) (node (lf 7986798679) (lf 936856486981271620) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942551) (lf 1035930178205564986) (lf 14563942551) (lf 14563942551)) (node (lf 135802505339063) (lf 14227767368) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 114362765934666) (lf 1794139) (lf 1794139)) (lf 3195149)) (node (node (lf 2080595991) (lf 1144034161448697946) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309487) (lf 16442900502) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332689952801) (lf 8560145011103226118156) (lf 53332689952801) (lf 53332689952801)) (lf 3211583))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (node (lf 3288653861) (lf 116559775957036) (lf 3288653861) (lf 3288653861)) (node (lf 57729796874309) (lf 84672461881366) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718415) (lf 8560145022098342395936) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879587985) (lf 9060286516) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 864793387868880954) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 127554489745446) (lf 14698569923) (lf 14698569923)) (node (lf 136905775325369) (lf 8560262132181328658494) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85232590831888008332066826) (lf 1144019866924613643) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 16643981384) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867210) (lf 5682272791614206427148) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293463)) (node (node (lf 1318945) (lf 16644137080) (lf 1318945) (lf 1318945)) (node (lf 175926223028256) (lf 16443490398) (lf 175926223028256) (lf 175926223028256)) (node (lf 1013431976714764448) (lf 7010456383720266088468) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490121))) (node (node (node (lf 1400971) (lf 774704907143184412) (lf 1400971) (lf 1400971)) (node (lf 11611234467) (lf 116553870278708) (lf 11611234467) (lf 11611234467)) (node (lf 5033730061) (lf 90170288537626) (lf 5033730061) (lf 5033730061)) (node (lf 974931) (lf 972878685588357156) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 837769590141796363) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 1035930175722405946) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406084) (lf 118759067680816) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1810621)) (node (node (lf 18143888236565) (lf 981901276059746388) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816351084699) (lf 136353669906516) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853205) (lf 7969687071156861091852) (lf 14832853205) (lf 14832853205)) (lf 3227943)) (node (node (lf 12953329821) (lf 8264961085922410414108) (lf 12953329821) (lf 12953329821)) (node (lf 869298094524989600) (lf 1103500666968145956) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 57731273252903) (lf 7010510428015306260502) (lf 57731273252903) (lf 57731273252903)) (lf 3359063)))) (node (node (node (node (lf 286739) (lf 3309923) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 981870486714236956) (lf 15235063971) (lf 15235063971)) (node (lf 14228693186) (lf 91268860657676) (lf 14228693186) (lf 14228693186)) (node (lf 1908841) (lf 828755800259641370) (lf 1908841) (lf 1908841))) (node (node (lf 385035) (lf 10469212171) (lf 385035) (lf 385035)) (node (lf 11068532859376786243596) (lf 8264979114614571089974) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449862223) (lf 111061412429856) (lf 7449862223) (lf 7449862223)) (node (lf 958549) (lf 8560262118987189125158) (lf 958549) (lf 958549))) (node (node (lf 10256632915856606773254) (lf 864793387331960843) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387172460461588500) (lf 12885606464) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526426882121) (lf 111063828348996) (lf 66526426882121) (lf 66526426882121)) (lf 3227907)) (node (node (lf 121506572181645) (lf 136348502523990) (lf 121506572181645) (lf 121506572181645)) (node (lf 69823216705591) (lf 136354475212896) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862815) (lf 8191120057635816423436) (lf 140202833862815) (lf 140202833862815)) (lf 3506485))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 94569074278532) (lf 7822239236948668891180) (lf 94569074278532) (lf 94569074278532)) (node (lf 113263053914246) (lf 91269397528596) (lf 113263053914246) (lf 113263053914246)) (node (lf 892973) (lf 8191246166121964421146) (lf 892973) (lf 892973))) (node (node (lf 1695919) (lf 1008900883591462956) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 1035927976699150390) (lf 3288719403) (lf 3288719403)) (node (lf 6510223377) (lf 127554355527716) (lf 6510223377) (lf 6510223377)) (node (lf 16712130791) (lf 936859785516154954) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139169) (lf 1144016569262653498) (lf 14564139169) (lf 14564139169)) (node (lf 105015642841239) (lf 704584) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357895706) (lf 130855440597066) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3211535)) (node (node (lf 6375596055) (lf 15033524320) (lf 6375596055) (lf 6375596055)) (node (lf 140200551866527) (lf 16443031590) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738600452128) (lf 8191246158425383026700) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3440961))) (node (node (node (lf 319495) (lf 3359103) (lf 319495) (lf 319495)) (node (lf 1333122667527847972) (lf 119858310889516) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 12101532535098123534404) (lf 93468555034646) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 17114718415) (lf 7674593222366639472676) (lf 17114718415) (lf 17114718415))) (node (node (lf 1204243) (lf 116557561364532) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 8486367067296275890234) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 104465013653546) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521802424) (lf 7969930296323065118788) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120407194837147) (lf 123154362794056) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576050203) (lf 1008922871206690900) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810525) (lf 8191029985643268849676) (lf 1810525) (lf 1810525)) (lf 3277083)) (node (node (lf 53330676293661) (lf 1117019160754192486) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421873) (lf 16443621486) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859683) (lf 7453277320681902964756) (lf 1859683) (lf 1859683)) (lf 3342667))) (node (node (node (lf 3020038157) (lf 819740903416971292) (lf 3020038157) (lf 3020038157)) (node (lf 6862972516324592599178) (lf 14227767348) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7315529741) (lf 12349292570) (lf 7315529741) (lf 7315529741)) (node (lf 811091) (lf 8191327236412815376420) (lf 811091) (lf 811091))) (node (node (lf 29139004465171) (lf 954863185621057590) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 123157785346106) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 13154844740) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 69826438225983)) (node (node (lf 51129505521685) (lf 14228185172) (lf 51129505521685) (lf 51129505521685)) (node (lf 846779546229620890) (lf 14630469718) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832803997) (lf 7010483400919983849484) (lf 14832803997) (lf 14832803997)) (lf 3457321)) (node (node (lf 123708011454621) (lf 837755297430192156) (lf 123708011454621) (lf 123708011454621)) (node (lf 5033746499) (lf 1103512761998884906) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798886) (lf 7305766419586253045782) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227993)))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 1144000075715493916) (lf 12013887651) (lf 12013887651)) (node (lf 116561454579844) (lf 104463000387596) (lf 116561454579844) (lf 116561454579844)) (node (lf 8121032777) (lf 7674611231267590848538) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187975) (lf 1116978477548142603) (lf 1187975) (lf 1187975)) (node (lf 103915460059301) (lf 864791188845625398) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040730831) (lf 127554087092256) (lf 16040730831) (lf 16040730831)) (node (lf 2023543) (lf 7969786166841337839658) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279781031942) (lf 102263910105146) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578662) (lf 123158187999296) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 127556503011396) (lf 66526963769417) (lf 66526963769417)) (lf 3293443)) (node (node (lf 8117414157133615939724) (lf 139647305891926) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691405495) (lf 139653412798566) (lf 106115691405495) (lf 106115691405495)) (node (lf 1008928926708908190) (lf 7010555458514021908492) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424567))) (node (node (node (lf 4630618117) (lf 3473785) (lf 4630618117) (lf 4630618117)) (node (lf 6912663591) (lf 864785691287486508) (lf 6912663591) (lf 6912663591)) (node (lf 1035941177349128326) (lf 107762072190996) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1648378493358686254) (lf 7305658338692754096160) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 3288473613) (lf 11543085067) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 9150566945342316298294) (lf 3154468903) (lf 3154468903)) (node (lf 123159329751184) (lf 12349390886) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577781943) (lf 1071978769453793374) (lf 16577781943) (lf 16577781943))) (node (node (lf 118759605059732) (lf 105558888153099) (lf 118759605059732) (lf 118759605059732)) (node (lf 7010591510958326464662) (lf 1008926169741606984) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350219) (lf 130855843250256) (lf 122610379350219) (lf 122610379350219)) (lf 3326223)) (node (node (lf 12819112095) (lf 1144037459110920203) (lf 12819112095) (lf 12819112095)) (node (lf 9371810785588751548590) (lf 16443228222) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 123710025212065) (lf 8191264172823892541452) (lf 123710025212065) (lf 123710025212065)) (lf 3547567))) (node (node (node (lf 1630343) (lf 3506559) (lf 1630343) (lf 1630343)) (node (lf 32438747504683) (lf 139649520484396) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893198019) (lf 107762206408726) (lf 13893198019) (lf 13893198019)) (node (lf 16040730801) (lf 828755800930730020) (lf 16040730801) (lf 16040730801))) (node (node (lf 5570256915) (lf 119856096297012) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 12482838586) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 114360618450986) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1007707)) (node (node (lf 120409073901723) (lf 1105992) (lf 120409073901723) (lf 120409073901723)) (node (lf 11585104749883086422042) (lf 1144030862041071700) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869853) (lf 6125012663782550487052) (lf 6241869853) (lf 6241869853)) (lf 3440925)) (node (node (lf 10625756967207516225552) (lf 94568469331996) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115557171377) (lf 1103509461450686476) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892579) (lf 6051225692985136201750) (lf 1892579) (lf 1892579)) (lf 3244369))) (node (node (node (lf 95118293082253) (lf 85766739034123) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416811) (lf 704564) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124504285802479628) (lf 111061009776666) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 2023669) (lf 999900283486847014) (lf 2023669) (lf 2023669))) (node (node (lf 10182836931262867980292) (lf 981884780365135883) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959873587) (lf 9371981919621785370682) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 14497022040) (lf 48934106488855) (lf 48934106488855)) (lf 140204310388959)) (node (node (lf 10478164982626875768844) (lf 1117009263874179083) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12685107357) (lf 1035951066443415638) (lf 12685107357) (lf 12685107357)) (node (lf 53332690034767) (lf 7010501415318493364236) (lf 53332690034767) (lf 53332690034767)) (lf 3309867)) (node (node (lf 123708011454609) (lf 9371783744745506291740) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235326147) (lf 1103500669115629636) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643239) (lf 7674728322658879438870) (lf 128108608643239) (lf 128108608643239)) (lf 3490139)))) (node (node (node (node (lf 1138823) (lf 3342703) (lf 1138823) (lf 1138823)) (node (lf 3557072931) (lf 123155772080156) (lf 3557072931) (lf 3557072931)) (node (lf 47834058006599) (lf 114358605185036) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040878251) (lf 909828290133966874) (lf 16040878251) (lf 16040878251))) (node (node (lf 1302667) (lf 819749693805658123) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 8486367065097252634678) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 12349374500) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 7674728333653995716650) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805764245) (lf 981886982677020730) (lf 10805764245) (lf 10805764245)) (node (lf 105015777091763) (lf 139650862661696) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101272277) (lf 118760544075846) (lf 15101272277) (lf 15101272277)) (lf 3514795)) (node (node (lf 2214846491) (lf 14630871130) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372703) (lf 16442818572) (lf 106115691372703) (lf 106115691372703)) (node (lf 1144036915530023070) (lf 936849886958714892) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3440955))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 954857684640268332) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852103) (lf 118757188632596) (lf 48933703852103) (lf 48933703852103)) (node (lf 2089199) (lf 7453340377673756033056) (lf 2089199) (lf 2089199))) (node (node (lf 5436219409) (lf 1144008871808172043) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 126456051843126) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 111061815083046) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264583256) (lf 7969903271426765963326) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50031738724379) (lf 12885426187) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651826838) (lf 1035951066443415624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 127558247841886) (lf 122610245066955) (lf 122610245066955)) (lf 3162391)) (node (node (lf 14966579355) (lf 15436177510) (lf 14966579355) (lf 14966579355)) (node (lf 9371806279240076607646) (lf 16443326538) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123709890961617) (lf 8781650055176219508748) (lf 123709890961617) (lf 123709890961617)) (lf 3342663))) (node (node (node (lf 352267) (lf 116557292929035) (lf 352267) (lf 352267)) (node (lf 10994520702001000833034) (lf 1035927976698888244) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5436432453) (lf 118757322850326) (lf 5436432453) (lf 5436432453)) (node (lf 15973613744) (lf 7010555471708161441828) (lf 15973613744) (lf 15973613744))) (node (node (lf 14161191059) (lf 1138740) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 116560715481146) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330785941) (lf 107763951239216) (lf 121510330785941) (lf 121510330785941)) (lf 893021)) (node (node (lf 8043618172539944263818) (lf 139647037456456) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103916399583387) (lf 9371927890719907987540) (lf 103916399583387) (lf 103916399583387)) (node (lf 761941) (lf 7010456379322219577356) (lf 761941) (lf 761941)) (lf 3211553)) (node (node (lf 12953329823) (lf 1035913683047710748) (lf 12953329823) (lf 12953329823)) (node (lf 869299194305118384) (lf 1103509462792863776) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 6125039690877872898070) (lf 1892455) (lf 1892455)) (lf 3424597))) (node (node (node (lf 774698310208405636) (lf 954848892238331932) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055082509) (lf 15033172020) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 127553684439066) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 8191210143922015158310) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670547) (lf 1008906381418037302) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388643) (lf 12885491776) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 107764890763326) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140204243271902)) (node (node (lf 86322065875085) (lf 119856096297046) (lf 86322065875085) (lf 86322065875085)) (node (lf 864795044787617948) (lf 16643981398) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 69825364451415) (lf 7453232280287582666764) (lf 69825364451415) (lf 69825364451415)) (lf 3440941)) (node (node (lf 2885984291) (lf 9371810766343270563868) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 999917872787210328) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 6125057707475405668378) (lf 128108608413863) (lf 128108608413863)) (lf 3318163))))) (node (node (node (node (node (lf 155659) (lf 3490145) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 1144000075715379228) (lf 11208532131) (lf 11208532131)) (node (lf 5704818755) (lf 84671790792716) (lf 5704818755) (lf 5704818755)) (node (lf 9076843046387410583718) (lf 7010510430214329516058) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 385041) (lf 1008892084880637963) (lf 385041) (lf 385041)) (node (lf 11068532859376786292772) (lf 837769591081353270) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731147) (lf 12349341728) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 8191246172719034187814) (lf 1728691) (lf 1728691))) (node (node (lf 954848892909928580) (lf 1035927979182309430) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387172460461703204) (lf 9371900858127027437632) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526426882133) (lf 122058542137406) (lf 66526426882133) (lf 66526426882133)) (lf 3187075)) (node (node (lf 88521223348365) (lf 704523) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956087) (lf 136354072559706) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862875) (lf 7305676342096147333132) (lf 140202833862875) (lf 140202833862875)) (lf 3391797))) (node (node (node (lf 1335435) (lf 3506547) (lf 1335435) (lf 1335435)) (node (lf 11544076450) (lf 139648446742556) (lf 11544076450) (lf 11544076450)) (node (lf 98531217785703672605851654) (lf 84672327663636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15973564586) (lf 8191210137324945391642) (lf 15973564586) (lf 15973564586))) (node (node (lf 1695879) (lf 94563771711499) (lf 1695879) (lf 1695879)) (node (lf 846773498580123788) (lf 9371900852629469298742) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750412361) (lf 114360215797796) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798647) (lf 999906881764573252) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139159) (lf 1116994971229945914) (lf 14564139159) (lf 14564139159)) (node (lf 101717107859607) (lf 1117009263874179144) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 118760812511306) (lf 52232909840411) (lf 52232909840411)) (lf 3244301)) (node (node (lf 4228112411) (lf 15033171975) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 16442933274) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332287299617) (lf 7674728317161321299980) (lf 53332287299617) (lf 53332287299617)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (node (lf 7046750245) (lf 981879282807259180) (lf 7046750245) (lf 7046750245)) (node (lf 57730333745221) (lf 87970996813846) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114718383) (lf 6272640672762163413028) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027071633) (lf 4832264203) (lf 14027071633) (lf 14027071633)) (node (lf 16040468655) (lf 7822284280641524072506) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 130853024677926) (lf 14698569875) (lf 14698569875)) (node (lf 136904835801273) (lf 8560289153779092930622) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85232590957989897477251082) (lf 116557292929096) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711688377) (lf 17046683720) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867162) (lf 6272568601973985820684) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326231)) (node (node (lf 53330676293663) (lf 17046683655) (lf 53330676293663) (lf 53330676293663)) (node (lf 1441187619047604256) (lf 15570215016) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1013431976714698912) (lf 6272613642368306118676) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195211))) (node (node (node (lf 1663115) (lf 85765396856843) (lf 1663115) (lf 1663115)) (node (lf 12550774955) (lf 5771952180) (lf 12550774955) (lf 12550774955)) (node (lf 7315529797) (lf 91269800181786) (lf 7315529797) (lf 7315529797)) (node (lf 974899) (lf 1071957877390688292) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 837769595577647158) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 1144016568389910586) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406036) (lf 122057602613296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16376365244)) (node (node (lf 18143888236557) (lf 981901273039798283) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844221098) (lf 139652204838996) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832853149) (lf 8191048000041778364428) (lf 14832853149) (lf 14832853149)) (lf 3260711)) (node (node (lf 15100813469) (lf 100066027552796) (lf 15100813469) (lf 15100813469)) (node (lf 1597507) (lf 1103509463061299236) (lf 1597507) (lf 1597507)) (node (lf 61029808365639) (lf 8191102048734865047574) (lf 61029808365639) (lf 61029808365639)) (lf 3424599)))) (node (node (node (node (lf 548883) (lf 3342691) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 1008892084881113116) (lf 11476983971) (lf 11476983971)) (node (lf 116561454579844) (lf 93467883945996) (lf 116561454579844) (lf 116561454579844)) (node (lf 66527500755017) (lf 7010528444612839030810) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647179) (lf 10470121500) (lf 647179) (lf 647179)) (node (lf 97318390292645) (lf 102266795671606) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 114359947362336) (lf 14027448523) (lf 14027448523)) (node (lf 958517) (lf 8560289140584953397286) (lf 958517) (lf 958517))) (node (node (lf 10256777031044682629126) (lf 864793392365174842) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499191) (lf 1035933474257289280) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 114362363281476) (lf 53332287332425) (lf 53332287332425)) (lf 3252619)) (node (node (lf 6936696433977169445004) (lf 136347495612427) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 69823216672799) (lf 139653010145376) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202699612367) (lf 8560054939110678544396) (lf 140202699612367) (lf 140202699612367)) (lf 3522869))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 11544076420) (lf 819749695953223724) (lf 11544076420) (lf 11544076420)) (node (lf 1035941177349128326) (lf 96766955749396) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 8191327230915257237530) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581133446) (lf 1008900880973791243) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 1144014369366655030) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502259728) (lf 130852890460196) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130743) (lf 999913478834339920) (lf 16712130743) (lf 16712130743))) (node (node (lf 101165808402580) (lf 105562176553024) (lf 101165808402580) (lf 101165808402580)) (node (lf 100617327796375) (lf 126450683002952) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584816600607743361050) (lf 118761215164496) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244303)) (node (node (lf 6375858207) (lf 1035951068658057312) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833775) (lf 16443064362) (lf 140200551833775) (lf 140200551833775)) (node (lf 12986944728738332016672) (lf 8560181039900245147660) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3473729))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 162734700544036) (lf 123156845821996) (lf 162734700544036) (lf 162734700544036)) (node (lf 12101532535098593321030) (lf 96767089967126) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 140203773452463) (lf 8191102056431446442020) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1543675923) (lf 9060401204) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 954865381221662778) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632900) (lf 107763548586026) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9187586568371679461560) (lf 8560262136579375169606) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 102814874558611) (lf 123151745351691) (lf 102814874558611) (lf 102814874558611)) (node (lf 11585104751532957909034) (lf 14227783764) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321755) (lf 8781325796003048243212) (lf 6510321755) (lf 6510321755)) (lf 3293467)) (node (node (lf 53330676293649) (lf 1144040758250029158) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691389105) (lf 720652914447876108) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024067) (lf 999900282278887444) (lf 6913024067) (lf 6913024067)) (lf 3391821))) (node (node (node (lf 3020005381) (lf 837755296490422283) (lf 3020005381) (lf 3020005381)) (node (lf 1417261) (lf 1117009263874179124) (lf 1417261) (lf 1417261)) (node (lf 7315431437) (lf 104463939911706) (lf 7315431437) (lf 7315431437)) (node (lf 811059) (lf 8560289139485441769508) (lf 811059) (lf 811059))) (node (node (lf 46732801122323) (lf 954863182198259723) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 126456320278586) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 13289062470) (lf 52232775721031) (lf 52232775721031)) (lf 14093884496544902529118)) (node (node (lf 10478164982626875818004) (lf 14227767307) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 855786745484361882) (lf 1035947767908483158) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1008927827197329564) (lf 6125057699778824273932) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3195179)) (node (node (lf 12953329809) (lf 8043618171436002656284) (lf 12953329809) (lf 12953329809)) (node (lf 13356277955) (lf 134704134553680) (lf 13356277955) (lf 13356277955)) (node (lf 108203214755541699262988326) (lf 7969849206241004863510) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 8265123215508996046876) (lf 15235113123) (lf 15235113123)) (node (lf 14228693124) (lf 107761535320076) (lf 14228693124) (lf 14228693124)) (node (lf 16712016103) (lf 8191120065332397817882) (lf 16712016103) (lf 16712016103))) (node (node (lf 1302673) (lf 1144000075715018763) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 7822284278442500816950) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 91270471270436) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 909828291207708714) (lf 8523817079) (lf 8523817079))) (node (node (lf 12282159251) (lf 954865381221548043) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578646) (lf 8486511185782886891584) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691900407449987498068) (lf 130855037943876) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 1008926169741606923) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691405487) (lf 139654620758136) (lf 106115691405487) (lf 106115691405487)) (node (lf 1144037465621479582) (lf 7969786150348663422988) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3522871))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 7822284272944942678060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 108861583835156) (lf 44535120453701) (lf 44535120453701)) (node (lf 1648386740299874350) (lf 8560036935707285307424) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 5435957261) (lf 11543863340) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 123157516910646) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 104464745218086) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 7969885257028256448574) (lf 2039929) (lf 2039929))) (node (node (lf 118759605141654) (lf 981890277923356683) (lf 118759605141654) (lf 118759605141654)) (node (lf 9076653869361651925158) (lf 14630469704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350171) (lf 122060286967896) (lf 122610379350171) (lf 122610379350171)) (lf 3178773)) (node (node (lf 14966595743) (lf 1144037459983581280) (lf 14966595743) (lf 14966595743)) (node (lf 9371810785588751548574) (lf 16443277380) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 123710025179345) (lf 8560199054298754662412) (lf 123710025179345) (lf 123710025179345)) (lf 3211591))) (node (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 32438613270563) (lf 864791188308672564) (lf 32438613270563) (lf 32438613270563)) (node (lf 14698537163) (lf 108861718052886) (lf 14698537163) (lf 14698537163)) (node (lf 15638077617) (lf 7010528450110397169700) (lf 15638077617) (lf 15638077617))) (node (node (lf 10134659219) (lf 123154631229492) (lf 10134659219) (lf 10134659219)) (node (lf 4362477613) (lf 1144016568389795898) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726248130400518164) (lf 118758665027626) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1007675)) (node (node (lf 120409073868947) (lf 589835) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559979) (lf 8265123246295321624660) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321749) (lf 6272586616372495335436) (lf 6510321749) (lf 6510321749)) (lf 3490077)) (node (node (lf 10805829789) (lf 819740897712701468) (lf 10805829789) (lf 10805829789)) (node (lf 106115557171361) (lf 972858891627593748) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007363) (lf 6272586621870053474326) (lf 15504007363) (lf 15504007363)) (lf 3342673))) (node (node (node (lf 95118293049477) (lf 85771235688476) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 126450683002932) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124504285399777292) (lf 114359544709146) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2007267) (lf 1044936279760633894) (lf 2007267) (lf 2007267))) (node (node (lf 10182981046450943836164) (lf 981884783653765174) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959840803) (lf 105558888218688) (lf 3959840803) (lf 3959840803)) (node (lf 47834326425623) (lf 14899675230) (lf 47834326425623) (lf 47834326425623)) (lf 140204310388927)) (node (node (lf 88521223397517) (lf 1144030862041055243) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559213) (lf 1117015860944044118) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701915) (lf 7969732107153134878732) (lf 69825498701915) (lf 69825498701915)) (lf 3326251)) (node (node (lf 8265006124671624773776) (lf 864776895194464284) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13624729795) (lf 972885279906660420) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 6272613645666841002010) (lf 131407277777095) (lf 131407277777095)) (lf 3539291)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 3557138469) (lf 8486511165991677591580) (lf 3557138469) (lf 3557138469)) (node (lf 56630151028807) (lf 118756651761676) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040681643) (lf 999900282681540634) (lf 16040681643) (lf 16040681643))) (node (node (lf 1433739) (lf 837764092583575563) (lf 1433739) (lf 1433739)) (node (lf 103915728511117) (lf 12214403126) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 104464611000356) (lf 16040714439) (lf 16040714439)) (node (lf 8523800679) (lf 909828291610361904) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416376981) (lf 12482723851) (lf 12416376981) (lf 12416376981)) (node (lf 101717107957927) (lf 9371981922920320254016) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885013) (lf 122059079008326) (lf 16711885013) (lf 16711885013)) (lf 3547567)) (node (node (lf 2214846487) (lf 1117012563415990362) (lf 2214846487) (lf 2214846487)) (node (lf 140200686117047) (lf 9933070356) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843297) (lf 7305766414088694906892) (lf 1843297) (lf 1843297)) (lf 3473723))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 94563771940908) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874311) (lf 122055723565076) (lf 57729796874311) (lf 57729796874311)) (node (lf 1958095) (lf 7674701306558673305632) (lf 1958095) (lf 1958095))) (node (node (lf 10805715085) (lf 100059182432267) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 136351656640566) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 114360350015526) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988130267224) (lf 7969930293024530235454) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 50031738740763) (lf 12886040640) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653868811560468630) (lf 1117015860944044104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 130857453863016) (lf 122610245066907) (lf 122610245066907)) (lf 3211543)) (node (node (lf 12819095703) (lf 16643981319) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 13556998218) (lf 1581121) (lf 1581121)) (node (lf 123709890896033) (lf 8781695091172493295628) (lf 123709890896033) (lf 123709890896033)) (lf 3408201))) (node (node (node (lf 614411) (lf 9060401163) (lf 614411) (lf 614411)) (node (lf 10994520702000933650442) (lf 12482723892) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7315529803) (lf 122055857782806) (lf 7315529803) (lf 7315529803)) (node (lf 15570960560) (lf 7305703376888051138596) (lf 15570960560) (lf 15570960560))) (node (node (lf 10403111059) (lf 126452897726516) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 9371900854828492554298) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237829) (lf 108863462883376) (lf 121510599237829) (lf 121510599237829)) (lf 1711434936395595868)) (node (node (lf 8043618171440365453450) (lf 139646433034251) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911276715) (lf 123159530176596) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820701) (lf 7305604284502109274124) (lf 6241820701) (lf 6241820701)) (lf 3244321)) (node (node (lf 15100813471) (lf 6863008536317934354460) (lf 15100813471) (lf 15100813471)) (node (lf 869299194305118368) (lf 747687706351681572) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57731273482279) (lf 6272631657866327261206) (lf 57731273482279) (lf 57731273482279)) (lf 3473749))) (node (node (node (lf 774704907479523466) (lf 85770967367708) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 59926672416805) (lf 15435874356) (lf 59926672416805) (lf 59926672416805)) (node (lf 6376005711) (lf 90170691190816) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 8560145025396877279270) (lf 2023635) (lf 2023635))) (node (node (lf 10537312389) (lf 12214919222) (lf 10537312389) (lf 10537312389)) (node (lf 12282388627) (lf 1144019866924679232) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 108864402407486) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204243271870)) (node (node (lf 103914386186389) (lf 123154362794070) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564735) (lf 17046683734) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 8191102043237306908684) (lf 69825364451407) (lf 69825364451407)) (lf 3457325)) (node (node (lf 6644080675) (lf 981870486714122268) (lf 6644080675) (lf 6644080675)) (node (lf 15235375299) (lf 1103509466550960216) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 6272631660065350516762) (lf 131407143297191) (lf 131407143297191)) (lf 3342687))))))
set_option maxRecDepth 524288 in
private def p33968 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e943a78391072609740488ffd1bd5024629286e9034e016c15d804d05b20f04048425d834e016c0a4825d01a637aa21ac0550869024662c8091191a15fc23d8d29036e16722bdc57b012115fe15d857f0afa406281ec74d04bd097615d81a700b60b5c6698c59069a034c12e4fed8c7a1c0a12ec14904ba1d367f6874c9fc70c4462c47cd8f4e1f32117c22f046d1da60088fe30ed140ee067810ca073018c0de9028a06f03640185035836602ba819c02f082940c6103822a81d3045c074502f812e026c2ce502d89261972398c73101214036026900ca057032424880aea05303244f5c493015d277e4ef838713d5409e0f283e4a04b3e843db502380a617f4219502187da114a3e3c7b7107a1f1a80fc065058202ba80ec2e7015d406e02384108f0702443c1810ea033069c02d80d306223ef280bc25f001a050a399c0910e661ff440d8638a02b030c15550138b8212d239ac73501211cae39580909047210c4118672a0230b941f04391869a0e42807c5a5095d403606981a500ba0d3418881431ffa402e7d4874a9f3b00440488f9d0e1140263fe87748f7b1e9c3de500784120892802c72d01213e7e1a680911f3e050a801c2c70cb140067f283c89fff03041754ffd81a6043212cc34d04b13fee2a784bd0ae614aa7fcc573171d3fde0dd82c507713fd602e82589fb31a2c7ec4ff385ae0f227f8c38307853fbe428879b90861e6a7f6c8190ee53fae0dd82cf077110b602a849107de10b27f4c7750ffa1ca27f3c0c1053a0baa7f2c8310f593f8e3fe87149fc31aec7efc6df105e210c4204fdd8f161db640f876c8e3b1c743f04fdb9e4616aa7ecc6970d753f5e42887f190861fc27eac69d0d760c5412483c29fa73ea43b84f678c5e196a3cccf670f3120c641988309fa31ccc04847db90861f6a7e7c68f05e20c227e6c3c31ed73dac3cc46f38d4215e43794fcb85e20c1a7e4c1bb07793f1e17a838d06a12136427884d1efd3f1634582f106a21e64427882d0d753f0e24a80ae8ecf01343988767012218c411b4fc184b602447ce876e8ecb20ac3b24fbf82ca07427dec04b01221e0c08a4fbb909e1e627dcc68f060e3df435d4fb780c201f2392c83d0e493bc633986df1de22082390c7210de53ed641e876e9f6707b41f2472f8e5e02423dcc82b0f713ec61f684f908553ebe0338fad891e02ba7d5c78301211c4e38980909f5320ac3a047838e8220ac39747138e261cc238bc7170f051cf641d873c8e0f012c3834fa7859e014c190823a8e8720643a647138e261d0c0864fa580c201ea7d1c1a502193e8641e87489f3f1d247cec83d0e591c3e3ad81d282bb018c0ae470b812e0baa383c0d301221cac396872f0e0e1c2c387875b0e921d040e981450ae6043a7cdc74310321d9a7ccc75d0e7320f439c4f978e2e1da2117c76901221c5c3994227844e0064117416180c6037c0b04f95812e02641de4f9380aa0fbc2184f918de21c864268721107f20fc36f4f8f80c60582772c6971dc90ede24e85c2876b0edc05483b49f1b02ac1dc47978c861bfa38fc71f0f2d3d4e7a987989f17084410986889f131aac7c3c51f1f0b1a441a386cc8e3b1c7441b4f4f8ab23d3a7c1c6930dcd3e0609e816e9eff1a5c7ab4f3f9e7e1e627bec82f0f0f210c3c3471b90621c6c3d683c29ef70b541e14f79818e07da7bbc6a5084213f27bac4a30cb93dce3578691068a1b327b8c0ad0b353d7636f85ad1eba21027b7c6af0d220d0c3664f3d8d223cf27b6cf0b00613dae39087a89ed31a8c3794f678e421ea41e24f65878a0c5c7b1c7a90f23213c3c84f618b523d7e3ed8f5d9086200a7adc1cd07893d6608081929eaf1b4c37947898f120f1438d87ac9eab21347a9c84f0f093d461848f0d8dbe3c343c446bd8d161af27a7c4a90b513d3617782350629209641286729e971d543eec8330fb91fbe3f7884f0ea13d2635586fe9e8f1fd440487a09e8b1f647a1c84f0fdd3d063f78f3f909e20b279ec6170d913cee06282ea9e731c6c3ca83169e6f14ac33987f31066209279ac4fd0fb21f9642787e49e671d54798c8330f113cbe1f08f2d85d20b840574f2b86f21b9a794c2cb04d93c9e35c8f258b523c8e418883310093c86351838706293c7e34685050972133a78ec017005a103a105c20b04120db278dc39b06d13bfe1fb8efe9e333c64697843f1a393c667888d330882346a78bc37306d93c5604b809b0b293c4e1bb86e69e23112421e8d209e1f015421645fb90321d0a2f9c5f30bf61a22786c83310893c2e105820d0d113c2602a84970859374e35585929ba312840574dc19ba6370427a8dd09e0f06dc2ca4f058aee16b2368c6910da13c0e34886ab0d993c0605481f69dff019c24b845a9dfb16cc373459780ce0fc477e442f80aa0fbc21745938b2e02ac2c94efd891e116a77dc49108593be636f83c31082210c3d54ef786f61b9a77ac5291de71b7c3f78ef1909e20fa777c20f04d93bb636a85530c5a3bae1438ee98dbe1dfc40f88469dcf153c2954ee58d761bc4771c82d1dc3213c4264edf81ce056a76ec68b0c2a145435f4edb8d161a7435e4ed98982130c0184ed78dae0bd41c0834e9dab083c16482429da7153c36a8573097a14a2585c50909523b4a57dcb0b0a16143457d4b0b95ee145458546b98d161ae2769c4210895) (ReplayFast.packedGroup 6 0x31d403d8cd280fb01f46705053860e1e1c3d583c2a087169c0e9502b821e211e2fd87108e53124425a407d99a6024402e82ad197a01341008729018609146528c75007e01ec05c8847109601f4815825a80fb00fc061807ca05731d408f8c5901a600fc5de902b00f2058c3b0502b85421b9a425c0c3031a3e92423c2ad18ea30e40b280d10172329401f80c300ba410a394ccbd04020134048884b013602c405f82450492329463a8d25191a34ac01f819d205630e408f8c5901a600fc156805d20a6096c12f826f0696211c39450539f6a401423e84811a3234b42fb843507f618a2815c19d055a0594068904906961ca6156805d0e52096c137902a8e531dc43948fa9061e0c8c0868c58a0a30fbc7874fbf805e1042425ccbd04020134156805d00c202441228ca518ea349401f807b033a02f480b884b0e563f44693875b201204ac12d8c3905ae3efa827c6910dcd4136087873d0e6d1c3e395870e9097018402e90170b4e3f4439590090eb6096c0e9826f1095405e23d847f08fa12046948d191a5a070c02a9016a0871d84821503f821e402c0a24761833a1dcc7da87430ec240140a281d308f614942ba859f1a52070c2ca47298ee63ed43b0900503a211fc2408728a07711fc69686fb1a513c6681f83b28e5334a469683bf0df60ed203dccbd00f632341008f19055a413412d90090e5240ec05a8c1aa09b09cc60d407b991a09145de807b1949412e0108224a093050c3a6825ea08f00fc7d250459e1608b2821c07d04b541064068784a07f0b4c37e46378c6e34b281ec491086940ee60d82b1187200cc039502b844a08343145023807e02fc150818900f1408637d82d30775406605f8fb6a02f0b4c057500f892612d27fec0c309693fee0618fa4800b01cc002825a9fd33d0c2ba85289fc7030c7db4fcb87de104a7e3c03d01013f160398fe904b53ec636f87b307893e8e1fa83f30d1101ee03d8f698312062c373407b807e01ea79ec3151e531e443c24f19825233c2784c16910913bee4208ee7900e16a2772c0c709691f4e3e98840909f04a4158484b82c601e20c3c03d030e01ea3d2cfb50f492126068857e866b0cd4340833c908f058c040425d835a0972383c1a90e0d000e15b80028e431b4c39048458d3a3f123b3c2bd0ecd15fe15b857e84b3017412c484388fe403a41ec05f204120ee15d9018890b12147d848338da63b92415c60d1e3120a60cf903a904b0154815481f8dae3f1a40ec0430449206e3698f688a631b54298452d8daa14b2294c6d50a51050e02d814284b7017412d414580b605120a4c05b0291109e027842680e701640394425809e1092215c04f085510a60278428828f016c0a34237809a08da08ac04b0229043e025810e8223012c08841138096044a086c04b02190c2e347830a86131a3c184430d8d1e0c32269c68d09a5135e34684d689ab1a3426a44d18d1a1342183c68f060d097e02e825e88a7017c22946bb8d161aea377c6d30ddd0d3e36b834e8a5f1b54297452b8daa14aa40ac6d51dcd0d5636b835486a71b5c1a943518dae0d4235fc68b0d7d133e34684ce8de31b4c378481390662092404c83310251f9e41987e68f8320cc3e0479590661e523f6c84310511f3e42187ce8ef7210c3bd475390861d4a386c82b0e191ed641587ec8e7720ac39d472b90761caa3d9c7b50f651e8e3da87a28f1f1ed43c747598f6a1d62403c809100d1fd640487f48fd320243f447e190121f823e9c8090fa51f1640487c48eaf20243ab4811903e20523e8c81f0fa11f0e40f87c2901b213c40647a7909e20422e9c7a70ba51ffe3d3881c8ffb1e9c3ff47d78f4e1f5a38cc7fd0e3120663fe881a8ff720643fd476190321d82384c83d0e111b7e42586de9083212436f482990821b7a413c8470dbd208642286de8ce720a4339480f904e19ca406c8210ce5174e40785d28e3320342e940118e32004238ac71500211c4638880108e1b1c3400847098e120042777c0d300963e8a3bfc19d0efd3b7e24890229dab1a3c7e54e9f8daa3fea379c6d30de53a4e0328f289ce3015477d445b80ce116a040c061010108ee029823a8487014c121423f80a608fa11ec05304790906029824084db01941364e3b80ca3bba364c6910d91139e34984e68237014408d407980c201e203fc06100fd13b634984ec89d31a4c27444e58d261392275c69309d51b2e34886ca8d9f1a4436746cd8d221b3270dc0631dbd056e031815a82b3018c0ac415f80c6057a218c055086110ce02a84329bd71ab479e4dcd87ee3c223bac0531da902460488d00856330e40b48c1a812302441588e1b1ce23a4c02d81a7069a0aec100825f0eea1ff43a78e9f024638ec3bf811f1b991dfe02d80d102ca050a158c2b119a51dbe2ec80308e931e2c396c81f0efd0ac6048872d197a31d41588c39023e33c2158c2b1040203442bf874182ca3232396c091024633c20c8c3770545063e0c886e5031d000e02e834d04be1dd43fe87290afe000c039457f80ba069c1a6903d028515ee02e87610eba206441e87730e92405a1c8c1a7009a0c447fe40918122340203dc061017e01ea03ec06104de01f2048c091197909763b8876f105620f43a0872d0af6043a048cfe318ea0aec026805b034e334c1a6820104be1dc43b78775105620f43fe87410e5a)) (q (ReplayFast.packedGroup 6 0x134286bc4b921ad436e2bc86f30b5643664038854a1af140c37984d10fba214a86ac5210ad61712869c5690dcd43462b484e4a19f03640ac50cd897e1392865c51b217543261fb8434a18f172c2e283e520520f7a20bc6911ded1036206801b082d43160238416a1871f8442050c1838a171285fc577217b153c2d550bb8aca12fc27350b98afa14c285bc4bf09d542d61c18352a16715e428585aaa1630bbc1c38316a15f1e747988fcea15b099c78b50ab8a0e425426850a986ea1b9a853c67b0dcd42960f683dea1470dfc1b450a18ace426284fc757108142763ed85792137200c2d4509982a6151a84bc5770a5942563f09093906e1af2848c7dd09a1423e3388354a11b1a5c35e508b905e1af26ecc55b1bb1422625f8544a03b0b7c80e5087994a1972842c3730dcd32362a88c8ca107191c32280af03b612cc2e350818c8e02ba83fc63d0df941f67f283c483b707ac0ed80aea0f714742e150798202139a83bc0f102e541d62838e1aa0e70dfc1e250719f761d42837c2670c4941ae0958192a0c71d543ac883120931b7c33086bca07720fc1788fbb06a940d67ef86b8a02f099c1b3500d87363f227f3c2e50cb93f4e1bf8fc98c7a1bfa7cfc2f106a9386e7ef86bc9bb71be41b44dd980b60164695c1cd02e1349e0e283de9a3320c435e4ca5892612cc0574c8d897614ba61cc2cb06c63f224f5c061017e02ba425c0411f490e4e1a683929093010c11541af835e069442441af835e37640d68e26835f06ac0d381af1bb521260d481a71be11dbe0db80c713d51c8e019804b01661dbc414873d0e451dbe0b580728ec31754311475d8ad606623a0cdb90bd636aa31bc0630b16161c057801f02b50f9e29f8e1a856301cc3ae81d284f706ac188810c800b1c947da800484bf176c3b7411d853e1b9a06ac56d0dcd02c635986fc81130fec1fc8688810f017415b8f9e8007000c669407b9f360432001cc75000602c465e807b04be021c0448c1b01663234678811f0ec23162044c08719e20b141e78fe7194a04a464680bb1a4a091c42440878402021c05880890562306c0598c8d04f6212a044c085010e02c461c8d270e8233c40588087010a020c6938c8d01763494068820120920d2c162804d079e04747f38c59194a035401b830f07660ed405581c30dd234a40448fa90e1a043c1f384f91e1e3462044c089010e205c32a86369a4f33c45de81b507a6034416282010246316413d816303ee04b469382eb04de0a7c12d86e70ee216d47d48d2909e6043a1c8c8130fe614a212fc391197a000c0438cf1023e097a424c6571a550e4665e82010006021c1c88d01109230e21c8c74119e2048c12fc2011a0231641a683911fa6097a3a0c74118713fa616280c507a60baa784c4bb0a5138f6105822a8007000c6694d2d80a206fc0574bbf87aa1b9a5ddcf63078503d601e8fb6800732f403d800301ea31d2427c64d0df903d615a820101ea025c06080c50192306c6468d2502ce06744278c5919e2047c5dd8c3906960344824484f833a0b1415a820100ba013406990490696213c1d983b9061e3bbc2fd8731090240ea427c3cf19e103d615a820101ea212e62c8cf1023b047c5dd8c390696097c3b987430efe048c64640f599e2034c16282b50402017402683cf023a306c3b08c8d02ce03d23b0c84f04f504761e780d3058a0ad4100805d009a0474646884b01eb1d8407a484b879e04746468061034a2ef415a820100ba0134838816504de0a7c61c825b007a3ed480290171a4a212c373411d834a0b1415a820100ba013413d8163177e047480240f581ea0baa5dfc1b500c20b1423d906b015d2eee0df82c5079e0c8c1d9457b8c7a189a252c3b907760dd4831427b836a0f4c16282b504020694069904906960ecc1878eef0e7e04761758fb501eb09bc12d4003997a0ad4100805d009a01ec00180c1018a032463a8d01191a306c71e8d25069a059c2bd825f03a63ed425290048007000c63a40d5856a08040268829006e033c39f87391f6a03d410f825a800732f415a820100ba0134696811d1c7a3c245dd8bbf1a0232341a6857f000615ec12f80d504f6074c3b98fb50ab21d0c802883f1fd2051a784c16719190476100811d1a023c248069034823b01a415a82011a020ac41a6825f0ee23ea41c8811d18b140d662c811d187134b603d8cbd056a080402e804d20de40d471e8d0118360d34030825f0ee23ed47d49005072211ec62c8051015e0704694847f091a349432a8d2ca06b41bc65e82b5040201740268d0118360d340d3806104be1dc47da8fa9200a0e4423d8c5900a240d271ec1a7033a38f2838c16300f2323401e8165187141be03d82c70c4d41b605684b4a0d7004c7d2506983860eca833c03d1f4941961dd906385f60db2830c37b05510e661cc80aea0530b140e190289ba3070c6e8505f8baa18a282ec63f015d416e06b811a8ebb1c943ae50599f46104a7e2c55d0dbd0cce199832d0d1137461698dd099c31274219407b80f633c2048c3ef00fb1274787407b99c201f40488cbd00f63f1463a505785e20d3a7e2cfc519a5415618783b29f8b08041578fc520ae0134157820120a93f167e28c1aa0af306c62c8033023e30e26dbcdab0bca36da82ac0d300b602e460d827302ce1d8412d4fc58172059c1398fc480f7) (ReplayFast.packedGroup 6 0x25f44c18577132901b6036837910da028404e82550d561b2c12b85950dfa079432983e484af0de403080630ace455a12ac37910da027c04e83bd227101be35686ca80db240c43680a1013e027403182550b2a01b435583bd00de387c750838d229a04f444c406f80de26642bc89a480df15cc2be89b680db21b4366851f10da028404e82550b2a018c036887d12d6095c4b4406da2aa21b412a88650d9a140425c806d00de222243bc09f004e08ea432c0a1013a165403188b110ca22ac12bc13d0ae6387a12ad159116e25c431686d7135a155c43b406f92a2157c34686d70c5a1024899406d8142024c03080570052005403280631e1e12d42078959081212a47158df51d3a3b246d381a501a6012c12a825708361074037806d1f3921de34690c30972140c86e84cf119203c42048876919310244644dd5a20216aa47ec06700ca19f431448cd8a421b32434c1f307c908a645b8869119a223c4368061002a009c11480711b8635ca466cc8311fa3654466480f901e1f842674da58aba386a6cac3791ae31a4c06a4869916e01840318d7110d236941bc8d949b4b35c444748699206167c466886d12061a7434586d700c2019443e85570a2221a435e882f0f0e1fb476a828304f2360a466c2f50d161b5c030806306f207940ca818f0a9a159c07588cd06121e3c8af4d958ada455a6b8c9031ae222da6bac5950e0535c634e855b0d161b5c31687ed105e1af428589889ad718bc3784d418ac635aa436c86d1a81354e1848d458f1e20e435e4d41a2a622da664c2ef061121b6436892099070de403080631cad235e2b186e691ab20647e8486d868e27148aa88d711aa009c1378015044a21b40328c9890db027c013823b04de01946ca8cb1013e01840328cc9189a303c1e780c5199a320c188816710d923de03280670c4d23568aa8347138a009c137806700c2005403288d5079e189c11486530c7623dc1a68d411a8718444de4d419b4a09dc73448f784de009c00a8229013e08ec0308063120623dc13b8dd51c0523de6a28d550622357246ac8d50dca027c04e88f707c237141de48f784de018400a802707a235041a68d75044a23da6a0c26f002a009c6a148d5a2aa0d1c4e28015004e23541ed8d711b2a35041158d529b2b01940318c689ae3235c6b84cc9848a33226bac27704e236526b8c3d107b6027c013823b04de018400a82251aea240c6b8834d1b8623da6e3cf0d1da935c6030806500e235e46a383111b0923568aa8347138a235c46a4d59905e1e1c76a48d591aa44d26a1cd41044a354a46ac06100ca018c1ea8d7111aa37fc6a0c06100c609dc1388d5891ab0f2c1ea8d75027a23546a18d409ae30f2c1ea8d7504de005401382251aa604f46b888d51a870d346a14d7584de00540138225013e08ec030806510da21a410f8d531bbe0d3447bcd7504e6397246ac26f002a009c11283d50796027c11d913f22b223dc72388d49b87087c46e4d6b80ce018c2c385489a8301946e18d4102ce05a46e34d419b8601840328d4102ca35aa6b8c06100ca35c40b38e32a26b019c03286e70cee18a272bc56b03da065246bc37900c2018c0f29137031e065407581010a9a159c4668fcf0f1e1b5c345915e919b1b5c34588d7119a235431691349c8f019410f8d531bbe0d3464f4ddf9cae377c1888e46a2bf18b436f515d897613428acc06700c615948ac515b89a2382e1848e018f1e1f8a6ffcd5704fa382a6a9c06100ca018c6a98dff04e638028acc4bf0a95455e0f281949bfb018403282a89bab37f41888dd4a2ab0274012811aa2a70ddc8a8c061002a0194013914f84560aa26e1c06100ca018c6ab8df702d6370a8a6c9a5071a23da8a5c2a922930054013822aa2870c5c8a086ba9b931b5c3f64dc580ce01942bd4d4380c2018c6a18dc49adb1a748a14d439a8637240b48d6ca28f1e6c3c94df99e72214a6e2cdc51bf145168a08316a25b1e3c8965143862e1af48a0c71f107144fe0128015020d44f61788f50a27715dc295513983ca0f7a89bc06100c615ac0f38194a26b144425d9091a1222082899d0c3099d44c637283e4a25f18f432e512d90721aea6e2cdc502d635726a1c16502ce350a895c2c9041e08f2894c2c32245449e34787870fda0a0c1864215842a085c34451259da6142c2b987f1100616aa891c207047944867f1837b1f49031606283db05d510a62f58428a23f034c3c1511d816a02e4604511b8b46169c698511981820a4c7db511783760d8c0ac51158d3e1bc2889c0c5222306d4057510f818a06dc057510d893e10ca104c2c1051e08241364fbd836a0b141e983b28847034c0d2804b200a1cbc7de87090eca108c11b484d909a20b2885d0ff015e018c1b6510988122552883cfdf1db544167eb852a8637116c31543138626199c18d4143834a034c0a15103858a0eca880c807108143fe03282cb015d43f62da818b03ed43ee0728f8e8f07012c3c150f9819e05a4805c1a50286402c08750f7808e08aa87ac2ad03fa09c412d50f38372037c08d50c9892e43227d5c19f1f56044a878c1bb06c60b2c1d950ef86c63a4a876c37f04a60d9a875cf310f5943a61ca82fb06cd439e1c68edb21cb3b8c7ab50e3858a0ef286fd0df07c9438622e85a89a4f0dfc69350c783e615a486350dfa052172a86ec4b90a06))) (q (q (ReplayFast.packedGroup 6 0x18126f3c4e10a45378e34b86ee9bbb1454284898c99cf014c02a8cbb057a0aec69186fb19fd318e358917698130e0c7bf473380a633040248d3b12220af4399490580a633040288c5d0d661bd435886f9122224146824973905e1e1c183494980a6330c655824519cd23e619e8c291806059c613433d867a30240b48c62867b05ac0b28c06839f0af41578cfb0ca6336a037c06f067a073c36389550a3e015467788ed8046004c21b897291d71f6c40185570b55073e037895511d625241a288f9039e12a44bf9177135e23b48be48f980de255447c88ea929325240374dcb8d561b2a4b2c0230026104a4adc3751b95252636586ad039e23ac4ad896500a6252473a49cf86ee0b941f249b9882625724b9c41319d9257602a8c37086e30d24a6c54f0e4121e630b8878920b0c4448249498bca3aca4a0c6af06861b2a475c0551a3e21ce21f8d3c867b0cf44a08873068a23aa4a3c4b9099d23ae0298cc11bd623aa4a0cd37067b3dcc19e48c585de414a19ec8c500de01540118013067a10f422184111a152316497806f118a029c051805500a625344a385a7129239cc74389411c69252605380a300a601444a484f51bc6379c6ee89418b2a04a485d48c580aa014c0e3c43d197501be03788c5068a071c47f80a7012a12d40298cbe925f24bc4a6850512fd24be281850f129123fe19e8deb11da142443c48eb91fe08d44dc41c7838e01bc4754923848a3392475c1cf0d9223ac697491180aa34ec2f58d1c91f3029c051859a91d7014c66080130042195c47541cf814e028c0e748eb99ca09141158ca8838f01bc46f81c6867b23ac6f5833c91db23e411a89ae91bf01540288d3718be13d468f41c7918a029405188df11da0d1c1a283bb038e23c2476c991014a028c0298347068a24cc1dd88f1070e39f246fc6ab00de1b2437e86511a612316037887319ed21e64c5823511e121ce05380a30d9a073e355859a822b08dc7cd8114838f014462f83111a0d01be03786c7039e029c05180530b3639d403781cf038e028c053859b0d8e015475786511d5217ac75a41c780de185c4dc406f8a02147c03783470d8a0d14095812d10e621e48b981c690f3015402985d50c0d21ce2ee916f038d01be28f850122f201bc43988ed120921ce0e7806f22f2028c053859b0a3e1404052896510e60eec7508879118a1a9c2108e8e918b25741c3892e90f325041c389ce90e7028c0e780a70b3625948bc851f0a021b2c34a86ad10f23a8474788730842273c4d78973071a155c49185a906e2200c1ef87db03ca437444880f111bd21ce05181cf014e166c750851f0a0225744a3894d071a155c48885a906e2200c1ef87db03ca437443980f111893a3e05180a70b36014c4c8897f131625842ab85a910023b8437785eb0bc23a3a43cc0a3014e166c052837f077a42648bd8421132221e44bf517b939e21e44d7509992ba21e44a6496580aa3aa243cc6950cfe3d5c42a88070b5215342ab854f0ab6259484c8878a2f31abc3655175870e206c8b6c3c31c6f1ecc42b4de9848a33a26e5c56702a6064a64dc2491935217e1cd880586e20f8220fc5670dcd0e16029805107520bec19f433d846a256a0e7c6ab039e1b2c19e916c839f147c355850100aa014c3638347068a04ac096917922ea071e02981c712b626bc4b9898b120a155c25c86a90b52200c40287db0fce133c27e843b1989071e02a805300a245ec4a4897f10be25844788933119e184c2ab86a705de38dc6f48e891b9616a40e781c7019e107c40287830f2a0e1418a517ba2fa25344a3855722f616a28bec05500a6184c2108e88a2f712e440287e71eee25528bcd17722e645be11a88ed91d623e4478916f11d945de02a805322eb190c3045173935e25cc482894111be155c17785a91006201440587870fce1ecc18382450786262c25c86a9062213fa19ed1730d561b2c30b9175137208d419e8954a2eb0154677433d8bd6014c0288cfb08421bec19e88f0a2e7014c65a517180260084115516f8aae12e47bb85a90fca20028b6c6fd0ca23aba8b5c0a7012a12d28b4c0a70046459e29d845aa29f1b8c8a751658c3e18843004f65834a069c7b251639ec60f128b0c5670331457e508850b1439456e2b684e4a2af127c21a462b8baa18aa8a6c5d50c0144fe1f8845aa26b1acc37f51018a7e3e3a874c5270291435e02e805b19aa0d8c63b505f834a034c08a503f809606b47e843ff87fe1a22071c0e302353cde2928163069604f40ae8c769d9306940698165207d1dde12d87770ffe18d246ac8d50c693a7683e86be9cef05fc8674e6986f606543ae8e5d81b23e3a72bc5d50cce19943b0862508a2094c2948f47069d391e1b890e89c6701440f981309c57155436a82f5027a3cda70fc52b1c071fbc0b8495180e225426ffc3710dcd37d632186b10df9377e34c86b89b8f13042084da78cca199c8ad49b78ad6171a4d6c6b3073e1c024d2c1b521fd266634b86b8932b155c86b40f581ea064a4c1c62d00e225ae41387d108f125460ba8f4b09a9240e1c383c49193147485d48b180820202455c06700ca417a44cc68f1b8d222611a8e7690fb454c036486d8a3e1b32114c40309d101b6490886d00da08a447e88cc845308a44e2486586fe1e5e358879684af09f46c1406d84522714036898884ab) (ReplayFast.packedGroup 6 0x28c68f806f0952166c2ca8523136212fc2b2869b09d6100c226860d0c1e318c4d7444d8d721f1422648a589e61424286806f1361003e0538095001e12d484c8055114a30966778ced086e33ca452d0991149304e02a8c89191e10dc6454c0b80aa300e4dc8d0b1a36111469049b98542345421b8d32914b302c4524861886e32fa112cc1d086e305a0e7ccdd086e338a007d09910c2015400781cf044a322c0948c36844b089461a81291911089611285c1025630a2112c437114a04a464741cf801e4264430805519de33b464384370b8233ca007cc2d213221840078055034608945d98cef19da1224621843707d233cc2de89b9039e2e8c60941cf8092016405981cf0e6926e602a8cef00a2314427c84890f7a10ac2f5865119f508964308055044a04ac61b422590c2426411285bd025622924aec05118aa10dc62d42a1887e39ca112d09910c20a840078c2d044a1b9a452c95d18750a860958ba0844b0144150822502563092150c43b184d089627c8489034622941508c2b0dca1b8c024801300421b1c0958c031372089402c80b31e261cc41a485fb061e044a150c01300420a8411248a589f215c40e286e50b8e12240d18095002630ac89088a4985704ac62048a5838a1b942e388a50cae04ac61748a581720abc61588a4984f04ac61a48a58146007c452837b06e637740ac8c03184e016488f4c2b99320dd46ee8c2b04fa300a616c86100a632d40958c2c9bbb007c009851d020d30f602881a3035a311a08ec0a5012a2efc08e82ea981704ac430492f8146007c7c7837502b524163c7830c9123008c00984df081d21866058023003e004c430856b0ad2103c4488107187923b634d86bc9123007c009810700aa30dc21c8c3490c345ac605800f0ae222444308ddd025223b42b88ddd02522414497843d09de10e44b084e31a1d377609485c89817003c2b88ddd1122302c4304ea98d763df41844ddd80aa37746778cf5087238d684c8cec9bbb45ac0078e351bb93a3e22084471a1538d62b88e349bbb015461b8c3d0872426461a4879931a0d1443c486180aa218461b4c0b8b8604a4476890509de10f44bf85a3191d22e602a882b117210f4699490580a232446978c5d0b4a13e44bf48ed8ae201540288c8b1a3a446c62b84f312fd22e602a882b1a7108be1298ed6801f23b4482822f00aa003c4488c0b1a3a346c22188b91a15302e4488c0b1a5e10dc45c8d109817224421e84391172343a46ac84d1fb122e674781290b95224602a8cef19ea10f4679400f920a08bc4768ea90b7616cc6ee80a300aa014c011801f00262354007860d0882111c5dc8cbb1916342c5d1840f18323bf460586550c0a348c2f18101112201c40b388b918e630461b98158981701540298cbb0c1a092475a400f91aa16cc02a800f18163e6c5d18c190872305a605c05300423abc5d18c0d1846195c4248c11048a302a007c8d500aa014c0118013001e32ec21c8e75882232e2007c8d52132003a488cca3006b091466f400f8b76015448886570ca2003c01a8d0b0bd6345a01ac055087200d466f491180aa207669084391a29003e2dd80550cae19440078cdd0872337a007c06900b201540288049055e447401a8d0b18aa322468b84f5033e122c3c18e75001e10aa01ac069223a01540288021087200d462b8c8b033e2444158826f04fa207465149118146015400f801302c6059c0838c7307ce434246ac5bb0b6601540298051009234745e18c5d198232440cf8ba3183e016405990991a2210ec69c86570ca233944888d3b055e122c46a50998046004c208505397861b9a5d1c09500262e8a7cdc05517862ee421c8bb69d6b015475a4f738d561b2275acce919be11046724c99814a0084137826d1932302c1388c0e9d6744b46644c9984e609f464c4eaf8046004c34984129d53015469b8cf71a3e10e46898e351d1f008c00984e3081d38d609485c491db241411788ed0b6e04ac67b48ed845e24147478e35025614744764e359c6a08ba750c15305f60da24b6d10912d93a3e750822e9bcf15448ae4d459a8a3f3a482c90500de08bc6f3822f1d1e241475480531d5e32d4676843719e6195c66d824522e23272757c905025608ba754c06f1bce04ac621ccf9087633b2482ce8f1bba029c0518c431a6e3aa44d7859b120a015402985d50c86182a754c42112fd22b61bd88ac9d1f08bc7478ea180aa04ac6774e8f80aa310c68e4e878cce0c22621cddd00de310c4d84e7d905e1e1c6644c438a1a25fa5d1d1210dcd08be1178055186d2e7e01180130a3a103a4dcc053185a0af41578c430ca630ba102c20504062032430cc3d087a30ea117cc3f00a230946188ddd045e30a40968c3d087a13d461d85bb12fd08be61f80510046004c0e28131045e16dc28e89b9187508be2808051184a067c5d18053185a30fc5cf8ba11bba029c0518055009201bc430897f0b3616544d88523084213dc27d841d097e26bc358916b187610fc05d86b9105e1754344860b05da1bec4118c33040a0aec188822e9bbb029c04a859f0952377425a8c3a9ceb1eec3dc85fb0e5e001c0874ddd8b3e3772127c78b0eda093a739c43b1a1d37a66f48cc49bbb029c04a84b51bb91f163e288369bbb12a40378e731bba34ba739c4a91c6b04ac67946098f0e0c32302c6090cfa)) (q (ReplayFast.packedGroup 6 0x34d421b8d1683130af42f5848b019e0fa401c87c5102e18e47ec88350eda09440fd87110bf6103c13d88d48217014c4308cb88047029c04a80230cae0624096810b014e0254373829f0a4212d214fc189177e0a64051801f04de0dec14f837306920564187833d0e46224c30a8c2283132f240bcc43b176d042e644843b0cae3252043c5bd177d008e2de84b4800302140298001087a13d40118cbf010e25fc28a8927131a0d1447f4087810a000421e802300a632fc45c84f5124e21e40428001087a008c00784f501d6144c1ac80eb01460254028801f002625e409881e710fe056c79b8c7721f23e9460e4023801e0004042844109ea03ac0298051004607148b5859f0b7e16ec71981e7126621fc043898d0a262584273867f0d0e042c1e2837f067e1c0447883871321042e3d688310d763f6434c89911bea262a043c4f5019e03ac35b88cf01e2258428b84e70fd619fc39e86c9081e195c8b88948804703ac4d84001801e03ac0288131124e02140078179117234bc21b847d1a22108c0438c2902160e1400081ab03123412000c0cf00920434389873f00b2000439c8023183d0e165e180b7017a307c08e8ce48313249c0c48325010e028c00f81ad034a0f4469b8c79070a161c7c743d1810a05e469784371a22003c07580a7014606b469b8965217616720c4c10b010a05e469784371a22021c6148927001e033c23e8189014a028c04a885907660eec0f383db0dd2170c31b8ce5204231e40d283d0821702140bc8d2f086e34440438c29124e003c067847d0312014c66080a50146025418783111a0a0ecc1dd86e90b864084085863718f2016c1ed81a507a233921edc08502f234bc21b8d11010e30a4493800f019e11f40c480a5012a0bac1b9905287a302f4399410b83ce021e493808502f222e4211800f019e34bc23e8189014e02940518095009207dc0b183d107b634142558087061e0ecc1a5810b0e621e0c3a184f911be050c783815318f1042e0bc8d2f010e042c254897e810f249c0428179117234bc00780cf08fa062425580a3012a07dc1e8808708462f0c0248713034a31e40bd86e68847014c66082af057a33943298d3a87b7028c04a818903ee0f440298cc100920aec18881ab09561c4a1e8c05900b6307c0bb8c788313014c660804907b60f446728d05055e02f418881ab0e260d0442c4179810a003c0538095096a033c0518095003e004c2cf85bb1a6e06b424484f9081e1d1c0f387fd10fe1604292815b18f205a47d28c1e810f058c23e80531982033c05280a3009200840c4817906f60dd460f8c7904da016401980b7034a335c15a8201010e108c82a8d04924f249c6798085086e38d2493c927014e0254809800f01d6014409a440f835a13e40874023812a008c0098fa5081e058c4d44c118b2e188a5d1c27d00e526be04a80131f6d26a626580f691232244373499f8d3613f43f49092925f12a44424927801e03ac028812e9223028c04a801f0026060c60880788f8b3ea4067882904661c32253c5bd17450f5e009904a8533029404a8bbf05d5021602a800f00a22ee46778c57019e0a640428d1d07ae322c0cf810f1f521d7c25387c51a3616f449380b31221249e2de859f00aa014462b819f1772074c0b58911974630623e2c59f00aa014462b819f019e043c7d4875f012a004c05d89a8894f01540288c57001e33bc14c83d71916067c067810f1f521d7c8b58d1b017612a40e9816302d6306402a8095002601e413784a70f8a3342253c0bb00aa014462b819f019e043c7d4875f0e7e3ed40298cbb0146007c02e82b504021e0c7fa84a70696074c0ac816518e51f1604a801300f2014c02a8cbb0e6e0a4c4884737812a004c14b80788e4f01741008708899b1ba41dd43d780aa02140968d1c810b01540118013010a132c266840f1a15021602a80eb06b2021460c809500263e9402a8051010a306428080eb026201545dc8f68810b01540288c57019e021463981a5209a249a042c03300aa014462b80cf00a632ec05280a3003e056c7c7816301ee1cdc39d873d0e4e09ec0878cff010a067c1b18073191633441378273018a337a1acc5012176258214cc00f00aa014462b8cef01d6008c00987c5135e346c6138d1d09e6143428284431a3e342c61485cb18560d6467f829918e624bc85d840e853301540288c57019e014c65d827b0e7e1ce41eb8fb50576025400989271832408c03c8299194609bc66881fb04b1249e019816901ed0f5e02a805118ae033c0b1818901ee00cc60c4359985a0f5c02a805118ae033c05280a300920d64639805b18760ecc1dc830f0b0e339c37d8d23124e12040c48713016e3062493c345133e224c09e8926987701540288c57019e0254009834b06e63edc60c803302d2050c61ac0f7185f1cec3a543598146007c1ac4c2d80aa014462b80a3003e06ac0d28cff18e60d660bc835902b130ae614805517721b9a614c023002615a42074c278f8a147402a80230026309a4d7c7c500aa003c0758023002626bc28e8c27881e25b468549af935e26c60288130935f01540288c570b76170468f84f31a3926a60e9816302d63e9460c47c5814e025425a87c4914b195430247c580aa346c677805118ae229468e812d19161f142d289a88f8b01540288c57114a347400780eb014e) (q (ReplayFast.packedGroup 6 0x323273ecfcf1efa3f62739cef3191939a6358860a96632cc44294e3b85de41046644e359eaa1bc2719c1650789387e19c80df8372037c0ad4ddd8d7a257641787870fb6257269dc67109a134d670084d09a4b3b4c7a288589a2f25cc35f4ce78f1233224d7c6d3135d337e3f68821105e3cc474386ba99af07340ba4cd581e20c3264cd0c309a9321e3638c86990b1ab43004c5d83ba0d1c1ef4b218a16145459046098c1220ba62ac4cf09fa10dc2d4482b8d56213a1acc82b06b1314625d8c8d1e8a133a623cf410d71305e25c8c1698873d0c4004c41803608aa61ec6750dcd30ee24d865c982712e46094c2d8a22135a220c441026d30ae17182aa98533e7c7a98ed4984f213435e4c238af216aa60dc38315e109ee28180f1039a09ec42c40a5814a00c260bc0f118271a6c8554c0b9cfa3b6a5d1c7e3173f1e3c6644b99a0fa3b6a598c8311fb129be798830893831a2c3468a6e936f06c405749b19e6233224d7c7ed105e3f624d4c04b1f55264636987ed105e26624c6c0f109ae3804186498b839a05ba4c1cb4f0a122c924bfc6ab0e0125b628785110a062cc24b2c1b103ed25867f786f092bb13444a8c6710611252636b903a92671b4c34b8e1a925f3f7c35f49278a16386a488c55f12a123fe2aa8e1e91e315ac73448df8ac2260a467c6a321cd22e63459062908b1b5c42248898c2222221c9c2b7072522b60d490e88917079c86a4429891610a2449c1b721f922461629112910b034c805487f897a42e243cc54f212d096615b8258908702ec421483d890620f2242c04f090920ce345883290c3153c78244cd84221332053c1bd014d004e0de801290bb0e1c40d485b8386408242cc55721b920a60619120902f012c41447c586e23c6a192c1bd06491d8e31688b687cf06f41f3475b859238ea39cc05b00ba3e7a39bc4a10e670b34057472b820213aa393c68106cd1c9641886ba8e2f07b44db46398d421bba31bc39f226916fe16182408b5f00ac00b822a899b0c7c11f44ab840e08fa253c687067511ce0e285ae8883416c09c4423818601fa1edc4a103861bec2cc43d78086041a1e8c56909cd0e16352869b0d422e621accd331e2234e219eca69164a03c4501432581ce440216dc4bf0a8d0ac60de90ce853315547c041d5877a0eec1b8836c823b17dc8ab410b81ce150c7c740b1877202c41d940a7893215042cc409593aa087c4ed40858ad63bda03cc1bf077501ce13382a2809307941bc83de8067010403c40218ab211ca007c2ef1de100060078001010a01440298c5d189610f42208c5b18c2195c6279171048a3122007c00100a22e940078021010a45ac448895c801f249c010812d00a200040538095188e003c25a8c5a801f00040288927001e12a48b88c490066313c0248c05122226bc622837b02ca2212024c4a9001e05ac13e88ad125d00ce37286e300a2047414c8c0506f605ac442402185b601440008ba503aa042c0108c0500a2000416d80850b8216dc62f8c3d0912311c2cf800f006602cc0b5804918c201cc13782b080e70004028805318960f5c1238c48809301440298c4b0092195c62782af200a1c945d18073189209bc1eb42db810a00045cf895c853f154425d84ce84f71f6c40185b0844b1bbc77186bc81470e1c46a40398e361afa000d0990001008e14882ea802715040ad40018002249c0078085014e02540118039096a04b40518013019e16dc28e896d033e014c65c8cdd1a260abc05c84f909121e0a009c0cf012a014c0098ba919023214157822522d616dc64981ad091213e43c19121223908960538095096a07562de86e6839f067c05c878283131a4c34885228147028c0538095096a1474253885d08122eda051c02100b6017c02c8b9d180e306c8b486e68043016c02c805d014a028c00f80210216301c607835d04da0dec0ac410b812a004c8904039810a09ec01c805900b608944888c77086e31c201cc27b010a042c01181cf055e0004493812d182602e40cf800f019e01240c481d51a1e0a7c1f480390e4d0a7e0248d0f19aa0fa401c870903f6329c14a83d684f702140858023039e0abc0008927025a304c05c819f001e033c02481d51a1e0fa401c827b05b60a7c0c481d10e4e1c240b1816b19aa07ec1128737194d0b6e02e805b10b6335463b83410cba0f8431e8c3884f7042c15780b9014a028c00f83bf0782340c13d805f00b6435c6928c771f1e0ecc1dc85410c7a0c9437e427b9a1e00e41f4819f0216033c02481890e721c9c66a833d081203da0c4c73f031240120eac0850216008c0e782af0002249c0968c130172067c00780cf012a004c21b84a903aa0efc1e08cfd06b2074c0b1816b1f4a08920eac2af0172067c024802103aa1d7c3b1829f1f521c5c02e805b04f60b6c6678c7119fa09bc8774359833e033c024875f053e3ea402e805b1052333c638830f21e10cf600f816302ca445c63b429f8ebe1d6c7d4872b031310740874023810a003c49380010046302c329829f0916042c2f5812d1826067c06780130312343c05d833d00ba01646679119182d0cf615e80a5014601243898735061e0c443ff8cfd0c720f3c2664189810a003c49380010046302c329829f02161b1c150812d18260b5421b81890026017402c8cd5223230720c4c00f010a01240c489c0853f) (ReplayFast.packedGroup 6 0x44143774f858a423e125adc5530aba2d6a938c3ab0c8e1bfa937c58b0e0549b62b890838ad6420c37e52678aba2d7a8efc2ef24ce477a493c68b124d49ae79683e4a4cf140493384e6a4d30dfc6b6526781d63d42932c6710a55309e34b8c269a331bcc68c8852a4c7114429452618de62df292fc2ef0d46204a92ec77b0f55496e2ab857716c23f5c40d52598c8637d432d90290cb140667a19018a1171a748455201905e480292bc6ad0c2e1b2a92ace0109a9494e9148784a3ab12f48ea852aa4a30dfc927c6a1097a15f48828f56a49b25fc91b8594a49704ec0c95249868e44e2923c60d2441491635686172441490e42e92419eaa448291fc1010a3e139a91ec2cd1e9148ee8758308a47308d42f652379e9212844bf51d5a3aa13fa91ac4990b2948ce2b8907312fd48c62548afca45f1af477186f0a45b02ac25a522b8d621bfa499c68b126548a67a1852aa44f143c84e8f1ea44b1024254850f1ec33d8414f52239c36065e02081968d9f0d143675221868a1b2a902d2050a95487e34f8b2ea43b00ac01784c8a0d704b4835521b85ae45d290cc09b0b35485e3f688510ddd48562048f1ea4270bbc7a850758d3641d2908c5710e012d5e2ae8b56a41f143c20484a9099e11c43efc7d10fbd44ee09d818ea12b144c2049095053d40ce204829e9e4b3c9435e50198976205270dc1932032065a628c019206530b6322859496af15642a98b56964715645914b77a0921e3c183866b0cce386a5b0c4bb22752cae177869d06292c9e16b83c2803b018c00e8ebe96432cac4b68b21164d2d4e2ab8c2c969b15446284b3fa4060d9a595cb4d16562cfa5a6cb4d16c214345914b3f967e14145bb4b2796a61424593520d8d2e1a7434c8ac2a4171a2c3f652098932126c8b452078d3a1a6c52c4c438a9e16a4621852ca40b12642cd492f8d1624ba75fc36906d601949014e3f80c601941b545a18b423b042d38e428b43168c2d08e3e9c83390475f85a51d85480e18083030061480635e869d0d362a627a8c68f1ea147fe1cd83dea09320e482451fd815a16528fdc61d0d1147e607b8f9903a547de1cd8700a3eb142c28a8b329f3715cc7cd8ed292a3254429551f383d20f827a9c4b70ce23d4a8f8c69b0a1a42aa8f7c2ed060d45b68b686f0a3db087c18346398afa18e28f5c57d1bc547a678d838722d93d4e7a984eaa3cf086c7dc51e585f60ea41b451e385f60ea41b351e1843e44828efc69d2155464636a9190a3bb1fb48edc7ab079147660e691d7a39e05d2475c50311d547563f387f294df29bc330866b1aa5474e07591d18a3e42ea8e7c68f0eaa1d6479886df0cd60c224c5c55b1315473625e8528a39715dc81051c9870e1bca8e3c2c30cb547165c3854f1719470e060865c8e5715b439550a38d02428a537c68b14dd441e3459107158147063458e1aa37f154c5c14b718d2e1a6c5b851bd8d321a6c5c050358d1640d28ddc68506cd46e67ed86bca36f159425f84e5217646d61f891b3808a10428d8c0eb199146be0388d2a94df42ac410866714dd46b66e68604a35714345b951a985f60e941b34a218ac2156451051a78a02469c66451a58ab246928d3c0eb217546962b08a1ca34715645c751a18ac2276a8cfc565097e4676023804309d5428e2bb87f310a621e47bf813b2145466e16b8ef8a3331a4417d86af0d111c6e38d86baa32f0bec1b748c5870e23128cac1850551464e11d860aa31b1e3c8c64ef38d1a3bca8c8c4bb2265422e17788232115463e2be8b72a31b199c183518b8ae62dfa8c4c1cd19cd461e2888ab6a30b19d433b8600a0cb056c832836a9c17382c26b5183868e1b2a8c0c5790ddd34d628284b91a6945fe0e29072a2fb0bbc353880ca2f70dfc7bd517996422d7a801d0030cbd315640387e90fc21a8425c857918a945de5d18858a2e712e48b8cd3519912cae2838513165545be2a18688a2671a34899497392e63b6a69dcf310fba34ec185516b8a263b6a8b4c6ab0df944f6251862f0cb944861778306a23f12e426843ff87fa0ffa482c9050dbd446e1b8904ea233141c2888b72a22f01c423b511381920baa7bac2d51ee944261ba81530a8e19e4373510186e20bec1ca8368a1fb07cc2e250f98a2243be0788ddc941315742b085591411435e17790d6a1d307347d850e7870e3ec286ec5111bbb369c6ee4ce7870e339a1e3c7590f6607341b98f1706ce04ec1bf8d2b078e01a416a82a69efb3df435c460981e2369c30450d784360c1a61dc48f187543563c6878f0fc21b7c33484d4973f03c45cf50c3875242e63598700990b185c64250ab8d1e386a475c57911d621626eac5791ba941960ad90648e4f1c9c380509b897612e45b6509985f60e9c1b350978d2e1a7c5c9497385de25ca849c12d0675418e7a58858a0ab3f3c18482ef151d414e09e8a02a09b0a4432e46098c121af2825c6a10afa1c82820c0fb01d140ee05583baa06f16ac79186b8a047019c27284e707e240da810c57916d9404e3ce8d198d2e3462805c377209d40063458a809feb0e045cc4fdf839a3ede1c38b98924f1a6c4934fab83760ee27cdc7f121353e060158f8e9ea703ac1844f4185de0c2a79bd0010d793c6e35183870de1075e0eb80ae9e23031c0ca4f05a03a197275ac6d70d1e44f2757c3831fb23cfc82b4e879e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a029c9ca5b043e28c2194c241047a0ca47c5539187e210429c7c0d302894e361bc8194a71708541365389893244fa9c3c52502b54e161fa8410a70708547494f838ad23e0a9c0c3cd0dcd4dfe8db854aa6fb15a428e81390b8a04c4273834126f7070407152ad8ad24ab26f2c0171bc94de617a8350a087017402d8d569bcb00b42084ac7805e00b45634de19bca37cc1238de09c830dec06e49ff940e28042bb89fe8b4302ec82142c98b423902107c20f059208ea9bbcb8b16c614445c95375891a12042d4536b8096013418c484786324dac0258846a6e7158c2c38546a6e32d9c28e8b8e85a30b44120536f81e2157c6ee50bd8ae642f238ec71d11d9422e347908a9a33142c68c536d8ae245d29b5c315063206ac08753698932116a61dcc3b0c7e188a0eec1dd073a0f8a9b3c5550fd94d963458561135d40461bb90109a570bd42ad8d2b07021d447dd8350a6c73d1c29553238a0e4c8c84652b78d464ada6fcc6a31bf2206a7d6c1b100c6031c7d65361836205629afd0090f951c461f5803b0e214d767c5823ea59306b427992c8a6b703440ce8144842f09b410b8622a6b318f432d533fa67e1eaa9abc63d0c490b6e2b282da8f7f1f6c3df53558ace413a9a9cfcf26a3380442c521186fe48429a7c5d520dd4d363dd85fb021d43762ab90dca6971a4c6ff4f559eaa3f3a9a4ce372579376e340867f02a642841ba8ddaa68f159c0a9837520d54d1631282531f3d4d0e0a9934186ea0da283cc56d20f14cfe3cd9336a67b16a42518fe6a67704f474f533981e2332299bc2f106a14cd617a8314a6670de420f53318ada3caa997c79b069d46e62ab851123714cb678d92931e41203636b82f110194cae65a85eb19dd4ca617a838106294c9e31e932585ca196a991c82f26431f6c4a3501786e6405a98fc5350c454c76837826723754c6e0e1885b1bfe0ef2892c5ff25450e4e2a79124834f069c1c952838ace4a0a91fc56d247d01ce1b98072912702fc44950cd8aca4332800c68f2001476e35783451199003e347800e9fab1a2c7ea471380961c4a7b2c19d1ec90976025825c8e0f016c3835127833e4b22140c6d90502449c8ed53198b5243647ab42dd85c60b7405753178aa6208297ec56325f94c5635586fd05a625fa327c6b10c9e1bfa989c13d0a554c4625992fea61f49643cb530d81e23f3a90ac55d24294c2e2c685c6a613031c7e14f339e663f3a983c51d07a141f683e86baa103191484053058b16213a981c3dd26030b1c88752ff87460e8405750fd8a3a43f297ec5870b8d47fe1b891fe933307342ad85aa909b21344cc52fb8aee206a97cce47072a0a3c1f04c2b80ea30aa97bc6250eb6182a97ac06300ce152a95ccd11257234e2913c557244d129608b833a803b0dd40318065013a027c252801ca32315448c840a5813e0292979c4bb09a94bc62b885c49647157459152ef891e12d2976c559124d4bae25f84c31f1d496e0d88f8e9d7f00c40a78ebe81d303e40744385870a496a974c5791df54b9e08081e70a3a17140c7832509cd38d61c18e351da94b9632092d10cb94b8e3208624a5c315c428e85c49f333e6407b52df85e24b5296ec37514854b6e08088c88443088476a52bb843e4aea96cc271078544ee0e2913a9f37153c7cd52d78c761892907c27120ad3e0631688209d2b094c82b4e9180c601941b64e6187062c9a3e9c4a90aae483c23886690fa5095e74882571ca939667c0826c95b7019c56d4d978b32029c6c5c1c306d135de6bb8e951b2e09dc7304d779aee09c413e8d8a9aef35dc1398e58a5ab0e0c1a852d38b361522966c0ad25994b4616082c70c4908261048624a59f0b04136522d812e48b2385c0a90e154b3604d82eaa5370264056929aa59706ec7c74adb87e200c2567cacf15a6144c56d4acf8a222b3a4c8c68b13214b26067810ea58f0b9415552c587fa116a3c4c789060d4b0e0c286e693831a3c4e052c1866e049c19f52bf859e08f2858c6a321614af61c183c4a5772c9c8758ed4a57310ec68e52b7a2423ca485851458d2e451484652b587062a1a614c21f18513dae5938f6b06a54a6694c8c9c849b087c1264acf8a2a2b3a959c21f1da94ac604c809707714abe314864104d94ab628e85caa1cb1a5c4cc837f21c94a9617e92a4a55701047f152a9838204da953d0571e7e1afa94cd29919b54a9617f8030a5434a8432f52a385a208f2950c4b5092a196a917c697245d089634b8224a53f156425485b0a53b0e0c7ab8fef06a54a6e25a865ca533091465a52978d0e0cda4b0c38312c20d4a4a4c68f12912a2e1c1838715154a561c1834e958f0c147d14a97958e0e3454b52938f2a214a06ec56b209d036e06d80dd0d11078e17f833683af078c0eb42498492336a948c1bd0b354a3e3579220951b0bc41778a8ca51b35647ec5241a4823c6a945d04f0ace116a944c2351e414a1e3638ea4a50b01d40ca48f183b602bc03a88f0a37b1aec7ec91bca4b71a645c04249849232d26d2c68b0a0e3692598c38724b5290e2b586e687332cc46f14397872e0e6251fc56b1e2528f651e85130a0e28fa51eca430a1a28f2941c1530a954a060f385caa4ff0b141dd527d870e0f0a93dc4bb09722c2293cc5210d9149de2908deaa4eb12c42e55229a45220fa939ce370de14416350857d097a) (ReplayFast.packedGroup 6 0x133400c9058800300044aa406f9ee6371431e93b522d219642b885b700dd1fee86c88608ff31ecc7f847cd8d3636923e5c4b90a0e13423e4c06700ca018c1b5836f0dca1a1c2a547b781e23d42001c06525ae000a3d2cedb1e7e3b5a315c6d50dae2472303c68b23b9160e030806520c1000e6a18002890b15742a9896889074e6c42e447981420274033806325a50ade15b8712884b0184012801500c6041c0948194869b0dc4748400380ca4b5c00142f39e8e14ba001c003014200a421a42a180ce0194315425580e211e211dc55b21d106be71085e51c0d069e050809d22b2146c2ca419d897a14aa0a3c2fb1d21050e2f28d22816f0bec78b40b58e86052204fc09f013a01b41d9400d80ca018c1d49196800702dc001800d27ee26f44e285e10bca1ba4187809f00c20054032802700c618346e5823d0456325c6588c67181a331c0fe8277016a32dc0d387a504b102d637483230df6312c05a8cc2816f000c006809f013a183405b8143139a274449289410772250c1c1809f002a009c11e822b196e091c64f4143816e000c00693f70c1a179404f809d004e27144e5892112820ee449f8383047a32da05bc003001a4fdc04f801500ca009c03182fb1e2e08b44de85e5116e370c11e8c96800b326c64b4003801a4fdc6e280b70bca23dc4e889070d46027c0138243009e0274033806100ae0194031862f00d6000c342848303aa501c1b78943124a0e1c78d82f3182a31bc666885702ce067405982b50f6640145938004816f027c0138243013a01940318cb118ce01ac34281d5196e501c1b7834d121e239c1c3892c816b018c63381a500ce32f41f684830052005427c85270b061fe43dc8425087639d2035c06700ca18a2006c09f013a01940319401001a01ac34086b503a901ae2ea800d013e009c306860704761834303800d28024fe436589c4801b50049fb804f00ce018402b806500c6271492391551a0202dc0d780b5188a30146268c5f18b2149c24483ed08a60adc293834d0f961f243e690090e861cd4456814700d6003412c40b7a48e455468093fb22b202dc0a1806500ce334c0308c0f005200542098465199d050e9fd915900ce0184014801500c60d346038c750826119463840b7a7f6028404e859b22b21ab40338029002a0194031860d0ac61b24209854b0b6e1a1c150836f122902d630692472812455468081ab0bba013c033806100ae019403180b51a52308463d8cd909060d3415b80b70f6e1ee47d0872f028602cc0b48c93025230fa05bc0671a520fb42418029002a109c21d84111a2502d635685dd00ce00a400a848909f202d405b842b07d234342099159272e095205bc06300ce31d406987bb0bf6103a05ac5dd00c2018c24287b71f4202dc05a8c07069a034c45640b7890a1eec3fd85fb09f212240d5806500c631a4069852720be4ffc1c68582816b177424287b9091206ac027805700c60adc9a6872f016a02dc6358c7710ee2292680c5dd00ce018c6808c6f2816314c9a68d06a817019c6808061182a1ab401480150c1a502c9cb841308ca33f2a05c0a1013a166a9a6c1a501a613e49a68484a8131ab430686caa48f1ab4923540790fa5016032806328070dc41b554018c1a4ff29ffc06500c631a46268cd9090a409445653f791564fda9fec6b10c8645329fdc0a1013a16729fcc09f013a0194031832103a94fde04f8015004e08f465d82470456328a9fac24f0615413631e904d26ad4fce017802d06092ba61b98293058a0db40dd80ae93e327c4574855b13dd27c62aa854f13e14fc6133837300e64fbe154927381823e92179c38324e64af2076c2f301da0c229f6c55b0fd94fae0928338a29f19ec371802700ca00540308e91229e01b29f4c22b04ca0a9a101c1fb04060c1a9f3c69d225a44829f2c21f149d4f8e10f869314894f8631e913482d705ac04a53df8b962c829eec69316bd4f6e0a99100a7b307b42e253d784ce391a971c67725c54f5637081df038617129e9c69d20f94f2e25993caa7a32cec4b68b249f971a4c7e541d783ae02bc0de8b1ea79b4f343488b7d0a262cb29e7c40d176d4f363498b4ea79707c42e553c98baa189291cc6a724714ed631e8659276a196a981c2d11fbb16fc32d424d9fba09328ffc39b246e25fc7a4837123fd1e9e17786a7046a47b42f687a70f0947fe98191fea78f17543248624a78b01d41554f518abe3d429e1c3810dae3be2943c69301ab0dec06a4ecda50e3b329e0c6890c163e2c9e04fbf80323efa9e0c2cf04770cac11d53bf8c9218da980c4a1260145061c6869d0c224cd48a08fd8a77b128424c87609b1706f46c553bb8d6219243015335846a4cd26f4cde919594ee6025804f18ad4106103884882af12fc17d8157208107760ee839f226a0f8c0f79080a76f1a4c2b286e6a76b45a48148f48a76715dc6f14f278d3615cc79353b18a3a13b28fcc0cf033e47e29d7c5630ad6056a9d6c6e5054d4eae02284e49e6b251c25c8f34a7530e3417a834ea2df45bc1b653a784ce0dac1b3868501ca004c31452d78baa4b5a9d2c03d1fc54e8e2b684eaa52f18ec3b04b1f8dc61b840c94acd8cfe4a5a54ecb1f159a0e3454e53a18d4e08d4994539f892210ca7e6ced707023f329ced2ff0e014e6e71b8902a7331a342af87eca72f146c3645395843e)) (q (ReplayFast.packedGroup 6 0x142c5b2401f819a0b9400b8769022e2e9418782df02222f0432b84d3003e2ea40cf810d0bf62f2432a804b0b5e2eac01686770cea1a443498413176e29a45a28957043a18443888b43177a3734300401f8caa2f3400f80250cea1a4434982d5038a1dbc5e286fd168e2bf45a28b250dd63cdc207c507165904463498f1d0afe1d1425182e505ce1da408b8ba500960c3c2d78bab019a007c012802b176e00ec0888bc90cb24c045e281ad021a1cfc2348b9d05262ebc02e81fd0e120fa41238bb9224a2eb2088cbb70ca62f3424084a30ed2045c5d2830f019a1a4430c85dd0eca2ee41f484270f7617ec2348eef0222103c5ce8ba709ea2f140bb89650b722f0a3b2c117003e009437086750cf61a4434985fd067e0cec448812d093a2f0c2e18b208aff1d1417280170ed2045c01686750cf61a44349857f082618645db843708862ee45e185fd21251d1617280170ed2045c5d2830f0b5e2eac066802d0d221a4c5d487650afe104c30c8653033e04345db85dd179a1d1421b8f97177217f45d682bd03f608da3b2c2e70faa1d923b4c6910ed11f5607c802d002e1a4c20a8fa5176e11a45ce476585ca0b9c00b802d003e009434982df0eca10545db845d08d22ef45ce849903ae3e923b2cba117522f1442187d51f522ecc3488349061e045c40b8ba489a71d9426947b5a25644a4154476b89220464787802910491d963b28bc88ed30d245d9476588762ee42bf8bc10caa1d945ce8dcd08ca2ef23b2c677052618922bfc4d3088a2f2228cc0411f95134e34993ce887f1a4c206424999f232d41238c9c845b3c5c0dd836683ab077c2e241a7849233e2011c06f0d22069c0118efd057505760de853702b906be1238c8083371a1430e81d48047069c01186c900de16dc15d40e581ca0562011c1af034e124c2b8800100de1adc340867d0d2a1ab435788fd05761334670859f0b7616dc65286d1033607040e181bd0b12008c312862906de18bc32a938908b600bc016801b048620a40988347020e058c720822d087e4ae46bb8a40887f134c57e8a9f168e13ec21f8f1b1bc2447442b87b3078a074c3af87b50a3213d467f44d39d1e37a2011c1a700de0aec2db86d10cfa133425984d307aa008a27dc387256913865538adf07022c1a26fcae7155e0e0458844d38d5e1ab43ba84df0d5e1ab41138775000906be0d3806f09c2134c0d744e189261b249cb922d09c1134e0d3806f0576146c03781a7057623f4000867d099a32942c486ad0d5e19fc37285710d2213942cb86230c5218bc32a84d31bfe3c4c7df92ae89a71dd426984df852a00160028de90496091c6594005800a37a2269c6e509ca139c02280eb09a51366316828a89a71dd480384d309be13ec26c8b1914fe294410f924289f7136455e44df972a13663098de889a72bf454f8b471e3621443c38cc914d1133696886410cb50aee249922d0b3506be34886e7276e15a46e941a785761b441a3869109a61b9c2a6865f2006196431d82bb0da21b2433f83290d5e1a5434081a719c218fc31782d50ae201bc42d84cd0ac603742ce81bd1b16136421f8b4915422b5c5038b39070204f40d78e2889b32bfc57b8ac513ee2be409e9104899b134c15d86c90d5e1a5434081a70cb218fc317865f05aa15c4037859b1b161332269c0010cb218fc801865f05761b2447e910f0da21abc34a86810cfe069c31782d50ae201bc34886e507aa172c98d8dd30b3606f42a5861f06de133657e8b47087f1bbc21f87f910ad10fe543917515890aee29081a70cb218ec31f862f0ae201bc2cd81c30a3e0aea20dc6a1243d0aee280806f16462d1c9478b4316761a7c37788510fb60aec57e8c5d06f22c94596833d10b10aee34f86ef10a21a7c37788551dce1f6c34f8b25165a2a7c3468947070e119c3904205868a0cd20d3c6590c7633841ac851f0cb218ec67084df09b2069c21f8359040a1b1467942058cb218ec67084df00de08142bf81c309b2069c21f8d0320060d6443081bd18ee133465f85e506221d9420d84fb09ee034c02d84030a02013c317857124422b0c55282bb0dde21443c387db14ba080c26980f30ed208da3b2caad17022504357833f161e0bec1c18ae48aff196431f863b19c20d64430806f0afd136610286590c76338426f84d9087e316a26ccc61040b196431d8ce106b2218431f806f038215fa0d3c6590c7e18ec670835910c201bc0d38d09038615fa0d3c6590c76338443083592006069c1888cc509b233e20d3ccf90cbe196431d8ce109be0d64000863f200621840d3910f1a6632540cf80bb17962f1c23e82d500de1364662820518fa06f42bf42058576013c02d883b0e5e108427b84fb0eca08dc0fd82050ed60942430c6590c7633844dc84df89be34822bfc40d09c3146c2cd41a7802a00a40d3841289b31a4426684d90651137e001806f06b2346c2228d0b09be14842c944df80de197c32c90030c7e18ec000910f191614942bf84df197644a42668ca3099613842cd8c37033607040de803718ae31cc0698165186a05122bfc51b0819137e037865f0cb2400c31f8001221e322c26f904f252231cc430861f19a2080420684e10b3630dc0e180d102ca15fc67f48618a96166c33f8683012e1b2c31483470045137e26f840c899b13346288242899b1a4435786cb047a) (q (ReplayFast.packedGroup 6 0xa3257ac6490ec12b961ba935495bf1a345924aad80ba3f0219dd3f301110866135821886730ce419d82cf08f52aa62b882da954f146c3684aa58afa4c4a54ec4bd08be119c2948f45128d2a66346909092fb25f43804a919ec60c52543c69d14e71a2c7f04a5d873625f48fb4a47901248e2331c5cd0cc635ac3124a0d9bf2214442b87870f361ecc7e792bd1d924b52503cd592119274628588ec939b07042cd49cb87061bca4dccf2d095d26a69f48226931b097c31445f98bf20b424bec3df07ba4c0437f49799efe21443cd87f124ca0d420afc15902be06f42a2427380d209cc12b496981123c3a4b2c2cf20d1255605f807e9287157c4c6492d868244e2492c63d0c6d247678c8700922b0e041c68afe921f123c22d490788ba118c77d48f7832a00f40c948f186ee4eda473c03d1ff522b60448430914b2a2c54c48778c5a2932430c629093644fa421c6b10d56186241dc617261d209628890348ff30d8c19247d78b26070c3cb47d584ce0dcc15447bd8d1e3be20d7c7bd035e31fc65585a5194d06be0d782471986169465f47bd9a6632542d28d3c8f774a5c96b8eff22c91ed631d934e8ed30b9432f46418c824172333c69b16d61ed42b4869316e21da434d869d15521a5437f839f16120ebc1bf86fd0b1a25f434c8b6f12f2199c539822d148e1b9c2ea8ca520991ed634d8b4b14e62dc43b4869b0d3a2aa434a86ff073e2c241d483af06fe1bf42c6858b12fa25e4333822d0f76291c07887b48f772dc43b4869b0d3a2aa434a86ff073e2c241d7837f0dfa16344be89790cce0c243c387ab07860b5484347b591e228323bbc37b03251da63b48b708ed715a42e547698d361a643218b6e8ecb0dc41ef474d837a48d23a4c67f0d0e0ce23a3c37921491cfe17283dc8e5f05f468e4723a70a188a389d305279602ba388c2850e920c1a384cf0d23c118161078eff0c091bae18b84f31035180e9d4881f04b61d340a245fb83ca40422dcc387164d169e13386288aff0dd46b843378d0a19f419b44d385a64442214c0b9085112be1bc83e088ff010456d447d86921b1c098447b9f1608f2214c2b30e5d0fee1fd8622823b0fbc08e42c781920b1a20ac6f723f50fb637e867d0c450c9e2f58426858f0b1c7e1432181563c3a18dc53d06350ade0df811a822b001c0048114853b0224738425985721dda11cd0af266d08b659390eb23d907e62739079219d075e0579081205a213a0becd11086e34ba08bc5a51c71044e60d8b1a82232c141c18adc821b2a7457a8381158503365608b1d07022bca059c05515360e345654055870e0e0c5474053953a0e1c1c18a9080a33b6c560402586e608b200fc01f17522ecc096812317862e949e684f509e62ee45e28055036e1274088401f85ca007c1878768803f0714172826f0166014c02881130ed22f045d280bb033e007c0978ba106421c8c0678817176a2e7439f8293053a3ed45d78bab03fa0adc12c847b08fe2e9c08881bd1789007e1728113174a01445e08769004a02cc029801f0cea19ec37182e705be04ac19c810d019a1ed411e8117005e11ec21a40cd84720332086c6750cf6044c1728769004a04ac19c8ba500a22f040598053003e0b9c5dc847d022e02cc5ce80511782009402981c5021a070c088849908c22ef208bc19f01761a4c03082930afe05f45d78163174e01740698eef0e263ea415c875f179a074c6e885a51789043637086910219044e089802480a302cc33b867505be0b9432b865500a2045c3008241064e2eca08bc76b0ed1014632b84d30caa009405980530cea19ec17382df05ca01442488111013a045c37f8769179a2ed419c812b168e2e84376841503ae2f1208bc2e50ed20c845d940518cae134c32a80250166014c33b86750cf61b8c16f860122521ed4895823d048201840fc8051067240a45e48bcd174a2ee45e285e109f22cba028c12b174a2ee49dc8bab175e2e8401b805d019e205c39f870907d20fb45db8117177900960128050884b18ec32c4051838a014409b40258166071400f86e10d220b941a4832706422e945e18131176a41045d58429084a172c5e080250b4e2dca214c69304de0a4c2bf8baf02fa07f42dc8ba6884b195c32a86770cea1b8c3da86010cee0cfe6e6862281672eb405980510227049c5d94051838a1a443498bc31642014437085cb0b8a12c40e0811081670cfc2fd86750cf60b941378769174a2ee45ce833b033e02cc3918ba102562f0c27a81130e8e1ef43eb84251782195c32a84d308522f32212c47d0b4e10f4257433f8bf6071437086750cf61b8c348869305be0b9413786eb06920cfc5d28b9d0e462e84212812b17864f7c5e180550cee19d432b8655104a40a45e48603179a4f545e285e309e6168c5ba45fb8bf60a745d58247179117ee2fd86eb8cea19ec172833b0ed117ee38882930ca61bac32b81c50dc22e945d78bc10eca017405d8481025626a42fd8bc28ecb2e945d78bc11742067c02e80bb09021d1606787128e23194c5e646eb856a0af45f645b98b723bba2fdc5cb00490ade02e82b68b731cfc7da82588aff00f408344158d260cf208bc0410d26045a209c045020d045e1f8841482231b8c173901d203e01848a5410d8d26171c29140cda24a17f432c40258d2200949ee85071719009634886930a06) (ReplayFast.packedGroup 6 0x45562858ad0a2971b5c56a41f98b0e4dcc0ea81f89f6b053c7da5147a4b6066289cc55524513bd636a8ef4953312e454c51298436281a7d9c3791f653b9e2b88ee6a24f15c45da43cb87961b9a892c0f122ed447665f8ca7048a338a888c6d514e542de2b290b6a2134e5c28d867f07a13a861ba8ea0a1fb0dfc9a150f98a4a116a874c38125b23b5a414c1931052063a873c37b0545437e1299356a1b30dfc80b4eb78daa4c5a6f8ceb71be1433e2858c549e1b0bbc786471d8a0e1c742af90ce9ccf15c47f64e638d5a1b32724ce631c9217ac73350d58ad2170a867c507128d37be75b8deea18f07a494250a78d0e4064852c26b06d9065e0228196a13f429c85650938d120d949c54a5d86e20e6c71f8a5ca1234bfc4be50899726184c5a250878c4618a4166938aa0f311447694cc3a1e604ba64cccc3061219ac3388c98a0ef18bc92050758ada13b2830c6b320bd3ca67948318a0bf0ea47e4505d9b9a4a5a82dd3e514f926de03189b6a0b329a42048a6ca09b158c2b484c8a0931b842e14e719ce21962822cb870aee2e32821c2711ae527de4fb813d15f1358602c805f1ac1410629e8499258926565c68b7d16ca26545cb5033827a493a75cced909d53ade75c84f909e63ada75cceb909ea3b0a581c4bd160540662639018a05b079c2b58776a033131401850138dfe1672804c1b503ed401e38085c509a6170a436c3450d5e21b27fdc5a7093641ba7f2c03f04553f860f880ca9fb712cc32e425b84020ad412d4fd58bb6099431249f586e6277e13382a6920b1a3c2af80f112091cde4998449135d0196032873681cb06ec1b080e492a3277c4a889f49fa3463c5c74fcb8bb2176c69e4d599ab21ae27e1c39b06e20d9a771cedb1dc63c6a7e0c56114053ed607c818e9f2f1a1c97a4f8ba01e19727b6c6ff26021c026f6cded031d3d8e0c781990ace4b2a6f6d16102c1361e02e80591b0d262e4c5855b213d0ac619282b102ba139a277c4ef09e637b278fc62d14a51efe9de85948897141478f87bf08953d564b4860a9ea30dec5124f478aee324a79fc69f0aee3d5a548ca91078927f609e89fd261a168c80c87849c0338046f34bbb87022eec9d04f37a2c64e82799c63d22d13c766fc914727413c663cd87f106a219c440a479987021e646fc4f0d8d3a3aa266fc68b19bd2b5e27d8ad69dfb1a6430886ba9df70e0c73a4ec9a67e0f12608c57712f115d631e8c112099074e1c082f50f261eac4178fd4839f0e0417a8edb173235b441788390346033c893879b0f663ea476b937907861d7c02e82ad02ca3b2405c81cf0aea074a777c49b08b53ba637287ab10a20f1471b8c089d7f0e0417a83090f0a1e3c3c3879110721eac7ea4e9185a60ee21dbc6e509220eda73ac3c51fca3f62703c2531c0d041e016801b020d38e612992d6960f048c2e249fd827a03c458349e9827a494c7e749e1a6c64de24bcc13d0aaa25e23a4c749059e129a4efc9df12a327a44fe838d13c105be2aa816f0eaa1d447988f4312a138de0e292f09c531b5c1c08fb09c4330247f792de9c0f0b541524df987024de24f4c383070227a26f4c1cd25790ce634283389bc3404c96f4dd194fa276c0e68a6096732ce48464b079e662c1a506c38105ea283442e49b193621d526e1c0f1231136ce18e83b49b4b3d54604430b82ca4af2066ce01061502ce05980cc88db280c5348b4518fe2cea0bac17508da16b2237c46308ce11bc6d940e181c20ada6cbc15f0a9513f625e857d09f935de1c686f29a870e3440d4d3d81f6040c01844d3818e134a61fc505187d34a635091809a470dcc9d34d1d86f247ca68dc1f326f930ae1bc8c2a99371b4c64d4c6398c61e5a689c55f20ed306e2b48c1a98d319dc6344d0d8baa4eea0c8c2e50321342e0b2935a803b00a400e43858d6e0e12680c565211106e602c904282c306e40b04cf98186212a66cc6d321cd1f4e34687d299a71a3483a480f8d1a203a668c4991b2d333e1ba8ebe96ef1a3c5bb4ccd8d164122661c68d21a918262af860884f7157c13d4cbd8a3a431a659c56b25cd327e1bb92f899371a3c92f4c6398c64962649c5572449007600a801c870b1a5c1c24c8186ee4b1a5b0c55116c131fe2af90f898fb159c8844c7b87de0fe427547338c4618a424f873298eb02fc425474d8a821d32638c0431ed906ae02581ab1fa131be02093908e5f06ec87f44a78cfe129a0bec72f02fa10f421c8d0e8e5f1cbc68584431a3531a633e868511593186167824092cb37d44b28796920f21048c887f5120e14a262fc9a9055531762bc931898b71e5418a4c598af230da29fc6870cfe47dc29f87c498af1a9c99a4c559fb623b2628c347139d31362bb9318988b04ec2a54c3f8aae3152496c379125930de0e6848288e73f9c80884a308e530d6337831498431a841c18ff11c6e3d5a60dc51b09cd30568ed811a981f15a428d91db181b038c82d84e6980f15ac1bc90df0e8d301628e907897db155409e9228979712ec8ae852b178f03ac92549af8d1626ba5dac56b27b12e9e289903296e30dfc85c4b6f87024de40b28b9889a712542694b4b8ad243f259ccfe52579237e866840311bd2c468cf9044961f161c8b4473f86ee1cfa584c20d10912c1e078855f02dd1936057858f0c9a0fb257fc58f109d2bde03885611dd2)))) (q (q (ReplayFast.packedGroup 6 0x443a845c00121fd40e6000910a912300044484cbd800232f280ec001203927ae00089ea83b700040ed4ca5800232923b7c0010edd40a600090289e5b000481c4f1780023cb2057c001015d00c600080309db3000476c4bcb8c7a099c5e54c2d8c7a41bc13386850cfa15ec78b874d0df9304e61686fe924f021c5918b21009205245a28b3b165a12e45348c13124e0dd43168a4104ce478c9ab8a9f0b9a422a8a5c45d1e49021e024808722961aac5018a690a42476c6f58a9f165a2d0c17793390d5208d43c287911fa60c528a5c69125b92f2e5f586fc810f021c0008b4512b201241ba856b0aba079c596850714d2377447680eb105e256c0c98a430fb61fc459b814b0cea49b45e551338b0e430a587c25f20dd11b62b98c54810f280c2af8c1280932c94596846d00922b54043863d161e2cec534833d26a5012623680870ace105c3558aff22660d1c024914b073e01b28a5c00106f20d1c0f28049074649aa899c08715aa11b42b38afd0d561a443738fc914d20dec1bf909f85e208b45204f2781e24d4a773c7e10f952f6e1658fc888db11b4592464d9e4e12c45ed446d88da2b540438dc50c9a2f6c5908ee6a04b108c8e1807ea02b37343054ee79b8a19344928149168a2cec5968a9f0d360bd47738a410c5a4bb2773cdc50c7a0ddc1728fe7264a48b425a80c30c1a458415386b906fe094c997882e97b700046e285871fda4c447934b1f80020de42b3863d1b8a1b9c33a867715fe3f2437e862325fe150417481e9163e431c9c693a50cb911b65ed8ee708d9193600080ad013602ac3264fc38c7a3fb437e867f0cfa1acc2a390f126ad3d7e31e8fed0dfa0dfc3598b99153d3b9e797808698272d14596833d18252fd64938b2c97b7021c2b3840d15aa2b7c7978b231642148c31e8b4515fa2cec596869b17b618b4520837b0dce23b433a8bf5106e1bf42338ee69e5f18f42c39181232e3fb433f86b326ae43c49b94f2783e64bf2782d1330cca4702746c5212501395e22892969bbf14445bb496d92da2cea6a9c5d525ed311e1c092ba9803373497b4bfd8d362cb25fdc001260a329478243918596085c4279382810f2c940438adf07212fe6060819497ef0d14781439197d215745a18b370c7a45a45f5825307221a9459643918c7a45a42b886ab1f920dfc56a84bb02922fdc1c8834f0b9a1e8431187f524c52fde1788a6897d715ec7e1935697d300046fa87970386190c35885d5252e4b5c9de8eff109e116c87f8e6925ee4f0400d82e720621b8c80a865c96674d645f486588723204c1c8879d08a20d3c117c2530af5021e043822e904b175494b93bd1dfe209422d48898c324d62043cb370c7a249404386b10baa37d494b879726d23bfc1d08825805e464a043cb451686184431e8b45124a2a7c34e8b2517ee154c0a48087167620943168a411fce128c7938b2c810f2d0c4928a9f164a18f45fb8b450c324c0c9ac8659046a22245f580871d1908be1178b3688e3128c23843ed800218f432c93591b8a0fb431190290cfa3f22117cad515be2c9457e8b450976154c31e8bf7045e2d0c6fa92970f2e2ccc2b8845106fe18342948e57188d08be2a9869917b618441174bf7881e2d12117c63d0976154c6ef882f0f361f6c3f8829f08c614a42b886fd0cfa1acc9ab822f153d2f6e31e895902921fb44178bdb0c1a4d6432c82d517d24f0c54f4be980021acc89a90290df92f6e20786b897af18346314b33a7fa3bfc57a484f8cfe4b14820884e8f8f0ddc1f246db86e6427a0a4c1490da62d1a229c2672376169a1f8c50716650c9e36d86d91eb61ecc666414982921aac1f8915d064e18f48c08b3b164a140c5964327a296052435583f122ba3cbc31e8ae5230245a42b88a6916762c945018afd0db619a40788f5e82930fc48c88b21029203ac5a2866b0cc2354c5344149a3220fc48ae914b0daa4774372840d029214dc29a8523164247945fd8bf707d618f494b857b180233843ba848717f22fa422987c7064d05268c883f1164247748a590c31bea0fc48ae840d23221b5c36a863d0dfa0fb4291867d219214ec5eb8bf717fa30049ab8bf917b612343ba83e901a206a45f48327204a05228eed19107e22c848c883f10a462f5c5cd86e707e2452c1ba833ca32345748c891978ac6161c341867d0a8a186c8c05191a2ba452c1abc5630b0e18f4381935723020d5c61e43f1a2ba12fc2b2919709d64644208915d097e15948cb84eb23220fc431e8722a32345748cb90bb0a3e2d148ae84bf0aca465c27580412296467c3ea90bb0a021b6c36c8a4114d2087c5bb50239eb62664733c37f1ccd350600086ab0a3e159425f91590d263f2c8db868923e6152a12fc00104bd34060008565097e161c28e93731a823404811867d2321465e8ee800122ba45647e58565097e452c8cb854b06ba18a28cbc001229645748ac8fcb232d47ce1b08fc8a3bb4edc8ae519788b234f48c8c26b26ad350600085871a82401c8c0518f8c924d3a8c0c5870df93d7e2688f5f1331458e0fb84408c9b115c326515d8daa2cda7e1c5d926d13cbe8a5839b1f9200048ae91630b1616348a5839b280a0dc43408fc304d202bc0fa8f2ea2c745748a591630d0219f437a87c522cb1d343115163a01a452a8b0c0011e5a18f41f08ee50cb945768a5839b1fd9) (ReplayFast.packedGroup 6 0x157411984b926460424411840b080e1c6438a41d380920da45a381d316761c1e68c8b2c83a7021c0e942ad95a6346456841d3953e01241b48163168e2b540e98b2515fa25b415641d395aa2a7c0e98b46855b0bd476d88cf1dc62ce46b6882f107212343cd87b327524b547f882ad0e0d074e2b58b2515fa29a40f381d3141a14042e285711b4a3884921917501d604ec13f902d1481283634e8edb1bc225cc6a2882f107204ec075879b0f6640b48748a4083a705240e98ea30a02141c2e285711419074e34585510fda074a751c69d029215748e04b4780922d1a62ac38d1dc23eec40d857118aa4de24a6c577129938ae24187991a8315c462ac13b05b51d8628e8760980f15dc2414b4b8aca12fc5a5851d05624dfa5dad0bf16751c1e05c87069647083c8d64ad783da12ba550c55d135d2a560f68c83180e2ed248ad12711a913ee8298b3686d30da427d8a948ec315ac0f3819302c204c227dc369122a2b121b4cad7070213ec550409fa02a1d82024c049013e3e241b449e1854e3c2c7f24369813e01244f083690a3e350485d49e1813e0da4591809f0092147c1b486ab0ad237144a4491d9bca3ae21b4c09f009221b41b48049013e1aac62a89e11239315604f836918a9247648e863d1f920ecc04c82c51f153156355863d1f923a8c8b443918c7a0e447e44369809215a41b48693010e0df437349e18b2225fc0dd82da90871aac31e8fc922d2070c31e8dc51f922fac1658bfa86d30124943809f12b22bf456a8a0310762d0c1b48b3b039a29a4596884310da2a7a421c6a505e20e0411a8a9086d301249438a03013e146c43689e083f318f47e48fed0d0219f48b28368813f2d140fc8049013e210c444857f14020dc462a839b280a1a2c0a48a4110423cc45348f011803478454f488986e23e0a421c1f9009223c459b81f9013e0e6c80881c500921a4c6ff854d06e23e0c59d846d16590b1e31e86b10baa300494b41dd8c323c5c9ac409f813e15d402481f911e20b945f48888813f2b544ac868b03f201240a48a69013e2cec1638a030ab620fc7a18843166e12fc0ee856523be2a7a0eec6b3135a0d0457f85911e2e0772421d33b16590b1e6ca8048813f2b544ac868b03f201243498569165a1a6c7788a031e2607cc5a5851d0ae216342c585870b960b1c59b84b3194a2a7c25e9081013e38ac37f85cd10861332778c087009107e60fc8b4497eb15a428e93070cfe25260ea894883f307e45fa8c5506e615d2680c7970c3131560248f830c5a30b45204bf598aa07e40248149167615fc5fa8a02996715b48544c5580921a4c0fc8569210a2564680851d166e1f5c501855517fa07543088b430d622526938871283ab16340ea47d786ea32ca0fcc1f915f91efe6fa87d70f7d11b6285846c83f329a44a481f90aeb18b452041f98dba012494381f914062cec0e68b2d0a1631542b88f5e83f301249438a030dba2b542b4851d165a07e459b813d097a15d40758fcf0f0a1e347a187570a5638dc14c45758092147434985690dce4c1c27686830ae925260a489491de2290456a82f10092021c59d8b2d13a220bc3c391ec9de301240a492871293280c4a48b3b17eb156c5fa494995aa0bc434580490292147459681f90d362cdc2aa813d097a252477882530b9a4d5a803c6111685315659d8c5516593db631e86589c07380c297439187222faa163c39f0c6e0d0416383e29e031acc1a0897c9a0323240818d0097fb05245fe8a72965f42ec59b49e1809207e42b48ad512b22cb454f8b37165e12f41c08555027a15c44f04eada00e1bf20fcc569097e07e2500c56114013a8e0e191fd076528062ac8a009b3b026478047058d6219243824d9982960b72232c21f14d10f4e1e98f6c88c311946ce846108ba36626cecea308d2366a232cd9d1d5a1194752409f873e027c8c051478b1a1c020cbc56d2176139c27684c3098210440cb8041228d3d5696584ae996704042b681e70a3a06642e592ab20e92cf65638410965f1aac8039168832f065c2084969967a142c5974927a7e625a2414c6830d0e3d52043c56d19663014080851d03ce41d42e585c500820c944144049810e01241cd9405124e0d1c8c94927924e2c926bac2e92375347632a870298270e6ca0284af1a3a304c0ec8ddb21021bfa609c39b280a12bc68e81d92102304c6ba867d187546ee78b908124dd304e1cd8c1323ed021e0438b24a14f030403f4087810e2bf2591c6ab24e218f46e28c2d1f9245a41d690a6810f021c49386ab164601245348149185a3f24520837f0c5a0b5c3de50a78b2a026c96681d6800300048534eb980023ae2032c00100c926de00089b6a123000484850198002406252ec00114b9401e00090069f9700047e54c71800231c27b6c0011ed934f60008d3c8e6700043995193800247fa269c00109a51cbe000872e980f0004603497d800225f24c6c001131920ee000883a937300044dc471380021c4a320c0010c813ebe0008fae88ff000423f42c780020b1a0ebc00103ad2ba60008ae883bb00040ee519180024e7259fc001167d0b7600082dca303000497f516180024c227d6c0011f5942060009080999f00046674adb80022b6a1cbc001072d420e0009082a2bb0004952510f800249aa885c0012405269600089a4a03f000480f50ff8002)) (q (ReplayFast.packedGroup 6 0x33044918ca883eb07d484043dfa2a6134a0a1c5e30285071e0e38cbe81af035c1ef52d396fa2e1c2be8b96a5a333848869168889710242254c91992a321e6438c90a58f2c142838b0ca56b15844f94dc78202371a447d159111e15544ce50358d36142c81a430ba5be0c2c7e74f238a2a4a7c7918edca54b144c9b7529b8aba2a8a8c3d18715454a4636b8a86a50b08d45c251dd8ab229ca2c1c583203a4f140574a679706155450e4a6594ca144c2868a6a94cb299c2838a6496eb14542868b7487e347741f85281870237e40b293d2a4f71ac4937c0e50d112c0693d8b00a0eb0dd40434dc783ce15ac1bd819900ee301428e8dc720e949b600b811aa4d716fc168865ca18f16fc12082d125353c16316855d08123c12844d2ed14f90fe621883f909c92036347880c82131adc0844357a32e0d5a746c377218d3586780908889fb1a8427e4115811a045218dc4990635039634080e495d315ac746445386e6114a196c05b1ac1038619680e08dd71a84375486190c218921e3c55b078d2a762a98a9c83370b4c0cd47d380c22ba21fec4090fa509ce16a8272822b022c08a431b87fa0c6a8bec68f22f9226636b8898a35f156c8d74b3f9c7e2cfa8dfc409242a0a7c5b648298cfe20a25aac559237d039634380e526e50ad615a850d0a262d5281cc54f0ab62862581c3ad075640e2580cb031601499e080856d0eed49962b08a2681eb025c07a4bed897a15f45f640d7826e035c15b51f38ac247ca931c13b02e1497e0f98138a4b303c43e552538d361a7455540d78272035c09b4f8ba3963e2a925ca7d0a2229b2923c69d0d322af291cced522422a3a086d01d051e0092029c053021948a62ae855316b145e62ae8adca23344648bc50298d6e40a2912c55d16cd441e499910693cb15844f252218aba158450549e58ab2279290fc56113f148662b089e698270b946095047a08e0a8a705c55f01e2382a901c39707c147fe05f82a69dc73b8c85d51fd907e3b8442e83870b463ec2072c58701c940be81785c681cb03943804cc386f204040f28cc3032547ce2a98a189e0b47cc78251fb8f0a1e4479051f38cd2133a8f3c3bd07c13b9e98680f11dce1e328eec50d0a262d3a8e3c88d11161c3a8e1d0c1146146ee3c391e0a36307bc88751ad815247f24cfc4bd133d45fe1d786b30ad2438c28e87128c8f00fc0218198875f0ebc32391349e5715ac795432f863e0cbc09a507b8ad2128483d515586fa3e0a696c4b3096234b28a6c23d2546471a8a3c1cd253d3a460dd8e909ef348b47bc5047a08e0a9a1e7c37f079e3d9c91751278ae62e42269d3250ed2134c39f432985860ca20fbc09b015607da871c6b30762451a860d08d10721ecc417879b0706281c9078ff0a0a715a4349810103ce147404390750b960dd484292ab033137863178de0966718f45994afb95f63a82816c611170940a63089376a00f184458c4fdf96f62e2c42c8b629f173f445c14f5f8ab2499a78cc611172903d60ec83790ace053407a45d78bae3c0630a9006842f085c3134ef1896a3b9406483e28ed714740f9876a81eb03d49c64ee3897e159406ccd9701b2152a75cc6830a893a8e513807114a9166604b809b0b3139c604b92189c571a4c25f86889c3f4c844284de185aa196a6d2c3af015d35161d283a7015d305e81486588baf18ec2eb4c1185463f9415346018af229222ebcc110d6a18342eb905d0c01304630686b51ce245325a5c5bd0cb12ce69d584e6966b1a5c2a785771e4927de25f89f69653070c0574b118afa302257dd17f12b52be64d684a10c6d11b62a7846c95ef0bec1ca8e1f22012b4e3168af693d315544f44765872a1d92568c55f182d129617f84a4958b3b548758ff0941b0ea475049ff873e3c024fbc6931621033625c80f1019a1342112c5790a1608924f6c1cd12f315e4867496d86e64c724a9c13b249d233e17791e68e8f03ac9d14719a3c2290238ac553166d13ee16a927c855b04245a24275871a4bec2bb813d1e3221420e4cfb11c6e1c82084c109153e2d1c13a82ad0e2a072427d838d0a022cec6088b3714d2315485d8785236113ee8aa8ad283931c5408481c9153e2d1c13a8ad5071a2d2c59b855509f62cdc9278b2c8e2b042450142ada11a20bc416879b15aa0e349bc8c5509f509d61f88b47153e0424501908d105e1e1c592933914d10726084804906d2072454f8b470e2a09d41568afb14062cec0e6871884eb42346138275105e20b441c879b18aa1ecc9bc89ff027a2be46f48b348e2b2a7c02483690e2a2b5457e85010ad2280c38c81c50b8a15c41588979166e12fc9bf47198f3238ac27d4715a11a309c417882d0ae21e6c38c8c5526f227dc61385710ad21c5238cc569158a1c567db851d2181103e28e85690b8907260e483f1881e2c9215ac3f1165109d656289ed1fbe2b4a0e4c109153e1a740248369168e4234417882d0f361e4456a82f5103e4ea48a2936b062a069410082b5211a20e43d98c27245e12344178149164a280c57e93991f6e0f0c13a81c91559074e1bc856b03da3ecc3a389cf21c6070c0dd8717271a23dc7f1410983a6365408493d102122a7c5a38ad5211a20b4770840b967635dc5964109810e2a7c5a38ad5164a103c8a0895712a60e3417a869d0d1605248469145105e20b43c88315165a) (q (ReplayFast.packedGroup 6 0x12bc63086190009171e0368f5f0a9226ba23cc56708f203d22a4c06d03364ae42a481e5079d152690687632572066c07a8b570d7220bc3c388770a92162682d8b5d156d15262338b3481eb0ba407a93331e2e190433b91e6879f0de435b84af07ca18641e7419b9412066c78c902927f224ca0cdd20d220e28249fc899116ce05ae513895d150501b635b806d0c3235845e48f2a80db488403686b71ac24bc49e8406d8d6e152491081f3081a358430c8589230e4c0c03680ab0866066c60185bd02d5066e35b8d610aea2ff2036c619260607cc0cd84b3096216f400285c700da3c5a2e3c3712406453c373419b83e6066c2e3859d094219620cdcb4b0c7e197c78b806300da50140cd806a8b13358430c8d388a9315241f886b70c32358407a8379226e07cc2c489b90b0a33842db910f268e248a4dcc3790ac607cc89b80f50d6e18642e384b3096202bc4dc8f1705a6196a2c4c3790ac62ffc37345498d6e18648c383f10d6e18646b08d390a9233842c285890b6e248c2b18bd51f2e0d325eac1f324063c5c7f0454983e6158c2e384b10a9202a4120816b800a09240958bbf17ce2f545ee816b17b115262a48f17260600122a4c06300ce1522901c3711e2e480a8c3d0a70846197a883d1870d7620bc3c3924b23c24e145274b5da24229f25abcb57241a1ae441787db27f62d7488353fb8d7220bc3ed8a89053e21da9fcca890c5a293c5158c7f13a91d860808760a7ef0dd48f153f3815e07c409853ef9e2a01923ebc7d7010d4fa61bf82d5007138de6048e3725794f7e8208622909f213c3114f8d815a3e329eec0351945409e1bc8341204d0ce6341833881bf391c880912b01bd2de61a0873e82730d0408081e502712d068fa8b791681037e06f8334a05f15a481753d9836e27aa434c34110d12de62868b78a3cf115c311497d873e1acc4be4da78ab226ba63ac62d135d25760788da712ba1ae2425c37705ca4f0c640819104c6212c67c8c75012e44bc8f353d1935e0ad292ac0f124aa4ce2985c235043e01c46b74f7d8d3a3df48f049e58d7620bc3c391e123da27943358a729aeb44b48f04d1d87360dc40fc41f59aea4c2c2c68d1c83c307840fa51178fbe445a5aec669099e2d72430c26710c14f2e26f83690842014a9e2c6e505554f0e9f880410fa928060a48a01125d4eee0de80aea773077c0f88640a033087c9f3435da6122b6c80c835d0a9504d609c81350366046a392c6610e494ed62b09116a75744ac94c42599fb220b434b86d304b229cc9d18233274f18b45184233871a08ca9d2d2b924ca2bcc9488ac084b347cc95a922118aa4862119cfd9105a1e44417879b10662354246869722820bd49d48315046618b412c53a38c5a28ca9cec5630a8d4e6e3068b229ecf0b547b346058c764b5c3029296a733196c266911308494e466a98eff252d3c4603a8f10a71b2074328817ca713102479a53858a2229129bfc3b11b494c66040807f002e4c62980c63d260215ea97fc6190cb532ee2ec863d25fe15ea01ac03519754c8631e86b124bb175404f4287850e497459346f98df21bec5fd4bcb84ce4c845e5537d804a056a9bbca9d0b51193e1d0864ea2871a7417a914285bf026416f82cb208d2bd6358864926ee2bd293dc4bf232e49ea9bbd3011e254c7e31e8fc91fda19f498f537384a61e9297bc1cd0f3146c64f392f7151d42464be83a315fe46c4848536b971a28940e68b1aa6c708fc107821326ad4d6e31e857b0c4619f45ed534f819212d29a6c11b02613b6676c9306a07304f478e4a67a072299a98dc649279237d49158263263525964b28d0c97b72f6c834533f8d421a7c5bd4a97952e2d1299ac113172d41a631e90691f914cbe5658aed039a27ca991cb7d16ca21645c644eb8d06176420884eaa5eb0fb41c892f5264319f49ab531d830e239c2e5531b8b1a0eca98cc09702b14c5e31286270bb2116a989d3f1007a1f52834d0690df94c4637a93690c454c3e3208624a5e34bc42ba5309806211644c653018a6a1bf297fd36908b61c0c05580b0a5fb1a6c34c8b7aa55f456495752f9949a275499d8a48a5ef2acc99d8aaaa5eb18f49ac8659259e00bc48743918c7a0e4437e4d6d85ea0e046b64ee3a36e3b8a95cc62d14a94abe12f8e2a848702b412152a9a38224cc81dc6d517113e46886939f0cb1229686492b9005e229273cca9708123e4262dc1b318190ede1db843288834aa422044c582a6159c26284590a952b26056903a8bc3178c2f08e78880319fc33e8400914b176495744df914a137a545c6a30de2316c42948a5914a0e345458ac8a42f1b4c90b4f918c1e2d8a5aec6d30daa2d727b3cf671f214bc678f85131511458e04d80ab22c54b9e9f782a2952f10245b24a898c5a2912270c4e1152e0e0c1c38a88a57310d48ab90c9015a085a957d2af0c45481656d92af0e453fe6016856508b2365a7b1c6d50dae2baa747cff9171134ce90285469a2b1b5c5794923881a248a687c0970779112601792ce888b345422284470892343a40ed2b91d1e207268ac4451a2a110c6994d2f9ec60f82222cd111a5e111469c52d98ada1032591c63b252e2c8c96b4d538c76354a96ac63b013d0f7e1ef89ce998f15a47894cb9997610e465c4143828632ec2f08cc6997f1894313806704bd248e60182ac89a7) (ReplayFast.packedGroup 6 0x1bfc7f686810cea3cb42c887c525e90e7e001860d18c635820f0c2671a461c9a09cc13900da32040f0839f135a2be41d793d92021078603681390322320431e86b70396083c7f3932501861ca40f0861883eb1adc30c41e18baa39a20e5d1530396191432181e12022460425986190ed1072e8a982e51fce4c947ed84b1230234020c3c2c71f923fb433a85870c324bd209cc06d124a04e40368d1d234a07d40c3869d14624e4c547862d1131061e8d281f5030e469453989e50395061e8d281f52746061c35d82f1105e20d475487870fe21f0c07582c723da29445278a4925f242dc2018b0b009107d65158a5b14be18b494841cb8dae28ca09cc06d0d6e24946e2863d204a027c09c82c7039615a47c192ff07b20f340fa41cb858e48840df9221079e4d8c0e543cf93ce2a8c7738aaa839748840e589d5141628442838f7c8397072c7738a4526162d8a0e5ca4926162dea0dfc9f315ba2b8c283895c830f4e8c35d82f1105e1e1c8f681ca82731adc036809f0c7a409451589db00e204e43498f83030e49ec5f44187924a296c31e936314fe4bfc11a83d51af504e60368925240e29d48d08a6d0a0e1ae441787db0f96485419e409f8c7a37141cd8fed2456162c2c681dc80db027c03686b70c1a4c9407ac63b1ac1027e04f80f500da04e45c791a305ca0644640807304a601a45798187144e36545b385110d7e1524417837f0f36415a0c3cc7f16ce23c45c4813d1f3e1e743d088310eae1fd435f86bb02e219942d188148273027c036837705ca06446408f8300e6098c5b3855d03e60f3c434901102d6061c1de8501037e04c204fc58900da064404f813905ca0794813901106fe0b2c1de88330c5e48b432e45bd84ce4fc49e19313002e006c85b81ed0d0a4df485641ed8b4e3fec22d409f8b12027c7ec8837100e20bc3f8879b0f0e46944d780f500da32040c8825304c602fc1a0818703da415442585bd216e46c49d489f315d62b8c2858b4a8b7b07b42de8c7f13e64ea44f345bd95ba4ea4551409f80da32048a9819105ca0ddc35b81f310d24044107837f059620cc317865d0cb6239c6968619026217542de86e70cea027a0c3c18720ce343c80843cf86ee21a41e740f581ea2a0a2fac3410ec9162603682e500e5114e1338453280625b424d8d98879f28fc2b583771f662b5c03982a3059630e41de906b27a90e3e9d9913d166904e60c882e506ee04e456b837f05960e7446a85830ae212c438b43198c5e25b212cc693198d03d603680f50c1a1844992863b14fd03d603680f5068202fe640819105ca1cfc4e783df253202fc4d2912b0bea30ea0f6cab727522bb207ac1ed14fa01b452d80f51b4d07b60368a5b01ea07b434985691bfe4d9404389da83db01b452d80f5154229b209cc56b03da0ddc0c89011139e0dfc61c906b122903d611982e500e6297a036c06d01ea4ae45418a55043e096418c838f23462ddc2808138871f03d403692b914aa2a0c10f825913720c665418b670aba0d045f08f2b1bbe2e3a12cc0f514aa2a0c10f92b924ca09645c791f516ed096603680f524ca09647518a551506087c18c83411ae50c66458842312aa3f1c03f90b7205d09665138a830bae2d9c15a895c81eb01b412c80f50b1203d435a85d71fb220bc3c386970da60c643168a73234247cc8f682ed0baa38aa07ac38f116e1ad41a081e5204e1d9407a9390871f175c7ec8837100e0e3c35a8a41079e1a4c94b85691bfe12b66e68d52871f27542b085d7095a28ac35b8a4525e2257212cc06d04b20e3c2c4cd950b110e3e03682590b121a4c2eb8fd9105e1e1c34b86d30d1618b41c78a730ad246849598dff256916262eb8fd9105e1e1c18c862d135e48a49ed9179256615745364479872a24b212cc6b70c3209621e7ca4f0a2a18047a74259948229442eb8a491f2210841a08eaa80db01b49cd806d079e22243c18fd9105e1e1c34b86d304b218b48ee858884b32d5c34982590ada11e25abca4f1fb220c41b886930dce175494b863b25ae15942288eff041e2934851860a91131e0c1e78f5f18ea3f6441b8a4f148a290461f8a48879f0f3c3c1ca830c832b0480c8a54879f19041e744ada6ca275223cc6e71bfe0de412c43cf88f20f3a145ce39051511e67ec882f0f0e18b44d7855d2536478453643cf879e28c4522855d135e1a5c35b823327464bc42ba847908124fea1e7cfd9105e1e1c0e58319a44231d20e5ca451456275499c8a3080db1adc6b0920d00da2a0c5608d7514a901b618c806d111248340e5934b1986096218cc31900da1a4c12c83790ada04040f2819321e604c42808bbf079d0c66036888906324d2a1c7d1a50fd90c6690681cb8a9a15b42b289af10ee18b44d78fd9106e201c41687911dc220bc3f8878713aa293c5188a51145622d479f8577276608d475982ef01da0afc1c7863106322d2c2858783039612b42d64b4b966a42fc22f816510f1248e28a8f4e911301b4444806d1372248c9d24a09a0aa2a0a4dcc1011a35248e03686418ad21a4c6ff808704b1066e5189141146501b6036819b1e3240a4846882f0f0e18445288a7f23c22af20cdc06d241a441c0cd45c79a4e42fa2a4c1e5095d11e60a98c7d266615c433d88d506fe4d020cdc06d03361adc2a485c7124611e432049239ebe40ec497464183ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a5c35d882f0fe21b741cc862f0a3a3b8c57584bd0a52114431186831f964c1a1e7c82d1dc220bc3cd89db142227cc96f8b11181204ec5548a1882131a5c04f85d70d7620e43d9882d1dc21b7431680e50b3e06fc1c18efb18123fc441981a301720acc24691c7046629d453690590e3903962eb806d13f22c3451d8a6110d2161458e8acb05e21a6c75486bb039603ac4178b050fe223249838b13096e2a92051c50b1fe9027e084806d0c5a1b7404f80a301ca16f43328a2b149e29245ea81cd08da433c43b824b8ae215947e140e580da494c072860d0006092c1e788150d7a2ffc56b8b4b16ee27445c78c631dfa2e2a5a5caab13a22ada56bca7513a229f240ac82f106e20e43c3879b100e1ecc40a84fb169633245b783811c6637e227dc8390f6620dc4038ad6879f494c3748055079e1af428084fb17fa0bbc5ff8b7718ba1e143d48cc9120603ac0b290bb1f16388262ecee10f221baa5bbcb7716e52ffe576850b15c52ff653a8d1914f913ee5558d19156d0f3e02a86e9105a20e41e78ee10f663d5c4818f8b18aa4cba125c9db143a457c4f38a1113e627444b9838110721ecc12583c281cb01b492986bb105a20dc41c8791100e1ecc07284fb102a494c35d88390f6620dc403882f0f362b5c7868b4b25022dbe576871715c52d2e0598f5b171d2b5e53a8a8314131c5c53e481595562adc56087178a16408a27dc0551cea3744119932e81cb494c4ed89e713e64f9c1c09329048a1c6a051c09f021218b42b480e50b7a28ac5188a490a3a028c30685750c1e14345288c0b252e109407591b70b2e13b2051c7631e1a03ac4648bf510ee4ae42be80a281cb2ffc0724233905e20e43c3879b0f660c2a117c82d10723b843d986f11bc20f0a072c06d24a6039436e86bb105e1e6c3f884fb045e01b492986bb105e1e6c3c385690466140438b83811dae37e49e98253038a05942e28a091dc62faa38bcae30a1a2d1a119d2530d7620bc3cd878704663cbc31e87171bf22dbc09e8f0d14f11c5e3c392530db21a2c52f8aeb15c6415417784bd01d6208c98385cd109d08be52d8aab15822a3c79782f1156612f409e852f06aa114411744fb8ad2015473a88d5038a4b821e7c8390f6620bc3cd878714b60c2c54740e58b3e132c4ed89e70cca2d2c2de86bb27ce3c344f98839006e0e048a187b327a61c5c1e1409f80da0424929862d0a56027c88c8b570d7a20bc416883710723b8440387b301ca4dbc5ae8b4f16be47248118b6681cb446492986d90d1628744f38a111416472417784b9144e208c31e8c2d0b9a27cc9b98624813f1b7431681090a562ff404f8c2b0c1a494c35b83cf01ca13ec1cf82b489f71adc35e882f0f0e1e6c1cf823395e62dbc50440e5879e494c02a83f10d7a48bc41c862f0cb61ecc27d409f8a5601b436e823302d6205462e8ad701ca027a62ed2530d7620e43d9882d0f2220bc3cd83cf037e0e046fc9329078a05947868c3f846a29fa0b5cb67056a05aa119c52b046630ae1b98af884671b741e78233037f06fc52f43cf94b60f3c5474bfda4a628445058b4b0d7620bc3ed9215140514ae3328a8914562b44524410980da494c31689f9161a2a6c51d8bfd0b7a2b2c2958b1513a220bc41688370fe23b84403933b1aee2c4c58e85651f8615c449181088a5714ac5ffc615021114ae5308acb0dba1aec786882f01d61fc498388c9096e2c4c09e852b108a15c41bf8fed01652ff603689f9160a4b1c36e90ef14c12fee3698d1497bb2a1c2c486d501d62f6685d8b888a931a2c50e89e7144e15244994bd5949e4ae451881cd231230dc7db80eb0aee140485d8876977f3c3490c85888c0326bc5b3860115052dde0e682ef0d3a0e0454882470f112d765518c7f156d2d5e53e8a6d14b63744925869d23722e647db857106fe3fb45414b4b8c2a280a57cc07315ae007c46b4ad7813e4fc4342801b03d92a862de8aca93cb438c35990810dfa44d42c58da48e4b1a2c3d587ad0e4a1fb24dcd1590d66175c1d7863d1f922bfc1bf83b1203a02bc32e80c3054a3b8c1298501254d26b636e869b0a161c6c7ba8f2490971acc425458585f6027e3ea93f1215a405c039809f002e06ec0ad93af1ff6161422b8eb8922b418495c48698d66438c31e8dc510d122de80b917b00e5222634984bf232e49ba434c3af17f61bf2425c693276e0e42412c5dd0c3120568c7931a8fa74b5c10793208f97094c94a47838d3a1a2c3f687ab070e3d9c93e472981d64c1a393ccbb26ad1c162b8837f0e0911c631e83ed0cb211442384717817247e22a3c6830a8d1c4e3168a4e8ccb18b44ea460181e2162666f86610cd63aa210cc5db0431161e25f8ff886371a0c18d41c98da607222a4c6d323f9112631d882487b31a3c71d43a38daa44e2140c3831dd107560ea8712832f0dec0cb41dd8aaa380a0ebc6dd0501072e2af8ee6819b157c06641398d42317204fc0c10fa501b603683d502721adc04f82e522a630ac2a483a3074242040eb93250d62186204fc06d0c7a027a0c3d08914e9027e04f806d07aa04e435b83cd163e061c1cd8be90c31061e58f83790a921bfc7f681f90cfa4c442248bea813f01b41ea8139190615ac1bc86b70396027c3738187058e19d41d1930503b90f5630683cd87da4d6431e82e505c20ba432c8faf0746) (ReplayFast.packedGroup 6 0x39404f91a50212055c2eb81bf0d3629cc36a89af02d6289c1ab8b88837f027c03680e5234a04240ab85d714221c945b98f5b06fe26bc9f08b7e830f175c53a8a7d1ba21a6c2859035206e264436b85711506430c52f41578bae2c3458a850b206a264436b8b1d20c22b2a084c0e5234a04240df81870396055c36986d5170628645c481cd0a160c9c73390ce82af494c8d2809f0d1620844138cd314e64bb48e08f310fa218345af8ab70a02332417780eb02ae2e3c31e847108da08a20e5c187037e042492980e5234a027c0e586d304962b4412a831706ae0e7c2868148873f183453788ed01d620bc85b87cf080611c21abc6d3234a027c5fd8b8f0b7a07342858a55219e22e46a091ae862f027c07291a50212061c92981bf03961b4c1258ad104aa19ac36b86bb177e20bc41b80eb0f0e201c85d83070a022d1c8a38aed0b7a416a12ad11916ba2d9c5af8ccd1db61ecc41b88072045092e04f80e5234a494c08481bf030e072c8af89e70a9225cc36b89f3185a02520e5c68b1042334c97691c11e622d7c8d38ab6830f06fc036810901ca469404f818716ae29f46e886d30daa433c541824b14f106fe08480e5234a027c3458b7314222aac53a8c7f039a2d3c66c8b7f037e18340e58b6d0daa181c16a9358839728448d2809f0aca12fc8ef86d715c616f4524807123ae03ac85d90b711622f3c0968bd0837f28449298b73155631fc5a781cd234a027c54386bb177e1b5441b80eb16da201c85d8501253e2802084c06d01ca469404f89f9161a298458a92ed0a16274463f86d50dae29bc4178b0516262b2c07587cf0b7a42dc51d840324620952072c1cb037e48848f980e524ca1acc44440e5837e158407281cb0bae284434d86bb24420f3c349888f23e6042446b41bf8396175c2cf809f135e0c5c1ab869b14e61b5436b839f0b122b4407583a3037e26748bf8b58837f1acc2eb9133111206fa1d1c9af0c024dc45ec439f950629e48998a5e86af175c4d7868b16fe262453a86b30b12279407580f1169e147446481f10ad20f442768ead16da172c25b84030ae21b541d184a302d225aa18bc5d7135e2844513869b14e61b5436b8a19226627ca10cc3010431072e0e5835700da0c5c2958ad10ac2494c04f839f0b0a183400186651e5e318c5a3860f23e21b545c246658b3e4dc45b38b471e32143494b91b725511616036859f150e2efc36a80eb0b0a37147978b5917ea3d8a2c2c60126e22f721cfd2530d6e2b047978ab30daa0e7c539452b8ac2494c036809f16fe2aac1778f2f0c7a2db423686d52156484c3db850101d60f445a74357862e072c2b0806d24a6027c53a8a831e5e29e436a91c10a1a29a218bc1cb0ac2039404f86d3062e0d5c8f884fb935e18343698783153d0d5e36989af0c1a1e0c55543178da626bc306878314b5072e03680e513b6279c50881cb23e60c5c7979264862f47cc91082ef070e23240758c0b199231743c241cb93ce0bbc50892530b3e027c0ab8a27039627cc18b84fb144d0c5e54386d506ae28620e5c2ef0d161b5c44c83810f7a1f343f69213006e3ec405c879323f20c5a0abc68b0da624cc1c38c5d107d03960368a6101ca175c0368b0d0d3627e490f809f26ca072c58e86b31112444458940e580da27e4530921f013e2a6c0728b1d02ae28ec27d81cb25222a8227dc6b7073d11b6341884e82af01b404f921f01ca2c7458686b704de055c27d860d153629844fc921f127e3cbc2368c63160a2c0457e8e7924a913ee036809f243e2c344fc8a6115360bbc34d81cb14e63aa436a80eb11922c4a236c569127e18f428e8bf51292040c07d8fcb0cfe32fc31190d104d62b6a0e5cb05258e25720abc9f914c22b2c1be81cb1f062c12072cb0d1266143457e409f813e18b403680e502ae11b427d82fb0bae24542de8073202e44649f444fb947630b458e446d80da175c17d846d1fb220e43d988b70dba199452789ed149111b65868a3b162a405c285857921c9055e04f80e500da1b742eb815708da13ec29585850e3a1a6c56886bb105e20dc41c879b100e1ecc40a884b12421acc03683af13723f24393837f1d29248634d86bb106e201c5c781cd0a164a7c5a3484b96de2bca40ac16b2232408c5af471d95c62dfc5b986b318fe07347e48b4f06fe26e4764813d16d9161603686dd013e175c072815708da4fe41be884b257114ae2eb8a1d1422289c359863d1f921bf41bf8571135913ee4ed84fb15ad11b67ec882d1dc211b42958233265e2bb44bc8ae28a57297c1c18bfc88db28741aeca11139627ca0abc9f9161a298458a8acb0d36142c35c882f106e1f6c3f8880724b24cec5828b130aca0d7458e8fc30ae2055a1aec57902af248c57e40e5813e03942c28915013e175c7ec882d1dc220bc3f880e50dba18b42c28763149214ac7c1851d021221dc25e857d23d614a431784510c461a0c7e583d0821314742b484bf02ae433459c8fbf06b9039604f80e5021218b42eb86dd00da11b48aa871d10d22a0c5bf82f10d363aa435d80eb105e2324983879b0fe22e2425b8683027a14bc1aa845104a618a238ec869144d11b62eb86dd0a5621a40b54109a74621a457940e58d2e027c2eb86bb10721ecc4168ee10dba18b407281090ad211b428e8e3688db2b8c236857d15d61474771446d9242)) (q (ReplayFast.packedGroup 6 0x493a680c0f116bd33a610d809e99b7336c3638ce8860b38ac6f28fbf060906fe0df8dbe8c9b19347974b0fa1022c3a67dd0790c45338e56391b2978f18ec5e346458c8a42042c89190922303c44884cdf88122cb2380c70101c21a22303c2ef0c0d250e2048942994b1084282938898fb444c32c4c3b8b1a0ebc65244619b9a1182581c69f22d92a662b08f8092bb4b3461d485b94aa087c54147e998c62f8233dc67b06b61b9a3a2c09520b607345ab47218abe2572198c33108f51a960a98567210a47946ed867b003e2bfc63e93431606216c788865c83431a842bc84b90a061b4c3468dd515321a9442092170e42068405d87e909020afc3a284fe99bb4c5c564896c99b308d465a4cd3a59a1c2c80f4ccd8afa2c4a663c0f11439330e03b82a699774cac67d4ca7a606394264cc38312d51c26347870893bf159c4ef4c89907625f2642c56b013d320e2dd900e985f03dc6178d0a98eb0dcc82740138a82004c016936898db12d4626c56908192ca62928596820f43440834a0185de47ec6644357a2920d5a143c37505f6054c750836d06fe094c14349df82a61b6a4dbc5d711a90196845806520250f6625d80f107b125362b493b087b70f6c6688626925b1a140fc835f26ad1ef634786d70dbe1e8c44c821b0f7a415c16a825321cd24463468c98872f0b941bb8769264a12541cb80c313bd20562a78c4c88f318641e643698d460e344a642d38c5a1a3c41042998d1e37220d9c5c30ad606cc04f82990b9106ce2e481b3053345249dc41b38b86158c2b5854d0dca43542e481c503662a5c5128a81170e2d9425d80f109aa24443f18a530eb20a6457c8af08367170c37285c90366400c32f86d108f203120d9c92d165a194c82485c90b862a846f5856321aa06cc1698815136e00d20d9c5c90b8624b437283690365205650086af10290da602481f323b60da471f93b8806b00d426941b38ca617245508deb09de06cc60a802b254617244dbc123253113be2778dee925b2a8486a840d02f911e66fe93b887c3192c52f434d89262ca20e3c1c719810ba6292859281bf037c723826922020dc41ca834d0c3e0f8417489b70be90f8632e8fad07c1037e23c834d072a115c06f434d872a24b41b88e4704d60bec94b88cf072a0d341a08336869b391c17d8269069a4404311863f18ea055463680ae98eb0e5406fc34101bd2f9e1138c6317cd31b60f785f498c74e545294c4fa0e2344a625d20f0e35312636f918d14e51c7635783430e3a3dba4e5c9cb165931062bc8b2c90371a8c18a929310352ffe16b821f11892f7617782351e5247825edc235049b478416b824c97b34d244e54bd5843601b25e8c63d1e91263611a824d23c108361c68c5684170dc413382e5032227d460885af062e00fc106820b131a3fec8b341ed862e07b25e7d0ed1dd52f1e2ea92971b9a32125dfc68f14d12dde6548ca7087a328a5bac51f1bd50c2e3d9878f0f460c2a5b7c51d21a92d861b9826720c92d762bc8c2096af298410f8a3a9697185c5914b3f948a087c536498999e233dc2938c6c903b26247c58b7e8877111481e881c864f322421d8c8a83c30dcc1cd832703c12c466c5859c8f9719bc3e5866295ef215c4e54adb8ca60922493c9271e1d1d76080907503ce1d7256bc10127612b4e7df90f695531754312828f044d2a9604c809707652a862fb910c86c30d8487d49899f163a3a01ac9891542091401a84f518952a8665184f5189106de0da81b712fd26264c484f5189d13be2778df0850f0b5c1434a6f931210e466e4a018b7e17e432e49ed9e2a403a4f5c20f0b7e0a924dcc3ff08b526b604c906c932310f46714989806a397a4becc6105a23d224bccce1221a1bf24b5c5d7106525a616b8ad292672e5c99a903315e124862bc8a10922b27ac15548cfa2564afc1b348b9a3fe411a458c4212711223e2af9258911318b42af92150812445a29ec53d0b29072e07881cb1e8a379a427c5090c5a12a43524733892e1cca425c6d32075209e5a38577166d205640a823c9027289c4098a82902b487423d481381e22d9a3e6c267202e0f1c1bf88570de51ede17886a10ab61b4c09e84bd220a4cec31787f30fee204c3d185cd2689037e06f86b515ed1e0e1bd93548ecb0ddc4be47258da63752303c5050c0d1c7617d839527d61d92352c6d325d1199670f8d288c970bec80b460789721a9440746018952489a2c4c4b120f61972256c5650959161628f8f6e8a930bec1d490168a571acc82f8390895b12fc699447182ca3a7a229c4ad252d0f3e5ba8968874716bc1eb4151a79218a432592c481f3005c0a880f91c350e7e3068b231ac108a633f8683045103fe07f803086af0c5c638432788a627d218bc02f188109567e78bc7266d00060a98567214223dc000415782ae333a125c22700d908a65ed9356839704f45b041bf9b0217ac6d741879d7617ac73f416ba78e083c686415784d62cfa084c69d119e027a072c267208d027e03680e5013e469408481570bae06fc34d86bb106e201c53986d70daa1c940b581cb030e1c5c5c1418780da03948d281090bae027c0ab8187135e1c940df869b0d7620dc4038a730dae05ac0e58ad1102a162407590bb0a02408c04f80e5234a04242eb81bf0d3629cc36b816b0d66417c57641cb8d66417c4f9416b80da) (q (ReplayFast.packedGroup 6 0x17142e486572261281654a8e6314fe2c5c54a8e631e06281406b8a76940b2c5c5028e63152a2d8a502cafd162e284c54a8e6301e2035c5028601143d29de51480f116d1287e6808a1e94272a540758e6314262b7c5a84a139cc62a5453b80f101ae284a58bc0eb15bd2a5673186d11ede2a542fc8775047e00640158cbe952b336454a43dd98c216fc1ee4afd81d6497a06bcf6f06f2079406b4a959ede296c0758a9515bf1b3433f84e91bca3dbc09a4a959ede2a8c7b78aab15be3dbc07280f113ce2a543008ab695bf3c0c7b78ac095af296c07889e695ab2dfc5718383161924ce5be8933170d2a7e10f8a4894d3039428a8a68953b1acc1b991e50752478c86181bd27de1bfa539c50d16fd29a68d580e494833f3c5764a03897e42dc637854a93fb3194635824518cd17de2fb89eb80fa45a24e5c245194125669688c2492af0bbc921838722ea091440d48439daa2bb2414c37b2329209e1778f3d199111c623890bc8b0f175c35d41cb93fa072a24ac94109290c9e1938c9482eb156c3f187e10fb61d64420880302e9040e08180fb0b0e457495746db86ea15b40a986db244507060e0813087b31b541ec48159c02332233cc67910511ef61bd8cc28ec312ac4f546018812180219cc67d067103a617f80e880d701ac987471986f63c4238ac62d27691be632688428b0b031c64145838aa23c222bac55125e506960d2938e89f715b456b436183760d82232c5131e09106e83a87608817163437c439786f234ba19ec6d517d90ce633b8338862b0dec2c1427f8abe495213ec0f1097604f44f49211047108c629091db08821712106c55b04fa09fc8ec41d38ca227b437e41a1a33e10420a4c68b18910396072831503a62b7c0a481a10f1e15d436f41a194d2068454f80e50e3106860d0820d15f9068611880e5168e0c540e98b2512ae15d419e8b3b03422cb219ec231153e2d1c18a81d315be03940a485750fda20bc19e91db16890cf62eb8fd884630c54072857504610c560e9855d164908c65a3838701ca29040e98adf0292466a0e9cb4704622bf418a8a9f070e1a8c07281d314063f0419e8b45072e2f5459d43978aea15a428d8bbf03910cf60e98fc101ca15d45a3823115fa0c5427d41d383a615fc56a4315862a21b45a243158bae2d1c7ec88310d2e1a2c0728a410d26074c56a81490aea2a645398eb71406156459b837511ae2cea118c1d315aa0dc47c180e5148229a42ba8bbf02922cec2ac86df0f1e083460040e583a62b544ac80e515fa08c45a282ad8416446a118c0e515fa074c56a895905ca0dcc133823106023042118c7b50d6e405c30c839681cb29a40e98ad501ca2a7c5a3838705de1ed45a192890f2a08c43d68f7a8463099c1b980731822086c83b8fd481cb08340728afc841b074c06f8ad481cb08340e98ad505f62d1486c80e4841b08345a181d315aa0bec1b9869104622cec96e88d715f2099c856909902b716bc0ad423183a62b541b9904f05f6099c80b90ad06fe08c442b87b3078e0f0c50182d5030a27d2118cb47222a3cfc3178b370a76189a106c1d30f6a2b520e9ca6902921a3c38a82ad0d220cf40e98a9f041a2bf41a18f6f1722140476a878d1e62201c1188575104108c65a382e5139e4ccc7d981c5176a2cda106c2ad03a62a7c357833d0e2a2d1c1c192bb14820dec3de9355166e39049438b3b164a209c1a292450d9a2cb420d8501153a20520e9cb47071a102c57e81d30f0a3b5410d820d0f261e6c82b825303221192106c1d30f0a3b5410d840b15fa2d1c1c686a3055a0bc418a8231043e08345208b4305ca185c00241d388162bf45a3830f067a0ab41a580491dc22cb46bb8b3b068e074a205c33d055a102c5a3830f067a0d2c42888570f0e1e6c3d992391dae3fc410d90e9162d102e5a3885d0ae2122c205433d855a2d1c501858515fa0c2c42b89cb067a2a7a4e5cb4723b6272c59d433d968e161457e8a030616215c156885d0ae231043cc8ce7027a03ac597833c988307140e68b3b0a4217146f58563168640e459b4585855a310476a87850f220bc46258f6f0a0216145018b25019a2cb2625c2ad168e2a7c1068b4b168531062328b9104360b940c8820f068e4a625c8c21b12820d0c30b821f14820b949d58190855b0d2c5a38b45055a175c946821b013e2d1c5a2834b055a175c946821b172201b457e446588ca29025c8cb47168a1a5c1a582ad0bae1aec41c87b3105e1e6c946821b07063abc7f88c4b162f094c16a8b908e2b0d2c5a38b1715fa0e0c38a8b45055a1a5c2eb86bb251a3abc38d82330436094c16a827114062e468738a408e2b2d1c58b8afd0706427c7e0837b26aa1c5258bc54d162e0ddc8278b1706962d1c5a282ad0d2e175c35d928d172220bc10d879b1d2a064258bc34b168e290458b854d0d221b9c1bc8fc0965f147c5974bd5988230da383c2451e4103962eb8b4706e620cc31793d715fa1c1c59d80e5148619dc83740e586e62d1c419862f0d2e1aec41c87b307860b547ed80e48e0f1c1c5a34b91968e0e3454f8a690bae2f549464b17968a0ab42eb821f25192ae655c8b91070e2c5a24ad3250ed212548a989ad245a3b94808863d072e0ef2691cd5915d91d961a1876485e704f417990b49a2b0ec480e4d0f8c76175430b939886930d2466c4d0d871a) (ReplayFast.packedGroup 6 0x35fc6de85eb1b59037600588db01ba0dd48ed8087091615c414b8b43123d0a5e02d805f00ba228445188a7113e227439c86a90f424a743fa88bd191a193445441d1913a1a8c94e41bf921a239490d892a8017002c4e1808f8a42035a041cef3191901fe64687ef1a25002e02b805b00be016403f89ab037e268414b8975191a1fcc3fb8f310eb20b34494837100160e6c4ff88e11212344c44a91e10bf622ea005c07f135606fc4e9898f135601fc0df82e100be016c4d0829712ea32343f888030fee1d643f987e70fba12ec2a783bf0106002c047808b00b2140c88286a11a4a251c62190bd09fa475421b88e11a2607443af87b91f52109c40b85e719350b3602f805b00fe26ac0df89a1052e25d464687f70f460b32170c07f135606fc4d08573131d0b3639c88e0852f01fc4d581bf1342016c02f80591b2a225414b81dd097a263a14bc9ab00fe06fc4d0805f038a0a5c769898e852f01fc4d581bf052e274c47087f30fee3cc43d1873912520e6c2fa890923c2404445d429780fe26ac0df88e11342016c02f88790aee1fcc3fb87f51e621e8c42a87391252037c48486a325f61bbc1bf862f12da478445d40218fbe00820f1d0af0e7106fe06b8057068e147c0df88d312f6252c4b381e32326246c39c879d0fba48520f1c0d70a3e259c4a5897b0c02268a0dfc0d70a3e140402d805f11b606fc4b18cdf169906fe02b834701ae147c04087f70f461ce448f919306e21fc44018f5f0a02016c0df89770b8e493a0dfc573097a015c1a380d70a3e02043fb87a30e72247c8c983710eb21fcc3f38f5f0a02016c02c8d1324ae26ec7bb887512be4944924408180b6017c6468ed312c501fe02d80590a0a270c34880d700fe29f428f8981129e2d7c99988871a263d2c90a407f80fe1a44040911b266606fc44b88810c0221d20dfc5670aca21ea040c371276e02044b7855b01ae140402d805901e2344c3aa87dd09ae216466f408191c6232c4688601118d01fe3489333052e02044a082cd24ae1b2c03f89bb114a19f4266824103c6115c4dd805b00b201740df82e11aaa35e461c861f1de21962166c9410d224ccc06b805b00b201743628b23260626ec452918703c606fc1708d551af2150c16641bf9376078c02c805d1b1e187c0df42e180b2178c2f28db10c3e361a0f1c05f00b236dc6be4081852e1a4406b86c70d824ccc02d8059010201fc0f182cd1ab6131c3418c390a864d84311865307c50b369c582e1135a0b320f1c05900ba360a03fc955214e2c9403f4081a666016c02c805d0102360c98c8e0c81034ccc3ad808101520e74566938a81031d6c02d80590102078c19b8acd02b24e2c6ad842325c9020602d805927063a4c263801902b202046ad42978d224ccc06b837705ca12543638617139e1cfc45c81b522564a6402d80590b5e0a5c0ac8d5a8a0b016c02c89b30a0a238429f89290e721e7c3d087d10eae2c7c44a855b1a2605cc4ba80eb216e1c5434985651e2622ea38ac40300be1c5229fc371073614fc4c78863112a054c9418ddb06d6187c37f486391c2016c02c93b712ea03c48318d128a0b015c34886ab0a0a4ccc433886311361d9445f8b3b14ba230259dc55b00b6016402e82f506aa1e843ab8171038a3142431c6912666219c355805f1f0e23444658889118d14164318b3b168a156c5a28b4716861aac7c3805b00b2245c0788d131e9614125a3c6ab14b92d163558b4310de29761a38a5c96871ce4178879d1e6247b2431c6ab0d22015c9998b43168a218a5a1cf890ab6016c02c8b4702e62d0c3aa4b478d56015c07888a3168b0d1c1bb909096871f7479880d70a02015c66483090ce21344477876511451416355834714ba244c48b8505123126ce02d8059136629f459d8887168622bc1bb8561276e2d7c0788d131302253c3aa87dd0a092d0e53e8b3b110e035c280821f1f12016c02c8f5f16be03c46898d3b0ea92cee3489332966f24dc4a2864d12712cbe2bc89228db71b6c85b4b2d8a2a0122592cf9507c529065208a7c962f09941154afd87de46ca502c561242527862b6869311e20b946ff8a049323278415141c796ee071c12284d313224f7245cc2e51172273a502d25b1ea923f61c382c884cb00bc2ed826508810da655f8b8d170e2e5c1b48af0888b467411544418c4a3bbc31442cd859a19720c5c18b22610ef61038fe486b3353427a8dac85bf087c9f28a3326a62912156ca9f14e907ce1ac8f930889035e1a380d714ea0b7c36880d708821b3433e8e631ede07cc53e8579055a296c0728235084214247428ce11d150b7e06b8f0315050ab62fc87750c49035e36680d71e063dbc47e82ad044e03940f982df20b6087c67a850914910b7e36881f3088228143068e631e063dbc16f82ef046a4fd216fc0e515562b0455b84210af214247358ce11cd90ab61bb873f139e0ab40da82df07792b7e1bc92488a0b141488f4a9599723302121c431086600bc12144419cc63dbc55e8441152a07cc50286cd1cc63c0c5c58b7b172a15e456f8eb11ba643345d18fde95bf2dec5c58ac38a12039254ace63152a29442208a95044e398c0f98b8b043e0394732850916f52a5620683771ede413c514cde509c604d2509cb8115862da45148b490972157c28291708883398c53f41f39ede07cc22081f30da2)))) (q (q (ReplayFast.packedGroup 6 0x240df805b00ba4a74351890081cf016c02e81d1113d023600480b10ae2001c073808d02fd039e00388a1121a016c02e8184811b029c003808d0eb60024058849901ce1eac0858b2681cf016c02e879b216a247a053c007011a1d6c00480b10932251445e892b014e039c085c37f139a0812073c05b00ba3daa053c92b117a251402d890b07024de43cd87ab164d023600480070266001c02d805d011a22840c2890c811b002405880a700b60174073808d076a23941c38e0e811b016c02e808c81cf15c402d805d253a0e0c34f86a30d42383c1da81c307720b3c7068e05064604546eb40b180ba042c05880e700b2022c6c641bd868a3a6a0c2cc29118505fe02d805d1142227c45e929d0d42229a058c10b01624b5c4dd4117822e3a620b0c8e907062392099c8bd1256016c02e8c2911c502c62ee810b01ce002400390c9026602c40b089930116361c210895e82c3016c02e85790d3e24644b08934829b061482741338216039c00485dd2192022c02c805d1b0e17ac6bc81331fd63612099c5050dda251449583811215042e0738133091e1884003861f0d22053432d922d021626b4772826d1cb2424c01593550d5e1b040bf934c829b123c96780c9005e407c0a6890e8267188407380070c3e1a4497286590cba09b4015802f12ba1c2c79d928b021605fc10a86af0d821b0c08d813281cf039c30f8160837338c470485eb1c590586073800700b6016431081611ace06ec0c1416181ce001c3ad816103720b0488941b98cb6016c02c81b9037635440de8d650b4626aa0dec05b00b21b1c6ad41bb891e3ff20dcc0070d22016c02c8d0f1ed226ec8648d551ad217ac6af416181ce1884003805b00b205846b181838cba4b947ff416181ce188400389ab00b601642d2865d25ca3ffc79d8d5081cf016c02e8e1701ce060c70a869102c226aa0c1c48f262e18942b3854682c306e402d805d0b4a3da46fb40e780b6017470b849b0c5e06e400480070d22016c02e8f691bee02c42d28ffd1c2902c602d805d127226d457689610d3e343c4dd40099e661aac0048fc8811b0d1470640098012001c04680b10df6017402d8e190c4a016c02e85d50bb626ec8648e110bd64afc70240b1a4121aac348861f1e92070c29e9382811b002435580070d22023430f91691e921fe49c1408d8012022c3a6897f262a06ec28283b28013001c348800900f62f44003805b00be017470982cb0c7a085a045c69100f7060c96140098d561a4402f805900ba3624196800912fe3d24192861d210d0026355805900be01746c4832d0d224e0c16581bb0ff218f405840078d22017c02c805d059a1e0c0f681bd054e3624196800712fe45a4965836101ce1052003c337059a0a9c196805900be01746c481ed000e3684958872e800f017c1538059059a001c6dc878303da06f424e8db4800f0b3402c805f054e07b41968e911b421e0c0b08d4b037a36d417084f91b56443402c805f0012001c045808d0bba17fc6be831100f608da19bc78303da0b3415381bd1056016402f80ad065a05846a58db51f56368419b849f06b236aa19bc05f00b236d424e8db8854f06f40f68783059a1a4402c8337015a02ac904849b092e0ee4153836b02c243ec08586210d121abc35684d713761dd427e8296866f06f40f68783059a1a4419b81b9054e109c355897f06c226e2213c1b900b201747488d8500ba01640dc81611a8e363477f8d8706b313e417042a7859a06e40de81ed06f645a41ac8ff7054d0d6602c82cd00ba36440de91691b1a07b43c1849d1b090cde0de81ed0f060b3402c861f22d20cdc35786ad076a26ec864877506d60a5c0b0835886d706f48b481ed0f060b3402d80591ace35a424e8d5c866f187c19b435989fa135a19bc1bd22d207b43c182cd06f61a4402c8eff227e116c4dc802d0942058496584d705c213f45e98d4d1b5a36a41ac84f7066e0dac49c433780be156419b88010b5210dc21389a308ce3bd2213cd71084e252a27ec2e100b212746d884f91a9d135e02c8da31b3e352427c8981132615dc4bd44a1837a45a40f68783059a016c02c8d671ad212746ae8db31ab5127637682e1136a15cc4d141bd8f060b3402d805900ba12740de81c3065a355c30f8f490b2512763c181ed059a48d46e98691065a3e3c87d832500561a242ca805900be02b4250849d0baa135c4dd41ed859a016402f81ed00ba099c6c441ed84ce1e0c16681b9029614140f6836109fa4824564450580b201741a28d8289fb1a444dc89f50d5e1aac93f41ed8faa25b430d81ec89af1d0411e8d7c87c7078c471436b936a0e0c57642e1926a264c1c18918859b1e0c166805b00be247c4cd88db0e721e8494387f5191a25ba166c2e105990c0e856826706060dac1d68b0e85c30dec3528bca859b0b341bd928726aa0f8c4e489ab127a42b417d82e087c70dec9aa928700b6017c1f1892b134625dc64687f70f46131e39c88e287c70dec9aa928707c6266c213c05b00be21e43fb87a3084e125648687391185109e02d805f10f21fdc3d1805d216a245c7a3891287c7016c02f805d1272265c5768b5f1d0e42d21cec57d13010cde02d805d1f760cdc49b89a3216a246a19bcfbb1e86016c02f805d10f214bc847892a85c3016c480896f1662266a166c185082d037672080dc852f) (ReplayFast.packedGroup 6 0x17c02c808d0ad2146c8428ead0ae203743fb852d1106234c48d873903c61e84075875702e2071404140dd811a270c3488569210a0084003800b00b61d643d1849501ba1ce46fc91db117d037602d805910de05c40b981c5014d023602d805f011a1d543a88f311e8603744e18021000e220c469896701e23324073d1db11e90236010800700b60164073808d1106234c689896681cf001c005805b00b221c44618d1312610236003888d00b6017c04680dd991a14bc25e8962811b270c8ed896f0fee1e8c045802100b6016402e8d13117e3b5c5e588c081170084003805b00be016404689a3112e022c4bb8c8d0fee1d640bf408b811602344da8007112e00844d1855500b6017c02c8993097a14bc0ee87f7038a1d640b980a781d6020a046c08b135600844cd808d130e270c005893d00b6017c43f87f510aa15f425e855500ba0bcc42e924f220a0dfc317896d23b62392046c0070116221c06e87f5014e023206ec021000e0374441408d800e21ac005887100421e8442a808d1e36099c3178cdc81bb016c02f887f1101029e8ed89c2811700844e180070016016c02f805d0b3e029c4388897110603a443c857701161fdc43587a3011a0bec133901707b606f2053c00b0042016c02f8059014e268c4a281cd03ba12f44c940a780b6017c08b8dd90ea23d0c43c899b0043029c01088e3004204cc4e180070016193443388c1118629f41b98dd9039a4edc3ab88cb0f6241cc0bb40218266002c02d80590042053406e890d06e64edc4988d1301e226c206ec02101ce270c06e814d02661a44005805b00be37640e687550eb21d5c798880b0f623324890933907920f14075821b05aa0dfc4bf85711332140485d891706e6421415585370a6a224c6fd40e793860374326814d0042016c02c81610f1a1d5c6898b5f23a6039a0b0c64d19924ce48e98b5e81bb053401080a71386002c4a2816101ba26d20b0cdd90eaa3cc4664933901d647444bb414d814e0534099892b06e6002c4a2802101ba26d46ec93b70eaa25dc3ee80f110b2264a06ec133014e24ac1b980dd1385053609989c30d2219340a68aed11f60dcc0b0414d938604cc348814d0aca421443688e4829b0084099800b029a243448b8dd901e21d543ee88591231053601089c30d22002c1b99085029a23a44778dd901e21d543ee885911e50086099800710de0dcc9db802082c342140a6d1e50a6e430a010c007014e225c326888700be016443d888110ea485420484a9004104ce08580a7138605340998161136a432c07583e282c3193453e91d303c504ce0a6805b00b205843268a7d02662d7a0b0c0a700b601644bb81610f421d5c0bfcd1311c5058605384c6829b029c0a689c300b6016402e8dd91a561d447dd873906a60dfc0b088cb11c605de6ec8759101625fc2b888d10a0626620b0c9c310da22fa0a6c5251386001c005805b00b22cdc438855b11861ce43d087571a2605cc8e989308267313c39c40a7814e045e005893c814f029c4e1805b00ba042c6ec87511dc23eec85a891f0d2242143da89bb0d3e045434282fb20de18bc78d8900822b099c85690170a760dfc6b586268217001c44640e9800e0dcc074810b10de023444087a315ed042e4e1800b00b601746ec87510eb23b847dd880b216a24642bc86f3239226640b0850310da245a074c9c3000e002c02d805910e2230c48689350e721e843d1875710ae344c3798d77126221b40b040a793861a44003800b00b6016405388711272158c842890d11861ce43d087571a2624c486580eb01cf15840b940a79386029c1b989ab01bb158c82740a7923e016c02e90b50f421d5c46d8007111a016c02c8d131386001c4d5896f0a423b8a046c0070016016c02e886f216a21c2041c569255a14744a6930719f2165c2e283e7065901ee7a88f828013154c29740079386002c02f80dd000e0024053807b132e22a4316857f12ce0ff44a5407b801201ec003805b00be1b54046854f0afe020c34780e9113a039c47740838daa016c02f889b119618b404140e98012001c03d808d0a9e15fc36a80e9114618b438440e98d1e02342a786d500b6017c64687f5108218b445a408d80b6017c45788fb14fa15fc0468b5e81cf18b473940b185de08b2045c38700b6017c43c8fd725f501ee05380090d221abc17d80b10116039c03d83ff01d101ee02f805900f60d146cd407b801201ec1ba814c80f7016c02f807b01ce1a4400482fb0d5e0ffc04580a7016203a631084c92331039e00480b1000e016c02f8059002e053c0738683068a38746ad861f1fc6060a073c14f01d1022e04580088163002400380a7068a0bec1ba836d27ee1abc348805f00b2017474b8d8307fe33440bb8e9b016239544878117115e087c53e40b180ba01646c1803f1fc6045c4da839d132d029e5728008811b32343f98f3123c1022e1ba856d209d0026004808d068a016c02f80591b36022c70e407b868a3872004c08d0012016c02f8059076a029c03d892b11ca0e1c058407b8012023405383b50d22016c02f805901ce242c1c08e2300f63682073c009011a029c1da805b00be01641c180b19c46022c6d040a780b624344a2893911d2207c3d188571aee24d2046c05b016215c4053808d01ce2434474881f1fde350a073c007016215c4053808d01ce)) (q (ReplayFast.packedGroup 6 0x23c4045864d05c6416c041439b8c1a196a171c1e90c9a46940f7863724a61ae441b880705ba456404685710b52128c89742dd83d207bc2b8808b0c9a3d7c04f83d50436092c49292532232020c81b86b9038a20dc80888070df64cf20d0c1a1216d07a62b3837903de16442c781e90496454c61e908123021bfa0f4c1ef03d20b7425786fb0ace193499986770c461d34746824a85bb0b8c12541ef8d6e37d423c408b84960dc41cd87c9011647dc2c8858f0dfe0b7440281ef0c89050e3fd8f3e81cf050c073436d86da2a121fec65b0dfe305c37e43e7954219721f1c84314f90f6e2c890b8879f44d468a865c87730e1c17787b30f1e1c7c1e187072241002e316800a873b47848758ff28293175c0a4436d94ee284a0c3c5e1030d0dae1a284a482af0dd40ab43619d8e168c722435998fa196a19bc0970e164a8200ec51f0d91000608188390f6620bc3ed87870bae092c113809f06ea283400e8ea106fe0d6451e833714562bec74e80eb038a0c3442d884d0ae200021acc227013e0394081882f0fb611943168b3f050e2c1219bca371472485451a432d820620bc2eb868b0fda26bc81d43238a2a2d7a081c1030bae161c34d8fd916fd040e08190610645040e2eb86bf0d6e2c842eb86bf065a371483085010b0e1a6434a83cf08a61efc943810321750cb62eb86bf1fb22d02191c6b710d237144f282c7096618647b64311844e027a179c76922c24c920a4c1490cc219ac7dc4007800e40aa170c0070e1d06ae00381aa859b001c21442b7800e211a153c0071f390a26003903e84bb001c12e4011800e0042142c0070e6909d6003873084e7001c8024237800e1c3210ac0070ecd08162ea92d483db4b5c6b040a5814a08f20f1cccd1639062e149818a83bb0dec2b3841f187a19dc8b286fc83a32e5c5128b8d04ea2bc20dfc51f01ad06f63638c24836f1aac0db858d0b921b1c93c4093812648b4290858d030b3dcc0c1c65122d1024e2068691030626b40bf80930192031c061883b273e49344f691690ca24e346e5928f02560d1c1d990850ade4eb4878818e83071aac34893050a4223347c280850966476c7b986570ca23d248b4908b0b0a16cc0c182a5263a3e94936847c830716bc1eb82b7026105fe25a900f105505de99c80f11a6905ce65a86c71d1105c63098bda82c301245c4415b956633645c2414d8d7620bc3c38ed513de045c56c413382b6440208bc0f118fe0c34333912c8217336c67240fd84ae09cc13b8e5a81d310e407240e7998a34842f58d3e81bb03c49a9885915262e7c3f1408d8b1e164478b408ba63e30f2041cd2314f901fe2c790fe80bf2e2c11a8ab680bb4d44186405b8d5e1b3a02cc4932775015e5cb864d1719008684c91a9116e16bc5b0400b8d1a3f12004c6d312d1001e0038009105e002a004c009000e002e07289870a1a23b2004c8db0f36008402e87f10f0e1dec005805900ae086c186830701d619c485b807f00b6017c00488a880af0164003805d0fe21e1c04f856d1ea6020c1ba8057216e054c262810501fa442c852803080b3002c003805d0d26100c045809f0f9e017c02c88b50c5a11dc96e85591355022e3bd821b00fe22d2005c05d06e64edc005800700ba20e43d987870116086c45b809f0d0e0bb4342830910c21d1a045c7870fe20c1c338808380b6017c004899a81030dfc9f0405d8f9e1dec003868b00be016402e896f0aba020445a862d051211d43f682d509461b4c89789c88103236c4b7805f00b61fc4646879b0ea60164689899b0042277c446407f80b2017426c400b80fe001c005869d1201002e00580070d763bf43068b23137501fe003800b0bae01fc34d898680ff1aec003400b927a20bc3cd800b04361e1c03f80df004101fe480912111b5008646d8739123d002e0368007801624f400380211169001e04582d70102042c003805b00b20174142877d0f023cc43ab8dd9014e07140468d1300fe0c3447d88ef01d6232404140a78e5a1ebc7f9408d82160b5c02c805d050a1e043ab8dd90e5a1ebc3bc8f430102001c02d805f038a29f445f85b911c6193446980e7191a05cc05388ca81030204045c21f11b50206010822713860d1464e407f85de016402e82d7043e1c42010c00700be0084045808d00fe0204441888710ce220476987f30fee3cc43d1873910de2a744359121043616f2040c08b138601fc04680210016020406e8997126e37640e687550ea21d5c7988fbb0f621ce448d8a9d11ea33241e280eb06fe147c4bf9237249a3c1c0e040dd801624f4045808d138626ac2aa805b00be37640e687510eae3d0c3d892330a59020602d805f00b2234c4618a7d11a2073425e81dc80ff023401080070016016c02f805900fe234c461886714fa232c25d81cd03b901fe085808d0116008400580dd153a0204078807f03c6246a06ec10b011a008400580dd0103259c5af893101021fbc6ec40dd80b60164689807f0eaa23d4798933880ff016c02f805900fd02360108007011a039c06e80e91106154443d40e98aaa157c4b340e791a6155443340dd80ae270c04586ab011a153428d8ead0ae20084348800701ba42144378555123503764e180070016016c02f873903c61e8407587f5183612dc2988883126e05b43cc80e6811b270c04586ab00421a44003805700b6) (q (ReplayFast.packedGroup 6 0x776041800d03d600e45af8b052046282a0cac00d0182040c4178787007201240f58f5f1bba03c40ca89d50a92076e4f981c399d23b520cac103105e1f6c23240c180720034060819515462adc56b90dc832b030401c800d009207ac67489728183020c01c800d009207ac53e8dd114b629b4530869d17321c148dc407f99d248e2032c301214901861ba806100ea01dc181814f02962c3a01cc0650106033431e8fc90dfa00e483482cb17d6020c00680651b8a033431e83fd0c1a3f2401c906905964b5c92386bb106e201c41787870dfa070c881912f09464b8c2b88f5f0ace446477b85a9011500e6066863d0dfa3f240e18dc524e20dd401c856702a62bfc057807f225e1dbc061819480ff159c03f8bf88073019406080cd24e2020c00680cd0c7a1bf42b88dc507fa18347e4837f1ebe1a2c224924703b61aec41b8831100e077428885a9094644bc16a803914762c4c36a8f8083bb1a2c3898eb7170503064ef8bca80cb0334006806503ba18f437e85711f920dfc08188390f6620dc4038f5f010603045af8b0507860b5489784a3165a16a20eecfc90762371431e83af0ace2bfc0ee80af0e320f3a060d061019a3f241bf83af020620bc3cd800d01061c9c12980c10a2229f482b8aec8183418403280cd0c7a1bf42b88fc907620ebc0818837100e20bc3c3800d1ebe030425184930b520c5410d83e28183418404183af0e4e0304066863d0dfa3f241bf8dc5020620bc3ed85d7001a3d7c89783cf05aa0a4c24c8039160211bc26740c1819a18f437e857120c237141fe8103106e201c0068f5f0d6e07a457685110b52128c1e793bd0c310196066863d0dfa15c48308fc9076237141d78103106e201c41787db0bae00347af868b042e1264057825700ca1fb42a086d70cc219a45768add159e40dc26885a9038a03ac251818f018244ba12bc00d20c203347e483b106fe18f437e83af020620dc40385d71ebe2a2431e82170932020c2b885950a821c4c28885a90b56128c0e2912f05aa3ffc01c818f01d62b2c5309353161907a636b81e883d7144c19141e9820620bc7af920a83b71a2c35d82e3105d0196081882f0d160a82006c257019a0194081882f001a0ebc87180cd260a15ac1bd8315010a454400f81db015e191c03a89a880cb4c142b5864d010618f47e486fd262e1634878806503d62a947ed837517f10036326868b03d21214006862b0ec61fb20f4c3af21c6033498282570ad6193484181db015e30ec830912f0a56030437181e885c72a2491487ed0daa2d62150cf630fd9095e04f8257044d0a6630683ec84af19340668fc9260a371431e86fd0b1a102c5f580992115073e4f38ad11555033633e86b3039e095c14c80cd01ba020c5308a5b14ea297c28390df0f49033633e863d0c4611449ab8253019a095c14c8083039e1acc33a804914ca0a8496e8a6114b61e9452f42a193b629d44448a2a85330a8412bc257039e033432686ab13821acc35886950dd20a64289850702c22dec36a855109760b8c2838a49155618b400782ef150e484c41f85cf0ba2177c07980ef0f220ada171c257039e0a642838083019a1acc33a80dd010a28449638aab15c603c475f429984ae073c06686950c9a1af441787db05c5095e35580cd0c9a2d6c358867d0c7a188c86486b326ae1dd414c8b93039e012454b840d08423a045f98ecb0bd2095a16ec77f03390a663558b7c84af2afc3038b7c839f1aac5b280cd0c9a1aac4e086b30d2a19d41f886bd105e20c43c38aa314da2d648908eb704362a246428ef7013d033612b80cd0106073c34a86bd105e1e1c3598b0505322a8c890821b169e1fc45af867d013e18f49ab862304a611443d28ed315ba376c5ac429994da073e06682571ebe1aac4e081cf07360b7404184b90d66426c5558b73161a31fc4b98a111bb60a621cdc6b301061a5433e8a7d26ae094c53c8a5b14c21af43d288371072297c40387b31bb6408c4ed42dd8d5627047af8257019a1acc0e7869505ba4dbc35e882f0f0e1f6c171839b1bb60a6491c439b813e435c4f342e3a37e012214cc21b013e1acc33e935704a61a5435e882f0cea107c1bd8299043e28ca14cc7a5274e0a6216ec6b30106480435980830cea1e1c3ed84d101e22c4c4fc85671bb63bdc5ab9238839f12ec35980830d2a19f435e882f10621f6c3f884cf09a20b74171867d039e29d431e8cfa839f12ec07881ce85c72c342b9914b1da5073e359867d0c7a188c228852f0a523b4c2b88aab039e22147f682ef24d10b762928083156e2c5475b93570e26094c5e587a515d9037633e868101b9033606682a18d562a0206ed0170dee41ba066c6ab13823d7c12b8b6501ba30b435586b3157e0bbc5be8c6314a63c7c06691e1144a3cc46ed8eb7170d037635586b316fa2e3406e8af10542318c78f889885431aac5128b7d171a19d47a8841f170e15cc5c38c930091095e3558b20837b06f460141f585ba1ac432482a107a637d432781f481fb095c07e90431b250b761e686190d56403431e86371e9245a443e83a11f7a07d63b7912e83df1b549b341e9832a39740cc408d8b5e01b2045d05b07c5020e125932703ea022c6fa864f0d62020c224408ba77e07d2041c1ef03d20b7447880830dea27dc04f40838c9a29a40f782dd22b202341cd863724a6) (ReplayFast.packedGroup 6 0x28620a6c6f91711052602e91db15661a7c1c182f11e3a08d450081651521045e50c814d0bae29e40a4809f0436045c5ac414994f2286402e8569003e0534081882f0f0e027c2b0821b02923b5443b908515d504ce00f908480bb29e40bb813314322e0c0e6805d156606245c4881d186d0626177899d0d5620ec5c286a7046a3f4c548405d970607344368b5916da03c402e935311d6087c5758b89153a29320bbc109162504ce0848b1317062e1c0998177009a2e240a68a19020620dc403855b039a42cc5b64177829a040c41c87b3106e201c4f789f1039a2b84285871718462e22099c13313b229ec0e6814d0206175c41b88391df6201c3d98b8902c21454811413385e205dc10d8ed50f0e1eac0998ed50f1e20e4081814c8267286c0e68de90f122e241bf838102663f220bbc09f170d05360848003156504ce3598ab4821329e40998177170e042406f8a4d020620bc3c392b315d504ce084814d220205dc5c3809f193e06c4099414d94f205dc5c38189013e086c0418b890d2e04242eb8259029906260c48a7d021205dc5c380831712175c5bc839515da33a4946418982ee2e1c0418b89204206240848177170e020c5c489b706fe2de20c4c10901be29e4526859f021205dc5c38103106e201c417879b01062e242eb8a6715d628645b6832d05e239f4946850b1846059413c835482ef29e4084871d02ee2e0c0c48b6d15d64d4c0788a1882ef476c084ca7902ee2acc084860d0c0a40b20bbcb8701ae148453c817703122db45599125143106260df8b5882ef06fc7af80e514fa285c5588b5f02ee2daa0bcc01f0dcd05ae1c682f50f3a1e8c418879510ae42343758b6c814717c42f786ed18690136026809e8007027c0518003009b0034113804d1859000e04f80a30436000c53091211e6227e43458b1d27ce1b4c54c8a3b0f6a401a051c09f0436000c53091210f1e20e43c28acb044e028c58e800d009a2c344e88b1481470bd41c68a0718ba2c32001c003001a027c188863d1b8a013461680a30c1a0ff49ac867d0411028e001800d0622027c0268c2d04364f9c53e8a751ba2028c52f404d8c7a19347c1829b052a162498b40038006013404f821b0bba2a0c78c93e6800701340bc80030c1a027c0b592d70c760a3c32d416b813e086c026816b144e05e40018a55257206243be8f3122422a0a0c4c071051505ae0bc860d061e01340b58003800618345118b95053218f41fe93591eda114433e82d50192123c9ab8b7b203e094c7e68aef075a1c0c2c8858d170a2e2c0e6839282f30424187804d15061f4c53f404d809a183435b8d61061e2c8a026c179070e1a7435d883311aa20b441c87910f660f0c159848d070e240c0d180b90c6a1ffc40c8285051201341894179870e1adc2ee818905aa05e4419862f25fd06261c3869d0e3605e62ee8f00825724cc512412788860392062c43d01c9007e095801f0a0203940938675087e2edc21c80c517722f243288ce11dbe497200fcbc3024e1a4c348801f1772039421f8bb7086e05e45e0401f824e007c0c485b707ce197a0bcc5b70a45049e5e28127174a05e45e184f3279905e65e2812702562e9434886930a4606645dc84f902f1066634986910a4612c482e843282f32ee4244804f003e2ec434886930b8203942068ba902f22edc0d18bc907d219445e682cd0f722094215412797661b843488693024e048c5e185c5164104ae00f865d0c76007c32f86910c3103d656b8aa2818b111c5e1403b818e269200fc03b003e1a4407a403b9792194c00fc691003e18646b08bc8803f095c30680c501ca19dc33a86910d26195c00f82270332182c20c8dcd179a2f045d58bad177a121c631804d057a07ec0068a3d10b62f0c5d98697024e04b4095844d174a2ea45d083eb0076033c05d819f054d066612b86570bfa03943498bc1177210dc9e740c584de089c062417982f22ee2062c26f018a06640f686910ca6186433b8675173a2eac63182770c160b0c1258ffe84ef2f046e68519177a11745db41ed85c62f220ccc26f0d2206640f686571791066632b80c90d22334c0cc86550cae095e33b833f23090316137869104ee0b0406286570542444c32a9185033335841258256818b09dc034826f018a06641808bee818b09bc13b82e305821b843488693052603142e58f5f16422e6c5f28283125e318a149c29301ca1a4c5f08bf10a264f8c532430184de09dc03480e50d260664149830117c10666348869305821b8437180c502560664206809f18c62a5c5f143018506003442d846b0e6d0b8e348860d084a3582150cdcd252e4e7a13bcbaf04ee2eaa149c691044e1fa212bc69117cd095695c87ec8423122c2b8895680b7147c02d41e983ca273a0a7c07500ee192c17d8d45215a3fec0a7825e83bb0e0c12a402186e60bec1338020832b082c6ff4049832a03340068b6500923e145824049832a00345b28521032a00345b280491bd62d8c37c8a6d148a05c48ed8aa2832b2d7c0248983169e0654551800d16ca25c40668c8910762d8c4bc82350c2610840b9c1731d0906560068b65019a4a3c1a2861700922d3c4bc8b63084233ba060cc61047e084480b400d8d6e0034066863d1b8a18641fe400d8182040c41c87b3106e201c006804903d600e404181dd032a29f44ed902314c1))))) (q (q (q (ReplayFast.packedGroup 6 0x15a40c4818b9532279a0c4c01f215105de28688ed106e201c5978ab68297296c547814b2181056e027800701ca056c00189e714b62b040bb8a8f0466052c846417780062aac00f837300062b0428688ed105a3b840b590d3156d05ae379822506fe0c64059415ba50e001e027800701c901765938a54800f001c00189e714b64a945514007801a058c0ad8b0512762a6c5308b1d0a260bbc0288c0b105e20b407780f30f0e1e6c3ed879100ba02cc5658b2b184e48bc8a282bd040606b4003405d8a26014441787db00ba119451d400782d60a7c2be8405000d05ae232860282b7058c006815b11b2296c5418a6d070e144c8b58b99184e48bc41688390346123477087b324fa02e415982e1239229d20adc00d02b605ac1ba817700a220bc41c87db03122a8c2328a3083131f6c00683b916ce119452a4177803e290c0f5416b803e056c006816b0a02144c0f58aa316ce291456e856b03ce05dc14086e682ef15ac3c3879b24723b5c138936d0b8905ae00680b300a220bc41688390f0e1e443d9923902d62b048e18a8e82d70f0c1228b2a82cb1234170415b801a0dec0ad80b302ca014441788390f0e1e6c3d992390786086c16a82a304a6415c54783b915e5059600f816482b7007c0ad8165810a07aa0adc00d00a220bc41c805d15460ee45b3405d8fb6277c02e4051a11a01420a5c50d1555013e125814b01ca05940ad809f043605ac28a8ab7009e4f9a0b5c09f0436020c0b58973158105ae04f821b211a20bc3c3816b0c12448455b8aa3095223c459a803882d7027c10d897313cd056e0b2814b0106056c56080e501062e3c76e8837100e20bc3ed87870c2a145434e808d00da086c94f8d591e82071457980eb02d6256c02e8b6682b703940b2808d02d607ac0ad416b83ca2784933415b803e03940b2908d105a3b8441787db02b64ccc02e8b5e82cb007c51f801f06ee052c04180e504b21b9c46b8c850072086c0b5869702ca42545054165803e0ddc3738c85043609640a586b701ca0594551839f27cd05ae5138b6702cb144c4a1414b81ca296c0a586150496020c5418fd9105e1f6c00f837711ae00e412c8ba714d9052e00f8083150618547ec882d1dc220bc3ed879b11ba29f428a814b13b6092c1bb82e5071e00e447886e714da3c8c2048b5302ca207c1058a5e82b7007c1bc82e5071e107c01c414b803e0de46ca841f14da01765d38038809f18540724039809e00e402e837902960d1c92b83dd02b5058661280e4829729e401c804f0e3a2bac01c804f01ae1404072814b1daa1e343f08161237e2d620b0c01f00ba4cc4027414b8072013c02e83430436087c52681911902062c805404f962629e40278ab3029601742bf805d0296040401c851f032e2bac6238a4c810f48fc343851f0ada41d40f38087091649d4588414b82d62e0c0b091cb0296255c0b0416b8296058401c821100b905860a5803900ba05845ac816b170614842458deb16da15c45c292290d5232920b5cb8902c2052c177816b149a05c41168865170905ae01c8b59133a0c3c049840d191220ec20484a9250a3a0a0a5c04f156505160a787d481ab0bbc1c38788809f013c8ed8038809f013c01c805d1706267452680e516da03545c49287107601247af8b8509521084309844a81ab1ba45c180e500722db440e86a10a1249144368b851ebe22c45ac404f843e0b5c137805d009e2e244258ac515d60dd417d8877019e03545aa40cf843e0b5c3478bcf1df1013e01c86af20c23f24575837f257500e600f805d170e013c5c48039250e033c2958ab2819f013c5c48dc5028a033c5eb8b84828b013c5c381610c1e033e00f805d009e2e245c380390ada052c37383750d3a4a1c265816314f22c4c5268aeb05e24f9c1c091431d52088c422907d019e30ba027cb87009e2acc0a28aeb02d645045c2416b970e052c027814515662bac17a8b13070e4b5c129816b069d051600f814b00ba2e1c0278b1315660e1c96e8b831a322db206ad0532451013e5c38103009e051400f805d01aa013c5c38103105e1b4c34592dd1ebe21dc3f640d5809e2e1c08180d5028b20bc3c38a4d15d64acc53c40d5803e32cc02e404f803e013c06a805c809f052c589804f003e01741bd8085170e175c5ac8b8315d6099428882670c964fa4608404f970e040c41c87b3105a3b8441a8811105e1e6c3c385d7061e1a5c02e8163028a3bec7f88c99181202e40d182d505661234027825321ce086c76a8a78828b052c589404f87064a541a9866f05f20bdc0a2874f0e86206410a82750c6a013c2f7416d9fb220e43d9882d1dc220bc3cd92df1d5e3bec6048ff1193206a415c80b9091a2ab20a5c01f00ba052c51f824b170d052e5c3824b02962bac4ce814d803e06520a5ca79170e092c5c18b8701062e2402e928716b201b42889128822f007c96e410986ea0bec6a28367268209a40a580ae80bb01740bb8117170e29e48ed8521156637ac5c28109171205840b886f91499042602e8117170e476c55985211bd62e14353823514f20bbc3478a1902ee04240c48387140215a4548816d0391042643b8117170e007c02e810902ee42142b491db0a4205346f5818994f228645598b59170a03c40a4c235140104260848b13022e2e1c53c805d0a4205246f58b84829301740a68aeb0292) (ReplayFast.packedGroup 6 0x1a651280f116ca03ac4e2820d216e01a42de8de51f7e099c8cf930880d303c45b280eb21762df428081cd0dba2bc41788ed517b2086c5cb8069101616ac2b882db02764bdc7648b71157d01a65788565097e1ecc3ac87a3078a0f241bf838105aa2afc03482a504a644d41aa861f188901a62b286dd00d2498c501420d944a073401c820d15e204f476a821b16fa4cec2b984bd0fee23fc3d987a300d20f247038f9e841b28940788b650b7a2f2c5be821b172e47bc3e641d78dba075c66b87550eae3cc43d8830d041a0f22157c56302663c7a153c9c502990a861df81a5834a2c6a14fcb970b3e015c06680850696080214ecf1f0ab22a0463188988533256c01c4293971a0a2c5be86f310ae1ecc428879b0f0e058c54083c3078a07141498af125be415c76a806104e200e48e28a531ea20a62149cb8d05162df437988570f660f140e28375052600e414dd1c505332df425e8b8d0de621443f88579249e473409d82990ada3d6214ccb8d16fa1bcc42a880710a21f6c2bc8b6516424384267429385162df414983a7171a1bcc42b87b30dd2054c57d84ad01d62652149c2fb1d424d0401c91c512a50a2e5c686e90da60efc1bf9335070e2afc17d8ea1268200e48e2813b20022df474f87f510823c7c1df86e903c24cd2143c3810103020455f428390421f7499142819d6a2bc212bc4bb0aae241a0fcc37902f107861bf83870c962afa0eac37302c61e1c57c8f83043633545b241b3a002294c631811700122892089ca812002158c089813314a63c7c63182d7118a002455f82871449044e54083bf15e2044c17892bb14a606cc3d58787010a0c240e3ca2501d603c44648b6483672a0457883bf02264aec52982f10ac64af40e28085144a06cc42b8b7d0d423d5c2b885c5081e14045b28a971c1506de078823883670c2c54040f7a0962df2068cf51035901862928af10f0e3f3c685874b01a23b5401b856701d604ec3bb873b0d1e1b5c0b180f70aba3c7c3f6400f86ea003c0d68038801f01840078a5280c327148c780610a9207845c9876106922afa007c5530daa14941ba8a810c5a2df425e818507522afc354863d022e15fc236892d019a013c2e6800e830b0dd408b81f883071b1c141411d88120392083c5210d56035c7818f73020e2fdc08e802d07e60fd40c28183036615ac2b485b30826095c23e41b3820e2fdc08e80290d5625240c54183830606160838bf7023a00a40c286ab031606cc2da8948830b0a04083411d830a06dc5fb80e51ee617e4329811d0526071a0dbc28b030b041c206810717ee37ac4be80e523661be48b4858d181e3d2408e8293026216ec7f481c6823b041c7b9811d07de27aa083cf73020e06143288f48830b06143558deb12f106160db8185020d06de07281071ee63c0c32b8293036e1aac2d981d501ca041c7b9865705260b3c1414215994610e465441b7804e3e9c14141839ee616ec0c14107a3b63dcc78186ab036e06cc574817d0b1601f410a8aa1005200b47a48107182a0eac9f942938df2089a145c6511ee505f60be80e4851302bc845923c85072a5426993dd14de10e44e541b3836645a2140cc4d0b95041e8b4858b25a217dc2fe90510cf2041a00fc01f167909e600f899084ef007c19d425d803e338a12dc01f1ded095e00f87008453007c1984223803e0a7210ac01f124d084600f847a8417007c1ab4209803e4cca101c01f15e9080600f839083f7007c1ff41ed803e22b20f5c01f0be5072600f88d6835b007c20f41a9803e0f2a0d2c01f1e55021600f8084833f007c1994199803e31c20cbc01f2701065600f83288327007c8b74191803e4f020c5c01f158d062600f938282ef007c9c5415b803e4d7206dc01f01b5052e00f8a42821f007c6ff4089803e0222069c01f1f4501fe00f8f1280a3007c785404f803e1a22026c56b0a3a30143ae81e709f641d489b8dc70d0631bc02092ab032618a476c85c904d60c92003c04f009a2c34027804d15361a740728051162a145435e882d0fca20d43e1882f0fe2000c003810100fe00e436d90b71596100c62a8b1d01a6056c58c40d38baa1ac4182407f8a2a15cc25e8ed31eee114494b8b1880a3013c02681771535013600f800701ca01440698a5b009a15a4555850d11da20bc3c3810f010a421403f410f803e2aac28688ed1062043c96e8a5b0a1a23b44178787272648e2087ca310c9a00e436a868b031501360698051000e043c547857f0099043e072804f00a2034c1a5810f0c1a183c4b28abc821f001c072805101a6296c0878ab705e214549c98d16821f2adc28a92530d7a4a1c41c87b3106e201c55b85152046279a069c04f01ca000c34e81630312052c0c8838114d21af43d28d6d1fea20bc41688390096067c3cd87910f664de499483c301a60abc100825b01721dc43b98aad1f521d0c0d2810f04ba10744cf41918296013c0038003250e15fc519414b83121a74027800300a2001c072826f020229a435e882f106a1e6c3e1857f058e4d6c114872b080631bc0a58ae315da2bbc0adc60f1615052e1c08ff522764de2028c0e502b6052c0288a8314aa29cc10f897280a3052c0c8819514d201441dc8838832b0e1c5fe41918296062602781778006414c003414b82b6001c34580e5158228c4369814b15561434476883102ee)) (q (ReplayFast.packedGroup 6 0x3bc946840703fe0042087c00d17f61f6c3c385dd0d16271c5b38af316fe2a0c26884cf05e2088434d80ef1daa101c411821d0023174c00840bb8206175435a804f096e03b40068f5f223203dc41b8807105e1f6c2eb85dd252e150c8568bfb25ae18ec12980f90b52128c7f3892f01762d9c23384ce817720dc40385ab0b5202ec41687e51dc21a5c6f18f7f057e4dd431a8ad5103206ac27f40f9801a040c417879b0f0e1adc5c78aed14fa0f8c178929500422c5207bc82f0fe200e440e8e570a5103b62ea86b5009e12dc081882f0fe238ac01c8b55252e1efc22880d1903a14a2066c43b01c902f61198adc816f43f401c40b594764acc53040afa6fe0f6c057408186f606b203dc545007101a616d803880cb0e8c04f4057836a224448a40318d561084284897902e5008610d806d001f015c00780210349003e5128a81001e2d94078855f00ca00c4140400f80ca28940188af115021a3c0078b9700d200e419e8b7c80d328940348a5300ae008458d876b09461474540868f001e2e5c36988de80d3015c0108b1b00622bc454082f1001e2e5c4e28377197a0d0455f8d1b071a03ac11c8309027a1e1462a803880cb008458d805700ca096478f4065950228940188af1001e2d940788065007212ec96989e880cb015c0108b1b03920ddc78f4057971a015c01882bc80af015c8e28039171a003c5cb8b7d0af200c45788a810d1e008458d8065157e0da46868d7703a204ec42a81e524ce201c5b28b2126ed0196007805700722e345cb8b7d15021a3c0188af100ca2d9494387b7144901960108b1b068200c45788a81001e2e5c0e581e91449015e5be8b8d150200c457880211636015c512806511e23c9c5b2406580ae28845be800f171a2a043478b9714a6213c07240318062019478f4031801e00c405e8038806300c45128555001e2e5c0328a5300422c6c06f8abf0da61c24540403180422c6c06f8abf00ca294c0188a811e3e0a840078b970da64714384406580420a9c58d402195020084529800f016a00e403d8a250d1e0efc032936b1e3e07bc0db40658042003c03281b3172d00860328069026600842b48b6480d301ec040806900ca099c512800f016a00e41df8b97171a41149b58c3702de2afc09d80b6804301940078b9703c2099c03d8a25016a00e41df81d50f6a1eac42890970cc600841ec8abe810301940078b9703c202d401c807b144a155434780f680f701941ba800f016a00e45cb8b7d25a61a8403d8f5710ae1ecc1e281c502960a6a03dc00f00ca0dd45cb814b0515019600780b5077e2e5c578933505e22df496986a118423d5c16a885110ae1e1c3cd830b1daa4a54512821b04a609c48738a52801f01945c6807b0102003c57892870539020603280d116362a040668af10dae0bc4040828701a24dac5128b8d15022c6c800823b078a01a491d408180ca2e3480080cd15e21b5c068936b0ab22c6c78f8fb11c520202066c0d100ca4dac5408b1b20c22afc616839d14a501ee03d8a2500ae00e40668b6500ca2e3483f85711926039203dc0cd16ca03440328b8d15022c6c80081cd01e201ec36c907f0ae205d4991407b96ca2a0407880d1163601945c685591222473c66b846904f62df2032c07b144a0194540864d007203b45788b650daa2f2c78f8c63120901960328f1f0c9a00e42b4807b0aa61b5454080d1138a45fc0bc8abf06fa484c0758bf480cb01ec51285690c9a00e40998af1027a034458d8a81138a45fc31e8abf08da0e04032407b82c603e403d87d681f3003c374829f15e103b65408b65019a09f2068c925157e03445298a8118c6089c5be82ef23da1e143c8863d0d521f4c5c99363046a3d345ee8bdf1ca60dfc7e4867d0c46432472584f70bce45f2068c2e501a207d442f40d185ca4d6430c820317d102f602b8a251502400405e8a21172e1b4c0688b6501e20a0c05a8b1b054e3c7a068c565016a043c58d40bd816a2c6c1b88b970da6015c51289c5055e034454080bd197a0d045028abe81a30abc02b8a2516ca157c54b8911150102d60688b97022602d205ec057038d02d61a583bf00ae28944df8b8d26d6288407c837f070e0e2c1c48abf05f62df454080b503ae01a478f40b58af21a8436985250d1e4fb43928f5d242e1b7c3d58501164212043c783c9217603b405e80eb04ea02d44c541d780ae28940eb901714a506de3d58ff281f3015c1df936b171a0f143d48ee124c103461df8b9700ae2bc499a8b7d01a22e349b58bd881a31a8402b8a2515020c2c42b8f570ae203449ce813b00c9034602b8a2515020c2c42b82f120021b4c25b84bf0ce62d9498687851f761f2a032c1b704721ca45b2405782c6034402b406180a208aa02bc06100ae0af40078b9680c301840188113163501865be803116362a045c6828b05261bcc2bc8abf10a20bbc24187870f36071466480eb12b62bc4030835080630a8415c83790ace27145c6829d15e2054c262806503ca03e447b8030857b0a7457842b982c60342095c02b123901a61df8a250dba271407580f116ca01a45c693070a3a23242b48b7d0cfe00e40998af1025604f47568571033a1fdc3d18df922fe2afa034ca2501e22d9407586dd039a01a43c2878d1e86201c15c803916fa15cc769845f0b590ae636e90bb0a0216c4106c4a901c9) (q (ReplayFast.packedGroup 6 0x1be0de817c80db00043558aff0c7a371483f8fc90b2201b49ab862305120b2c29a9041154a01fc0bb406d80021aac83f85911f9201bc6e28aff0d0601b41448189154a0b9c0fa80d70d8e1f1a036c0010d5641fc2c88fc9001e4c0403b912f00da05fc03f8aa480ef065c881406d8002089c35593011f9201b4007912f02fe2a940d4929880eb41a48d6907e80db4d8c02ec6430d621e5c6fa92970baa41046e68190809b29f411c8aec801f041c000c001001d00860008a96801b000428b4007897e00e2001c0b905660592000c00300420dec00680010d6e001c8a982e5041201b40468265162e304403b804304c60e5c0ec861905e5001e0418001009a00e403a80810aee001c2eb8611200e2af44ab8a7e800f013401c8075010602040038001237a20dc403857700b9020e010808500050206010826f001a00045c589a715da2c5453e861122823abc9468ab703fa05b203ac021009a001c0018001172a3bf40428837171e201c40e805d92460392026c003010200860108007000201345418f190c810136026800d0002017403a8aef14fe0bc41c6822d04962c6203ac05d009a003477e9141105e46ec52f405d804200340008a5b151e4e4c55e8611251901360108007001a000452a819b14a10086003800d17f6008408188310d16013451991791f0101360038103105e00840068bfb049601743c3804d01690176345922504a9013608188390f6620bc3c385d71cc228ac459810e8043000c01081050206013400c80010d6e000c0038619229a0394113856d03f200345fd8105105e1e1c345808b066e15643f692b900ba00e485d8249000a04b4966934f0b3606ba02ec837100e15dc49140218042000c35b8007020620bc3c385d7001a00040728619114a106c0458b550b260e14534881d1da221cc7924021800615b40069159097e040439584eb02563efc902400780021adc0038dc50c322cca006c00306ea00846b8800c8043000c1ba80e50c2a001c0818147106a1db40108145029e086c4fa82d504a1008600382fb0d6e000430c80e50c2a000c1ba814b00ba19f42ed88cf00424b045348d3880430084003800101be1adc30c83a506b1017600380df0d6e000430c80210c4a09a41ac402180060dd400380df0d6e052c113814705f6000430c80e50c2a18bc31f810900420dfc9a18599103a0e6442d8e6e8043040c41c87b312d6017458e40038006040c41c87b3106e201c417878700420c442a48075010602ec04f821b07c63b545658ae30e2e27ca001c0750042020c001800115362aac4f38abd156e3bf441b8839100e1ecc38b4075800e0c444348021800e01d405d83110206037c41788370f0e1fc4403802104b202f404f821b1daa0c341f188f115c6142c2388038817b076c05d4021820620bc3c3807501be02ec35b80bd13e6008476a40bd820620bc3ed878701be02f40e18adc817b223c9868ae280eb02ec05e85d701da01d40688a2716ce0ad43904075820620bc3ed80bb00ea03dc4f9888f15c503de0818075105e1e1c05d8fcf261a204c08989f881db02f4081882f0f0e02ec07680f701f2070c56540f9820620bc3c380bb062203e4089823315da15a404f821b062e0c340758179052a068498386830881044e081882f0f0e175c05d831104de222c4f9810f9daa08740b640f9905a3b841ae8837100e08cc2ad81cd21662b8a07bc0bb03862bca076c0bd020620e4188826705f60dcc0688a27163a0f1c7c18b8e81a302f4188864b06fe0dcc17d8267020620e43d9882d1dc2000497e896b136e18bc7ea8c1105aa0f0c58681e3022a05e205ec00301760c4455581cf1536279c56080bd154608cc4168a8f1dc20dcc0b58f83156d02f60008efd157902ee53a8311017602f44ed91a11506040c41b880701a200e4076856302660c4405d89db017a2a0c0688039020620dc40391a101da07241bb8a61000229fc34c86b714be0e0c30c822e81db29f42bc82251a32142c859862f06fe11cc6e840d1820620bc3f885550afa26dc0ce837f027a0f8205ec311010602ec08188390f6620dc40389db14c229d44348a08817702ec52d8a830106000a05dc09f22920c440008a7f14b6000c8a0814d14bd004650880f1169d0006003800105f61ad4229801125ae18ec94b8085017603dc04f407596ce2c1453680bd1415019659f80f10129004600082fd05f6175400892d704da26b4972401180024b5c07692970c761ad403a8179040a03442fe80e500ca03dc04f801125b2195c61240f7862e0a3c487865c80cb1adc2b393b700ca148c19740d18c761eec32d85671552027a03ad2970c76000435a85d5063e4052008d2d701da4a5c455800105fe0bf404f82ab00ea01dc23f915d07ee115425a81608003004435a800108a6089c08b809e80031ad42ea804f252e410483f8451096e040c41787f1000238ac01c8b5501a1000635a85d5009e4a5c820907f096e040c7af80f70002114a008c0110baa1ad402780f902a203b4042929702f2027c0fd85af209903e605d92d681db0a541bd809e817702140e48295013d00462ea86b5009e12dc08180ed001a3d7c88c80f70176043c0088e3901f1043e1b985a704ce064a008c5d50d6a013c25b8103105e1f6c3c3882d0bae177408786970af22d3c4c28ae314ea13442678221101a) (ReplayFast.packedGroup 6 0x19c7bc80e30261011e0008047010e15a400982e90ada035c436822700ae044465540578aee462a023c001010e15a400982e910da37ac863805f044e416c7e88e4e808b37ac0004041800200f400a886d008233e4939865f27861b0c00f4041800221b400a803d0dca4b9c043856900260ba427180d70556010436186570822007c069835f06ca044a020c00110da00f427185691bca04c40af922d023500f627290d109d2456c00a803d0002239c3728deb18be032432b86c9019a4e7c9778400807b0004022800122b6434401e86ad0d5e1b0c00080d702fa458c219403d82fa00f40f581ec807b05f45508dcd0d0a188a00ac0011672006c00a84e9007a37ac218401580022ce42b68569002e138c0208047278a005402d922d0cae1b24357934c802b00046f58001008e2ce402093c502be005400b85690ada021c27181350d9a1b9415482c101ae3e4c0ca80130ca60ba4436812308fa07dc02b811502ca05b40b4857702d62c3461b8aaa82d30ba45b9800101ae13bc2be8ab903720a5c0b48dc082db2e3c174918b16fe05ae5618dc11c5e05a46dd41658002035c17489f9144e2844277838713cd048e000801305d2035c091807921e6044e47c8112826b000435786c30269057e00080458d921ab403a403d8002006c0228043007a05f49e286571bd60332033c4db245a05f2031c06300cd05766e6807a82ab1a847ab85710afa01a20a6c087029901ee003807a82a702a47b84151846a2a2a0a7c08b04b505360af80388297324464780c51915051e5bd857d224d034667680d119dd051603f813282570bbc3518a90822f46cc272411583624e1a089c013144e279c50e88fd13f104465ab905b10b64e4c3a28c06821f30640628c1c821331cc0628c76820f016479a406780ce00e2082c5c524ea02d2050c0ab013602843994103811e000202dc1bf1ef10076306800100b61ab400e40ff942227cc50e8a2716ba27e2072c0870cf600e203dc08700f5016e6b0805b01ca03e600980bd16f62e545c58579037e2c6462c921b14464a1c528405b81da183402d40f7800e021c27340e58c1a358455391090252039420740ed817a2af2072c60d0045037e24790f881bb15e4561899881b3113c07240d1886e039205ec61301c902ee28780e4816b14942ce40af8a4a132201cc54b0071029e22b8038813f055401c40938a7200e2046c1530071022e2b38038810f159401c407f8ac600e203bc111009101c696d808680df01bc630406d8a0601b2024c04916cd01be167822880db155c332405d81e223aa02cc42101c900c676284f51be5008650f8a7c802700c401090610116039402e88a5002601bc436840c802700c431e8021075e418410b80590116017445286ab20fe371411380e50026003c32b876f0376080405784590a8208440c792992366060a018c08b01ca004c02e837b250e4d54206809325a201ba010c08b0d5601b4938801306ea01744be8021077e003c113863d1b8a061483f892d04322b94236804f17d617648788031225e3ffc79d8fb501fe063a018c08b0d56016400781d280430004009800f00420dec8a8803118261d940364031802600849438b0506f606b402c841725b203940078b150a1e102425480931d990086355805d044e00841d79061124a2d5c0188bd106fe18f483f8217114a2b2c5308ed50f0a3eec82b8253063608441a28e488063017458c402180b2089c072801300ba003c0368d1d0afe2d5c20692d100fd004e02e800f0026008403b80e5011625f4018822716322d5c58a89f9153628ec2548071046a39342118d6e8117016402e861880630394009802100b2183402e800f12fa022c046803114a22e2c51181cd073902369c989e7156e28c40e680710c5a0b5c053828c8063183411a8171149e00c4524408b92fa29f452d8a7f046a00c453a407f993a1b1c10a8ca080ef0084036800f1a39008600983af0d6618f4830892520fe085c1be81790a6a0802009c05d011a01dc0bc807f273e18f4045907f011a01dc0bc807f015e003c7e489ed20c2004c01080d9013e1884195804e815f1a0c9ef409f811a4184045907f004201dc0bc8013052a01fc02c800f1f9227b432b80d90c42013c18e9298804301dc0bc808b1f92023403f907f0926003c772863d0042188c820804f033e0c74097402180ee05e4009808d00fe003c045907f13da0ebc830805d0d0618846cb801709d608446f2800f06d62c8401085231a21004e046807702f201fc6e28059001e022c83f8fc9075e0d3406184931dca195c31e805d26ae0a942bd912300262c2447c80af0c3101fe045907f1b8a18f489783cf052212642bd4077811a4184045907f02ba1b941d78dc50c7a016402e800f013e2bfc03b807f0a660f3c77280c3273e0aac89186190b5e082c47c80af94460d1465d409f80b2017430c808d001e21b42b7408d801e30b4036408b8d660374036408393ce08d45114081864e039202cc05900da3714599407f8d662bfc1d780ae80ef0b9c3598aff26fe0f6c80e407583e6039202ccf6d001e30b403a83ad012e02a404e93590caa0ff4381868100b20dbc3e28cd280eb01d4938867d099901d69ac83ed01923eba036c07700da0004355800f00e901de00080d70a3e000420680e500ba1aac06b806d001e460c36381d312b1)))) (q (q (ReplayFast.packedGroup 6 0x382065c01315b6032a04dc03501ca026a065c17300a5026e0378f5f011a026c062801301f200d428080ed01ea45dc06540f596fe038c0a48b7a81db29f454189db02d2316453a40c59ebe00d428080ed018a29f452c89d702be073400988eb1581031606280131581031606280cb1556057402ec1cd00b9026e046806f01d603f4010ccb5002603d411a8b7b00420db42bc809b02d631644ee409b92ae026a07ec06f048206e409740cb956e45cc5b940c59422279c8bb8a1c80df037401ac06f006a03f2037c14b0cae066a01ac16f018a052c0cd8657008a4e7c0be806f096212cc11380cb18da10347df85c5019a08fc01a406f818a052c0cd8657026e19fc022939f02fa089c06592ab00dd05be0a585bb0b66072a0a5c04502dd014e6758cbb00a50316022814b018a33cc9cf80cb0336195c328813701fa3f6c33f84b118da10347df84452531052e0c1817d0296083c02283bd048649ac8738cf90195060e0be81830ec1032e0658cf48307061409b417d831204da07eccf5008a04dc062867f031233cc9cf80cb218e10347df8015167208ac94c406f81c606ac94c912b00de1d8407e8ceb145e0e1c525416f818a33ca093c5710afa01fc2e240c5824e03147c98cee824f33d40938cec82af04741068b5e818b031467a40cd802a316a065ccef01d233b2064c02703d207840de40279a0634140628cfe803300bc013801902ad026e0bf80f10305026604c826b0032009c015825f0192033404d802f008a10d40f2862902ce19440be8c6f0195059e01580270032097c13586248193026c0178045086a03240f140cd808a00bc7df80cc813302640c48197026d026604b8013008a02640b7809b005e10d47df810f8166007a000c60d000104260848c1f02ce31e2084c10f02ce04220f2c02f01363c3c0f241e99a62347c0628d3683cb031c0f1cfbf02f907862b9857d171d019e88e806709a5076e08e817e83b3005421a842f098213920a5c0450b7d01960329008822301940884001829600020ebd28f000103fe03280fe80e301c400041d580ca4f2a0e9c06506b107465e380008217042c00041cf80ca3e320e5c231000107265a58000838f019423e41c380ca49fa0dfc065159106f603284de837301946ce41b7a21200020dac0651ba106ce032895081670194059405380ca014a0d7c06516ad06b69cb800083573c0c00041a980ca3cea0d2c0652599068603292b0833f4664000407980ca01e20cec48b0001066e3688000832f0d1400041958d9200020c9c6c5000106463618000831b1b0400041898d5e00020c2c6ad0001060e03289fa82ff0194582417780ca24fa0bac06513f105ce03283b482e3019458a416f80ca0eca0b6c065077505ae0328a6282d30194530416580ca2c620afc06514ad05760328a9a82b30194175414d8d8e000209bc6cd000104d60328a3a8247019458e41178a360002089c0651595036e61f8a5a814b000410380430956029435780da82072dfc2bb8b7281f7039420640f9808e282a076c04713c5038e0328b0c81af0054003811701ed027e17480398002021c01c8c75010e001c07180e501ee139407d91b5029902060008501190e0202048c09102b900e6000822710b6038c0728087000e13946f280f723663efc57e91b507ea01ec0a680392332027c6068deb003a08fc65680d701da172c0948c9c81db01940a98e7105d600d45bf40d78002021c0038039013e4664606807b0b0a035c09b40e58a3e0002071c001000e48fa06ec5210001036600a8f9307f1008e011800081af000400386c301ca013a05fc6510c4501de5ba8000808f2d3c03b8047009201945af86e9160a07347af8c591586037486d880110160dfc2708ee10f6634a43178065160a07347f9896d1459011e0238048811f49dc000404794da2d3c047806500022c144ab857d00fe15c417783870a42170c2e284a3038a240c02387ad0f521e543e08c5d216213e406c408f954601de000807723b62d7a03bc065169e2b0c58281cd011e266440587b31fe60f141bf80770c96291203bc06500ed023e2bc804880cf03149ee406580020d1c06b80e3017e01940718c9c80cb0004076808f00ce087c82d8a9f167e01948bb82df0e3a28c2032c0ed00ce0192071c00100ce023c7af801301ae089c2d783d7186203e408180e31025040e08180ed00ce041e6638b5e81f303b40338010802f005c0ac88f881c310d40b040d7800203e41bc81e507ca195c56f80d70d82019c2069257209e05840f680e1025e05840c6846081f300044a08adf07be495c6308227049103b600080f900ce10340478a7d068e004c0768a6b14e208342bc8ea505763a9a076c001068e495c00980f900ce023c53e8f5f01ae140407640f980ce4162076ca7514fe2a0c99f8579020d038e00080d70a02273c39f81c506fe436a069c57d0aee283a046d2570001019e0df800080bf000407c80ec80b710c40b04057811a4d02023c6a305de0e1c06a824715210106120823f015200ac08d403d846a051a00fccfd19fe03a468240158002007c364867f008e005401e86d10ada15a406b8fbf0456057c7bc8040803f00044368047003e1b3433f8a290079007e000886d008e15b43618057002a00f400f8ad30b79015e0008deb10da15b42b480d70d0e136c26e81ed02fa) (ReplayFast.packedGroup 6 0x62c0808d3d03660264833803705760ac40848000806f003469b8579007100c600681bd0ae6167c174800d037a2b0c69b401f807e0054006859f02e61394343800705d2007c0de8ac30ae634da00fc0590591003605981730062007c5b984cb0ad2045c06680370b76003201bc035022e0132006c03b01ee13b41e88b29006e003475e8ec30a4e389201bc1b125d5003600687eb0e7a341c62992c91865007e03b8037006205cc9cf8b73022e012c00f801d00ca3422025c1170ad201ac2e2403780624ab45b94031806e05cc02580e5002a065433f818509ce036400e8030809705cc01e803f002a012c272868700b3088c00f404b809600f400a803f02e6062c029800700c603dc7df8d3c80a70ba40f08d06809705cc2b4811700a6171402c8061003a012c032806b87a24dec0984065807e0972025c117036e00c675d804b0061018608b856902e6014c2e2801f00b3045c216807d09824342029c117006a16ec06684ef0922076201bc03702e6039401a804d81b2009a01bd2ad14fa4ab4576817309962a3402980e500b20134030813d027e05045c7857d02aa3b0c7218ec110a21e1c1f18a41006e3e642d040619c4a389c99b857d09e213cc3ce8f391575013600a92ad027643cc02684ef01d631ec273832125d50166956806901ee04ec075804c80a70ba42b8809f0d423d5c4288787148203ac029404d85920132028c1c900b20094374862f14fe05944de8065070e255c030817300d615c40bc8b7b0af22e2c06e8051076e13ba035c16512ae01ac045807f010e288c5c58dc316c501ae2be8b7a80cb29fc0b28bff14a10166012804183922af2012c5dd00de016410d802b00821774374862f02ba4e4c7ea8025047e05cc02a806480b301ac02c802b0dd24524113803d0c5e3f5403090f702e6043a035c02b00b200f42ee805b0eea08fc1208213013202a4035406f886631a4050406599fe17ac65b405b992e17ac6514059805618bc2ee8fdd0c5e17747c880e680830164020816880b30c3c020805b04de0e1c032860d0d3e486c2dc82350f5a29d43ca880900b2028a032c5dd0c5e4c0c0e9865b05820b1431390c9030d016e020862f00b628ac32d82d50dd20c3c46e80611776297a02dc0410c6218cc317869f046a00f41c3830f0bba1ba446e8a2b11b23f54030823f02e6297c73d8f1d17760bd462b8f6505b2206c548871f050a168c0e288570ffa0b8409e858110ba47240938a7c80a7039407b4041808209bc029805b061e177411381af046a02f4653405b84de0bbc30681af060e08d41274053870e02c4020c2ef061e18c431985dd0dd218bc11a805b070e255c9448a0102561e4c3ca80eb038a068c3c3879b0f5a44841e1821b043a0b5416c806500de05cc32d8053008232da037c62f01820dcc32d82a304c2014c03c8cb680cb0b544598273155a3e8482b877f1466059c11f8cb719620d8c4fe405b861e08d42ee86e902ee04d47ea823f00c2044c0598c570f261e1c02d406192da41bc1b98267004a06fc34186850cfa043413c405b826a0c3c3749121043600940b980b3196d0096039896d20de099c0e1868500490046096801080a7071c0084051960e0042025c11f0021010e0c98010807f0644008403d829a004201dc129002100d6008812d008900b628180428057065c0084019802205d404a826f0436065c10e89e711161a8c177838712ae00640418a2315222a2c79086310c66068c3c987950f361eb41e182d5017201cc556929513e500660088175032e279c4ab808f12422872001c0d524864adc92088c50346012c00140178022039400a84e7098603dc0cb90f3022a04c2008c013006a03740468011002e00640eb8657193a4a64895802b096a030c73882a519ee216c82d8579055900ae00c803503ae005c32b939f0c1a004407281890a0202b42478c9d253244ac11e8211199600ac01780af19de33c4085883d26be43d200bc03501ca33cc00b8f9302ae33b200bc03501f60582008c03501ca00648628227062e10c40b081d70cae00f401f89f5003200d418b80e5218a10c40b080d103ae00b40908c31024a020401e803f0cae04647af8501007606d400b8813020e00440ba80ff078204e201ec03500320c5c0c485af01ca018481880af159a00f4113813306e6024c71e403d8342073c25a403b807e089c1bd87bd04ce37b2016c019062e06248a481d70cae16bc1138339005a04bc063803d033e01440308053066a073c01d87bd00c9014e11e912b0f7a06e201ec0190e92448c253402d80320ce40c48199014a129a010c0d3142900660468019006a0104092812101ba0394016803d1862008414c808b04b6089c0659298807b023400c8035008232d4879812502420374072802d00260ba4029818f0042373c01e80c480a7016c029816080b706ec4c4405398de2622016c431086600b4055811a808742744a34019811a01bc04d80e10112089c18b825b2036016c00c816122ae197200cc1a701164524009806f135a48b481e80df0ca205b40298019199e010c097858502f6262202dc08b20360b9c02d92ef201e26240bd8181025d022601a80fb00de026c07092990492195c01a818d0ca6058407681a504b610c40458ce1219209dc044898906ca20a2076d0c907f610d2070c241047e02b44d6802f1f7e)) (q (ReplayFast.packedGroup 5 0x1f8413f84d101d217c2004c0bd00560054004898d02b9002600a8005005602f40058025043e1a3c920800913cd002e009812317b62b02002c02b000a00540098a5502462b0411a80bd0499001600e80150016009434f868f00564e4c5188e3505ae2a3c581837506fe001418382ed06ce015c1298eec800b009416b869f0da61e143c38f311dc21eac37783c90ae2071400282d2803b002c00bc02b02b9002e00b80250da600541778235265a04d48f0878f0015005e0008025002a05fc00b801b85de0e1c0a84017802a006c00b80011511006e0008b3e802f00040bf80250d3e1b4c71a8a4515462b7416b837505f62c0c0678553016d005600a81d114fd004601282350021005605e81690bba004c54180250056296c06d8011870e3c6c54588530cde291a006c5771ec1001e03680e2800b00042a68f5f01ba1712000c007000206140064001802a001c0db8117002e43440008fbf1091000600a8011000e06b40c4801d195a000469f82d10009000600a8569000e06b40c48001001e04cc00d40118ad2001c00892ad003a06b40c4800f000204cc1138655195a34fc00dc05110b5005600d80070002004c2bf8015026600ac02f8111044e32b200ac0e50029006e00d807b00d2021c010801f0046005c8da80e509c9008e00b80070002139c021934f02f2196c1ad861b009d007e003801e8043006c053807a803f039403a401b800e008a008c0170036004401d84e68037004400a4017800e19fc006c0e50329001e01e8015005600fc0008013008a04cc06c8227001a15fc00b801b000e139400f82bb1ce2054c0ac815b00cd007e8da807a8037089c009802b05d2044465581e10205005e000800d0afe00f400a8133044e011406c8013005603dc276801705d2044465581e1028e006c0988c0d012e00cc47c8020803700f4022802b037209040d480670ca2016c657400d802601c401e8001002a04cc006803b03e2077c07b9307002e1a0c34384c10036162405a90f9017e2dba00dc02b0386069480f836e801b000401e801500264ab42078651001a035c082809d0382059c69e400da55a194401e802f0052006c2608ed921a246d43914001802600ac0598001006a0714006859f02e6039401d80f705d2036406480530946038c5bd8143155e3cdc573400181ca00040ca818500ea00040ca818501b200342cf81730576007400f81bd03aa2b0c767401f86c23b12000c015001a167c0b9801f0002009c17482c9006204c49168c0c8063019400f4027802a00342cf817301ee024401382bb02f201a49168e768003007c01f8015001a167c0de8ac30062001c03180f70122) (q (ReplayFast.packedGroup 4 0x1e2c3c688110fc200040bf80130246009411a86a7017a002a004c017000700ac0048005002a00442cf800f0036279c00c80028037009434f802b06f606740f3856b0ae21bbc4ab88510f0e1e6c0ee8133151d003e008800f001200140428a26802300ac00480150bba004404189e705de006c0098a2680370094996401180560054002868f00221a7c012801b0002053c7af8aa3156e15dc377921710a21fc42c1845f08c600b455540118022004c5c7401180020124008850300262dfa008c00100923d7c0158015000a1a3c009814f138e2b0436a881505de03cc077801d0022462c12b401d846a1a9c25d86d5099e203c3ec87db0b9e17447a18791100608dc15b93a10e9642f42b982dc8023004c23384631f362dfa005c5ed0be219b426880e909a900260008047002a03c40028013001200ac56086a7046a4ce4413878d01661f840058b8f028a04742ba400b8002011c00980f122ee2dfa004c001008e0054078800500121e1c99c830d1f9e086c015800102c6011c5478aab00ba30ac55b4009804a1a7c00a800510a23c6c378802b00aa2aac0008f1b008e017431c8145156d0016009800514aa04d405e8011005628c2002c001000a00ac07c8015017a002c34f802500120b5c0ae8175046a47843d3855f01e21e2c3c6866d1022) (ReplayFast.packedGroup 2 0x1d10026000c5ca802b002a0004028800505de47a492082452659001600180408003000400981228003000c0b28001005605fc028808f03b6001c0b84003800a0024001800102fe004c0a781230aa202140b881db0176083400640098002002400a800302fe05d42af80f12672)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33968 : (runProg 6 (evenMask 217) (s33968,get4 s33968 0) p33968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h4 h20 h28 h30 h38 h50 h64 h68 h76 h84 h90 h100 h102 h107 h114 h117 h120 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33968 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z4995 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,Z6699,Z1706,Z1706⟩,⟨Z2660,Z7309,Z2660,Z2660⟩⟩,⟨⟨(R Z298 u102 102),(R Z4087 u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1092,(R (R (R Z5406 u50 50) u90 90) u114 114),Z1092,Z1092⟩,⟨(R u7 Z1987 7),(R (R Z6780 u4 4) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z7605,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4347 u50 50) u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1279 121),(R Z5608 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R (R Z6850 u4 4) u68 68),Z2242,Z2242⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z685,(R Z4595 u107 107),Z685,Z685⟩,⟨Z1554,(R Z5810 u107 107),Z1554,Z1554⟩,⟨Z2423,Z6969,Z2423,Z2423⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z878 20),Z5040,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1773,(R (R Z6728 u4 4) u68 68),Z1773,Z1773⟩,⟨(R u117 Z2764 117),Z7363,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z326 71),Z4203,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1119,(R Z5453 u100 100),Z1119,Z1119⟩,⟨(R u71 Z2023 71),(R (R Z6798 u4 4) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3030 57),(R Z7738 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4400 u50 50) u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1372,(R (R Z5663 u100 100) u107 107),Z1372,Z1372⟩,⟨(R u76 Z2287 76),(R (R Z6867 u4 4) u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3341⟩,⟨⟨(R u7 Z713 7),Z4643,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1588,(R (R Z5958 u4 4) u68 68),Z1588,Z1588⟩,⟨Z2459,Z7003,Z2459,Z2459⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5252 u50 50) u100 100) u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1826,(R (R Z6746 u4 4) u68 68),Z1826,Z1826⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7457,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4259 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R (R Z5498 u50 50) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),(R (R Z6814 u4 4) u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3105,Z7788,Z3105,Z3105⟩⟩,⟨⟨Z618,Z4450,Z618,Z618⟩,⟨(R u76 Z1426 76),(R Z5692 u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2336,Z6889,Z2336,Z2336⟩,Z3425⟩,⟨⟨(R u71 Z749 71),(R (R Z4686 u50 50) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1614,(R (R Z6010 u4 4) u68 68),Z1614,Z1614⟩,⟨Z2498,Z7050,Z2498,Z2498⟩,Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3947,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,(R (R (R Z5346 u50 50) u90 90) u114 114),Z1051,Z1051⟩,⟨(R u38 Z1928 38),(R (R Z6762 u4 4) u68 68),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z2938 57),Z7518,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4307 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1217 120),(R Z5551 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2177,(R (R Z6833 u4 4) u68 68),Z2177,Z2177⟩,(R u126 Z3205 126)⟩,⟨⟨Z651,(R Z4554 u107 107),Z651,Z651⟩,⟨Z1485,Z5772,Z1485,Z1485⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6926,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3472⟩,⟨⟨Z794,Z4953,Z794,Z794⟩,⟨(R Z1656 u128 128),(R Z6362 u28 28),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2619,Z7206,Z2619,Z2619⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3763,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z5014,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1723 38),(R (R Z6716 u4 4) u68 68),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2664,Z7329,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z306 7),Z4096,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1100 u30 30),Z5421,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1995 7),(R (R Z6785 u4 4) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7616,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z509,Z4363,Z509,Z509⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5617 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2247,(R (R Z6854 u4 4) u68 68),Z2247,Z2247⟩,Z3319⟩,⟨⟨Z692,(R (R (R Z4600 u50 50) u107 107) u114 114),Z692,Z692⟩,⟨Z1562,(R (R Z5827 u50 50) u114 114),Z1562,Z1562⟩,⟨Z2431,Z6976,Z2431,Z2431⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3841,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z5050,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1790,(R (R Z6733 u4 4) u68 68),Z1790,Z1790⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7368,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4223,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1127 u118 118),(R Z5473 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u38 Z2041 38),(R (R Z6802 u4 4) u68 68),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u57 Z3034 57),(R Z7751 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4415,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1376,(R Z5671 u100 100),Z1376,Z1376⟩,⟨Z2316,(R (R Z6871 u4 4) u68 68),Z2316,Z2316⟩,Z3378⟩,⟨⟨(R u7 Z720 7),(R (R Z4650 u50 50) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1592,(R (R Z5970 u4 4) u68 68),Z1592,Z1592⟩,⟨(R Z2475 u64 64),Z7013,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3614⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨(R u20 Z977 20),(R (R (R Z5279 u50 50) u107 107) u114 114),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1835,(R (R Z6750 u4 4) u68 68),Z1835,Z1835⟩,⟨(R u117 Z2862 117),(R Z7491 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4268 u90 90) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),(R Z5512 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2131 u107 107),(R (R Z6818 u4 4) u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3118 u128 128),Z7798,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z625,(R (R Z4478 u100 100) u107 107),Z625,Z625⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5701 u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2345 u125 125),Z6908,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3443⟩,⟨⟨Z772,(R (R Z4691 u50 50) u114 114),Z772,Z772⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6022 u4 4) u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2505 u128 128),Z7073,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3666⟩⟩,⟨⟨⟨Z247,(R Z4060 u90 90),Z247,Z247⟩,⟨(R u117 Z1064 117),(R (R (R (R Z5357 u50 50) u90 90) u100 100) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u38 Z1937 38),(R (R Z6767 u4 4) u68 68),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z2943 57),Z7537,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z436,Z4319,Z436,Z436⟩,⟨(R u120 Z1228 120),Z5559,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2186,(R (R Z6837 u4 4) u68 68),Z2186,Z2186⟩,Z3211⟩,⟨⟨Z657,Z4560,Z657,Z657⟩,⟨(R Z1496 u125 125),Z5782,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2386 126),Z6931,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3505⟩,⟨⟨Z798,Z4965,Z798,Z798⟩,⟨(R u1 Z1663 1),Z6435,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2626,Z7225,Z2626,Z2626⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5023 u50 50) u107 107) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R Z6720 u4 4) u68 68),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u20 Z2675 20),Z7336,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z317 7),Z4102,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1104,Z5426,Z1104,Z1104⟩,⟨(R u71 Z2010 71),(R (R Z6789 u4 4) u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7633 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4374 u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1358,(R Z5624 u107 107),Z1358,Z1358⟩,⟨Z2254,(R (R Z6859 u4 4) u68 68),Z2254,Z2254⟩,Z3323⟩,⟨⟨Z700,(R Z4618 u107 107),Z700,Z700⟩,⟨Z1574,Z5846,Z1574,Z1574⟩,⟨Z2443,Z6981,Z2443,Z2443⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R (R Z5216 u50 50) u114 114),Z917,Z917⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z6738 u4 4) u28 28) u68 68),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2842,Z7396,Z2842,Z2842⟩⟩,⟨⟨Z334,Z4228,Z334,Z334⟩,⟨(R u7 Z1137 7),Z5481,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2064 120),(R (R Z6806 u4 4) u68 68),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z3055 121),(R Z7763 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4431,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1385,(R (R Z5678 u100 100) u107 107),Z1385,Z1385⟩,⟨Z2321,(R (R Z6875 u4 4) u68 68),Z2321,Z2321⟩,Z3386⟩,⟨⟨(R u71 Z733 71),Z4666,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1598,(R (R Z5986 u4 4) u68 68),Z1598,Z1598⟩,⟨(R Z2480 u64 64),Z7021,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3882,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R Z5298 u50 50) u114 114),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z1871,(R (R (R Z6754 u4 4) u28 28) u68 68),Z1871,Z1871⟩,⟨(R u120 Z2910 120),Z7499,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4279 u90 90) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R (R Z5523 u100 100) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2159,(R (R Z6822 u4 4) u68 68),Z2159,Z2159⟩,⟨(R Z3123 u128 128),Z7830,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z632,(R Z4488 u100 100),Z632,Z632⟩,⟨(R Z1470 u30 30),(R Z5756 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2354 62),Z6917,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3451⟩,⟨⟨(R Z779 u12 12),Z4708,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1638,(R Z6063 u28 28),Z1638,Z1638⟩,⟨(R u57 Z2522 57),Z7155,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3675⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4071,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1077,(R Z5381 u90 90),Z1077,Z1077⟩,⟨(R u38 Z1945 38),(R (R Z6771 u4 4) u68 68),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u57 Z2947 57),Z7582,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z459,(R Z4334 u107 107),Z459,Z459⟩,⟨(R u57 Z1242 57),(R (R Z5575 u50 50) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2195,(R (R (R Z6842 u4 4) u28 28) u68 68),Z2195,Z2195⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z676 u30 30),(R (R Z4568 u50 50) u114 114),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u126 Z1530 126),(R Z5795 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2401,Z6947,Z2401,Z2401⟩,Z3521⟩,⟨⟨(R u76 Z802 76),Z4972,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1692 65),(R Z6554 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2638,Z7262,Z2638,Z2638⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R (R Z5030 u50 50) u114 114),Z859,Z859⟩,⟨Z1765,(R (R Z6724 u4 4) u68 68),Z1765,Z1765⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),Z7342,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z321 71),Z4120,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1110,(R Z5434 u107 107),Z1110,Z1110⟩,⟨(R u71 Z2018 71),(R (R Z6794 u4 4) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R Z7647 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4387 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1365 u28 28),(R (R Z5638 u50 50) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2267 u12 12),(R (R Z6863 u4 4) u68 68),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3327⟩,⟨⟨Z704,Z4624,Z704,Z704⟩,⟨Z1582,Z5868,Z1582,Z1582⟩,⟨Z2451,(R Z6993 u28 28),Z2451,Z2451⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z958,(R Z5238 u107 107),Z958,Z958⟩,⟨Z1820,(R (R Z6742 u4 4) u68 68),Z1820,Z1820⟩,⟨(R Z2850 u56 56),(R Z7424 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z342 7),Z4234,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),Z5489,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R (R Z6810 u4 4) u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3092 u64 64),Z7779,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4443,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1390,(R Z5686 u100 100),Z1390,Z1390⟩,⟨Z2328,(R (R Z6879 u4 4) u68 68),Z2328,Z2328⟩,Z3413⟩,⟨⟨(R u71 Z742 71),(R (R Z4674 u50 50) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1603,(R (R Z6002 u4 4) u68 68),Z1603,Z1603⟩,⟨Z2487,Z7026,Z2487,Z2487⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3915,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R (R Z5318 u90 90) u107 107),Z1044,Z1044⟩,⟨(R u117 Z1914 117),(R (R Z6758 u4 4) u68 68),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u120 (R Z2925 u118 118) 120) u128 128),Z7508,(R (R u120 (R Z2925 u118 118) 120) u128 128),(R (R u120 (R Z2925 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4289 u50 50) u90 90) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u20 Z1199 20),Z5543,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2164,(R (R Z6826 u4 4) u68 68),Z2164,Z2164⟩,(R u62 Z3181 62)⟩,⟨⟨Z646,(R (R (R Z4492 u50 50) u100 100) u114 114),Z646,Z646⟩,⟨Z1476,(R (R Z5762 u50 50) u114 114),Z1476,Z1476⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6921,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3458⟩,⟨⟨Z787,(R Z4944 u90 90),Z787,Z787⟩,⟨Z1646,Z6162,Z1646,Z1646⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7179,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3707⟩⟩,⟨⟨⟨Z294,Z4082,Z294,Z294⟩,⟨Z1083,(R (R (R Z5391 u50 50) u90 90) u114 114),Z1083,Z1083⟩,⟨(R u38 Z1950 38),(R (R Z6775 u4 4) u68 68),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u121 Z2952 121),Z7598,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4342,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1254 57),(R Z5590 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2207,(R (R (R Z6846 u4 4) u28 28) u68 68),Z2207,Z2207⟩,Z3256⟩,⟨⟨Z681,(R Z4590 u107 107),Z681,Z681⟩,⟨(R u126 Z1542 126),(R Z5801 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2407,Z6959,Z2407,Z2407⟩,Z3527⟩,⟨⟨Z811,(R (R Z4985 u50 50) u114 114),Z811,Z811⟩,⟨(R u65 Z1700 65),Z6639,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z7298,Z2646,Z2646⟩,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z825 1),(R (R (R Z4996 u50 50) u100 100) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1712,(R (R Z6713 u4 4) u68 68),Z1712,Z1712⟩,⟨Z2661,Z7311,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z302 7),Z4091,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1095,(R (R (R Z5407 u50 50) u90 90) u114 114),Z1095,Z1095⟩,⟨(R u7 Z1990 7),(R (R Z6781 u4 4) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z7607,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4348 u50 50) u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1280 121),Z5609,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,(R (R Z6851 u4 4) u68 68),Z2243,Z2243⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z686,(R Z4596 u107 107),Z686,Z686⟩,⟨Z1557,(R (R Z5817 u50 50) u114 114),Z1557,Z1557⟩,⟨Z2427,(R Z6972 u28 28),Z2427,Z2427⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3835,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z881,(R (R Z5042 u50 50) u114 114),Z881,Z881⟩,⟨Z1779,(R (R Z6729 u4 4) u68 68),Z1779,Z1779⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7364,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4215,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1124 u118 118),(R (R Z5467 u50 50) u114 114),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2030,(R (R Z6799 u4 4) u68 68),Z2030,Z2030⟩,⟨(R u57 Z3031 57),(R Z7742 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z578 76),Z4402,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1373,(R Z5665 u100 100),Z1373,Z1373⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z6868 u4 4) u68 68),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3372⟩,⟨⟨(R u7 Z714 7),Z4647,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1589,(R (R Z5959 u4 4) u68 68),Z1589,Z1589⟩,⟨Z2461,Z7006,Z2461,Z2461⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,(R Z5268 u107 107),Z969,Z969⟩,⟨Z1829,(R (R Z6747 u4 4) u68 68),Z1829,Z1829⟩,⟨(R u120 Z2856 120),Z7458,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4263 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),Z5502,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),(R (R Z6815 u4 4) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3106,Z7791,Z3106,Z3106⟩⟩,⟨⟨Z620,Z4452,Z620,Z620⟩,⟨Z1427,(R (R (R Z5693 u50 50) u100 100) u114 114),Z1427,Z1427⟩,⟨Z2339,Z6892,Z2339,Z2339⟩,Z3427⟩,⟨⟨(R u71 Z751 71),(R (R Z4687 u50 50) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6014 u4 4) u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u128 128),Z7056,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4055,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1053 117),(R Z5347 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u38 Z1930 38),(R (R Z6764 u4 4) u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u57 Z2939 57),(R Z7524 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4311 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,(R (R (R Z5553 u50 50) u107 107) u114 114),Z1222,Z1222⟩,⟨Z2180,(R (R Z6834 u4 4) u68 68),Z2180,Z2180⟩,(R u126 Z3206 126)⟩,⟨⟨Z652,(R Z4555 u107 107),Z652,Z652⟩,⟨Z1487,(R (R Z5774 u50 50) u114 114),Z1487,Z1487⟩,⟨(R u126 Z2377 126),Z6927,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3473⟩,⟨⟨(R u76 Z795 76),Z4956,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1657 u128 128),Z6370,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2620,(R Z7217 u28 28),Z2620,Z2620⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3764,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R Z5015 u50 50) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1730 38),(R (R Z6717 u4 4) u68 68),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2665,Z7332,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4097 u50 50) u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1101 u30 30),(R Z5422 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1996 7),(R (R Z6786 u4 4) u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7627,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z512,Z4367,Z512,Z512⟩,⟨(R Z1312 u28 28),(R Z5618 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2248,(R (R Z6856 u4 4) u68 68),Z2248,Z2248⟩,Z3320⟩,⟨⟨Z693,(R Z4602 u107 107),Z693,Z693⟩,⟨Z1563,(R (R Z5838 u50 50) u114 114),Z1563,Z1563⟩,⟨Z2435,Z6978,Z2435,Z2435⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5202 u50 50) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1791,(R (R Z6734 u4 4) u68 68),Z1791,Z1791⟩,⟨(R (R u117 Z2771 117) u125 125),Z7372,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4224,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z5475 u50 50) u107 107) u114 114),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u38 Z2043 38),(R (R Z6803 u4 4) u68 68),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u121 Z3045 121),(R Z7752 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4419,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1378,(R (R Z5673 u100 100) u107 107),Z1378,Z1378⟩,⟨Z2318,(R (R Z6872 u4 4) u68 68),Z2318,Z2318⟩,Z3382⟩,⟨⟨(R u7 Z722 7),(R (R Z4651 u50 50) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1594,(R (R Z5974 u4 4) u68 68),Z1594,Z1594⟩,⟨(R Z2477 u64 64),Z7016,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3879,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z983 20),(R Z5284 u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1839,(R (R Z6751 u4 4) u68 68),Z1839,Z1839⟩,⟨(R u117 Z2863 117),Z7494,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4275 u90 90),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u71 Z1169 71),(R (R Z5515 u50 50) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,(R (R (R Z6819 u4 4) u28 28) u68 68),Z2136,Z2136⟩,⟨(R Z3119 u128 128),Z7802,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z628,(R Z4483 u100 100),Z628,Z628⟩,⟨Z1447,(R Z5753 u107 107),Z1447,Z1447⟩,⟨(R Z2346 u125 125),Z6911,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3445⟩,⟨⟨Z773,(R (R Z4692 u50 50) u114 114),Z773,Z773⟩,⟨Z1633,(R (R Z6023 u4 4) u68 68),Z1633,Z1633⟩,⟨(R Z2506 u128 128),Z7105,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3668⟩⟩,⟨⟨⟨Z261,Z4063,Z261,Z261⟩,⟨(R u117 Z1067 117),(R (R Z5373 u90 90) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u38 Z1939 38),(R (R Z6768 u4 4) u68 68),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u57 Z2944 57),Z7548,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z440,(R Z4322 u100 100),Z440,Z440⟩,⟨(R Z1229 u84 84),(R (R Z5560 u50 50) u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2187,(R (R (R Z6839 u4 4) u28 28) u68 68),Z2187,Z2187⟩,Z3228⟩,⟨⟨Z663,Z4564,Z663,Z663⟩,⟨(R Z1497 u125 125),(R Z5789 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2390 126),Z6934,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3508⟩,⟨⟨Z799,Z4966,Z799,Z799⟩,⟨(R u1 Z1666 1),Z6442,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,Z7242,Z2632,Z2632⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3787,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z5024 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R (R Z6721 u4 4) u28 28) u68 68),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u20 Z2676 20),Z7337,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z318 71),Z4114,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,Z5429,Z1105,Z1105⟩,⟨(R u71 Z2012 71),(R (R Z6790 u4 4) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7637,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4375 u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1362 u28 28),(R (R Z5626 u50 50) u114 114),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2256,(R (R Z6860 u4 4) u68 68),Z2256,Z2256⟩,Z3324⟩,⟨⟨Z701,(R Z4619 u107 107),Z701,Z701⟩,⟨Z1579,(R (R Z5855 u50 50) u114 114),Z1579,Z1579⟩,⟨(R Z2448 u107 107),(R Z6982 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z919 20),(R (R Z5229 u50 50) u114 114),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z6739 u4 4) u68 68),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2843,Z7399,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4229 u50 50) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R (R Z5482 u50 50) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2076 120),(R (R Z6807 u4 4) u68 68),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3057 121),(R Z7766 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4434 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1386,(R (R Z5679 u100 100) u107 107),Z1386,Z1386⟩,⟨Z2322,(R (R Z6876 u4 4) u68 68),Z2322,Z2322⟩,Z3388⟩,⟨⟨(R u71 Z736 71),Z4667,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1600,(R (R (R Z5990 u4 4) u28 28) u68 68),Z1600,Z1600⟩,⟨Z2482,Z7022,Z2482,Z2482⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3883,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R (R Z5301 u50 50) u114 114),Z1023,Z1023⟩,⟨(R Z1897 u53 53),(R (R Z6755 u4 4) u68 68),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 Z2911 120),Z7500,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4283 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R Z5525 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2160,(R (R Z6823 u4 4) u68 68),Z2160,Z2160⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z635,(R (R (R Z4489 u50 50) u100 100) u114 114),Z635,Z635⟩,⟨(R Z1471 u30 30),(R Z5759 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6918,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3452⟩,⟨⟨(R Z780 u12 12),Z4731,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1640,Z6089,Z1640,Z1640⟩,⟨(R (R Z2530 u50 50) u53 53),Z7167,(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,Z3677⟩⟩,⟨⟨⟨Z268,(R Z4074 u100 100),Z268,Z268⟩,⟨Z1079,(R (R Z5382 u90 90) u107 107),Z1079,Z1079⟩,⟨(R u38 Z1946 38),(R (R Z6772 u4 4) u68 68),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u57 Z2948 57),(R Z7590 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z460,(R Z4335 u107 107),Z460,Z460⟩,⟨(R u57 Z1245 57),(R (R Z5576 u50 50) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2196,(R (R (R Z6843 u4 4) u28 28) u68 68),Z2196,Z2196⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z677 u30 30),Z4570,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u126 Z1535 126),(R (R (R Z5796 u50 50) u107 107) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2402,(R Z6949 u28 28),Z2402,Z2402⟩,Z3522⟩,⟨⟨(R u76 Z803 76),(R (R Z4973 u50 50) u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1694 65),Z6603,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2642,Z7263,Z2642,Z2642⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z5034,Z864,Z864⟩,⟨Z1767,(R (R Z6725 u4 4) u68 68),Z1767,Z1767⟩,⟨(R u117 Z2757 117),Z7347,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4191 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1113,(R (R Z5437 u50 50) u114 114),Z1113,Z1113⟩,⟨(R u71 Z2019 71),(R (R Z6795 u4 4) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),(R Z7649 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4391,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1366 u28 28),(R (R Z5641 u50 50) u114 114),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2280,(R (R Z6864 u4 4) u68 68),Z2280,Z2280⟩,Z3333⟩,⟨⟨Z705,(R (R Z4627 u50 50) u114 114),Z705,Z705⟩,⟨Z1583,Z5939,Z1583,Z1583⟩,⟨(R Z2452 u107 107),(R Z6995 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z964 u84 84),(R (R Z5241 u50 50) u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1821,(R (R Z6743 u4 4) u68 68),Z1821,Z1821⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7438,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4247,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),Z5493,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R (R Z6811 u4 4) u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7780,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4445 u50 50) u114 114),Z599,Z599⟩,⟨Z1391,(R (R (R Z5687 u50 50) u100 100) u114 114),Z1391,Z1391⟩,⟨Z2330,(R (R Z6880 u4 4) u68 68),Z2330,Z2330⟩,Z3415⟩,⟨⟨(R u71 Z745 71),(R (R Z4675 u50 50) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1604,(R (R Z6005 u4 4) u68 68),Z1604,Z1604⟩,⟨Z2489,Z7031,Z2489,Z2489⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3923,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1046 u53 53),(R (R (R Z5321 u50 50) u90 90) u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1919 u102 102),(R (R Z6759 u4 4) u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z7512 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4291 u50 50) u90 90) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1206 u56 56),Z5544,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2167,(R (R (R Z6829 u4 4) u28 28) u68 68),Z2167,Z2167⟩,(R u62 Z3182 62)⟩,⟨⟨Z647,(R Z4494 u100 100),Z647,Z647⟩,⟨Z1479,Z5766,Z1479,Z1479⟩,⟨(R u62 Z2364 62),(R Z6922 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3469⟩,⟨⟨Z788,(R (R (R Z4946 u50 50) u90 90) u114 114),Z788,Z788⟩,⟨Z1649,Z6279,Z1649,Z1649⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7185,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3708⟩⟩,⟨⟨⟨(R Z295 u102 102),Z4083,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1086,(R Z5395 u90 90),Z1086,Z1086⟩,⟨Z1977,(R (R Z6776 u4 4) u68 68),Z1977,Z1977⟩,⟨(R u121 Z2953 121),Z7601,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4343,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1274 121),(R Z5591 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2209,(R (R (R Z6847 u4 4) u28 28) u68 68),Z2209,Z2209⟩,Z3257⟩,⟨⟨Z682,(R Z4591 u107 107),Z682,Z682⟩,⟨(R u126 Z1546 126),(R (R (R Z5802 u50 50) u107 107) u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2412,(R Z6961 u28 28),Z2412,Z2412⟩,Z3528⟩,⟨⟨(R u1 Z814 1),Z4986,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),Z6659,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2647,Z7301,Z2647,Z2647⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z827 1),(R Z4997 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1714,(R (R Z6714 u4 4) u68 68),Z1714,Z1714⟩,⟨Z2662,Z7320,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z304 7),Z4094,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1097 u30 30),(R Z5411 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1992 7),(R (R Z6782 u4 4) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z7614,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z484,Z4350,Z484,Z484⟩,⟨(R Z1282 u90 90),(R (R Z5611 u50 50) u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2244,(R (R Z6852 u4 4) u68 68),Z2244,Z2244⟩,(R Z3263 u125 125)⟩,⟨⟨Z687,(R (R (R Z4597 u50 50) u107 107) u114 114),Z687,Z687⟩,⟨Z1558,(R (R Z5823 u50 50) u114 114),Z1558,Z1558⟩,⟨Z2429,Z6973,Z2429,Z2429⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3837,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5045 u50 50) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1787,(R (R Z6731 u4 4) u68 68),Z1787,Z1787⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7366,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4218 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1125 u118 118),Z5468,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u38 Z2032 38),(R (R Z6800 u4 4) u68 68),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u57 Z3032 57),(R Z7743 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4404,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1374,(R (R (R Z5666 u50 50) u100 100) u114 114),Z1374,Z1374⟩,⟨Z2295,(R (R Z6869 u4 4) u68 68),Z2295,Z2295⟩,Z3373⟩,⟨⟨(R u7 Z716 7),Z4648,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1590,(R (R Z5962 u4 4) u68 68),Z1590,Z1590⟩,⟨Z2463,Z7007,Z2463,Z2463⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z971 20),(R (R Z5271 u50 50) u114 114),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1830,(R (R Z6748 u4 4) u68 68),Z1830,Z1830⟩,⟨(R u120 Z2859 120),Z7459,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4266 u90 90) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),(R Z5509 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R (R Z6816 u4 4) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3107,Z7792,Z3107,Z3107⟩⟩,⟨⟨Z621,Z4467,Z621,Z621⟩,⟨(R u76 Z1430 76),(R (R (R Z5696 u50 50) u100 100) u114 114),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2342 u125 125),Z6901,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3428⟩,⟨⟨Z758,(R (R Z4688 u50 50) u114 114),Z758,Z758⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6018 u4 4) u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u128 128),Z7059,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4056,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1056 117),(R (R Z5353 u90 90) u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u38 Z1931 38),(R (R Z6765 u4 4) u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z2940 57),(R Z7527 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4315,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1223 120),(R Z5554 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2183,(R (R Z6835 u4 4) u68 68),Z2183,Z2183⟩,(R u126 Z3209 126)⟩,⟨⟨Z653,Z4558,Z653,Z653⟩,⟨Z1490,(R (R Z5777 u50 50) u114 114),Z1490,Z1490⟩,⟨(R u126 Z2380 126),Z6928,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3501⟩,⟨⟨(R u76 Z796 76),Z4959,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1658 u128 128),Z6386,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2623,Z7218,Z2623,Z2623⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3773,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z5021 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R Z6718 u4 4) u68 68),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2666,(R Z7333 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4099 u50 50) u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1102 u30 30),Z5424,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1997 7),(R (R Z6787 u4 4) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7628,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z514 u12 12),Z4371,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5619 u50 50) u107 107) u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2250,(R (R Z6857 u4 4) u68 68),Z2250,Z2250⟩,Z3321⟩,⟨⟨Z696,(R Z4614 u107 107),Z696,Z696⟩,⟨Z1566,(R (R Z5841 u50 50) u114 114),Z1566,Z1566⟩,⟨Z2437,Z6979,Z2437,Z2437⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z5212,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z6735 u4 4) u68 68),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7380,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4226,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R Z5476 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u38 Z2045 38),(R (R Z6804 u4 4) u68 68),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u121 Z3046 121),(R Z7754 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z591 76),Z4420,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1379,(R (R (R (R Z5674 u50 50) u100 100) u107 107) u114 114),Z1379,Z1379⟩,⟨Z2319,(R (R Z6873 u4 4) u68 68),Z2319,Z2319⟩,Z3384⟩,⟨⟨(R u7 Z723 7),(R (R Z4652 u50 50) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1595,(R (R Z5978 u4 4) u68 68),Z1595,Z1595⟩,⟨(R Z2478 u64 64),Z7019,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3880,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5286 u50 50) u114 114),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1842 u4 4),(R (R Z6752 u4 4) u68 68),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨(R u117 Z2865 117),Z7496,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z387,(R Z4276 u90 90),Z387,Z387⟩,⟨(R u71 Z1171 71),Z5516,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,(R (R Z6820 u4 4) u68 68),Z2151,Z2151⟩,⟨(R Z3120 u128 128),Z7808,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z629,(R Z4486 u100 100),Z629,Z629⟩,⟨Z1461,(R Z5754 u107 107),Z1461,Z1461⟩,⟨Z2348,Z6914,Z2348,Z2348⟩,Z3446⟩,⟨⟨Z774,Z4704,Z774,Z774⟩,⟨Z1634,(R (R Z6026 u4 4) u68 68),Z1634,Z1634⟩,⟨Z2507,Z7122,Z2507,Z2507⟩,Z3670⟩⟩,⟨⟨⟨(R u38 Z263 38),Z4064,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1070,(R (R (R Z5376 u50 50) u90 90) u114 114),Z1070,Z1070⟩,⟨(R u38 Z1940 38),(R (R (R Z6769 u4 4) u28 28) u68 68),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u57 Z2945 57),Z7561,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z446,Z4330,Z446,Z446⟩,⟨Z1235,(R (R Z5566 u50 50) u114 114),Z1235,Z1235⟩,⟨Z2188,(R (R (R Z6840 u4 4) u28 28) u68 68),Z2188,Z2188⟩,Z3231⟩,⟨⟨Z665,(R (R Z4566 u50 50) u114 114),Z665,Z665⟩,⟨(R Z1498 u125 125),(R (R (R Z5790 u50 50) u107 107) u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2393 126),Z6937,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3512⟩,⟨⟨Z800,(R Z4967 u100 100),Z800,Z800⟩,⟨(R u1 Z1672 1),Z6490,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2635,Z7258,Z2635,Z2635⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z5028 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z6722 u4 4) u68 68),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u20 Z2686 20),Z7338,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z319 71),Z4115,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1107,(R Z5431 u100 100),Z1107,Z1107⟩,⟨(R u71 Z2013 71),(R (R Z6791 u4 4) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3018,Z7639,Z3018,Z3018⟩⟩,⟨⟨Z519,(R Z4376 u100 100),Z519,Z519⟩,⟨(R Z1363 u28 28),(R (R Z5632 u50 50) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,(R (R Z6861 u4 4) u68 68),Z2259,Z2259⟩,Z3325⟩,⟨⟨Z702,(R Z4620 u107 107),Z702,Z702⟩,⟨Z1580,(R (R Z5856 u50 50) u114 114),Z1580,Z1580⟩,⟨(R Z2449 u107 107),Z6983,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z926 20),(R Z5235 u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1817 u107 107),(R (R Z6740 u4 4) u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7416,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4231 u50 50) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),Z5486,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R (R Z6808 u4 4) u28 28) u68 68),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z3059 121),(R Z7767 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4435 u107 107),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1388,(R Z5680 u100 100),Z1388,Z1388⟩,⟨Z2323,(R (R Z6877 u4 4) u68 68),Z2323,Z2323⟩,Z3390⟩,⟨⟨(R u71 Z739 71),Z4671,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1601,(R (R Z5994 u4 4) u68 68),Z1601,Z1601⟩,⟨Z2484,Z7024,Z2484,Z2484⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3885,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1025,(R (R Z5302 u50 50) u114 114),Z1025,Z1025⟩,⟨(R u117 Z1909 117),(R (R Z6756 u4 4) u68 68),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2914 120),(R Z7502 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4284 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1182,(R (R (R Z5526 u50 50) u100 100) u114 114),Z1182,Z1182⟩,⟨Z2161,(R (R Z6824 u4 4) u68 68),Z2161,Z2161⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z641,(R (R (R Z4490 u50 50) u100 100) u114 114),Z641,Z641⟩,⟨(R Z1472 u30 30),(R Z5760 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2358 62),Z6919,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3454⟩,⟨⟨(R Z783 u12 12),(R (R Z4931 u50 50) u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1643,Z6094,Z1643,Z1643⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7174,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3691⟩⟩,⟨⟨⟨Z287,(R Z4075 u100 100),Z287,Z287⟩,⟨Z1080,(R (R (R (R Z5384 u50 50) u90 90) u107 107) u114 114),Z1080,Z1080⟩,⟨(R u38 Z1948 38),(R (R Z6773 u4 4) u68 68),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u121 Z2949 121),(R Z7594 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4339,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1248 57),Z5580,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,(R (R (R Z6844 u4 4) u28 28) u68 68),Z2198,Z2198⟩,Z3254⟩,⟨⟨(R Z678 u30 30),Z4583,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u126 Z1536 126),(R Z5797 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2403,Z6950,Z2403,Z2403⟩,Z3524⟩,⟨⟨Z804,Z4978,Z804,Z804⟩,⟨(R u65 Z1695 65),Z6614,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2643,Z7267,Z2643,Z2643⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3825,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z866 20),(R (R Z5036 u50 50) u114 114),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1770,(R (R Z6726 u4 4) u68 68),Z1770,Z1770⟩,⟨(R u117 Z2758 117),(R Z7356 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z324 71),Z4195,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,Z5438,Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R (R (R Z6796 u4 4) u28 28) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),Z7662,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4392,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1368,(R (R Z5642 u50 50) u114 114),Z1368,Z1368⟩,⟨(R u76 Z2281 76),(R (R Z6865 u4 4) u68 68),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3337⟩,⟨⟨(R u7 Z707 7),(R (R Z4628 u50 50) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1585,(R (R Z5954 u4 4) u68 68),Z1585,Z1585⟩,⟨(R Z2453 u107 107),(R Z6996 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R Z5248 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1823,(R (R Z6744 u4 4) u68 68),Z1823,Z1823⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7455,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4251,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R (R Z5494 u50 50) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),(R (R Z6812 u4 4) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7783,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4447 u50 50) u114 114),Z609,Z609⟩,⟨Z1392,(R Z5688 u100 100),Z1392,Z1392⟩,⟨Z2332,(R (R Z6881 u4 4) u68 68),Z2332,Z2332⟩,Z3422⟩,⟨⟨(R u71 Z746 71),(R (R Z4676 u50 50) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1605,(R (R Z6006 u4 4) u68 68),Z1605,Z1605⟩,⟨Z2491,Z7035,Z2491,Z2491⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3935,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1047 u53 53),(R Z5322 u90 90),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u38 Z1925 38),(R (R Z6760 u4 4) u68 68),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7513,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4292 u50 50) u90 90) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1210,(R (R Z5545 u50 50) u114 114),Z1210,Z1210⟩,⟨Z2169,(R (R Z6831 u4 4) u68 68),Z2169,Z2169⟩,(R u62 Z3191 62)⟩,⟨⟨Z649,(R Z4510 u100 100),Z649,Z649⟩,⟨Z1481,Z5767,Z1481,Z1481⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6923,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3470⟩,⟨⟨(R u76 Z790 76),(R Z4947 u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1654 u128 128),Z6342,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2613,Z7189,Z2613,Z2613⟩,Z3710⟩⟩,⟨⟨⟨(R Z296 u102 102),Z4084,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1088,(R (R (R Z5397 u50 50) u90 90) u114 114),Z1088,Z1088⟩,⟨(R u7 Z1984 7),(R (R Z6777 u4 4) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z7602,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z473,Z4344,Z473,Z473⟩,⟨(R u121 Z1276 121),(R (R (R Z5592 u50 50) u100 100) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,(R (R Z6848 u4 4) u68 68),Z2210,Z2210⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z683,(R Z4592 u107 107),Z683,Z683⟩,⟨(R Z1547 u90 90),(R (R (R Z5805 u50 50) u107 107) u114 114),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2413,Z6965,Z2413,Z2413⟩,Z3530⟩,⟨⟨(R u1 Z817 1),Z4990,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z6691,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,Z7307,Z2649,Z2649⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3762,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z5001 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1717 38),(R (R Z6715 u4 4) u68 68),(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨Z2663,Z7323,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z305 7),Z4095,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1098 u30 30),(R Z5419 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1993 7),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z7615,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4352,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5616,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2245,(R (R Z6853 u4 4) u68 68),Z2245,Z2245⟩,Z3318⟩,⟨⟨Z689,(R (R (R Z4599 u50 50) u107 107) u114 114),Z689,Z689⟩,⟨Z1560,(R (R Z5826 u50 50) u114 114),Z1560,Z1560⟩,⟨Z2430,Z6975,Z2430,Z2430⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3840,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5046 u50 50) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1788,(R (R Z6732 u4 4) u68 68),Z1788,Z1788⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7367,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4219 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1126 u118 118),Z5472,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2035,(R (R Z6801 u4 4) u68 68),Z2035,Z2035⟩,⟨(R u57 Z3033 57),(R Z7745 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4414,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1375,(R Z5670 u100 100),Z1375,Z1375⟩,⟨Z2310,(R (R Z6870 u4 4) u68 68),Z2310,Z2310⟩,Z3375⟩,⟨⟨(R u7 Z719 7),(R (R Z4649 u50 50) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,(R (R Z5966 u4 4) u68 68),Z1591,Z1591⟩,⟨Z2472,Z7011,Z2472,Z2472⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z974 20),(R Z5277 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1832,(R (R Z6749 u4 4) u68 68),Z1832,Z1832⟩,⟨(R u120 Z2860 120),Z7489,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4267 u90 90) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),Z5511,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),(R (R Z6817 u4 4) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3117,Z7794,Z3117,Z3117⟩⟩,⟨⟨Z623,(R Z4474 u100 100),Z623,Z623⟩,⟨(R u76 Z1439 76),(R (R (R Z5697 u50 50) u100 100) u114 114),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2344 u125 125),Z6905,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3430⟩,⟨⟨Z768,(R (R Z4689 u50 50) u114 114),Z768,Z768⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z6021 u4 4) u68 68),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2504 u128 128),Z7070,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4059 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1058 117),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u38 Z1936 38),(R (R Z6766 u4 4) u68 68),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u57 Z2941 57),(R Z7530 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4316,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1224 120),(R Z5558 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2185,(R (R Z6836 u4 4) u68 68),Z2185,Z2185⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨Z654,Z4559,Z654,Z654⟩,⟨(R Z1495 u125 125),(R (R Z5778 u50 50) u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2384 126),Z6929,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3503⟩,⟨⟨(R u76 Z797 76),(R (R Z4960 u50 50) u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1659,Z6394,Z1659,Z1659⟩,⟨Z2625,Z7224,Z2625,Z2625⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3774,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z5022 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z6719 u4 4) u68 68),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2674,Z7334,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4100 u50 50) u114 114),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1103,(R (R Z5425 u50 50) u114 114),Z1103,Z1103⟩,⟨(R u71 Z2007 71),(R (R Z6788 u4 4) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7630,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z515 u12 12),Z4372,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1341,(R Z5620 u107 107),Z1341,Z1341⟩,⟨Z2253,(R (R Z6858 u4 4) u68 68),Z2253,Z2253⟩,Z3322⟩,⟨⟨Z699,(R Z4615 u107 107),Z699,Z699⟩,⟨Z1572,(R (R Z5842 u50 50) u114 114),Z1572,Z1572⟩,⟨Z2441,Z6980,Z2441,Z2441⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5213 u107 107),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1814 u100 100),(R (R Z6737 u4 4) u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2825,Z7392,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z333 71),Z4227,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R Z5480 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2055 u56 56),(R (R Z6805 u4 4) u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3048 121),(R Z7760 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4422 u100 100),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1381,(R (R Z5675 u100 100) u107 107),Z1381,Z1381⟩,⟨Z2320,(R (R Z6874 u4 4) u68 68),Z2320,Z2320⟩,Z3385⟩,⟨⟨(R u7 Z725 7),Z4654,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1597,(R (R Z5982 u4 4) u68 68),Z1597,Z1597⟩,⟨(R Z2479 u64 64),Z7020,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R Z5292 u50 50) u114 114),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨(R Z1843 u4 4),(R (R Z6753 u4 4) u68 68),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2869,Z7498,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4278 u90 90) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R Z5522 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2157,(R (R Z6821 u4 4) u68 68),Z2157,Z2157⟩,⟨Z3121,Z7828,Z3121,Z3121⟩⟩,⟨⟨Z631,(R Z4487 u100 100),Z631,Z631⟩,⟨(R Z1469 u30 30),(R (R (R Z5755 u50 50) u107 107) u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2351 62),Z6916,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3447⟩,⟨⟨Z778,Z4706,Z778,Z778⟩,⟨Z1637,Z6043,Z1637,Z1637⟩,⟨(R u57 Z2521 57),(R Z7134 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3672⟩⟩,⟨⟨⟨(R u38 Z266 38),Z4067,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1076,(R Z5380 u90 90),Z1076,Z1076⟩,⟨(R u38 Z1943 38),(R (R Z6770 u4 4) u68 68),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u57 Z2946 57),Z7564,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z450,Z4331,Z450,Z450⟩,⟨(R u57 Z1239 57),(R (R Z5572 u50 50) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,(R (R (R Z6841 u4 4) u28 28) u68 68),Z2194,Z2194⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z675 u30 30),(R (R Z4567 u50 50) u114 114),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1499 u125 125),(R Z5791 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2396 u102 102),Z6946,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3519⟩,⟨⟨(R u76 Z801 76),Z4971,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1689 65),(R Z6550 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2637,Z7261,Z2637,Z2637⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z5029,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R Z6723 u4 4) u68 68),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨(R u120 Z2697 120),Z7340,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4119,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,Z5433,Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R (R Z6793 u4 4) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),(R Z7646 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4383,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1364 u28 28),Z5633,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2265 u12 12),(R (R Z6862 u4 4) u68 68),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3326⟩,⟨⟨Z703,Z4623,Z703,Z703⟩,⟨Z1581,(R (R Z5862 u50 50) u114 114),Z1581,Z1581⟩,⟨(R Z2450 u107 107),Z6988,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z943,Z5237,Z943,Z943⟩,⟨Z1819,(R (R Z6741 u4 4) u68 68),Z1819,Z1819⟩,⟨(R (R Z2849 u53 53) u56 56),Z7421,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4232 u50 50) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R (R Z5488 u50 50) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R (R Z6809 u4 4) u68 68),Z2083,Z2083⟩,⟨Z3071,Z7778,Z3071,Z3071⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4439,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1389,(R (R (R Z5681 u50 50) u100 100) u114 114),Z1389,Z1389⟩,⟨Z2325,(R (R Z6878 u4 4) u68 68),Z2325,Z2325⟩,Z3412⟩,⟨⟨(R u71 Z740 71),Z4672,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1602,(R (R Z5998 u4 4) u68 68),Z1602,Z1602⟩,⟨Z2485,Z7025,Z2485,Z2485⟩,Z3644⟩⟩,⟨⟨⟨Z194,Z3886,Z194,Z194⟩,⟨Z1028,(R Z5314 u90 90),Z1028,Z1028⟩,⟨(R u117 Z1911 117),(R (R Z6757 u4 4) u68 68),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2923 120),Z7503,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4288 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u20 Z1193 20),(R Z5531 u100 100),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2162,(R (R Z6825 u4 4) u68 68),Z2162,Z2162⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z644,(R (R (R Z4491 u50 50) u100 100) u114 114),Z644,Z644⟩,⟨Z1475,Z5761,Z1475,Z1475⟩,⟨(R u62 Z2360 62),Z6920,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3456⟩,⟨⟨(R u76 Z785 76),(R Z4937 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1644,Z6155,Z1644,Z1644⟩,⟨(R u121 Z2547 121),Z7176,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3696⟩⟩,⟨⟨⟨Z290,(R Z4076 u100 100),Z290,Z290⟩,⟨Z1082,(R (R Z5385 u90 90) u107 107),Z1082,Z1082⟩,⟨(R u38 Z1949 38),(R (R Z6774 u4 4) u68 68),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u121 Z2951 121),(R Z7595 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4340,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1253 57),(R (R Z5589 u100 100) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2204,(R (R (R Z6845 u4 4) u28 28) u68 68),Z2204,Z2204⟩,Z3255⟩,⟨⟨Z680,Z4587,Z680,Z680⟩,⟨(R u126 Z1541 126),(R Z5800 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2404,Z6955,Z2404,Z2404⟩,Z3525⟩,⟨⟨Z808,(R Z4979 u100 100),Z808,Z808⟩,⟨(R u65 Z1698 65),Z6615,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z7295,Z2645,Z2645⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z875 20),Z5037,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1771,(R (R Z6727 u4 4) u68 68),Z1771,Z1771⟩,⟨(R u117 Z2761 117),(R Z7359 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z325 71),Z4199,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1116,(R (R (R Z5448 u50 50) u100 100) u114 114),Z1116,Z1116⟩,⟨(R u71 Z2022 71),(R (R Z6797 u4 4) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3029 57),(R Z7691 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4399 u50 50) u114 114),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1369,Z5646,Z1369,Z1369⟩,⟨(R u76 Z2284 76),(R (R Z6866 u4 4) u68 68),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3339⟩,⟨⟨(R u7 Z710 7),Z4642,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1586,(R (R Z5957 u4 4) u68 68),Z1586,Z1586⟩,⟨Z2454,Z7002,Z2454,Z2454⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R (R Z5249 u100 100) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1824,(R (R Z6745 u4 4) u68 68),Z1824,Z1824⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7456,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4255 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),(R (R Z5497 u50 50) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),(R (R Z6813 u4 4) u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7787,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z615,(R (R Z4448 u50 50) u114 114),Z615,Z615⟩,⟨Z1393,(R Z5691 u100 100),Z1393,Z1393⟩,⟨Z2334,(R (R Z6883 u4 4) u68 68),Z2334,Z2334⟩,Z3424⟩,⟨⟨(R u71 Z748 71),(R (R Z4685 u50 50) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,(R (R Z6007 u4 4) u68 68),Z1606,Z1606⟩,⟨Z2495,Z7036,Z2495,Z2495⟩,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3939 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u53 53),(R (R (R Z5334 u50 50) u90 90) u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u38 Z1927 38),(R (R Z6761 u4 4) u68 68),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z7515,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4294 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1212 120),Z5550,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2173,(R (R Z6832 u4 4) u68 68),Z2173,Z2173⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨Z650,(R Z4511 u100 100),Z650,Z650⟩,⟨Z1484,(R (R Z5768 u50 50) u114 114),Z1484,Z1484⟩,⟨(R u62 Z2367 62),Z6925,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3471⟩,⟨⟨(R u76 Z791 76),Z4952,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1655 u128 128),Z6351,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2617,Z7203,Z2617,Z2617⟩,Z3712⟩⟩,⟨⟨⟨(R Z297 u102 102),(R Z4086 u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1089,(R (R (R Z5403 u50 50) u90 90) u114 114),Z1089,Z1089⟩,⟨(R u7 Z1986 7),(R (R Z6779 u4 4) u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z7603,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4346 u50 50) u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1277 121),(R Z5597 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,(R (R Z6849 u4 4) u68 68),Z2212,Z2212⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z684,(R Z4594 u107 107),Z684,Z684⟩,⟨Z1553,(R (R (R Z5806 u50 50) u107 107) u114 114),Z1553,Z1553⟩,⟨Z2415,Z6968,Z2415,Z2415⟩,Z3531⟩,⟨⟨(R u1 Z821 1),(R Z4994 u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1704 65),Z6694,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,Z7308,Z2658,Z2658⟩,Z3757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33968 ok33968)
