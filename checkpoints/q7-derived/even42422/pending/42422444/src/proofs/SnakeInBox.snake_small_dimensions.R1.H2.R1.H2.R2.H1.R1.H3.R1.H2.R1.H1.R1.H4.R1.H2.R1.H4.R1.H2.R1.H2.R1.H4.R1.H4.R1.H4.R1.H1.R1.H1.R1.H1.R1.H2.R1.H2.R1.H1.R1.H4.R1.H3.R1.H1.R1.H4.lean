import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s40504 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195211) (lf 882802289893998640) (lf 90117)) (node (lf 14966579355) (lf 900805692213428252) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342723) (lf 1116994970223149114) (lf 112713432342723) (lf 112713432342723)) (node (lf 13208400242012188368994) (lf 828755799320117260) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 1400971) (lf 3408249) (lf 1400971) (lf 1400971)) (node (lf 88859811120685952419553286) (lf 1116994970222805032) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 59928551710733) (lf 936823497136144392) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911055) (lf 101165002588180) (lf 16040911055) (lf 16040911055))) (node (node (lf 7674638256168252833928) (lf 94564711235595) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 130304007577741) (lf 900814490185564204) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 134703328460868) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284664) (lf 7674593216869081333786) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 50029725442067) (lf 1035940071326973963) (lf 50029725442067) (lf 50029725442067)) (node (lf 101717107859607) (lf 837769590544482358) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 1044936277747367944) (lf 15101305051) (lf 15101305051)) (node (lf 3473693) (lf 828753601907441700) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3178841) (lf 936859785516154954) (lf 1335435)) (node (lf 15100813471) (lf 954848889621086236) (lf 15100813471) (lf 15100813471)) (node (lf 1695945) (lf 1035944469373550656) (lf 1695945) (lf 1695945)) (node (lf 66527500755045) (lf 7674728317161321299980) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727112241161) (lf 981896874993221672) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510062301325) (lf 1103475377126588436) (lf 121510062301325) (lf 121510062301325)) (node (lf 958547) (lf 8560289130689348747284) (lf 958547) (lf 958547))) (node (node (lf 1220629) (lf 6711312395) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 900819985864507444) (lf 7449468971) (lf 7449468971)) (node (lf 48933972369477) (lf 630578720528236552) (lf 48933972369477) (lf 48933972369477)) (node (lf 909407) (lf 8560172040397571784730) (lf 909407) (lf 909407))) (node (node (lf 8043618172539944263818) (lf 126450683117579) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 102816351084699) (lf 7822320307239519846454) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195679) (lf 1044909887320686600) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457321) (lf 1044936279626416164) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630814725) (lf 3342687) (lf 8191291225207982391364) (lf 4630814725)) (node (lf 15235080355) (lf 1008900880973791272) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 9150539933640156676168) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835915977) (lf 5682272796012252938260) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187979) (lf 918820090991050763) (lf 1187979) (lf 1187979)) (node (lf 102815948431523) (lf 1117015860944044072) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 1103509462792863776) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 6494019608349008805910) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670533) (lf 918836583665713163) (lf 117108525670533) (lf 117108525670533)) (node (lf 3288703017) (lf 1116994970222805044) (lf 3288703017) (lf 3288703017)) (node (lf 2023647) (lf 8559982879317617229832) (lf 2023647) (lf 2023647)) (node (lf 3326217) (lf 8560027928508030550048) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 1116978477548240924) (lf 86322065875085) (lf 86322065875085)) (node (lf 483383) (lf 1035927976699265078) (lf 483383) (lf 483383)) (node (lf 123710025212065) (lf 8781316788803793485836) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260721) (lf 882806693175001126) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9740061023700435124228) (lf 3424615) (lf 8560289163674697580624) (lf 9740061023700435124228)) (node (lf 88253503491431971867082756) (lf 100059853537320) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12175202411205714526218) (lf 981901273710936148) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1941613) (lf 7231862348601457147924) (lf 1941613) (lf 1941613))) (node (node (lf 2214731785) (lf 116557561364520) (lf 2214731785) (lf 2214731785)) (node (lf 90673421184014633310388236) (lf 7822239236948668891180) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436448785) (lf 1103478677137915946) (lf 5436448785) (lf 5436448785)) (node (lf 16712130791) (lf 1044917583902081046) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659209) (lf 123151745286151) (lf 10134659209) (lf 10134659209)) (node (lf 12550856883) (lf 1008918473160097844) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224275530) (lf 828753600028393480) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277077) (lf 1044936279357980704) (lf 3277077) (lf 3277077))) (node (node (lf 8117414157133615890572) (lf 1116978477548339228) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161633475) (lf 7822338323837052616762) (lf 14161633475) (lf 14161633475)) (node (lf 1892579) (lf 8191048000041778364428) (lf 1892579) (lf 1892579)) (node (lf 3277119) (lf 8560081977201117233194) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 155655) (lf 3490125) (lf 936845485422542896) (lf 155655)) (node (lf 35736342749213) (lf 1008892084880932892) (lf 35736342749213) (lf 35736342749213)) (node (lf 112713432342661) (lf 1008916274136809536) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 8191120057635816423436) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217805837) (lf 3506553) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005875298467) (lf 119852807749672) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249124497688531386380) (lf 666609718516678668) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449976881) (lf 882786896731209748) (lf 7449976881) (lf 7449976881))) (node (node (lf 1812127763) (lf 102258474123275) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488486564) (lf 8265096202707324796972) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107586627) (lf 134704133767248) (lf 6107586627) (lf 6107586627)) (node (lf 2105589) (lf 7674611231267590848538) (lf 2105589) (lf 2105589))) (node (node (lf 85232590957989897410068490) (lf 1008922871206674443) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107986675685277862) (lf 8043618185729653817398) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101305045) (lf 882780299661443080) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 8560036937906308562980) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3342681) (lf 999913478834339920) (lf 1597603)) (node (lf 15100813457) (lf 9150593952646429409308) (lf 15100813457) (lf 15100813457)) (node (lf 1892559) (lf 1035947767908483136) (lf 1892559) (lf 1892559)) (node (lf 7047274537) (lf 909804096448970764) (lf 7047274537) (lf 7047274537))) (node (node (lf 7527046286980976582794) (lf 3506559) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 57727649128457) (lf 1117004865827602472) (lf 57727649128457) (lf 57727649128457)) (node (lf 8117504253868195217548) (lf 936830094205911060) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811091) (lf 7674566193072293806102) (lf 811091) (lf 811091))) (node (node (lf 46732801187861) (lf 837769590141796363) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 1008906378532012084) (lf 11879702699) (lf 11879702699)) (node (lf 12544308436063486623764) (lf 6124985639985762959368) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162371) (lf 8191291202118238208026) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236565) (lf 1117019159478976523) (lf 18143888236565) (lf 18143888236565)) (node (lf 846779546229620890) (lf 918834386253217846) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967070879) (lf 5903624713299868942348) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 8560199067492894195748) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 1044942872669519940) (lf 13221568645)) (node (lf 1351717) (lf 100059182432296) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 9150593976835685220424) (lf 15638012101) (lf 15638012101)) (node (lf 16644907208) (lf 8559964871516177481748) (lf 16644907208) (lf 16644907208))) (node (node (lf 1302667) (lf 1116978477548142599) (lf 1302667) (lf 1302667)) (node (lf 12550791339) (lf 819749693805723692) (lf 12550791339) (lf 12550791339)) (node (lf 1695947) (lf 1103489671851704356) (lf 1695947) (lf 1695947)) (node (lf 991349) (lf 8560081966206000955414) (lf 991349) (lf 991349))) (node (node (lf 1252017190627065862) (lf 102263910334522) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 91880723694654925561987088) (lf 119852807749684) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135254830104726) (lf 7674566185375712411656) (lf 135254830104726) (lf 135254830104726)) (node (lf 3260685) (lf 747685504979615776) (lf 3260685) (lf 3260685))) (node (node (lf 121506572230797) (lf 7822194192156302082076) (lf 121506572230797) (lf 121506572230797)) (node (lf 175926222913568) (lf 954865381221597242) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709890896033) (lf 7453160222693544607756) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424565) (lf 999900283486847014) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205152083120300038) (lf 3408241) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 94569074278532) (lf 981884780365135912) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410282221763) (lf 1117009263874310228) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315693645) (lf 6494001592850987663380) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436088337) (lf 126450682626059) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 7822257251347178405932) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573325) (lf 936845487368699952) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781943) (lf 7231844337501482516506) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416376969) (lf 126450682822667) (lf 12416376969) (lf 12416376969)) (node (lf 12550824083) (lf 1008922871206674484) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350171) (lf 8191102041038283653128) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227927) (lf 8560172043696106668064) (lf 3227927) (lf 3227927))) (node (node (lf 270367) (lf 8264961085922410414108) (lf 270367) (lf 270367)) (node (lf 55530505150531) (lf 8043735281518988918842) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859747) (lf 828750301761896460) (lf 1859747) (lf 1859747)) (node (lf 3440961) (lf 1044936280029069354) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 999895880608448560) (lf 548883)) (node (lf 53330676293661) (lf 7822320292945868685340) (lf 53330676293661) (lf 53330676293661)) (node (lf 7822338331541218279556) (lf 981896874993221696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911075) (lf 792710506137124876) (lf 16040911075) (lf 16040911075))) (node (node (lf 81000834017453136196747268) (lf 3375485) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 126456052375714) (lf 136347495432232) (lf 126456052375714) (lf 126456052375714)) (node (lf 121510062301387) (lf 1103472078054785036) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315726385) (lf 909808494495481876) (lf 7315726385) (lf 7315726385))) (node (node (lf 10403094675) (lf 109955995041803) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488437388) (lf 8265123224305089069100) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 134706147213400) (lf 14295916739) (lf 14295916739)) (node (lf 2007277) (lf 7674638252865355120666) (lf 2007277) (lf 2007277))) (node (node (lf 102814874558611) (lf 1117009263874179083) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107986125593821334) (lf 9150422830154240180278) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832803997) (lf 7674755336560062316552) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 8560054952304818077732) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3473755) (lf 127555697705048) (lf 1409359877)) (node (lf 2885984291) (lf 94561490010152) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 1117015860944044096) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258153) (lf 8191291194421656813580) (lf 7047258153) (lf 7047258153))) (node (node (lf 385041) (lf 774704900767711243) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 1035944469373550632) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 1103469879971020826) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023669) (lf 6272631657866327261206) (lf 2023669) (lf 2023669))) (node (node (lf 10182981059645083369476) (lf 981884780365135883) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16040452267) (lf 102258876825652) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 8559955857719852957704) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 1044919782925336602) (lf 3318163) (lf 3318163))) (node (node (lf 10477894764999764770828) (lf 837755296490520604) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12684992669) (lf 954863183272247350) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018337) (lf 6493920523659648335884) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391789) (lf 999889283538681892) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3375461) (lf 936859779073704010) (lf 11074183301)) (node (lf 29140078370853) (lf 112155286732840) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012041) (lf 9150539935839179931724) (lf 15638012041) (lf 15638012041)) (node (lf 16040878251) (lf 693635712381304852) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695903) (lf 94567328481320) (lf 1695903) (lf 1695903)) (node (lf 26941055131685) (lf 954857684640104492) (lf 26941055131685) (lf 26941055131685)) (node (lf 1958095) (lf 1103512761596231716) (lf 1958095) (lf 1958095)) (node (lf 2040053) (lf 7674728322658879438870) (lf 2040053) (lf 2040053))) (node (node (lf 12282159251) (lf 109955995140103) (lf 12282159251) (lf 12282159251)) (node (lf 97318457409680) (lf 136347495432244) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769417) (lf 6493992579054663139336) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 7674638256163890004000) (lf 3211535) (lf 3211535))) (node (node (lf 121506840682637) (lf 819740897712701468) (lf 121506840682637) (lf 121506840682637)) (node (lf 6644342851) (lf 1035930175722225722) (lf 6644342851) (lf 6644342851)) (node (lf 1153045214564941984) (lf 6125012663782550487052) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408183) (lf 882796792335859750) (lf 3408183) (lf 3408183)))) (node (node (node (lf 109960827576452) (lf 3539313) (lf 109960827576452) (lf 109960827576452)) (node (lf 1368103) (lf 1116992771199516712) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 1035951066443448416) (lf 14698537163) (lf 14698537163)) (node (lf 1941677) (lf 7231889370199221420052) (lf 1941677) (lf 1941677))) (node (node (lf 11879456909) (lf 94561490010123) (lf 11879456909) (lf 11879456909)) (node (lf 103915460059301) (lf 954857684640202796) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085556881) (lf 1103512762401538096) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988264583272) (lf 6125057707475405668378) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12416458889) (lf 1008916274136809479) (lf 12416458889) (lf 12416458889)) (node (lf 1387172460461703188) (lf 119853479051316) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066907) (lf 828759097586614280) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 8560226086891635212320) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 7379535384781250838556) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 9150539925943575281722) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 8560009903114404757516) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 1044928579018358826) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 909834889216999492) (lf 1204357)) (node (lf 10625756967207516225552) (lf 8265060165114212745244) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 954875284611965060) (lf 1117004865827602496) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16577781927) (lf 909828289194442764) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552868493) (lf 3473789) (lf 112711552868493) (lf 112711552868493)) (node (lf 22542605918217) (lf 109957874253864) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849485) (lf 134702523580428) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657385143260479536) (lf 8781587009179482718228) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 12013723795) (lf 116557561364532) (lf 12013723795) (lf 12013723795)) (node (lf 401455) (lf 1035922479141126188) (lf 401455) (lf 401455)) (node (lf 1728659) (lf 6272523563778688778248) (lf 1728659) (lf 1728659)) (node (lf 1941693) (lf 936849887898239002) (lf 1941693) (lf 1941693))) (node (node (lf 120409073901723) (lf 1117012562409111563) (lf 120409073901723) (lf 120409073901723)) (node (lf 3959775259) (lf 1008906378532094006) (lf 3959775259) (lf 3959775259)) (node (lf 6510338127) (lf 8191291192222633558024) (lf 6510338127) (lf 6510338127)) (node (lf 3227943) (lf 8560081973902582349860) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3211615) (lf 7674755369545411149892) (lf 2483134469)) (node (lf 12013838499) (lf 900814488306286632) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 8265060189303468556360) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032777) (lf 1044912086343942156) (lf 8121032777) (lf 8121032777))) (node (node (lf 385055) (lf 837755296490422283) (lf 385055) (lf 385055)) (node (lf 10994520702001000833034) (lf 1035947767908483112) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7449747535) (lf 1103472079396962336) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 738672808166719510) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670547) (lf 102258876825607) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622125) (lf 981886979388424244) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002017000365523092) (lf 6051225685288554807304) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211529) (lf 6493992592248802672672) (lf 3211529) (lf 3211529))) (node (node (lf 1279039888305586188) (lf 981870486713860124) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4362526767) (lf 9150566945342316298294) (lf 4362526767) (lf 4362526767)) (node (lf 1585320401457315872) (lf 7674512144379207122956) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522861) (lf 828759099599880230) (lf 3522861) (lf 3522861)))) (node (node (node (lf 73735) (lf 3506533) (lf 1071967769371279434) (lf 73735)) (node (lf 55528894308389) (lf 6711312424) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107132035209) (lf 9150593979034708475980) (lf 128107132035209) (lf 128107132035209)) (node (lf 130857723248810) (lf 720657310145576980) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1140957193) (lf 102258474024971) (lf 1140957193) (lf 1140957193)) (node (lf 26941055082509) (lf 1035922479140732972) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223439) (lf 1103489671985922086) (lf 6510223439) (lf 6510223439)) (node (lf 8121147447) (lf 909809594007109654) (lf 8121147447) (lf 8121147447))) (node (node (lf 100615985488019) (lf 116557561364544) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691421747) (lf 1008916274136809524) (lf 3691421747) (lf 3691421747)) (node (lf 1549304248956297288) (lf 738665111585325064) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3522835) (lf 882806692772347936) (lf 3522835) (lf 3522835))) (node (node (lf 8117288054694580748428) (lf 918820090991247388) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235326147) (lf 8043681238323460374586) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 7231817308207136849932) (lf 6913040483) (lf 6913040483)) (node (lf 3473723) (lf 8560226090190170095654) (lf 3473723) (lf 3473723)))) (node (node (node (lf 352267) (lf 3473779) (lf 352267) (lf 352267)) (node (lf 56628540153895) (lf 981886979388424232) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921925) (lf 1103473177297993736) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927759) (lf 7674638249566820237332) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940553) (lf 918828887084204043) (lf 14026940553) (lf 14026940553)) (node (lf 103915728511141) (lf 1035922479140831276) (lf 103915728511141) (lf 103915728511141)) (node (lf 941365585509941392) (lf 134705074077790) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303956299961) (lf 738675007189975066) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 101165808402568) (lf 954875276826345483) (lf 101165808402568) (lf 101165808402568)) (node (lf 3691405335) (lf 1035951066443415604) (lf 3691405335) (lf 3691405335)) (node (lf 999920078253867162) (lf 8560081958509419560968) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293467) (lf 1071944679627096096) (lf 3293467) (lf 3293467))) (node (node (lf 10805829787) (lf 8264979100320919928860) (lf 10805829787) (lf 10805829787)) (node (lf 97926681079912863791333380) (lf 1008908577824047162) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076771388835266596) (lf 828753600296828940) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342661) (lf 999900284157935664) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 8560172052492199690288) (lf 155653)) (node (lf 14966579351) (lf 918820090991345692) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 9150620990736868098106) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118798886) (lf 7231889365801174908940) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1663115) (lf 3424633) (lf 1663115) (lf 1663115)) (node (lf 88859811120685952352403462) (lf 109955995140136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 1103496267042521096) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 1044936278552674324) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 1035922479140667403) (lf 1204243) (lf 1204243)) (node (lf 103915460010125) (lf 9150485875051465343020) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 1103509465208782916) (lf 6107603027) (lf 6107603027)) (node (lf 1121531563521933496) (lf 747682206444732442) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 50031738724379) (lf 1117004865827602443) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802102669479) (lf 7379535399074901999670) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853205) (lf 1071957875511640072) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 7674593222366639472676) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3211609) (lf 111063023157322) (lf 1597579)) (node (lf 10805813393) (lf 9150539909450900865052) (lf 10805813393) (lf 10805813393)) (node (lf 1892553) (lf 1117009263874179136) (lf 1892553) (lf 1892553)) (node (lf 57731273498665) (lf 882782498684698636) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 6346382602072256233604) (lf 3408255) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26940786647049) (lf 1008918473160097832) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323533) (lf 1103478675661520916) (lf 130306155323533) (lf 130306155323533)) (node (lf 974947) (lf 8781695095570539806740) (lf 974947) (lf 974947))) (node (node (lf 29139004465171) (lf 126450682724363) (lf 29139004465171) (lf 29139004465171)) (node (lf 385063) (lf 918834384642424884) (lf 385063) (lf 385063)) (node (lf 48933972369429) (lf 5534689829625983565832) (lf 48933972369429) (lf 48933972369429)) (node (lf 210014640652382) (lf 7674755346455666966554) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 8043618171440365453450) (lf 136347495727111) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103366643826858) (lf 8265042165009354391606) (lf 103366643826858) (lf 103366643826858)) (node (lf 15101321423) (lf 8560289124092278980616) (lf 15101321423) (lf 15101321423)) (node (lf 3522857) (lf 7674728330355460833316) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 8560226106682844512324) (lf 9463472261)) (node (lf 12013887651) (lf 94564711235624) (lf 12013887651) (lf 12013887651)) (node (lf 12101532535098593321028) (lf 981894676641169480) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16644907238) (lf 5903633724897170210836) (lf 16644907238) (lf 16644907238))) (node (node (lf 1302673) (lf 1008892084880637963) (lf 1302673) (lf 1302673)) (node (lf 11611234467) (lf 126450683117608) (lf 11611234467) (lf 11611234467)) (node (lf 1712335) (lf 1103473179177041956) (lf 1712335) (lf 1712335)) (node (lf 1728691) (lf 765694405930991638) (lf 1728691) (lf 1728691))) (node (node (lf 954848892909928580) (lf 918836587893719098) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737416605713) (lf 109955995140148) (lf 35737416605713) (lf 35737416605713)) (node (lf 1826967) (lf 6051252706886319079432) (lf 1826967) (lf 1826967)) (node (lf 3178765) (lf 6494001599448057430048) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186389) (lf 774704901304713244) (lf 103914386186389) (lf 103914386186389)) (node (lf 450607) (lf 1116992771199893558) (lf 450607) (lf 450607)) (node (lf 141302345490641) (lf 6051207673089068548108) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309873) (lf 909828290939273254) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740205138888510980100) (lf 3457383) (lf 8781650092559614853200) (lf 9740205138888510980100)) (node (lf 88255274378863047984037892) (lf 900819985864507432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175256455500754599946) (lf 1008922871475208276) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 893029) (lf 7674584206371291693076) (lf 893029) (lf 893029))) (node (node (lf 3288473609) (lf 123151745089547) (lf 3288473609) (lf 3288473609)) (node (lf 11068532859376786292748) (lf 819749696892747820) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6510223433) (lf 1103509463463952426) (lf 6510223433) (lf 6510223433)) (node (lf 2040055) (lf 1071939182068957206) (lf 2040055) (lf 2040055))) (node (node (lf 12416376981) (lf 123151745286155) (lf 12416376981) (lf 12416376981)) (node (lf 12282388643) (lf 112156897542196) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275482) (lf 7231871349203642138632) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326229) (lf 7674728328156437577760) (lf 3326229) (lf 3326229))) (node (node (lf 1302559) (lf 6863008536317934354460) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 8265060181606887161914) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 8559982881516640485388) (lf 15504007363) (lf 15504007363)) (node (lf 3309887) (lf 909828291207708714) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 155659) (lf 3539277) (lf 8191291214212866113584) (lf 155659)) (node (lf 53328528793629) (lf 85768618377244) (lf 53328528793629) (lf 53328528793629)) (node (lf 117111478853765) (lf 109957874253888) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407277777063) (lf 8560054939110678544396) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 80999653353768227677749252) (lf 3539321) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127005875364007) (lf 123151745286184) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124496039062568972) (lf 1103463281961631756) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449944145) (lf 8191237155624174780436) (lf 7449944145) (lf 7449944145))) (node (node (lf 5570224147) (lf 102263909990452) (lf 5570224147) (lf 5570224147)) (node (lf 8707655931444491223180) (lf 954857685714108460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586579) (lf 1103509466014089296) (lf 6107586579) (lf 6107586579)) (node (lf 2105581) (lf 765696604954247194) (lf 2105581) (lf 2105581))) (node (node (lf 87421711769747) (lf 116554944118795) (lf 87421711769747) (lf 87421711769747)) (node (lf 1107986675685277846) (lf 8264979114614571089974) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15101305037) (lf 8191237149027105013768) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 828755800930730020) (lf 3244321) (lf 3244321)))) (node (node (node (lf 873787397950750852) (lf 3359067) (lf 1044949475108126800) (lf 873787397950750852)) (node (lf 1008894837821505680) (lf 1035913683048103964) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 126457663258818) (lf 1117012562409111616) (lf 126457663258818) (lf 126457663258818)) (node (lf 66527500754985) (lf 8191264172823892541452) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 139275) (lf 3539327) (lf 139275) (lf 139275)) (node (lf 10920940892388331929636) (lf 981901273039798312) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8707800064226900869260) (lf 1103509461987557396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811059) (lf 720658409657204758) (lf 811059) (lf 811059))) (node (node (lf 46732801122309) (lf 837769595577647158) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702695) (lf 100062269456436) (lf 11879702695) (lf 11879702695)) (node (lf 12544308434414017740820) (lf 6493920521460625080328) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195139) (lf 8560226083593100328986) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236557) (lf 774704900767809564) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816283967642) (lf 9150503894947532996662) (lf 102816283967642) (lf 102816283967642)) (node (lf 1008928926708908190) (lf 6051198665889813790732) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260715) (lf 936838888352776228) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 1071964470836396100) (lf 10000375941)) (node (lf 29139809902627) (lf 102258474123304) (lf 29139809902627) (lf 29139809902627)) (node (lf 13490495625) (lf 1117002666804543560) (lf 13490495625) (lf 13490495625)) (node (lf 16040960227) (lf 6051225691885624573972) (lf 16040960227) (lf 16040960227))) (node (node (lf 1433739) (lf 1116978477548142603) (lf 1433739) (lf 1433739)) (node (lf 12550758563) (lf 837764092583641132) (lf 12550758563) (lf 12550758563)) (node (lf 14966972619) (lf 1103496268921569316) (lf 14966972619) (lf 14966972619)) (node (lf 958565) (lf 936849887629803542) (lf 958565) (lf 958565))) (node (node (lf 1252030384766599174) (lf 1035930175722176523) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 97318457409680) (lf 123151745286196) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287332425) (lf 720650713075810312) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293453) (lf 8560036935707285307424) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 8264916049926136627228) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 981886979388473402) (lf 1597507) (lf 1597507)) (node (lf 141302345375905) (lf 675616915825278988) (lf 141302345375905) (lf 141302345375905)) (node (lf 3473717) (lf 1044936279760633894) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9731907717) (lf 3441009) (lf 9731907717) (lf 9731907717)) (node (lf 11074289796) (lf 1008906378532012072) (lf 11074289796) (lf 11074289796)) (node (lf 13758980291) (lf 1008926170010091610) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 828753600833699860) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436219409) (lf 126453166161960) (lf 5436219409) (lf 5436219409)) (node (lf 103915728511147) (lf 837764095402262572) (lf 103915728511147) (lf 103915728511147)) (node (lf 123709085573321) (lf 1103496269726875696) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023607) (lf 7674566195271317061658) (lf 2023607) (lf 2023607))) (node (node (lf 10805747849) (lf 136347495432203) (lf 10805747849) (lf 10805747849)) (node (lf 837769598262853778) (lf 116554944118836) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733439131) (lf 8560036922513145774088) (lf 121510733439131) (lf 121510733439131)) (node (lf 3277079) (lf 909815091565248544) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 819740900799725596) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021443) (lf 8265096210403906191418) (lf 55531042021443) (lf 55531042021443)) (node (lf 59930162520101) (lf 7231844329804901122060) (lf 59930162520101) (lf 59930162520101)) (node (lf 3473729) (lf 909820589123387434) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548899) (lf 3260753) (lf 1044931877553242160) (lf 548899)) (node (lf 53330676293649) (lf 8265042150715703230492) (lf 53330676293649) (lf 53330676293649)) (node (lf 918844288368394372) (lf 1008918473160097856) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15504007335) (lf 8191147079233580695564) (lf 15504007335) (lf 15504007335))) (node (node (lf 95117487743109) (lf 3391869) (lf 95117487743109) (lf 95117487743109)) (node (lf 126456052433063) (lf 918844280247222312) (lf 126456052433063) (lf 126456052433063)) (node (lf 130306155323595) (lf 1103473177566429196) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315529777) (lf 936830092259754004) (lf 7315529777) (lf 7315529777))) (node (node (lf 12013707411) (lf 109960491499572) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 981879283478380588) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1103509466953613406) (lf 14295916691) (lf 14295916691)) (node (lf 2007261) (lf 792718202718519322) (lf 2007261) (lf 2007261))) (node (node (lf 120407060603027) (lf 1008926169741606923) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622839) (lf 918834384642506806) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 909801897425715208) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 828759099465662500) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 130854232637528) (lf 2483101701)) (node (lf 2886000675) (lf 819749693805658152) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 126450683117632) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 8560226075896518934540) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647185) (lf 85765396856843) (lf 647185) (lf 647185)) (node (lf 25841543503907) (lf 1117009263874179112) (lf 25841543503907) (lf 25841543503907)) (node (lf 1695823) (lf 134702523695130) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 6493992586751244533782) (lf 2007267) (lf 2007267))) (node (node (lf 10182981059645553156100) (lf 1008906378532012043) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16040452263) (lf 900822184887795764) (lf 16040452263) (lf 16040452263)) (node (lf 1098999269653364932) (lf 5903633718300100444168) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3482023) (lf 1071941381092212762) (lf 3482023) (lf 3482023))) (node (node (lf 1279039888305635348) (lf 85766202261532) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 103916332482716) (lf 9150539923744552026166) (lf 103916332482716) (lf 103916332482716)) (node (lf 53332689952801) (lf 828743704692031500) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440941) (lf 8560289139485441769508) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221666949) (lf 3391845) (lf 8560226109981379395658) (lf 13221666949)) (node (lf 24741763391493) (lf 116553870114856) (lf 24741763391493) (lf 24741763391493)) (node (lf 128107132035269) (lf 8265123241897275113548) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040681643) (lf 6051252713483388846100) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695919) (lf 3489988619) (lf 1695919) (lf 1695919)) (node (lf 26941055131661) (lf 981879282806980652) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 1103478676869480486) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 882787996242837526) (lf 2007253) (lf 2007253))) (node (node (lf 1237139) (lf 112155286831115) (lf 1237139) (lf 1237139)) (node (lf 11879694480) (lf 918844280247222324) (lf 11879694480) (lf 11879694480)) (node (lf 1549291054346960968) (lf 828752500516749320) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3244303) (lf 792721501253402656) (lf 3244303) (lf 3244303))) (node (node (lf 103914386137229) (lf 837755296490618908) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 1116994970222854202) (lf 1614019) (lf 1614019)) (node (lf 1153045214564843680) (lf 6272586616372495335436) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3359035) (lf 909818390100131878) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1138699) (lf 3359091) (lf 1138699) (lf 1138699)) (node (lf 56627600613411) (lf 102258876825640) (lf 56627600613411) (lf 56627600613411)) (node (lf 14698504387) (lf 1117015860944076896) (lf 14698504387) (lf 14698504387)) (node (lf 15906480301) (lf 7674611227969055965204) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940557) (lf 819749693805658123) (lf 14026940557) (lf 14026940557)) (node (lf 95119232770189) (lf 981879282807078956) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085524113) (lf 134703329247300) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988264583256) (lf 6272631660065350516762) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 87970997764232) (lf 1008916274136809483) (lf 87970997764232) (lf 87970997764232)) (node (lf 11363716796102272647188) (lf 1035947767908483124) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245001371) (lf 7231916385199915925512) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 8781587015776552484896) (lf 3195163) (lf 3195163))) (node (node (lf 253975) (lf 7527109337371195686940) (lf 253975) (lf 253975)) (node (lf 55531042086981) (lf 8265123232001670463546) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162274341) (lf 8781370831999322030092) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178821) (lf 909828291610361904) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 936856486981271620) (lf 1335429)) (node (lf 10625756967207516209168) (lf 918820092602056732) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13893181635) (lf 981901273039798336) (lf 13893181635) (lf 13893181635)) (node (lf 9076870068535266394278) (lf 936849886958714892) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95118293049477) (lf 3506557) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727112241189) (lf 1035937872303685672) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510062301381) (lf 1103509461450686476) (lf 121510062301381) (lf 121510062301381)) (node (lf 1657385143260282928) (lf 999880487445659668) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 12013756563) (lf 119852807651339) (lf 12013756563) (lf 12013756563)) (node (lf 7449485359) (lf 1116987273641754668) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 7231754255613330292744) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 101165405241370) (lf 1810621) (lf 1810621))) (node (node (lf 120409073868947) (lf 123152013983755) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414162721943142426) (lf 100062269538358) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338079) (lf 8560226073697495678984) (lf 6510338079) (lf 6510338079)) (node (lf 3260711) (lf 882806693040783396) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3244383) (lf 909834882774548548) (lf 4630618117)) (node (lf 15235063971) (lf 918828887084204072) (lf 15235063971) (lf 15235063971)) (node (lf 57730333810761) (lf 9150503904843137646664) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032745) (lf 1071933684510818316) (lf 8121032745) (lf 8121032745))) (node (node (lf 647199) (lf 837755301926486044) (lf 647199) (lf 647199)) (node (lf 10994520702000933650442) (lf 1117012562409111592) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989323) (lf 1103489671583268896) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 8560027923010472411158) (lf 2023635) (lf 2023635))) (node (node (lf 10537312389) (lf 102258876825611) (lf 10537312389) (lf 10537312389)) (node (lf 35737416622121) (lf 1008908577555300404) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098999269653250196) (lf 7231817306008113594376) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227913) (lf 7674584212968361459744) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397525) (lf 1008892084880736284) (lf 88521223397525) (lf 88521223397525)) (node (lf 532535) (lf 1008906378800791606) (lf 532535) (lf 532535)) (node (lf 1585320401457250336) (lf 666609716570521612) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178801) (lf 7674638259462424887334) (lf 3178801) (lf 3178801)))) (node (node (node (lf 188423) (lf 3539301) (lf 999913472794493008) (lf 188423)) (node (lf 55528088969221) (lf 126450682724392) (lf 55528088969221) (lf 55528088969221)) (node (lf 1044949476249731208) (lf 1035940071327170636) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130857723052202) (lf 8191075026037589147668) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 2214731789) (lf 4295294983) (lf 2214731789) (lf 2214731789)) (node (lf 59926672416805) (lf 1116987273641361452) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750395977) (lf 1103496269055787046) (lf 53331750395977) (lf 53331750395977)) (node (lf 974951) (lf 936831191771381782) (lf 974951) (lf 974951))) (node (node (lf 12282159251) (lf 119852807749639) (lf 12282159251) (lf 12282159251)) (node (lf 3959857203) (lf 109957874253876) (lf 3959857203) (lf 3959857203)) (node (lf 12691900407449987481672) (lf 8191093033839028895752) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3178773) (lf 909828290536620064) (lf 3178773) (lf 3178773))) (node (node (lf 8117414157133615939732) (lf 954848888547082268) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663171) (lf 8265042167208377647162) (lf 1663171) (lf 1663171)) (node (lf 6778806339) (lf 7453178237092054122508) (lf 6778806339) (lf 6778806339)) (node (lf 3506491) (lf 999890383050309670) (lf 3506491) (lf 3506491)))) (node (node (node (lf 614411) (lf 3539315) (lf 614411) (lf 614411)) (node (lf 56628540203047) (lf 1008908577555300392) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928820162635) (lf 1103478674856214536) (lf 59928820162635) (lf 59928820162635)) (node (lf 909391) (lf 792714904183635988) (lf 909391) (lf 909391))) (node (node (lf 11879587985) (lf 954857684640038923) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 1116987273641459756) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322190992) (lf 127555697811560) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905775456441) (lf 8560027925209495666714) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101165808386184) (lf 981896874993221643) (lf 101165808386184) (lf 101165808386184)) (node (lf 3691307031) (lf 1117015860944044084) (lf 3691307031) (lf 3691307031)) (node (lf 999920078253801626) (lf 882806691161735176) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375389) (lf 8560289137286418513952) (lf 3375389) (lf 3375389))) (node (node (lf 10805829783) (lf 837755299309240348) (lf 10805829783) (lf 10805829783)) (node (lf 97926681115941660810297348) (lf 8486511182484352008250) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304034852) (lf 7453232280287582666764) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408201) (lf 1044936280431722544) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 286725) (lf 3440973) (lf 7674755358550294872112) (lf 286725)) (node (lf 999887088878043286) (lf 954848888547180572) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 117111747289283) (lf 954873077803057216) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638257891) (lf 7453250294686092181516) (lf 15638257891) (lf 15638257891))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 100617059360931) (lf 112155286831144) (lf 100617059360931) (lf 100617059360931)) (node (lf 59928551661581) (lf 1103509461182251016) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407076245678) (lf 7453367392674450538516) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1543675923) (lf 1116987273641295883) (lf 1543675923) (lf 1543675923)) (node (lf 130303739076749) (lf 918828888695078956) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933443) (lf 1103512763743715396) (lf 5704933443) (lf 5704933443)) (node (lf 1153058410180968632) (lf 828755800259641370) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 85231410240267290920763402) (lf 1117004867103031372) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 100617327796375) (lf 7527109351664846848054) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853197) (lf 7453367386077380771848) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 747687704002871332) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3227993) (lf 1044946176573243466) (lf 1335443)) (node (lf 15100813469) (lf 981870487385358364) (lf 15100813469) (lf 15100813469)) (node (lf 1695939) (lf 1008926169741606976) (lf 1695939) (lf 1695939)) (node (lf 8121032807) (lf 8191237151226128269324) (lf 8121032807) (lf 8121032807))) (node (node (lf 7526974222789667537028) (lf 3441023) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 57727649128485) (lf 112156897542184) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886822541) (lf 1103489670777962516) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 693636811892932630) (lf 974931) (lf 974931))) (node (node (lf 46732801122323) (lf 136347495333895) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468967) (lf 954863182198259764) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 5682263782215928414216) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018081) (lf 909811793030365210) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618172539877081226) (lf 136347495727115) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103366643826842) (lf 900819987743703094) (lf 103366643826842) (lf 103366643826842)) (node (lf 15101321375) (lf 5534689831825006821388) (lf 15101321375) (lf 15101321375)) (node (lf 3162411) (lf 8560172045895129923620) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 8781587035567761784900) (lf 10000343173)) (node (lf 15235113123) (lf 1035922479140667432) (lf 15235113123) (lf 15235113123)) (node (lf 12101532530700077006856) (lf 9150566955237920948296) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638249672) (lf 7674521155976508391444) (lf 15638249672) (lf 15638249672))) (node (node (lf 1433745) (lf 85768618082315) (lf 1433745) (lf 1433745)) (node (lf 12550774955) (lf 136347495727144) (lf 12550774955) (lf 12550774955)) (node (lf 14966989007) (lf 1103478676735262756) (lf 14966989007) (lf 14966989007)) (node (lf 1108019663920054450) (lf 7674638250666331865110) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1237015) (lf 981886979388424203) (lf 1237015) (lf 1237015)) (node (lf 4362477613) (lf 112155286831156) (lf 4362477613) (lf 4362477613)) (node (lf 16577716375) (lf 6125039683181291503624) (lf 16577716375) (lf 16577716375)) (node (lf 3195149) (lf 828753601639006240) (lf 3195149) (lf 3195149))) (node (node (lf 121506572230805) (lf 6715389547731715719196) (lf 121506572230805) (lf 121506572230805)) (node (lf 11732417493144888000542) (lf 900822184887844922) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 123710025113761) (lf 6272568601973985820684) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375413) (lf 936849888703545382) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 1044957166320730200) (lf 79791760605864921497911300)) (node (lf 94569074278532) (lf 918834384642424872) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416455883) (lf 9150593983432754987092) (lf 120410416455883) (lf 120410416455883)) (node (lf 893005) (lf 738671708655091732) (lf 893005) (lf 893005))) (node (node (lf 5435957257) (lf 6711214091) (lf 5435957257) (lf 5435957257)) (node (lf 11068532857727317475340) (lf 9150404810258172526636) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 101553310987325458780586000) (lf 134702523875376) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130743) (lf 8560289131788860375062) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805764233) (lf 6711410699) (lf 10805764233) (lf 10805764233)) (node (lf 12282388627) (lf 1117004865827602484) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224209946) (lf 7674593206973476683784) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162391) (lf 882793493800976416) (lf 3162391) (lf 3162391))) (node (node (lf 2214846491) (lf 819740898383806492) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 918836585276473402) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 8781343810401557757964) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 936849888971980842) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3178833) (lf 8560226095687728234544) (lf 286731)) (node (lf 53330676293663) (lf 1035913683047809052) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111747289221) (lf 1117002666804314176) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 8781415867995595816972) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 100067236438178) (lf 6711410728) (lf 100067236438178) (lf 100067236438178)) (node (lf 12249124497688531337228) (lf 1103466580496564236) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449944113) (lf 8560172037099036901396) (lf 7449944113) (lf 7449944113))) (node (node (lf 82814444134824463330082835) (lf 4295393291) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707709976289488486540) (lf 8486457131592242069548) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1745107) (lf 1103512764549021776) (lf 1745107) (lf 1745107)) (node (lf 2105565) (lf 8191120065332397817882) (lf 2105565) (lf 2105565))) (node (node (lf 102815008792731) (lf 116557561495636) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076626847213796245654) (lf 837769592960401462) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304989) (lf 8560172030501967134728) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 7674611236765148987428) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3391835) (lf 1071971072872398928) (lf 1089541)) (node (lf 1335331) (lf 1116978477548732444) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 123152013983808) (lf 1646665) (lf 1646665)) (node (lf 8121032805) (lf 8781559983183671934988) (lf 8121032805) (lf 8121032805))) (node (node (lf 139271) (lf 85764591550471) (lf 139271) (lf 139271)) (node (lf 10920940892388331929608) (lf 1008922871206674472) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8707854109071898132620) (lf 1103472078725873686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 679987) (lf 8191075027137100775446) (lf 679987) (lf 679987))) (node (node (lf 10182836931262867980292) (lf 100059853537291) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16040468655) (lf 1035927976698888244) (lf 16040468655) (lf 16040468655)) (node (lf 12544308436063486509076) (lf 7674512142180183867400) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3252619) (lf 8781587012478017601562) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 85765396955164) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 8043735279319965663286) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 6124985642184786214924) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 8191291207615796346916) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 8560289157077627813956) (lf 11074117765)) (node (lf 29140078338083) (lf 4295393320) (lf 29140078338083) (lf 29140078338083)) (node (lf 15638077641) (lf 9150620998433449492552) (lf 15638077641) (lf 15638077641)) (node (lf 15906463915) (lf 7231817312605183361044) (lf 15906463915) (lf 15906463915))) (node (node (lf 1695883) (lf 1116978478823964700) (lf 1695883) (lf 1695883)) (node (lf 6862972516324592599178) (lf 94562295382060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 134701180977188) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 101165136805910) (lf 958549) (lf 958549))) (node (node (lf 1252030385236402182) (lf 1116994970222805003) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 11879694508) (lf 6711410740) (lf 11879694508) (lf 11879694508)) (node (lf 66526963769429) (lf 8560009900915381501960) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326221) (lf 828755800662294560) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638229) (lf 774704904525938716) (lf 103914654638229) (lf 103914654638229)) (node (lf 5033730115) (lf 1008908577555349562) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564942032) (lf 5903651734897633214476) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506485) (lf 1071957877524906022) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13490004101) (lf 3457393) (lf 13490004101) (lf 13490004101)) (node (lf 94569074278532) (lf 100062269456424) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698520779) (lf 9150593986731289870426) (lf 14698520779) (lf 14698520779)) (node (lf 7315497005) (lf 7674593213570546450452) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731940489) (lf 136347495235595) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292621) (lf 9150422824656682041388) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556937) (lf 134701986283568) (lf 123709085556937) (lf 123709085556937)) (node (lf 2039929) (lf 720660608680460314) (lf 2039929) (lf 2039929))) (node (node (lf 12416458901) (lf 136348770959424) (lf 12416458901) (lf 12416458901)) (node (lf 29140480991253) (lf 1117009263874179124) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733373595) (lf 7674611221371986198536) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293463) (lf 936836689329520672) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 9150404801462079504412) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 954865382295502906) (lf 46734412161093) (lf 46734412161093)) (node (lf 55531981545509) (lf 7453205258689818394636) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506497) (lf 936842186887659562) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 1071953475720118320) (lf 77978150488493595035746308)) (node (lf 10625612834976808796176) (lf 900805694092541980) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 954873085387358340) (lf 112156897542208) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577847527) (lf 8560081960708442816524) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (node (lf 1035927981531652258) (lf 954873077803057192) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912724082829) (lf 765688910319009804) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047094321) (lf 8191291198819703324692) (lf 7047094321) (lf 7047094321))) (node (node (lf 14161191059) (lf 112155286732811) (lf 14161191059) (lf 14161191059)) (node (lf 3288719403) (lf 1008900881242652716) (lf 3288719403) (lf 3288719403)) (node (lf 1794259) (lf 1103512766159634536) (lf 1794259) (lf 1794259)) (node (lf 2007229) (lf 8191147086930162090010) (lf 2007229) (lf 2007229))) (node (node (lf 120409073885339) (lf 119853479051275) (lf 120409073885339) (lf 120409073885339)) (node (lf 16644513974) (lf 954863182198341686) (lf 16644513974) (lf 16644513974)) (node (lf 1826911) (lf 8560199052099731406856) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 7674638258362913259556) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 1044957171689521246) (lf 4630585349)) (node (lf 11208532131) (lf 837764092583575592) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745221) (lf 136347495727168) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738601) (lf 8781587004781436207116) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 385035) (lf 819740897712504843) (lf 385035) (lf 385035)) (node (lf 90067113590792198824411146) (lf 1008926169741606952) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 909811794976522266) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 828752501456273430) (lf 2007251) (lf 2007251))) (node (node (lf 10537312403) (lf 100064887078966) (lf 10537312403) (lf 10537312403)) (node (lf 1071953480082866342) (lf 918836583665713204) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1098999269653364884) (lf 7674521149379438624776) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3383707) (lf 8781650062872800903194) (lf 3383707) (lf 3383707))) (node (node (lf 1279039888305635340) (lf 900805692213231644) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4362559543) (lf 8265123229802647207990) (lf 4362559543) (lf 4362559543)) (node (lf 53332287299617) (lf 7231790286609372577804) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457325) (lf 828755801064947750) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3424613) (lf 8781587038866296668234) (lf 13221798021)) (node (lf 55528357437477) (lf 119852807651368) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912455598217) (lf 981896875664425036) (lf 114912455598217) (lf 114912455598217)) (node (lf 15235375275) (lf 7231844334202947633172) (lf 15235375275) (lf 15235375275))) (node (node (lf 927837191354318986) (lf 9328558120) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 24741897609229) (lf 1008900880973856812) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 101166210785318) (lf 1712209) (lf 1712209)) (node (lf 991351) (lf 8191237156723686408214) (lf 991351) (lf 991351))) (node (node (lf 1302679) (lf 112159514787904) (lf 1302679) (lf 1302679)) (node (lf 11879678096) (lf 954873077803057204) (lf 11879678096) (lf 11879678096)) (node (lf 1549304248956297300) (lf 7231862342004387381256) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3260687) (lf 8560081971703559094304) (lf 3260687) (lf 3260687))) (node (node (lf 121506572181645) (lf 85766202359836) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624713411) (lf 7527172404258653405242) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214430625952) (lf 6493947545257412608012) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3391803) (lf 936839987864404006) (lf 3391803) (lf 3391803)))) (node (node (node (lf 106507) (lf 3391859) (lf 106507) (lf 106507)) (node (lf 30239724216359) (lf 900822184887795752) (lf 30239724216359) (lf 30239724216359)) (node (lf 8043708269824413548682) (lf 1117019159478976612) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 765693306419363860) (lf 1957999) (lf 1957999))) (node (node (lf 10805715081) (lf 837764092583575563) (lf 10805715081) (lf 10805715081)) (node (lf 103915460059277) (lf 1008900880973955116) (lf 103915460059277) (lf 103915460059277)) (node (lf 1008921229322191048) (lf 114361558278224) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1693419988130267224) (lf 6493992588950267789338) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 101165808402580) (lf 1035937872303685643) (lf 101165808402580) (lf 101165808402580)) (node (lf 1387172460461588500) (lf 1117012562409111604) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 120410684874907) (lf 7674638242969750470664) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 999887084515426336) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 7822257242551085383708) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021381) (lf 981886980059775034) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678076773038304280644) (lf 738667310608580620) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195205) (lf 936849889374634032) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 107764488273988) (lf 1597573)) (node (lf 10805829789) (lf 9150503880653881835548) (lf 10805829789) (lf 10805829789)) (node (lf 1646787) (lf 1008922871206674496) (lf 1646787) (lf 1646787)) (node (lf 1908841) (lf 101164465717260) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 3539325) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786663433) (lf 1117002666804314152) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323589) (lf 1103512759985618956) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657385142991847472) (lf 1044916484390453268) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 14161240211) (lf 123151745187851) (lf 14161240211) (lf 14161240211)) (node (lf 3154468903) (lf 837769590141796404) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 7453115184498247565320) (lf 14698569875) (lf 14698569875)) (node (lf 1153055660864929980) (lf 1044936278955327514) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 6862900449933387776138) (lf 1035951066443415563) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103916399648923) (lf 1035927976698970166) (lf 103916399648923) (lf 103916399648923)) (node (lf 12913153249393756454942) (lf 8781587002582412951560) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309863) (lf 936849888569327652) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3277151) (lf 8560199085085080240196) (lf 2483200005)) (node (lf 11476983971) (lf 954857684640038952) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 8265096218100487585864) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047028777) (lf 8560289126291302236172) (lf 7047028777) (lf 7047028777))) (node (node (lf 647215) (lf 85766202163211) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 123152013983784) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731147) (lf 87968782680096) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 828753600967917590) (lf 2023603) (lf 2023603))) (node (node (lf 14295474325) (lf 102263910039610) (lf 14295474325) (lf 14295474325)) (node (lf 4362477615) (lf 102261292744756) (lf 4362477615) (lf 4362477615)) (node (lf 1827027) (lf 7674539163777948139528) (lf 1827027) (lf 1827027)) (node (lf 3260681) (lf 738678305724858400) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397517) (lf 85768618180636) (lf 88521223397517) (lf 88521223397517)) (node (lf 532527) (lf 8486511180285328752694) (lf 532527) (lf 532527)) (node (lf 1585320401054597152) (lf 8191020978444014092300) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211569) (lf 792724799788285990) (lf 3211569) (lf 3211569)))) (node (node (node (lf 319495) (lf 3359079) (lf 1044949469739286608) (lf 319495)) (node (lf 55528894341157) (lf 136347495333928) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 1117004865827799116) (lf 1663051) (lf 1663051)) (node (lf 129757540335786) (lf 8560009907512451268628) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 3288473613) (lf 4295294987) (lf 3288473613) (lf 3288473613)) (node (lf 59926403915789) (lf 6863008545114027376684) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448841) (lf 1103509463195516966) (lf 5436448841) (lf 5436448841)) (node (lf 974903) (lf 8560226081394077073430) (lf 974903) (lf 974903))) (node (node (lf 12282224791) (lf 119852807749643) (lf 12282224791) (lf 12282224791)) (node (lf 3557187603) (lf 1117002666804314164) (lf 3557187603) (lf 3557187603)) (node (lf 1794139) (lf 8560027915313891016712) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 936849888300892192) (lf 3195157) (lf 3195157))) (node (node (lf 8117414157133615939724) (lf 981870486713958428) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 900822186766958650) (lf 1728707) (lf 1728707)) (node (lf 6913024067) (lf 7674539165976971395084) (lf 6913024067) (lf 6913024067)) (node (lf 3522875) (lf 8560289140584953397286) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155211) (lf 3252619) (lf 1155211) (lf 1155211)) (node (lf 88858040197222780681601030) (lf 102261292744744) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921869) (lf 134702523547656) (lf 44535388921869) (lf 44535388921869)) (node (lf 909359) (lf 8560081965106489327636) (lf 909359) (lf 909359))) (node (node (lf 14027071633) (lf 981879282806915083) (lf 14027071633) (lf 14027071633)) (node (lf 130304007577765) (lf 7822320301741961707564) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322158224) (lf 134705745166440) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956185273) (lf 6272640667264605274138) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1269787) (lf 1008918473160097803) (lf 1269787) (lf 1269787)) (node (lf 11437512780695877238806) (lf 126450683117620) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 990912328639266970) (lf 936849886690279432) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391773) (lf 8781695102167609573408) (lf 3391773) (lf 3391773))) (node (node (lf 14966595743) (lf 8486340029205837201436) (lf 14966595743) (lf 14966595743)) (node (lf 97926681115943859833552900) (lf 9150593969139103825978) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 7674593209172499939340) (lf 1892455) (lf 1892455)) (node (lf 3424585) (lf 1071957878195994672) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 909823887658270768) (lf 548869)) (node (lf 1318945) (lf 981870486714056732) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 981894675969933376) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608643239) (lf 765688908372852748) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 24740957888517) (lf 3473785) (lf 24740957888517) (lf 24740957888517)) (node (lf 127005338427555) (lf 116553870213160) (lf 127005338427555) (lf 127005338427555)) (node (lf 12248998395249496195084) (lf 1103512759717183496) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449976913) (lf 7674728321559367811092) (lf 7449976913) (lf 7449976913))) (node (node (lf 1812111379) (lf 100059182432267) (lf 1812111379) (lf 1812111379)) (node (lf 6936768500368374268044) (lf 9150503889449974857772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5704933395) (lf 1103509465611436106) (lf 5704933395) (lf 5704933395)) (node (lf 25502318700) (lf 7453250302382673575962) (lf 25502318700) (lf 25502318700))) (node (node (lf 85232590831888008332066826) (lf 981901273039798283) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 828762948696850582) (lf 7822257256844736544822) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832853149) (lf 7674728314962298044424) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 8191102056431446442020) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3277145) (lf 114361558040656) (lf 1597587)) (node (lf 123705863938193) (lf 1008892085149630492) (lf 123705863938193) (lf 123705863938193)) (node (lf 1892547) (lf 119853479051328) (lf 1892547) (lf 1892547)) (node (lf 7047274569) (lf 8560172032700990390284) (lf 7047274569) (lf 7047274569))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 57727112224777) (lf 1035940071326973992) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898132676) (lf 1103492969312894996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974899) (lf 8191048005539336503318) (lf 974899) (lf 974899))) (node (node (lf 46731190509573) (lf 136347495333899) (lf 46731190509573) (lf 46731190509573)) (node (lf 909359) (lf 981884780365135924) (lf 909359) (lf 909359)) (node (lf 12544308436063486623812) (lf 5903624711100845686792) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17249009888) (lf 936833390794637338) (lf 17249009888) (lf 17249009888))) (node (node (lf 1286173) (lf 136348770959460) (lf 1286173) (lf 1286173)) (node (lf 103366643761306) (lf 9150485880549023481910) (lf 103366643761306) (lf 103366643761306)) (node (lf 14967070927) (lf 5682263784414951669772) (lf 14967070927) (lf 14967070927)) (node (lf 3195179) (lf 909817290588504100) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 999906875724726340) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 1116987273641295912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 1008916274405441608) (lf 14027399365) (lf 14027399365)) (node (lf 136355080093896) (lf 675621313871790100) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695889) (lf 1035913683047514123) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 1117019159478976552) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040730831) (lf 134702523777060) (lf 16040730831) (lf 16040730831)) (node (lf 2007157) (lf 792716003695263766) (lf 2007157) (lf 2007157))) (node (node (lf 10256632915856606773254) (lf 102261292744715) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362477609) (lf 116553870213172) (lf 4362477609) (lf 4362477609)) (node (lf 2023575) (lf 6493974564656153624584) (lf 2023575) (lf 2023575)) (node (lf 3244301) (lf 7674593220167616217120) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186381) (lf 774704902110019612) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362477601) (lf 918836583665762362) (lf 4362477601) (lf 4362477601)) (node (lf 141302345490593) (lf 6493929530858903093260) (lf 141302345490593) (lf 141302345490593)) (node (lf 3391797) (lf 101166210547750) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205152082650513412) (lf 3375473) (lf 1071984262045827160) (lf 9740205152082650513412)) (node (lf 11544076450) (lf 954863182198259752) (lf 11544076450) (lf 11544076450)) (node (lf 13893214411) (lf 1035944469373681748) (lf 13893214411) (lf 13893214411)) (node (lf 892973) (lf 8560027921910960783380) (lf 892973) (lf 892973))) (node (node (lf 3288604689) (lf 9328951336) (lf 3288604689) (lf 3288604689)) (node (lf 11068532859376786243596) (lf 837764092986343468) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912858317001) (lf 1103489672657010736) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023655) (lf 6051252716781923729434) (lf 2023655) (lf 2023655))) (node (node (lf 12416458903) (lf 9328951360) (lf 12416458903) (lf 12416458903)) (node (lf 12550824099) (lf 981901273039798324) (lf 12550824099) (lf 12550824099)) (node (lf 1558295504352788506) (lf 747672310840082440) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211543) (lf 8191237162221244547104) (lf 3211543) (lf 3211543))) (node (node (lf 2214846487) (lf 8043600157037493141532) (lf 2214846487) (lf 2214846487)) (node (lf 55530236715075) (lf 9150503897146556252218) (lf 55530236715075) (lf 55530236715075)) (node (lf 1859779) (lf 6051252709085342334988) (lf 1859779) (lf 1859779)) (node (lf 3408193) (lf 999900283755282474) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286739) (lf 3211601) (lf 8781587024572645507120) (lf 286739)) (node (lf 53328528777233) (lf 1116978477548437532) (lf 53328528777233) (lf 53328528777233)) (node (lf 954875284611965122) (lf 954875276826345536) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 15638257831) (lf 7674638245168773726220) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 126455515504802) (lf 126450682822696) (lf 126455515504802) (lf 126455515504802)) (node (lf 114912724082885) (lf 1103469879031496716) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449747505) (lf 7674755343157132083220) (lf 7449747505) (lf 7449747505))) (node (node (lf 10134659219) (lf 9328656436) (lf 10134659219) (lf 10134659219)) (node (lf 8707709974640019669132) (lf 9150539918246993887276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698586323) (lf 134705744511064) (lf 14698586323) (lf 14698586323)) (node (lf 2105533) (lf 828759098794573850) (lf 2105533) (lf 2105533))) (node (node (lf 120407194837147) (lf 1035944469373550603) (lf 120407194837147) (lf 120407194837147)) (node (lf 1107986675685179542) (lf 8486340043499488362550) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832804045) (lf 8781532959386884407304) (lf 14832804045) (lf 14832804045)) (node (lf 3326241) (lf 765702102512386084) (lf 3326241) (lf 3326241)))) (node (node (node (lf 872488965) (lf 3440987) (lf 122058139484248) (lf 872488965)) (node (lf 2617548835) (lf 9150620974244193681436) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 1035951066443415616) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258185) (lf 936825694213242892) (lf 7047258185) (lf 7047258185))) (node (node (lf 253969) (lf 85764591550475) (lf 253969) (lf 253969)) (node (lf 10920940892388331913224) (lf 116554944118824) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 8707854107422429315212) (lf 1103509462121775126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13651122103079349665842) (lf 8560009908611962896406) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10182981046450943836164) (lf 100064886784054) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11745452199) (lf 1116992771199516724) (lf 11745452199) (lf 11745452199)) (node (lf 117112149942421) (lf 666607517547266056) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 999883785980543002) (lf 3260675) (lf 3260675))) (node (node (lf 18143888187405) (lf 819740897712603164) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107357) (lf 8265096208204882935862) (lf 12685107357) (lf 12685107357)) (node (lf 53332690018385) (lf 6272559594774731063308) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375405) (lf 8560226089090658467876) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 8781695121958818873412) (lf 13221601413)) (node (lf 55528894275619) (lf 109955995041832) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027399305) (lf 954875277900152908) (lf 14027399305) (lf 14027399305)) (node (lf 16040878283) (lf 7674539170375017906196) (lf 16040878283) (lf 16040878283))) (node (node (lf 1433759) (lf 94560953106443) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 900814488306352172) (lf 1417261) (lf 1417261)) (node (lf 1827023) (lf 1103509463061299236) (lf 1827023) (lf 1827023)) (node (lf 958517) (lf 1044936278686892054) (lf 958517) (lf 958517))) (node (node (lf 10256632915856606773254) (lf 1116994971498381370) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 97318457409680) (lf 126450682822708) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426865737) (lf 6125057697579801018376) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 765699903489130528) (lf 3162383) (lf 3162383))) (node (node (lf 103914654638221) (lf 9150359765465805717532) (lf 103914654638221) (lf 103914654638221)) (node (lf 5570601027) (lf 102261292793914) (lf 5570601027) (lf 5570601027)) (node (lf 1013431976714698912) (lf 6051225687487578062860) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522869) (lf 7674728331454972461094) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13490069641) (lf 3482023) (lf 13490069641) (lf 13490069641)) (node (lf 11544076420) (lf 1035927976698888232) (lf 11544076420) (lf 11544076420)) (node (lf 13893198019) (lf 1117012562409193562) (lf 13893198019) (lf 13893198019)) (node (lf 1941709) (lf 8560036929110215540756) (lf 1941709) (lf 1941709))) (node (node (lf 10805715085) (lf 136348770959400) (lf 10805715085) (lf 10805715085)) (node (lf 130304007577771) (lf 900814488306450476) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724066449) (lf 1103509463866605616) (lf 114912724066449) (lf 114912724066449)) (node (lf 13872496543863466164312) (lf 8560009910810986151962) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416360585) (lf 918844280247222279) (lf 12416360585) (lf 12416360585)) (node (lf 1387172460461703204) (lf 1008926169741606964) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066955) (lf 765686709349597192) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 8191291205416773091360) (lf 3326231) (lf 3326231))) (node (node (lf 253979) (lf 837755296893321244) (lf 253979) (lf 253979)) (node (lf 55530505183301) (lf 8486457139288823463994) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930430971941) (lf 720652912099065868) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522881) (lf 999892582073565226) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 8560289146082511536176) (lf 1138821)) (node (lf 10625756950164884652048) (lf 9150485866255372320796) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 954875284410613892) (lf 1035940071326974016) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040911015) (lf 882806691430170636) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479126669) (lf 3441021) (lf 112710479126669) (lf 112710479126669)) (node (lf 26940786663461) (lf 1008916274136809512) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713566560397) (lf 1103478675124649996) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657385143260479568) (lf 8560226080294565445652) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10403111059) (lf 116553870114827) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 9150593961442522431532) (lf 3288719399) (lf 3288719399)) (node (lf 1728707) (lf 5460866824533992112136) (lf 1728707) (lf 1728707)) (node (lf 1941725) (lf 909828290133966874) (lf 1941725) (lf 1941725))) (node (node (lf 120407194820755) (lf 1035947767908483083) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 981884780365217846) (lf 1531963) (lf 1531963)) (node (lf 6510338139) (lf 936823495189987336) (lf 6510338139) (lf 6510338139)) (node (lf 3211559) (lf 792723700276658212) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3162463) (lf 1071984267011932264) (lf 1409392645)) (node (lf 11476967587) (lf 94562295316520) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 1117019159478976576) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731139051561) (lf 999876089399148556) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 647179) (lf 837755296490422279) (lf 647179) (lf 647179)) (node (lf 10994466657705893576714) (lf 119853479051304) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6376005711) (lf 936833392740794394) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 7674584207470803320854) (lf 2007219) (lf 2007219))) (node (node (lf 14295408787) (lf 1116992771199516683) (lf 14295408787) (lf 14295408787)) (node (lf 1450033) (lf 954865381221548084) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 675614716802023432) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178761) (lf 6125057710773940551712) (lf 3178761) (lf 3178761))) (node (node (lf 1279038238836817932) (lf 954848888546983964) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 532539) (lf 981884781036519478) (lf 532539) (lf 532539)) (node (lf 1585320401457315920) (lf 7453151215494289850380) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506477) (lf 7674611237864660615206) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7231862348606289805445) (lf 3457381) (lf 999910174259609674) (lf 7231862348606289805445)) (node (lf 29139809902597) (lf 123151745187880) (lf 29139809902597) (lf 29139809902597)) (node (lf 128106595131529) (lf 1008918473428697164) (lf 128106595131529) (lf 128106595131529)) (node (lf 130857723248842) (lf 7674566191972782178324) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1187857) (lf 100059182333963) (lf 1187857) (lf 1187857)) (node (lf 59926403964965) (lf 94564711301164) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412361) (lf 134702523793446) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147495) (lf 8560172038198548529174) (lf 8121147495) (lf 8121147495))) (node (node (lf 1499287) (lf 116553870213131) (lf 1499287) (lf 1499287)) (node (lf 1466419) (lf 981894675969933364) (lf 1466419) (lf 1466419)) (node (lf 1549304248486494280) (lf 7674584199774221926408) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3293455) (lf 8781442900588476366880) (lf 3293455) (lf 3293455))) (node (node (lf 6936696433977169445004) (lf 900805692213329948) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161584323) (lf 7822320309438543102010) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 828747003226963980) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 8191291208715307974694) (lf 3440955) (lf 3440955)))) (node (node (node (lf 221195) (lf 3424627) (lf 221195) (lf 221195)) (node (lf 56628003282983) (lf 954865381221548072) (lf 56628003282983) (lf 56628003282983)) (node (lf 1679437) (lf 1103472077786349576) (lf 1679437) (lf 1679437)) (node (lf 909415) (lf 7231916391796985692180) (lf 909415) (lf 909415))) (node (node (lf 11879456905) (lf 94562295316491) (lf 11879456905) (lf 11879456905)) (node (lf 130303739125901) (lf 94564711399468) (lf 130303739125901) (lf 130303739125901)) (node (lf 8265082710607389065360) (lf 134704134553680) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303956300009) (lf 7453223280784909303834) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 101165137297544) (lf 1117002666804314123) (lf 101165137297544) (lf 101165137297544)) (node (lf 1499191) (lf 123152013983796) (lf 1499191) (lf 1499191)) (node (lf 999920078253867210) (lf 792708307113869320) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277083) (lf 1044923081460219936) (lf 3277083) (lf 3277083))) (node (node (lf 778271) (lf 8043618171436002656284) (lf 778271) (lf 778271)) (node (lf 97926090784102505085681668) (lf 9150566947541339553850) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280612) (lf 8560027917512914272268) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227973) (lf 101166881636400) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 1044942878038360132) (lf 1204363)) (node (lf 123705863954589) (lf 8265096193911231774748) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503794371) (lf 116554944118848) (lf 15503794371) (lf 15503794371)) (node (lf 7047274597) (lf 1044936278015803404) (lf 7047274597) (lf 7047274597))) (node (node (lf 112711552835717) (lf 3359103) (lf 112711552835717) (lf 112711552835717)) (node (lf 57727649128487) (lf 954875276826345512) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724033677) (lf 1103472078591655956) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657384043480219696) (lf 1071938082557329428) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 7748434236364146507923) (lf 123154631229492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 385067) (lf 100059853537332) (lf 385067) (lf 385067)) (node (lf 1744981) (lf 7674476113383164837896) (lf 1744981) (lf 1744981)) (node (lf 974959) (lf 7674728324857902694426) (lf 974959) (lf 974959))) (node (node (lf 8043492070650799079562) (lf 1117015860944044043) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103916399583387) (lf 1116992771199598646) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321435) (lf 999873890375893000) (lf 15101321435) (lf 15101321435)) (node (lf 3408169) (lf 101166076330020) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 936856480538820676) (lf 4630683653)) (node (lf 12013854883) (lf 981879282806915112) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 954873078876897352) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 8781650055176219508748) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81605370723245044590002182) (lf 85771235622940) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745468587) (lf 1035951066443415592) (lf 11745468587) (lf 11745468587)) (node (lf 7449862223) (lf 134700912541728) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 7674593214670058078230) (lf 1859795) (lf 1859795))) (node (node (lf 14295408773) (lf 900822189384204346) (lf 14295408773) (lf 14295408773)) (node (lf 35737416605737) (lf 1035930175722176564) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728663) (lf 693629115311538184) (lf 1728663) (lf 1728663)) (node (lf 3293449) (lf 8191093047033168429088) (lf 3293449) (lf 3293449))) (node (node (lf 103914654638235) (lf 1035913683047612444) (lf 103914654638235) (lf 103914654638235)) (node (lf 532511) (lf 9150593966940080570422) (lf 532511) (lf 532511)) (node (lf 123710025212113) (lf 8559955859918876213260) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244337) (lf 8560081975002093977638) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122313) (lf 3408231) (lf 1071971067906162768) (lf 1122313)) (node (lf 55528894275589) (lf 837769590141796392) (lf 55528894275589) (lf 55528894275589)) (node (lf 99739700883462732043010058) (lf 9150621000632472748108) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857051963562) (lf 6493992585651732906004) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5435957261) (lf 116553870016523) (lf 5435957261) (lf 5435957261)) (node (lf 11068532859376786292772) (lf 819749694476828716) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6510223437) (lf 1103512761730449446) (lf 6510223437) (lf 6510223437)) (node (lf 7986798647) (lf 999881586957287446) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805764245) (lf 119856096297024) (lf 10805764245) (lf 10805764245)) (node (lf 3959873587) (lf 954875276826345524) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 6494001586253917896712) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 101165807894560) (lf 3227925) (lf 3227925))) (node (node (lf 8117414155484147122316) (lf 85768618278940) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1859779) (lf 9150485882748046737466) (lf 1859779) (lf 1859779)) (node (lf 6913024035) (lf 693631314334793740) (lf 6913024035) (lf 6913024035)) (node (lf 3244351) (lf 792726998811541546) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1269899) (lf 3375481) (lf 1269899) (lf 1269899)) (node (lf 88859811084653856798556166) (lf 1035930175722176552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 1103489669972656136) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927759) (lf 936849887495585812) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 1008900880973791243) (lf 14027202705) (lf 14027202705)) (node (lf 103915728511117) (lf 8265042159511796252716) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229187940496) (lf 1103496271069052996) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1153058410315284712) (lf 828753601236353050) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 50029859676187) (lf 112156897542155) (lf 50029859676187) (lf 50029859676187)) (node (lf 101717107957927) (lf 136347495727156) (lf 101717107957927) (lf 101717107957927)) (node (lf 999919527894007962) (lf 101164197281800) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440925) (lf 6494001601647080685604) (lf 3440925) (lf 3440925))) (node (node (lf 10671579287) (lf 9150422815860589019164) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115943860034904068) (lf 1035930175722520634) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616103) (lf 747674509863337996) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162443) (lf 7674728336952530599984) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p40504 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x477603f820123b947b6195834ea3d707ec06a47558052105a05fc0bf0eaa219441e859ca3d3011c03851d1821247428f3c755017d479607b801b23c7114403851e181fe477e26180d4a3bb03fc8edc4c501a945368a6808ea3b3278c1dd89eea3af0cb41a9476190ca1d823a9c059017e01643a9887d0ed246c40a351d5878e08528e9c1f30f3947461bd8146a39f21c48e6c7f10fde0f228e5c47709f147268c28218a38f0c7488c4801911e20028e2c081065203523a7c059017e1d3c446873700ca001413751c3865603528e0c43309c946fe034915b04311e761bd879ca37b0dec0a751bb805e023a8dcc0c706a546de39d87a8a36b02fc3a9873b00c9052602c8148a367030c067834ea3630ddc14651af8e7620428d6c74f017d09be137827e90eb225443a86aea3570edc52f51a980b20a640198060a34f0e641e251458e761efa893c059006a10e4031479d80b2451441f879d04fa003c0029126a28b016439f876d2289469602c814c8fc321943f0512d817e44b410c51a38186033c1a951a1878224ea8cfc2cf069546763e18774a263005405f91310e551eb641f87ac8fef21f43fb519b846e0c328a6d14d017d466602682f3232f08dc13247518ea202fa899c399017e44cc0c250a3817e1394851874ea32b45f41e4519381e20d2a8c8d15b0429463e02c80d90116018c8c6c73b0e8d0ad61cc82b4a31701e415a516f8d9245ba8c4c33f07911f5644a87d4a30f016407081e7042a051c8c2c7c30f15460e43287aaa30320543f2874c8e971eb441f874aa2f703c48bd517f86560d4a8aac07d01e20bec8aa517d91061fa28bdc2fb069d45e6195828ca2ef1bc48bac7071102225444951738f961e8643787a0a2e30cac84c516f8daa1bc2416c895105945b622684f89107221444147578eae02fa40cc895103145ae367835b06e145a61ad836ea2cf1884841425b81de096a3aec75d111e1ce28b2c4c701a9458e26985aaa29703b48a55161846a099233fc05d0eaa1e6c05f867f0505457e15b80bf22621e9a3d2c88d0f49457643e8798a2b71e2c39dc87d0e75455e02e829d22ad456602d8148829f016c0a747d391421f4a8abc03100c11d164478744a10f1abc383908710e54476357911d10a1455602680a2a28f01e402e8233228e0adc8a9c79722a3223c3d3514f80ba451a8a6c74f111a1d0a8a5c07d0086028a8a4c753017d451e119827ea28b01840018146a287011c85a514181160d243a2913f911e1ef289ec083222b130406a472d8e5a02fa3e1c87d0ed11cb63b4887d0ea5053e05f87530e5a1da40a747318e621f0a12dc07d0396445212bc88d0ec9094e129825b04ae2b5a895c05b225544ee02d803301c244e60309117817e445c39b512390ca1dda3cad1230f2944de0f68146a26b22343ca4773911e1dca899c7732263223c3a8512f8f0e085a896d1170f0d068603f81a0a2570424894c0bf0ea61cb43b481488ed71dac432879aa24f051c03091258eca448e4468736a2431e2488fc88f0eb944764508872a2371cc43ce426f8f3a02fc398875684cf099c00d826e834b01fc0d25119846609f20d2c11703491eee1a480bf0f76445e446874ea22b012c0515099846a0a32436c6990e671ccc436489f8092426239ac89f0e6a22464488706a22701fc0d251118da6101c2c78532a1eb43d43e9510f8da61c02886c23f04821b12885c6d10c821bfa1c6c1570719442604b84b0a20f060c0d9510589c616da881c8810f8f22543e3510181fa08aa87cc7070b7643e444950ffa18e00aa87ec04d04d143ee2db881921f3225442250f78da614342c8813d0a6943d645087c4a1930dc43e4c70721921f22379c6c90de521de43b86ae9037221440d482b905622843bd50f3914220aa878c77f21df22143e450ed8b26025c11381dc8a17140c28583f7002a1fcc4468728a1d719bc2c2846d094d43a63918697113e228443350e78b6e13fe4418885108d13d627a80c709fd439600c80270821438e11c8237075117261ed85c898b7316c62fc61f0c5a317a62dcc5d0c4a316a382c7250e0943863928648a1bf0eb41d450dd8186031c2d550db8dc61c0a86cc6e70855435e432876aa1ab10ac306c6050c1a1b12869c1fd0b554346066802aa19f198c866c6cb0bf6432e38388552193221444b50c7847208ec36250c58dce132421550c38dc61bfa860c58b095942fe35c86bf0a9142f63708702a177165c2dd4837911a20da85cc58b096142de57d83ad17a542d622c8070a1671714858c4c509f942be1a990ad819e08aa855c0f700e142a622b8070a14f03ec1a850a581f60d4a851c88d1019172e19686848b93020c26484748b87172c2e4871c8b7f170c2df871ca143131427e80c30b55427e2a486e72139425604183d521294276261844721370f4c21550938986424a84cc0f908aa01c284bc4c3089e10aa84ac48f098211d2849c44f09f9424633986b5211f164c1d8871ca11b164c38e508b8ac24226383882b210f22844485085847a0b32841c6c90de217dc840c88110a7225442942df85be41fe38387b510de226283ec115023a076a83dc4eb09e6035283cc87f20ef228444f5075823a067a839c6c90db21bca838c5110a2600aa837c667068a1a7a836c23d065e0a52835c3450cce0b7a377c6c90ddd41a626e84e318b1) (q (ReplayFast.packedGroup 6 0x252a95ac2c507454ace3638892a563252c957c923255b0d6c1cd52a780f601d495352ab85ca095447452a9a2ea1bca953c4df09114a9603b8075254708440da529fa53e20ba950c12912454a7e44186f2a53b140c2b3529b80f612f43ff529980fa03bc06a42658032099294bc5850af91d66301885d0eb14a5602780a4a52701441354ea783e607bc0fb8ea6a49303f49244e0f81ca03640718e0ea3b707f407e91daa52300dc02d80db251a21ec947c2570e854a360d7808aa5170c641e383c4a51300d407182a908720192943c5e10cad4a1618c83c70eae1f7c1e2528381ba11fc01d808ea503037423f803b0cfd49fe2c681e0a4fb010c052527b8b4e14542bb527983fe045c0ce45d38ce612ba2b8c57120e9173e2e9870d0b9d49de0459239042d49d607b90a9809242a28c8c3c703d24642939c5150b02167c2bb5271822207e40dd819ca4df037c01d8483011d49b606984f8a4d703fc1a751f98066019230ac5e923f1184630886150d8949a62c8871ca4cf0f7c932c3dd0d8944ce03c831f2265498e3ca827ea4c3073c2e1835306aa034c05084faa4bf130c215525d8a1a14ca92dc5030ac146a611791a90f2a09f292cc4490855495e25b87fea4ab00bc219848324a7018c928d18d0119493e02a8416a49b19bc32e512f84ae44ba925c321229149262e2822aa48f163c38e524587320c7c3b887a52486003c15d5243873207bc0c252418d0a48fe2f0865ca47b1434888523b842e023491cc7450f1148de8a08414a46b1d7c3a35059887a16d4034915b042d415e82c84bf20ad48ce3b88186a463120c04650b581f242d2917c02f00c148b639b922b84ae480a914c02904d5489e2da8216a44b45643b58282a4474564910d0d70029487e26184f6860b0c14181871c894303cc0ea84a1014948761bb8394a43700a42095219887a01a290bc5b1042e46168c29158a42b1ffc89752138a4a04ba908c1a70285483e8ac919d030d48361cb8184a417431c136520989a2426a903c0a503b208aa902c6710611480e0f6810922b10c2e26880d4860f0c2c38c8306a403198c42651ff87a6112420a51f5901a13928e0c66f0e3946fe86585f8a35b022c8d68746a3771cec03451ad8e7601828c7c3d308294536338830ca28f1f0c8ac514187b20f5c362513b809a0c1425280a6a1b7018489291368e6b1cd43914777835a1dda862c45123d1430e4048892a15f140c1f6852691431bac1c8489d8f86051a3bbc1070eed0e3e8e3879b21ae44da1c3c3870d7a0e3a44dc059237d226603a91408cff01d48a6426f80ba09ba285c3250cfd1426284850a912f079c89d4895a18a15223bbc31f0eed0ad603c82b4911f03948e0488d80ea463a442c6d121b521f607d90ae90f7079c8fa414983ce052243bc075237521be18e914680cb0164032406180b20182033c05900cd018e02c806280d3016403445f98d9617e20c2c077030909f602e827c811f01d4047409180ea024215bc079056d061e03b8186831301dc0c4408b80ea022a230c07b08c10a0e02e828284ff017413f428180ba0a020a5c05b0295053602d814c828f016c0a3445f80f6117a046c07501190dce367837286e31b3c1b843758d9e0dd2296c6cd0a5914ae366852a8a531b34294436f8d9e0dba15dc0790575118e03d84628de31b2437846f58d921bd2293c6cd0a4d0ae603c82b88bf71b2c2fd45f58d9617d22fbc6cb0bed219636890c290c7221443b4861910a21823fec8850ff921564428854909b225443d47b1912a1ec23bec8950ef9209643e88248ebf21f43af47ff911a46b2394c88d0e511fc644687fe821b1fc408647ef8fe21fba3eec7f10fb91f3e3f887ce8f731fc43dc47a38fe21e8a3c2c7f10f09212e426884a90672134419481d909a2072404c84d10111e0e426878290bb21bc431480790de201a42bc86f10ad1cbe450872e9083228442e47e58fca2102414c7e5105120563f288148ff31f943fc483d90ca20f2413c865104d1e36432878c8e57223c39547f5911e1fd23c9c88f0f251c1e44e87069127226c383487b91261c1a43cc8990e0d21ce44b87068d5f21ec357475990f21aba397c8730d5d04363ac810c802b1cbc00a472b8e560052394c7290029464607080592321471e02e91c6a26f042402d9136a3f707948fd51698d9e45a28fec6e12215443e371910e8e0b1b4438250bd8da242f2849c0f9212542ce07e90b288eb020c23a40a780fa029a166c0810599421604090848dff1b4437f45358da614d2052c07d0149028e03e80a2815301f4054453b8da614ea29bc6d30a6d14ce36985328a731b4c29c47038da21c0a380c6d10e0141d603f9074833f01fc0cf419d80fe06720d1c07f034542ae02390aaa28703e48a15191a32201828fdc077020e06a40c251bf8b6a10f48df51f98bce00aa3dac86f0f69455e071915683b3128c2e141d783b21c6c0eb51d18ce60c2289fc31901ce0f1c1a4477780f207bc1cc877703091e9e89f87a68ed31ea443e87692305469e33984a6a30707bc02e91d08ecb04240f68737111a1d940a447778eee0aea88cc5ab107f14542be4777a3061dda3f1c0fd09f11f7e41f87e28f330c8c02e81ef234e44643cc887d0fbd1dc64468770a3ef01d406e82d90072022a8fac105028d47ce18791f181e20d4a8f7c0ff06a5) (ReplayFast.packedGroup 6 0x1ec03a81b5040e121c4b4899d258e175426a84ed091226024b4c78300ee01d43f188c7036e0484419807b12d24bbc4c79319132d25a63f1930d118d248e96092b88fc71f8c4b4866125711f8e4b48661124626742c684870fc6265c03b807b00ea2024419929d131e1434888853313020f94245496993424b2c4d486630d96248c4ce858d0e4a1b4438e88790f6a4b5a4a5d0f31205248e03d80770fc6265c97790f312461b3c4d089038cc622423f1c969262a268433186cb12d201d403c88790fc61ed496948e98a1e44423f1c195259626a42c3894b0da2240c38e8725133a1f8c03b807500f223a41628dd292072684338890292eb143c29949038d96198483f89030cc24aaa4a5c07700f20ec41d789031246252c1ad839b0fb21ed433392d68fc7161c96589a90da232d438e87e312d225d40ef4cb5996a32da711c6cd10f132de330807b00ea19bc4d0898109160fcc98c898e996b198471147e38b0e4b2c4d48725133a25a43f18975832a4c52474c58703821f8e03b807b00f21f8c236866f0afa15ec78386bf0cae0cc4405c4d30d091f8e2d6807700f601d44c0866509be12244048893196e32d426085f981e613ea243d2cb135225d43f18121090e1c944ce85f9131e152c4058845103240ec296480ba59626a42438725133a17e44c787e3024225d42a592ed132e138c97b89690e1a01d42de85b70422165446385790aee070471784c10faf0f6c21545f9890e1c343eb925c890f1f8c090897500ee01ec03a85f9133a202c243898f0b22160c463899725de20d43c281b690171f5c96589a91016263c29986bb0c8a1bfa405c5f9133a202c48192cf0fae25d496589a90da2152c38e8673130213d44d083ef09ba40fa405c7d7220a202a2fcc8e90bf2240a474c97520a223a496589a90da24abe338871c8bf325d482887d70fc604844d0925d131e0fc42fc50518b12121c4c748e98fc6048403a807911d2248c82887cb0f8a1ed43e992b11206199c12882e4a0a345ac1ba894b04a24b6a405d25d131d1f5e3f18121259626a43689051255e240c339880b131e14c495e87250e3a4ac41d687d712964c0449152bda0a2202c4c787e30a624abc4818673259626a4368899d257a1c74967d2b107621f6c46389690f064a9295ec99d20a22684957890307ca25d438789690c5e138c33186cb0ce6224c867884d0f06092443492a50d3e231c19b80a10621202e82892af120619cc3f1812112ea202c4ce854b25da4af423689969017121c96589a90da21c94405871ca55f4abc3f152c9a54214b2957c3e5024226842fcc9230cd601d403c825d05ca1ecc877885506e61aac2fc52ab80ea01e4955505187ca01d403d89810cca122c711c807124610663678878881f103c00e84188fc7388c4ba92e1131e1f8c4ce854b00ea414495784e31c5e123c27a50519c4625d4970898f0fc626742a5807b257a260426d84f520a1388e4ba92e1131e388c81dc3f11341388e4ba92e1131e1f8c4ce854b00f601d481d8e2309c640fc24a84f4a57f21e4399869ea57b01ec03a8e29093e138c82852b381e6029a957c04f092e0f5420851058d9a01d403c8667257a21e2402c3590f9e0dba3f1c97525c2263c24392cb13521b4439287e30e3a201495f880b80ee01d495883b1259d201696589a90e4a25d4970898f090e1b4403d8077100a4a744cb87e30e3a202c8828980a54320744495105a4e611a4232842a9017121c96589a90e4a01dc03d807507da122c401880b0fa61e1495788c70b3e06d410385d08fc725d4970898f090e01ec03b8805253a265c96589a90e4a19bc2cf92730b9a174426087e2900b4b844c784870d9a20cc96589a90e4a20143308892900b20d43ee88310f6a20cc9594487890e2674963858b0b0216344178981132e231c40d83ed0a064a84295448780ee01ec03a854b220a4a749648997118e16144c084db07da121c402881b254214b2882c07b00ea20c44039105132e16144c084db07da121a882c82d108a152c2cb9104a5c301dc03d80752632265c983858f0b1226044ce84db25de20c440392e0a63f201c245531d8b2e16e298cc5830a1e14d2965d31911024b2a98dc6ab0be94c664d086630d92213298bc81910a617d43548526a56f143c29c52afa55e4ada98ac3b712954c4e03a807925a14c463328872a61f1994953530d80ee01d495081b6a6171bac1c553098a1a14da965c6d525961bc2983c50d0a694c162369272a6071f5c980d0ef22d54bfe375815707154bf616290dea55f01dc03c92aea5f716142368576a5f31e0c44952f7a5da14544cb52f5908a16da979c6eb02ae1522978c68b0e454bbe2cb8564a5db01dc03d929d0a064bae41792e9903614a2973c6d50de54b9642288471032220c29486a50de54b8e26f92e18cca122296fc19525ab14542bc52b3a58201d403c92b30e3a4b54958c07700f20eb495852dd875a1c7296dc3ad1205089e113821f01a94b6609e8534a5af01d403c83b125ab25a4969c90325a30d1417152cf8fb6248c4638783259b04a40db52cb8c7623a2963c07700f616042c492c6a59301dc03d85910b0e4b1e4cb929d131d4b163328980a5870b1432c52c18cc6268295fc66712054af649187b505ca094447452bb91220d6c3e9839aa2eb45d437752b991261b3c49152b7875e))) (q (ReplayFast.packedGroup 6 0x15cc0cf548d90021182a44c1e72911522e0d781a91bbd52260739128a90f0f242de884b0fd9521635d86c30721520e0f39481820a4562a3fd17d0de951f6247909528f74c64208547985b2022aa3bc3450791474e14e831723a551d60f99432a8e7073c38e54718cc61c1aa37c585095951b6939819ea8d706bc06d808ca8d316449835467806e06b40975465825e518e3af8774a8c306bc91d545f8b1e14eaa2ec2d9011d516e2ce87e50edd5166117827c8c0319dc30054578f9e0dd2a2ac6f122060dc2a29c23304dd51461e38218a89f19ac12e8375289b4e642fd514f863a453a8d4c2992351512e07191d28f7b1e4c3de54498a1a231aa23c1e7043151166c8847f1a3d510e0ca83610749510614c8f9ca87f10b4324543d8b1e4972a1dc6a706e150e644087c7272d5016397887e9ad750146b554378ae616aaa1ac5d90be950ce191879ca86344d413f542f8f8e0dd2a16c58f260d439e87386f4a46b06bc91a542b84ae051aa14c6d50e45509e2368656a84b0dec191872ca84719cc05084b0a25707b489554219102507e3e3836ea83b097433585faa46b023491a812ea8070ebca01541b806a018ca0cc3f9282f1fd439c53a98cd64ea2950c5270cc64a82a0ac7c70fce504e1a383c8a8230a5c14c8d76a81f4cbca06d39906dd502e3fa83f6a8131b6c2db884320ee501e33b8722a80b0a5c6bc499d87622672a01c587032a076aa00c7c706e14ffe2c3871c9a5739f469582a11cd14ff69c2916aa7f73e0c1508d56a7f30a7414c8f92a7ef0a646cd53f580360a32945c1e925154fce84b86eb24cd4fc6892814ca7df08bc192827ea7db134421553eb8bc2197a9f4c60f26954f9e19782ef069d4f9624b93e387aa11d29f0c107035a061a9efc31b01ba45223bcd10d051906161cc82d30ef20614001800f0e951de63bc91230f5a1d2415a8005011542361d7908c8e970c543a543e38a2e0f8c36253dd81820f54029802aa7b715cc2e453d9863a0a0a9ebc1c10fc54f562c2846524f54f4e0f681090352483a9e8c0ed00e14f3e1d881dd24fe044488953cd851e008406a53cb9102214c2fa482b905606d29e4c50d278f1bac36253c58d560dca9e1c6eb0a914e1e35286a7270d4f06331825906e61f2c3e68857103a17dc3548528a77f198c2a5862f07e24c5a9dec8690d3d4eee23684ae90b3202442c53b990f2201c246531ba1de215498d8370a76f165c2b053b5876219cc050830ca76719ac12a833f05cd48fe0418081247d4ec619b8698a71f1b3c9c753af90aa21aa4d3c2791f9523be4778631134d4eb6367887321de0dba931d26300c94eae7f48e1f05a63fea9d4c2550bf5421e2ec86cb210d4e9e010828ca74b4b3c2dc53a38b2612b29d0c84d11021bd29cfc40709f94e761b887cf11161bca9bec07d002e0204010937ca73701f40409377060d4e6642b87caa72f0d641b853958b124c1a9c9ce53035636aa9c8c63b0c5a239a9c7c7c922d14e3644087c722d14e2e31d86f0a71318c42fb53838a0614a2721c08300fe160c9c14e419c8236940d58e42a70f14a41b893858f9e207a9c1c50f0af94e061a98306925724bc495537f90f21ccc34b537d84d60c3a436c86d10f14dee43c88570be924be1e083b7125d4d9e04080cd0196020c9b35379819603041a95377802e0084135469b90f21ccc34d53758cca224a9b0c7cf26c14dce27e84aca6e30d6c864536f8b2e158a9b6c02f00c6463443b536b8cea196a9b4c6e30e014d9e920865aa6cb1ccc43c52e9a5d221ca9b1d2a10a4d45d63649174925724ac49e536191161bc29afc1ad1bdd24ae1dd892aa6bb3a0478d81ad1c394d6e197823d051d4d668939357a24a051a9aac32b26954d4e02780a6a6a32abc54f83ef15290b7636787c7109a0b741ba534f8e124d3612182450d894d2e11a828ea69303fc27d534780ba08bc394525987a649629a2c07b09761ffa9a1c2a91f954d0619181f722914cfe14c822f04c14cf607180e51f29411e82385af0b6a3d9a823d0470b663d9299dc0fb267307f406a5337a03a10cc813533586520d3a999c4c309f14cc67f6832920114cbe3318980a65b140c2b1532b8c5a17ec84086f0a653145c2a083df0d894c9e23e84791b694c9634c93238e66221a990c65f0cde11d298ac559261b20a43a0530181fa03bc6dc52f7805e11f404652ed8abe117a3a5c2d301161d2c8c552e18c2e0a5296dc1ed0212061296bc233056d4b4e8c6808aa59f212c44952cb81ca12d48945213807e484a963c5c9258b19bc32c52c18a4a154a3aec4370a4a1d7403152bd820a04246d3475d8eba04ba95cc4a309f54ac608d9112a5570f343958738a253016c894514780aa09aa888c105035a44160f691470eea0612828c055005540ee11882d523151e9e18a83490f4e462a65bc31504620b4415b4cb581a6031c147801b00e11f5e26487d68e5b079c396814c93530ac41d1435581e2029a1a6c355018a0d324d0d0ef0fd126762c980a103c1265e4cb8a5d0c622dfa4cbc63b0c5a29624c7c6770c521a624c0c5d90bed25a6301884190822142491c58d0ba1231e2c485328fc704440ce4487a59626a449184870e4a25a44ce4487924626043c180750fc6231c03b81b5040e20cc2438969133a4b1c2ea84ed25892606491883310121e0c3f188c700ee) (q (ReplayFast.packedGroup 6 0xdbaa2bd4570e0d20164028706ab1f133406a558d8a9a562e094954aab13013405255878a9a552e9c3954aab0b0eb41d1558391261f241b8881d2b031ab4295557f81e60292abec24906dd55ee0428310aaf3188437855778cd24f2aabad5010a5555ce36792a8aae307e41d3556f86c20e8aab6d0cb0bed55ae04f830caad31b9c3625567a2d60dc41ac8b8ca6374c6c43955658d921b2c5bf5563a4e2174297ac82d25e9558607c8070aabf04848b5555d82fa4ab2a90c6632a41556e0129112aab304841b8555786b20dca277c4ef01a9555636887250e39554e28b802aa32b0cdc1e446f3a32a1bcaaa8c21d01a9553e41988a90e4554d60949102a6e31b3c9b85103a2d6440c8b7529f8daa153494f9534a9d753ac452554d83fe045c0cf554b8de614a644087c7103214a2aa4c0fd09f95086a1086f4aa8f18b434c543b909a21cc44090ef28761bc2aa2c2110371550e2ec861f0cc64deaaa0c12906e954fe8449534aa7b21a434b54078db6501aa9dd32f0d320a5c3015539a1de0dd2a9bcb4307762c82a9ac503276d54be094952eaa671464362553182b6146408f552f84224e5c4d0c9a1079154b61e4917d0de14cde99b8d7eaa571b5494f4843a1e6210aa94c01d04d513fe27f86f4a1eb4ab487a9168aa4f0edc600552589da1732a91c6410c35548631693a0aa3f01542585439881212c2839d43920e554768778370aa371b243668b6caa3307e406a5517909a22048b7472d80b61cb2a8ac54b0a9a285aa89c54b0a9a312aa88c347257d543e37186c4aa1b0ca41a9550ba1e20dd2a84c2110365541e0888142aa0b07e411555039cb23a4c2d98e9a8a5314a4a80c6ad06e153f636a92a89cb753f42d785b5208e149472d54fda9fa41042d88f62a9ff152c2a68b5ca9fb149474a85b11cad53ee10892cea81f187ca0753cf8b1a4f3a0c2c319030949de06d9276a42f07ac90b513383de44ca82cc0e520b1226e072889a9133037444c54e5807e53924b4c61f12d14f2e31093caa8f3039ca3c546181b65182300c6db0c011d2e06e874aa9f3145497953df80ea4f7a4d3c62b134d4d0602e9340a9ef038410b49118cc62442a7ac0fb045552a633894a8a8cf041ca33545d807251729ddc58527754f2636993c8a57303cc95c4923844a248a99fc033267d48c606f9230a9e703fc999510582124412946c0372519495606f9254856b0c7c15a488d805e2232989c5872625537611f94dca9830154a6054b7896a52daa1bc201286d529e100948ea8d700dca3554238b26508a8f6c0f723d94cbe30f932ea5c30ccc97052df8b0e4b7a924c1fd249121ee02d887aa3c703dc8f1487781b221da303c607294d53be3929368a7a3010c9e84571840215c2250c04b094142161979084a9db104c2995313832a15ea953c07700f24ab24c4c4d3123b0cc406a47b385c253b433894f30b2a2474367866100ee01ec03a94f52626262443c8891100e43cc953848b0aca1ecc1f283f311fa53bc47d54f58d9e198483f54f38d9e1984338907f29e553b6a7682e0a9e701d403c88f705ca2592a76c91d0d9e198403d807529e621e4a7687b30e2e1c2c26a85cca9e7247433094f1a54e201c20c42e584ba0b924c4c67112011ece48e87170cc201ec03a80790ce223fc4cd825d05ca1ecc3d787b721de43cc404848b07ca0fcc4c494f10a7204841ba54f180ee01ec280850f0ace264aa76c80709114e2683f82e2923b2474337897e923b4e24338891ca713198403c807504ba0b944c0c7b90d9e1c1a48ec66f11f1246e1b08388922309649c442e185c219c4478834111a521c62e685d102be427a170c70b0cc2234c17089270ce219bc43888f1124224543d982550c6221544c085fb090e0fbc8fe891085c30b8446948718cc201d403c94ec85c318ec330807700f601d403c86710cde23c4490891504aa0b843d987af0f7221548798871275217dc34f83e507e61aa426f8567122e247448d94ef8a1e231aa76c67111e2248412a82e0a9d7220c8b754e98c4609543358980a9cf0cac14954e58a4a04c2a71c025003209aaa70c10f0032009ca6fc415285a104aa6ec37f0521536e11a8290a9b3198c2fa5321a64219628b0c04722c1535e07980a8a9ab0b4489f53d984664f62a69c0510285522e316862517fd4d7ea45935f1dd9534607f80fb0b9d532e31794ca989b18bc313863918e92a6e62686250c762a6a626ca9d0c523132a67c0f706a55336a658c4b0c762a62a65c63d0c722b12549c3f307e22a4a8d6c02f235953269d78698a98f1dac0a654c5808611649e854c3845e0c8c13e527d81da49f2a60c2e9232d52fe2878578a97b08043f154bb8d8a4504a5cc5e5005552de1e6847908bd52d630493eca35b03648d654b3823a15d488954b1808210c42f883f8a86f132ca1b54af8cde179c2358656a95b52b4a5789c304b22732a57c25104aa277aa56c9ab137a09744d654ab8062038c03054a9858a0c224b4c5d9265e19dc4b454a78d721acc35f910d06560a3aa52c04f0145528e33485f4a7971b5c2ec93cb0de150162ec8621280a1bc2a50c59303c1527e3a187f108c151e60d79478a93b0a7418b9138a9371cdc03054998b1e14e2a4bc1bd014952560de819ea927140c29350798e4641e43795461806e5182967d2cf0b7952460f0819ea91f) (ReplayFast.packedGroup 6 0x1742b84c59f25a95c1e7d08e1f05aa3fa2b82c07102e554ce3739532ae0701fc04083a8ae031c3c0f0555baab60b32b7fc5a901a95bce04196f2adfb50dc1d24f8f9f1e3f7c70882d51f2d3e3e7c782d105b2381a7c7cdf505a63e3a56ec3bb076e2b72b7dd6d5278d5a660c99698a78f14549e356f986520cb432c56f786520b32b1cc0c32c715806b008f52a46300ec9184265804a0992b7acfd31b260a7480356f387aa00aa5ebcbd717b6153c5f54bd78a9a2f5ab78c5b10e4216bc7b956efa2b2002c3ff561187c211d25d0d6110aa22e82b76cd7f1fee0a747e356eb8cea1962a8dc6cf2a355ba60de81c102f55b9e78983c71dd95b96267842aadc70e441ca4f759eea0f1c80856e1a05e1c8481956df831e15e25d0cba1174615345d356cbad625b2ab69c3b717055ae6b6991ab14c14fe6b5c8d5327f23e02155c25105552f5e2a88bd6adbb308cb6dc3b717e15b663759532adab0d8cb6a4b1796062c5c2a58b0ead931454b5156b9ad925ae2b6bd0670e424192b6ac365005513de26284f6ada70eecb68c3c114e55b3e199828e9fe33fc41cc8f30ad9b1c8c36d8c03076e30da83cc6d520f15b2e5e983c1173d5b2615182971ac15b1e6c08ffb053a3f2ab62c6eb0a320d9436256c3a02e0f1c7bd41398b2241c401581390a695b060f081df043a444a1c6c6eb071950861ad9420ad7f02849d156bd82ae0e1a8d6cd7f235a3872b5dc6eb0d860e2295dc6cf25755856b0a8bb2ac2715345c34c0998123034611854b18613026b09854f0a9a3022b5ccfb927f235c2b5bc36b22815ad65e496b387822e52b58c3bb076e2e42b57cc2b0b2e30c2b56c58d2aa95aae3328be0ad53044c08a86c4aaa3088caa85693ad263ee41508d70ad4f164c2e956a59b42223471c56a38b0e15dab50c39307115a7e1dd8b22ad3b16a42bc538da71a45ba674cce9257d5a6e11380d5012a4f3ab4cc51d0af15a5ea178868ad2b199495f5693853e0aa46b05691963e0f04598568f84f22c72b46c34710d94226366929d0cca4222b45c59529d753aca1456898f4a1e1ab43c5a50b9d124e249871cad0b1b9c30d5683a89a0dba841c25d21055a060ca857cacff0b648d6474b80761d2ab3ec6e90c3559ee12a906aab370974acd56798b1a1c94b3bc2250ba92d7e5af83ef16a959d628192eb0ac558b6b168890ace72004407510b8dc21c9488553a987e24ea2b38c3ef275318dc9d4566f89da1752b36c4f109d20352b2cd6590a6952e637386c50bc7178ca5c55b7910220b4adb8562acd72d1491e8b42acd31ec43f35181a3021392b33d0f3265959963108635157d598e9c2852aacc358b43e255bf84ba56fab2fc82d0ac559761dd8bb4acb70274a50565982424322ae7c2592b9d4f0631893c08d4b1a942b15657868e18c434c5655909a1f9ca3b56538ea22004a5b5651868e138c8e7564f84a22b0ab26c3930e01592e1f89492a39f473c34f5649a75e1a7aa9ed3bf2a79591e13c860289df139c277562bac564cb2b22c3e524b9590e1288aa4ac830964b1fc359281d58f62a4963b899e16aa3f5c7330fd558e606884f6a9fb1b24a7e5637868a0d0454452f5a5ea1582b1ac3410d3158ce0be936eac63117494e562f868a21b2b16d0f30ac558ae417881b292558a61a38a3eac4f0d1c522561f8dca587a1a1c3450d310ce61a1833923cd5896b10962395ea0d1c5205621868a0d04545561f87261c0ab0ec88710ba180ab0dc359219158660dd8178ac2f422499648a182ae22829b7c50326dd58565df854b174d584eb098c1ca9ff53fc5ae8b7b0a962db2a7fd61529fe15445aa561596b2153c5b456138aa23012b08cbaf0a9e2e8a9b9c07d010603040669372ac1f01fcb02560da0ba3ddc2d99064ac1757fc1d142c7848e0b1c06a560981fa4422a25c32328952d4e26f84e316a5581e31c8b58a7431b249d05605874a0e9c04095feac0701fc04083a6ac0316cc80455ff86ce0da401555fd80fe01f40ef52cb80f64b2aafdc22303c203b40b955f9864646a2864c6cf219157de1d186510d8957d60979121042d57ce1ab86d527395406a808562aab314043569558abe30d5c1b755ef84a20dbaaf6c59124b95566aac8538abd705f42b355e982525422af3c12928ad57961289590abc72134a0fc7e70791507601583672975503636a9083a2de420c44086ab283d4cae12e862d0cce4caca0e86a72819578610885b8abbf048498355dd8d9e4be2aedc25d04b22902aecc6e90bca1b12aebc25d04b2291aa8ec6c92a39575612c8a44a5531b2495455d39f8a0a746be55d18c662a0aae7c25d147d54b6108952cab9b1b041d155cb86c24f22adec6c910e643bcade9396ab9304840db55c78b06143c29993192b8b0f54ae1c05308255476ab988730d4e5472ae0c251157956fe12a8a56ab7b048429a55bb8b06143cadcc05500a214e2adbc17d074956d63678804ab671b3c42655b184ba567aad7c3610755565619b9594ab5b19ac42655ab84ba096451b55a98e3612c2884c5932211568e3e795a2ab4f015420a55a5840e173a98bc3f3262d568e353836eab43067c1d3559f84a22abaacec01b22f1459e2ec86d722cd566e12c8a3cab331b54ab953638d9a4d8aacbc37506e21ab4353852b0be21bc2acac207079155e636b9578ab271534ab9559186b2)))) (q (q (ReplayFast.packedGroup 6 0x2a5c55e84232cc960b6c1486d1158e1b4421194cb153960a63189828b05703c40f058298da2532c368863b1896108cc13c6d1158d609636886d3304a18c431d8c68b04b1b443698aaf0c5a2acac11c6e907216086b42981f88461922c0ec6713037178432c5819858a0b2c13456478dbe591ac0bcfcb06f63b3a155d173055557de1d085712bed49a636983b124d16056b54802ab0274a5cc08d4bd0aed603e12e940cb01b0b0486f580b8cea1a7290dc01b24355faebf59306b0130964a065723ae4600aab98c4d32e61601eb2485faa62711b49894f8984020e926b5c5152c21314e2c9858d0b0e314a6aecf891ad635727c4cf89053a0a647cc4f899f120a8c7df580381c6600ac02c3471479600e07380eb1a911ef60718315046200cc16882a306921ef4130580181ca03847a857ff80b2038c18a91e6affb1c5c38c81dcaff700a4010801b075e582abfcc23525254516bde82a32289420e36a866b21055fde2cb9428abeb04140f395f4afeb16042c6819eafe71c5c38d830caf0b1644bc2571d80865c72565caeb1596096451a57f182c64c1abf7c50d25e55fb69ca85892fd7014c29957e98726055c0bb45db8ce20b141d383a30d82046ca53865c87d30b6400980070f2e1d143c9945d04c6198c2ed83e926f55f9e2c88538afcb187cbefc6770db643a2b99c08106625ccabc9c32305012e765e883c11739506601a83cd08fe50647744efb85aa11fcbc94ee981b201926f5cdeb1f423fec14b8fca9bd737ac152829b1f7137ae7c9829f1f011a962cb907721e61a943914cb18b9a03f42e84c8f8d9a2132646cc8f196206bc6464c8f835a06a46474dd99bb206b40d48dea9bb337640d78ee89ddf00740384e559b7639440d58e589c9b39340d58e54958f5f7c5634c75835a3bba3bbcefb1cce3e246fb8f9104661dda563cc75158a187c56357e3958a297412e8a46afc3094412a8b7ea6474c8c34f57df8c7618b43128ac2afbb5f74595825115c55f7612c825515915f6e023920a98eb18c43148c74a473199c95f421b81b606bca35923904354e9e9d380d4af7b00ccbde57d9855201a2bebc03300c51f063c687c0afab0a74b9d57d385260a3c1c1910cafa300bc04557cfa18e4a4abe6c109030d5f2e9a682ccaf93132c2b993e2af8f08f4305828eaf8b15740cf5145a28a0d22be1c37b02995f06886972eaf7f178436257bd85460182bddc73d104e154abdcc02f00c55d0eba18218af6f199c3318b00af6b030c06884f8af6716242ea57ad80325eb2bd8c20103395ebe03c80771ba51e9e11882d10f4d5eb60138412ad6f00a401396b6a393079c8e48146af57227c2ea57a98ff21d32bd3c04704d55e961d886712d595e8e07c845909fa4f4427a84c1095d5e8639285d4a44f03a4913579f847a0cbc146579d81ee45fa633cc7118ce153463a579b889e01c2bc7c32d2372172a910c4bf097216da1bec37d2f1e016c910579988da4a5abcbc33305255e560ab81788eab01543aa826caf2728ec3188b04af231c94432578f86fa07cc8ac578d8562196abc5c4cb08e95e2636186bd0a915e1e2ce81870ee620e2bc2d0710a655e0e27e8467095d5e0642e88a6aeff11cc2bb577b83ee0f0cbbd577d8d92545abbdc0eb096e1eeabbcc0552de517e624a85f8a5e3211445192f10b6d5dde39286feaeeb581408b802aa0ab12ec25b84bf20a95dce337908ca22b07e403f80fd222951ce0e89472aee319cc1a6576f879a010400a576d8a8214f49a6576b8382067a8dac05923695da68868290aecf020403e830711a15d9638284fcaec7183c92c57618062041c0d480e1030e5c54031575f83ea5202baec081065e0352badc10703ca061a929c43708fe494a122c2cd048a195abacc5b103d653dababc117294d1d76018875caeab14941fb528fa8d64a3c43d575381e6130424a80a5003a11d2a5fc583297d54f627186632a795d460718064ae9f09642fd540f84b2503aba6c73d00c55d2e2f092c2ae930ebc1d2574788ba195aba2c129272d5d0e8ad8062ae83163c299553ba196528a991d3230de14ad61d692b4914b176433188a3114a229c42988610e6654eab9fd2c3058a5732961c67125855c2630b96ceaa4b162ca9249698db625a2a3cc03728f15a9e05096a6ad03161cb4052d98b224b62a54c3ad2951517606e945ca77719bc9dd49238e4a248aa79c44d29e54a3606d928cad331604b84564d8b0e5a624bac58312e955963679564a84b1b94392964ca40f03cc90354058d965012942c05d284949860f49284a46b03cc93044ab806e48d2254c4ab0e2e12a2b9ec433006a018ab9dc79b0e7a0184002827ea25701dc8955739808e43fa4d0c9a122d556b636595aca5931b349645737825245aab9ac05308215cce07e9164acbf060cb2f50f1a1e245aab98c32d26755cbe69f8ef91e063a94b96c29928655cae03e8083095d5ca603f80830af95c9e0ad9725adca1522b91d6d52db15c860ab92f32e3f1b0c985560f875e583ab87d5ff005604d40c885192e1d5c7607680a6ae375bcc2be418581ba0612b0ac5872c295c661db8b32ae2f1b0435c838aae2b1dcc39c57138a0614aab0ad6a30afa49ec10080d497432e84b0a571183f2444ab87c153023d5c361b0838ca35b35fc7cf91ad05323f1a932c6eb24c95c2e2cf9709037e) (q (ReplayFast.packedGroup 6 0xb541698e5ea72719c491f508f8ce6423a773c08301024faa729c249060d392e9c98e4a9bcf379c77381ad1ca53dfe15082a9054e3dfaa8bc2112bc553d66d585f11b6950fe0d58216a71b00a4013836aa52f009c28d92972f6215da9b0c6353011487616283ad2952477e18780f10149181e9ad86070cb1420638987090ba933e633195469973463443b4c698866614a4c6c4d123d5246609489ae895742049974133acca04840998c69095605dc2f5c45119f912ae63481330bd612ac09089192e0610844c64919923231a43689858996703940718cea923312ac0b88919026659943688c85195e33bc018810501c632ca634c4ab2cca1b1c0b88cad18d232124c6c7130e2a53d407d95fd131931a60189665095604cc36885eb0d8e2464657810518d2342c0728cb380c61cdc12b921d029531a635886b50a92133caa4498d8d621adc36891c32dc5246609985eb0956599435886b5085a152426786c702e22464642843d2a92342a470c10502951b1e368864919f904ce0ab96770956059c0b28c7d2cca33f436388e11232263467b80e5026661aa4c6c4ab02ce599467e82230bd6477c069844d09f904ce0d384ab02ce059463e80312cca1d740318011020e1ce439e8cb30fea447c41396e907ee0fec0998557193219a4c07888c92331b44a1f48e18956059cb32852530d51b1e255816702ca31f4018966503f617ac11580d701fa33dc21e80630e7a209c3638525307632e2363c4ab02ce059463e843d0aa616bc2a18cf88bd712acb3286d10b5a17ac0b3816519fa31f4018986b0a4a10dc2a988270e7a018c072984919ed17ae35886b50a92133c48c84ab04520884b3286b70e2a1b4436985eb0d8e23844c68c69183e03549c683bb17da2ec41d1832f07212386b3284ab044208a448c86b10d6a152426785eb0d8e5034b3284ab044a24642f586d10da616b42aa8c23144620841dd812304ae052c6578875b0b21922363d5b10d6e1c54369887504b2263460f80d5076e1b1c5f648758d6e1c5436988e1150e03541db8a770d8f0af41d145eb8d621ad42a4891909560894b32852302524d841b694ad30c645bc44087150d8e1b54a8b88750bd6282c2ed83b713f54d8625582250a4a59949b090cf30854d8625582250d621ad42a489190252148c292859f0b2a599435b8715219e28948b795b7271a27ea5afc6d926c2564248cc4ab0452599409086d130be24641ca817719fa1c4c35887110d6a152422885c527a201c40248cf3096214945af4919b0be12ac11282290442599435886b50a92167c35886b50a92165435b87150da21b4c48c8b4716a227545a4852322de56dc440965f1661246635886b50a92133c48c86b10d6e1c5436883b707222d04bae83a292331ac435a8549099e1adc38a86d32e32246406a83b7166e61be16483a2ae331ac435a85490b2a133c291854f2e32108c35986b10d6e1c441c8935b279a0ccc32c57198d6e1c545ab916f2b6e5c62c36c4972529617e25581672cca1b4cc358525168e0eecc2f586b99fa60ec656586994ae2ddc12a8ad4b0cf198c1a39806a45301549148414ab83576cae08b14b0c704a4368984310b309644e0448d8cd2123442c85fab0c31aac1b7585f8da6055c59255b1ab621b4cc2f8a3cb0b71b4432155b18da656c2c24c44d0c915456bdd806289570484255817302ae1b4465dc39502f532460708062895759943898709095614946488cbb19fa340c0b4889f195e1754685948303ce1f0c3c59227034e112c65c4cbb88a232b265cc6d10da653fc09495151452153cc244c918da6330465d804923fd12aeb3286d109563304228864889576184648985b2cca16d4255816919fa33dc22c8cac8957616c2da96650d621ad42a48cb927a232b464d8d0b195e036c07c84f7020a11dc2554cb988a2619a656c6d10c913246b328cb930c6333c6638169195a0414a4187670ede447c414986927a2324401b81af025d61a621684590aa616d46655863acca6194216986319fa05a465794830ede20a42a985b530cf113c6855865808e09ac11b82670e2a1c449e890ab061932e66608cb930c7099c023826b046e1c54388845123c64f441865861acca1c4c38485ad0baa6184c318cc1228632e2c31c0f930c647a49e88071198e3244016816901b606bcafa8cacb0c31c4c38485d50b5a5994368803d30c2618c9e8864919fa326c0b480db035e57d46575863acca10b422c855319fa20840b48257290632bac30c6d119821164324585f84b22c2ac2ec25515a1616e3698c63155a09645b458598846190aa06c6632819615e24a80f330ab130427c511da23a17d2c29cd0300aa6092c28c325062e33c2c27c22f309b0c5c13f584b83d65182c24cc3d0252284ac23c49f252961163a2808cb0871b445bf8129145961060f99480b07f198cc1ec5d926f560ee67e844919e560e607d8310b06f0394b9e5835844216942e84b5f8da62d7c5b55833945204a463251dfae06477aa89cc692a2631cac16c54f305960c66239513187d60b62a88c62b05301248c758258da6463ab81c6b10d6a07f40fd8548acef1adc38a970312555996c129829305a153c2a69665304a1b44b3b8129132d59de31689bcaccb1c4c38498312cee5992c18c1210e261c543849665044a17440f0854302e660be22793d0accb) (ReplayFast.packedGroup 6 0xb5e6d481fd1b7a0b5cb8487211b810b5e6d481f91b4e635406880cf0192322411f8235047a36ac6d783ab073255444d88a7303721e143c187070fda0b5c51a9195060d1e46c6b989931aa0344645817506fe0e0c3c892672e1262cc6e08dbf2f3a6302c6bd8d501a2033c3c8828cb1ab637cc6b98d4b1bf033c146802900360a4c06198d500e262cc30b844f1b7e630c6e058db819e47bac6bd8d70c1e636ac6ed1ef1b61636e1448dbf2f3a36c415297a71b55635e067934b051e36ac01498b31b7e0a94bce8db0b1ab033c68b98d726966352c6bd8d71a2e030c06782a931b30d4c6d8475386ee033c146829301a21e443a998d78c1e36fac6acdab0546468c6d847538ea6370406880cf0c2e1a123a9cd1701c21d4c6d3820123614d66bcf80791b5d46c63908dbca1b70ba41a74753840e05140be8205191661dc0848327019e345c3a984b9097a36e46db90db07b6078c06787031a2e322c84c837726b236d402a909d2de65b5430996d88ea7042403b81e3019e1d4a86dcdab00660a9c8d890daa93709bc3ff80052935634e07291b48adf15bc990572d8642370418a8db10c2e5cb2c68c319064e36c46e080ff098e470ac67d79f1b5d633607d91eab19712d4c64c3cd08c1631e3298dae931b0ccc4c658c5889e3bbc84b58c38d1636e2c60c68d1b6162fe2278db8b17b1a546dc58bb885a10e421583d31b6962e60f9805b06f648948a4814f22ba003c14152258016003491258b59b82034c06284b9097e36e46de842708461784990859f09f96216118831d053209fa3cac79500c95cb607b8d1701f636a407f8db901ae0314b968dad316a621414758b7a24a4692c5ac0d701ee345c07d8da92e5a36b4062828f01ae03dc68b80fb1b5200a40f38059018e10ac21697d70e7662aac42cc8b096e61dc6de572d83ce5cb2b77c0f9089e5bbcc5a85fd0bfe425cc428dbeaddf5bbc3cd58b5a7de47a46d557c3889e03e48518070addf435cbe150a3808e36ac14b8db125b636946d980f702e236a40f3829b1b7e08bc02e80491b6a0074a5a8dc1064a428c6dc925f0bfa0deca638282a14736940f38dbb01d2428c21785b5097236dc26487d70dce44ac6d390a909ca11dc9ed8d6b0a9142a6408880d0f865bba851c4b500f603a422890a900e236d4993801d296a3704c598dad00ba0c946d981691b7636942da842f03ce428ac59c4510c1e32d421558b181ee0352c57c397034e0672c56c1e906321ffac55c079063e4522c54c1671b650a063ca8280b14f09f43ca8068b14b450482858a18d2a36fabe3c313062a0c5c18d8daf1b5a5f1c6e05687897237023c8c021046a36acc50823d003601c42288dbf089653d4c5191c31b6a01042278daf045a629416782630f221e94b4381f9056a369ab43cdb91b7636a42da96871579629611a823d003636acc50807108a236fc22594f523da628e6d78dab1b620c1c16898a2b14308f46d78249018e03d407c80f71b620c1c16898a108a2112c6df94f531470a9452158a1847a36bc1688dbb1b7236a42da8029191610acc3b860f0b9e36fc1528a40b13f1a3c6dc589d8d2a36c2c4dc0e500c962660b88db2b12f0e046d953f5a7ea01c2aced59d00e162561e68db53127112cac0545380f2514ac47c68d1b7d498e0f3988e8e9f17fc931874eb12307a46d4526380020034931588f8a8636923cec79d1b4962361d794a0b1170a8c6d5588783d2621ac44c68f1b81621e0b38da8b10b007485a52db82d236ca8ced137233a4b6ac41c449296962061d8809503c13cfe2da85af1e7d3d362d98f4cab7f30b42a68c1ea53f56fc55e4e77876e29da738c2552fc209445b88b77253e2daa730ce611ce20b4473b5527aa4e30d2c3fcc1f076e2fb2c3ed879173661ee1e08bceb0f30eec5cec3b717192b9e5ce83bb076e2e3a56ecadd15be0f0457358778a7a150488658758c2e5e5a756cea90b5e3ab2b09d6cb30ea0edc69583bb2c2561d6b5a854d30e72e641e08bcc9d67038410a4dc79d660b541688dc69d67370c1698eb2b0e315345a5986b8a9a04a450458639846283c0948b50b0bf2bc457a854d15f56166b6a930ab0a705540bb56df8b0e5b7ac21c593094d60ee9938e86b01f603c747847f1b71603e24184791b6d60261cc82baaf63435cbb75719803a10aab81c76722a20ad29b6c0d926d95b8e0258142a91b523440756d380a6050a3a7c32505421d3ab63c1331a1d59de368839519f9599602798249b03354c7d08fcb053236026a9d66505420a6c6a956659f020a9c6b052eb8442173a7bfc2210ba139beb4996c69cd33cdc1508d429abf0a9c14d8d449a63140c97585609a570edc5c5c3bb171534a66958d291a620a747374d5d82360672694ce69053e34a26a7cd5d1abe3dfc6a78d5d1abe3dfc6a8565f87765b4aadbca4d2b562a32ad8c1ab24ed357e6ae82a5054e0a6c6af4d4f853e353aad0c0f72b0301240385569803600a420a55478252560486453918a1a55a2381d3910e054d7e09490c89cab4d7c72a53eb8cc248fa477c6c92bc51c0e47780cd0196020c040861d0e06219438586850cb51c0eaa3861d0dc243dc37f87030e1a1c3c9f595fcaa8f1b840648083003e020403f861d0dfe1c0c386870f072620fcad0892a9cd30a841548e68a7d701f400f801700fe050c0b681dc9cbf))) (q (ReplayFast.packedGroup 6 0xa3ac72c4411b75638605a829f054236c4c588d16b1bb184c30c86c4adb30094970864f2d89467e8cf836519160c9c18f8dc11b5e1944b6c519fa33e0c4c012828cb18f10b42d784b70ea620543f284e508ee17242ae97c383ee1672a46c7d71a2e16bc25b8753291a36c4be18dbf089236d4b9e81f70e6e1d0441b88150b3a223c2ae84770b915f0e264868b31c15236264948d1b6a4964c50548d9a2e016425b87532e7a1cec0fb868f3156631c6e0519580b216bc25b87530ffe203444797c308ee17242ae80be8643322cc3b8dbd048236ec2d78dc1047a36bc190807909721d4c01498dd08565d8c21684511b6a345c02c948d258e145488685471b4a07d48ca548d897213546db980f2f860f34a4658dd8992197ac6dc4b9097a36e46db808323c163660f9873b00b61d4cc558daf0e6e002c3ff83231b5a185c9ad58b783e6635cc5b883d8ea620f403158d783e6016c3a98001000600cc0a38dab0f864d5430b8dc131ab12e41939148b14701746d780790e6e1ffcc48cdb3310f07ccc438da4aea30a74ba854c789ca11dca6385c8af8f6284c4485b5040e1d4c26884510c12496468b8db52e7a1cf43c6989128a15f0e3a984d51b6e603c25a84e4af27134405a832d3162005c38191e31b7d5bbe03d84b70ea662649428da8a98f15742ce5165865a4592a58c297053e36ac8a18dbea57b0c8415b52639b6236fc3468dc09ddf4af400e8eef1b7e42d44b7c01d23c636c4be398991b52039c1ed8db700f60f4c6da8db90952603c25a8dbb0b6a10bc272896f101a498c3ff4eefa57a0f6c6db83d31b6a0f2c7778db9301e12d46dc84310ea662646d48dbb0b6a139440887f7296236ac855989c9ddf4af407c8eeea57b133cb7292bd1b5a185c3078dc11b7e1a2ca638db8a9eb02d4189831b2f25531e6df8703016a03e444f91e92eba470ca7a98a2a57b150c6d296e50bfa4af46dc94c70ea65bbc6df86091b820c94c5c56efb13236a49a096eeaf2762c46d856efadca17f42a18da503ce530aa63d2bd1b7262646d485431b4a079cb7285fd09723704a5a8dbf2682530e1bd94c72f254d0614d829f1b5642ac6d852bdb13236a426785431b4a079cb7285fd016a03e48c18dc1296a36fc381837b01aa0534198876d1b5e446c9ec5183b13236a46d281e72f865bba285d2db1b4902d68c18d17016a10b42858db9018636ecac0842f1b69460e05a850b1b7220f621e8dba82b35cf46da40b59b7605646d6850b1b7202d425b8dbd040636941bd81fd1b52080495e87530b6a530c8e440b58a1636e43a9883d016a460c6d481591b5a01740f1832323ce1e349a08da5040636f42d982192987030c06783c731b14d060ac8dad0a1636e43a991bd864662e205ac50b1b721d4c0ac8dad00ee02d46d381ff317236928cad1490e765cf28c1c50b1b721d4c0ac8dad03c607ec0fc8da51b4e4af403b832323791d4e07280e90ea520f62fe850b1b7205646d691951a2e62646d4934108a2112c6df8db51b7617fc2da8dc12306142c6dc81591b5a01740f194c331aa479c3ff883d101a139423b85c90aba16a42ce8dbcb1ab0564c6b8daca987142c6dc8db7301e0f34a4684e4a68362646d481591b5a1f5c6db807b02aa4a146d25195a32a05648cfc3231b5946562fe81591b5a03446dd91951b6a49646df82a126820004c6a51958a1636e40ac8dad00ba078c01a973d31aa1cdc13c82570ffe01dc0058da7028e07fc6d2518380f201ec6d786531b6d142e0ac8dad0186142c68b91831b7e465414d8dab233e47a28cad195233f142c2278d16a32b142c68b80c323d2460c6df889f29ea36d454c84351b75460e2858d17313236a4c6d8db101ce142c68b845902b236b48c18dbd232a639403b800b1b4e07fc6d2919f06f6530a8c1d183040636928c1c2011b4e05646d6837b2306530e3b581591b5a142c68b91431b56033ca61829731b963962858d1725b636942858d17313236a40ac92851b59467e0f19158a32b12fc25d8dc1232a36da285c0cf0a1663728cac3db2969142e2858da503f636a407082031b7a05646d681e3053a0f1c8ca82190b6236ea8cac50b1b4a07ec6d480e103fe369c03b82031b7a05646d6832300ba078c3c4878722a21ffc8cf91951b81638e89f98098cce4dfa285c1591b5a0dec0f1814d02b236b41bd81e301a2033c3b690d72236602414c829d1b5636c493590a505d236a46d780e100f208cc9ec850b0bfa63862e58dc0b01305646d6837b03c6033ca1994c3238e038c6d58daf1b620ba4935534182b236b415098091b7a1104034873b2681635e18e98c6b1ab05646d6805d03c644e403b8da703fe1e72c4bc48f09f160260ac8dad03c6080ca198da4a33f02cc05e81591b5a078c25f8dbd04061e728cac0b3017a05646d681e3097636dc3ce81ff1b4e194c6d7823330111e4607380e30ea736a4c4c8d1685af038cbde415985ae056468b989731ad05660ac82d703f636a407081ff1b4e635406180cf00c21cdc39f87a50e621d4c146979f045a08d46d78dab29aa0ad48cf8db08ea7625c16b415985ae033c0648c8b006600d46d58db5046a0a3c14686e9070a0564c5242d7b1aa36943c891950ea60b5ac6fc60f051d46566d298d503c6033c68b82d701c236ec0a690d70e7a01a40308441006628d66df93e91b55) (q (ReplayFast.packedGroup 6 0x36d46dd842d078a345c0fb919482b30f1468b87030f3617f43df8dad2e9a0cac1e28d172faa05623dfc79b0e0602d42ff830b1b811e6e38183c51a2e02d43cd87bf054236b48e18dc1099e46c23dfc79b1b821c0c1e28d17016a25bc6d687bf238a03546d79225229e44d439b8069078a639468b496f92de1c0c05a8429238525be38183c51a2e02d44b78dad06564784bea8db8996b4434147496f8f36370438183c5016a1efc8e280d51b5e48948a791350e6e0f1468b98bb078a01a468b47bf8e0602d406991e131851e6e38180b506170cb418543c592de36fc1e28dc12f2636c43cd80f931791e6e1e28dc12f2636c4268896f1b7e1c0cc4c8da9016a03541898333066236b46d7829f04661e6c2fe827f22ba1efca6a8dab0d2a62fc8f4479b878a3704bc98db112de36fc3cd98bc878b25bc6df83c50bfa1e6cc6147e180e232d4b8c479b81f263123cccdb11b56118e19490da869f0d3c16792bc878b0f142618db912de60221e2c96f1b7e0f142318db1053e0a946d68dab0a1708d4bd34463878a25bc6df870329ea62646d480b501ee47148e18daf1b5a01e411992db00ba4d046d281e9089e0dec6dc82830ea64574c6a43c592de36fc38180b5078a36b42318db101ee470a231c96f311d0f168d898991b5207a44b78dbf318225bc6df870329ea02d407b91c51b5e0f141bd850a878b453c3cd87e10f2e200407b83c5229e1e5c8a88233076e462c167834c878b02cc05a8799078a369c1cb91130aba15cc6db84bd312a118a777d28b033925be8c18db925b636947778dc108a21824a5a87d7005225bc6db97091b7a5bbc6d64eef9dde36c48c1989e9ddf49d46da80f7313236a48c18db908a201c400e8dbb0b6a10bc77798b30b9e428a8c1c61d1912370496d845901f201c400e98b32305428e54b90a31b595f56bea84d11b820c84c04c68b1b7d0c8619098deafab5b6405a93ccaf8f02d426797c706565b649e657c79b7610f42678c8b1b62150cc3b8da531d61cdc12b829106ee07cc0a6574d816a5b648e1528b872e4a2ab6cd4e701fe36e4b43cdb306ee0e04c5b8da4a96300cc06b8c9100ca36a415180fb1b6146ee14e879123754d2e1e986951b7e1a3cc418dc0a68b1d0414e83170f221f5cc638dbd0a861e766d281f30f39471e21b8db5098649628c1d1831b5932266dd8dbf269603e468b93451b62131c6d991c7296236b414e83171b521e4433a84d519125b64034873f0e620f1cb4354b1818a182c342534b9b7636fc6d993451b624d2ca588d17238e36a43c884c70cea135464496d900d21cfc39898e2ad0f60241a454b1a16a116400e94b4a697131c05a934b1b5a0a74a588d16a38f131c05a989901fa345c8e3829d1b5a4d2e199860b2799471e6dd80fd0f22131cb43974d1b5e1cdc3d291c71b5a0ccc9a5574db132345c26380692db310dc6da860924b1471e89a91c702ce0dec6d25687816a5cca9a5c0b50c165d749a58daf196e36aaab0c3d331054d1619691eea4c713e42c584fca44b345c0708da9315236943c88db1065636b4150832d1b8217fc05794c2a33f19c4188516583d64d12893c5b128a122760a281728ed703fc8b24159898636e2059c15902a6369491280b302b20ddc01286170c1e45e493140b382a6369408180270ed610ac8cf8db9089e345c44e80bb016645648929126913b467c6dc876b02b2054c6d2801f016a22746d880ff238648961bd8dac913b009c3b5842b233e36e42278d1702a636943c881f31139467e0a98da503e6009c3b58153244a345c3a9842b085a36948cf810322b2227496590d7097236dc39e8dc12db25cf40348dad1b6a0a84c418dbea44b009c3b58dbb085662642288da91b7e1a2c6e097932f8e36c244ec0270ed610ac21681531b4a467c08191592252435c000974c8ed7054c6d2919f020612cc26784c9098636f46db8db903ea01ec3a9912882b3054c6d2919f0206056425984cf0992130c6de8db71b7207d403d8753029d056600c8159244a36e43b595611a2d1dae3b58db10f22009c0ac842b0bfa467c6dd889d21ae1cf4bea8dad0c1e36fc22097d88ed748946dc802702b210ac00f80b50ed603fc8f09165238a62d2912c02702b210ac2fe919f0ea648946de8dbb1dde345cb43889d087a36c43b690d73162446c39e8dad00c6001414156879b76467c44e876d21ae446c21e873d31d663a46d652258ea6009c0ac842b0bfa14640a98da5233e040c64581f5096e053c03b92251b4e36b408d98dc82b310b444e90d70e7a5a1c68b81591b5a62c46d88791224e36e4c75c7912e7a5f646da98e7aec636fa893c44d088e36fc8938db4adb3322c25c96d91b8162c601280b50ed60cacc734159ad0e345c44e90d70e7a1db488d842d233e63a40ac8db101661daab43d899089e36a46dc8dbb2f8e36c43b597932d0d0566216919f31620a846df844d089205646dc58b1b1620192c74c29d2ea262c6002827c913b054c6d2810302951dae0a98da500b6467c081802731620cb419583291b8236b46d781f300f222748a487531b7263a42268dbf0bfe1daac74c42b0bfa1dae0a5876b27b162c60a98da5233e040c013801f016a322c06a91e13162035c07d8db91a2e36a40f38147029e435c03b80010e7a369c031811b023a10b421f90d51b7d639ec6d8dc10c2e) (ReplayFast.packedGroup 6 0x16413a8da503e600348a4915d0f86051c6d6837b070a003c0a5414781660f1468b8147006636ac11a815906430314146414784ea36940f983c51a2e01640ac80d72272003605982751b4a05640628079000200346d781471b5608dc1c183210e6e44d41c290991b590e161bd827c8707056406283c51a2e0a741468dac8643056406b83c500c2345a0a3c0b304ea36941e28d170546051c6d6837b11ad051e9ac80b384ea36940f9815901ae0f1468b80b306ee0c846d6838300f201ec0058daf1b6e08f43ab8db52ef236ac1c28db901fe051c6d84385816601e46d7823d00f636dcbbc8dab001600041bb82751b4a0e146d8874f0e6e095c0a5474f878a345c151815901ae031c3a78064828f051c89297bc8eaf0e0c005800106ee09d46d281f302b2035c1e28d170eae36c407f8db908664d5c0314757870601dc6d380791b5e002c1bb82751b4a07cc0ac83c51a2e02cc05a8757260236a41e38147230e1db40d387df1ddd1d5ec50823d02b20314c6f438386ee09d46d281f302b2035c06283c51a2e01643ff91490e6e1e1c3e18757070a0e0c6d88db50ea64a241518a348eaf09d46d281f302b2035c1e28d1700b202cc05a8db9260203fc6d48db1226e0f1c9308da7315e3aca1c1c2751b4a07cc1e28d1702b2035c06380c10166322c1c28db11b660dfc1c184631b5600cc15191b50e9f10fcc734463846a62921c2c3c52d0e345a190c37704ea36940f9815901ae031c1e28d1700b250cc8d482a1053a36ac6df8db101fe36e413dc27b0ffe45240a7873722ba003cb9e82831b6a17f492c427b82b203fc6dc82751b4a035c1e28d1700f2002c6d781472982435c6da873d2e7909de174834c84eb055c2318159078a345c13a8dad2db21b9c1c2427582b2118c07d8da90a8636f40f580ff1b7212dc6dd85b5078a345c21e94d10642035c02c827704f6108c54b8ba312e609d213dcabf177a121c13ac2750ffd09de0ac846301f636a407f8db91b7616d42a194d11b7a0c8406b83c51a2e01642fe948d1b6e459413b827b14d50e160ac80c5191614fc3bc43219b7605641e28d1708c60c846d696d90dce1cdc07f8db901ae03040598c8b087a52c4b9e8dab1b6a45c411a838531490c86410873702b2118c07d8da901fe36e406b83c51a2e0c841508dbf1b7610f42da8c912e7a154c0168db50a3e47fa190c15908c603fc6dc80d7078a0c8468b44639b7636c42318dad062e0f1468b829d02b2035c3ab843d088236e46df874f238e1e342fe973a8eaf150c6de8dbb078a345c6d884631b5a0a740ac80d723761e2c408874f1b7212dc2d784e526961a54993868f1b6a36fc6db8dc10ea618249a2474f8a8636f46dd8db102b2035c07e8da903d6449a231c159018a322c0ab853f0a8e1de2190d2191b750566c4883211b5e02043a78db902b202d423180d506626222231c1590e9e36e4268988886431d3c6dc846302b20c846d68317078a345c14e879100b201e4a2991490bfa1cec3a98db507a61d5c9f698888eaf0f1468b8159064236b421691ba8ea700d4219989a8e9f118c0ac83211b5a0c5c1e28d17053a1e4402c80b509861d3c644870301aa0cc46d7807931224524a29873b0bfa4a2484e8db48e9f62443a78db700f61d4c0ac83211b5a0c5c3c8874f1b6e01ec1e28d1700b2118c14e85fd213a36d401a91388ea7118c0ac83211b5a0c5c1e28d17053a1e4402c949a8e9f37042318159064236b418b83c51a2e0a743c887530fae10b42268dbf0f3a1d3c2a1896e8ea717f46e0846302b21e441908dad062e62e43a9446382b20c846d68317078a345c14e87910f3a02ec1e28d1702b20c846d687910a8636ec6de84b7097e36e46e08c89088246ec3c58db302ce449c6d444538982114a197c569033d0c860ac832106663704c4f832102b20cbc1998dc10d1a11346df434f80660a8c03287370f4a32da197c321066637040ac988f06420cbc199860f24be1f5c1ef865e86430c846dc80b50986035401187031b7e183c226925e8643056419b8321313a36fa190c60f0642183c05a84d1279905661e28d171b6205646df87bf1b720d3c6d6832b0c1e5f521a7c7bf1b7236c405a834f08c612e425a8dc11b6e0cb404180d48ea736942a191b088c736c43cd84631b5e0c743df8db90ea60f1468b8059312201e48a4915d27b21d5c3d6823307820aea1a7c4631b5e08cc18e83c51a2e1efc6dc87531b62016406984b3099e13446de8dc103ee01e43ab87ad069d118e1e28d1708c60a643cc44638f7e36e43a98db10f3602d447591c508c612cc26784c909a236ac6de8db71b8208bc03d832503ee09ba475cdb30f7e36e43a98db10f3605646df83c51a2e016405a8daf00f20c748a7915d2236428c47580d50966133c3ab896f83ee36f2475c08312de23aa851cdaf00f21d4c1e28d1700b20cb46e0988731a925be30286090cbd118e2318db08f7f36c405a81591b7e130c3df8dad238a36bc119844d09fa498c6448dc129e61e6c1a69771059e25bc3cb9151257925be1a683c51a2e62149ec8dab06ee0be46d9955507291efe195860f2799114e22998968f3705646df85fd0c8a10b48bf8dad02b236fc8eb8dc1064a11342248db91b6a1e6c05a91c5078a345c01a8db90ea645fc6d684b93146018a3cdc4cf099236f46db807b0892))))) (q (q (q (ReplayFast.packedGroup 6 0x5174130835d0cca048c86453318562471499885c51ea54d163318a0aa683585423880d50b525b7a993c08920fe0b9a6b4c3411ad14c0636586cd187d4bb636886e31ad61b12974c5d9280e5e0430052db8cba457e32b8eb186621a1241ec6771079371e03c915e9b8b3ac46e38dc484cb0994a695225a71a499a8e6c2cb048d0dce1ad8372a38f0e647da51bb868e47328d8c3471ff546a62ec8da6a32b1b349744afd8a1a4c1c2998af980a60f4c2094aefa32a471c9128afd15f22bbc8d88393235146c61a686e323621b448d48157163219dc7fe96bd2e3e4434b6751b18c822c028d4c3bb15c52be68d486fd15de4b6c8dd8a390c822912577caef0c8246c457c52db8c3a4784567864115b21b6c33b88a50776501c56485952e4146a69b491a925b646ec51c91fd14894b6e30e91e107260eec56451a995de28dc8fe91a915f12bf691291c7232a187457e864116162c34435c5d90cc619dc34c886b10c21802912d2250a9a4b6c3318b0aa5b748942a68ad1244a153495eca3d26c22c2a945c6d922ef1b248bb527589be5a5292bc211239d48de95f884d0b6a507a912cb0f0c3a2b6c5238b1b23c3096433186cd10f221cc867885721de14949e2891095db0f0457651c7a32a2bc48e385ad23c2617a90cc6631635483e12c9186a3c32bc42a69195238e0d1c52351c7a38e190457783471471471e8e3962715f1471e8d88347237718748dd8a42a387145497d51bb8cc61b3433b920110d2228c34b85af280d46c630e8af7146e198c2ec91a90db619dc45294070b2a16bcb90869715be21ac4309646a3530e4c56f964115992bc6c028af0a32b152c57898050a9616b42a8842d162e2bc4271861d2352465458683bb15c20edc574860f2e1946a630e839315c22b4451e8b0b04b2198cac8869f0e661f2a8cacaf10db619dc34e886720ee1c8c1dd85952e422b828c8c03b07ee5ea404651878d9e21e438388570f9e61842fb518386b61c6cb2c517fa47a2f1a8b2cc2322bb0e4c9b4513790ca0e527d4ce671e8237dc75d8fa91f5e11f494751319f020dec75a512783ce085a890c35b2d05436e3059796a14706740d182010aed405e25e98c89d83361c23e8d8495272a4c80b8aa49d6302146e38eb105b23b0280bd35115260fb454c4fdd80a648da549ca9326a13ece07780a89dfb374477e82d51de11e9e07383c707321e9a7c8c2a323210fee15385f100ce505c1fd4f87898211d27a5c4bb0b6216727a1c4371e735d648ad8c909e6f489c89092129ddf041c3ae4e6989764bb2705c7d70a7e5efa6e0c051009a077a6dfc05929391da611987690569141e06080c90455097e08a95528427168c26185ce841b152c36784e307e2198c31793bf2a7a43349b192cf257e2114910824f04be14142838213041a0cf48984dbdb02220fa6ddd2f9220d36e6088819e9b6f012cabf4db5822236ce0fc819e9b6303bc6d7c04b0149210e42185609b5b034c19683292641313632e830f099a4f9254dcc4d153536ae2d096de9b5319bca134d4780520b3419894ae8f3317a43cc4d439a8636a46a382991e8536a615182971a89350e79c8d43053a3cda6b4c6310cce19dca6494e89abf19c416283ad061d356e332977c9a9b35346af8e691ab616cc9fd4d5b9f0e0a846ad4d5f9abe0a9c14d8d690b6635926a6cd4d1e823ecc2d98fae9a9b36a46a682991e9616cc7ee4d4d9a9a16cc6d14da9a7ee3f626d3c3f32945369620694989a2f1c342584cb78762076a645c70f0e3660d2644c051008e05da5dec66326c128d604183332b1d25ce04184cb26710e0e1c18e151bee0b44705496f89da42e2475c8eb20c21a3480548eb8d161a3c80b48d7ad9e196244ec67309f120f6331861f0bb21a5c9d785f4880f101ca2f47df8f9257923dfc7cf0cce1c1a3d6c109241d1e76338981d061219d49d8479b8ce20b1432e479988da49323c8c4af01e6028a3abc6cd2c2d1d3e33996be878b12dc0fb87fe870b0444bb5438387063f8416a8f9887070b641698f9084f71c34b80427581d2495a0acc685099a19720a3c0f105da4cd205ec495015102d623380b38cde4a1a007c49726a500360078377016a36b413a8da5001a056405991711b565cb4c6740b3816636c2007c00d028e056407f8db9016a36b400782751b4a0f1468b800d017a02e406b832731ae3704030873731b250aa05ac3230019003e00683c51a2e003c6d68317063a0a646d88daf04ee36aa007c00d017a056406083c51a2e02d418c98d11b6236e4b43800e828f0c646d840b38632003613a815901ae0f1468b800d01660e0c98081470f3a36b2059c27b1b620f1468b829d016636b21c1c3c504ea22746d240b384f636c400683c51a2e02ccc45427b801a02ec13a8da502b2035c06380c501820f1468b80b501fe636c6dc8dc1028e36b4a1998e11b7e18242e54147878a345c25b84b91b7a370430b97c6816708d40ac80c5078a345c14780b31b620aa49f48dbe8167056406280b531b6185c6e0400d84ea36940ac80d7018e0f1468b805903e600346d880ff1b7202cc6d6837b28660a848d48dbf04f636aa059c00d1b6202cc007c3c51a2e45c46d5803302b209d46d280ff1b7207cc06b80592f3e36bcc55873b1079003605983c51a2e0034151829d070636ac11a8dac801b056406b83c51a2e) (q (ReplayFast.packedGroup 6 0xf545cc96d9084630b49748c2e97330f045cc4bef875a2fbcb858bef0e3614545fd85790b52165441f83ad0762276438a83b70d921454b9489d3042221349d283bb108a153458e95e1166e04dc09f925d07b64d440159593a21a22825f7c3ad13b25df41db8bef0c7629ea5f7c71b075a2fec4ec95992efa0edc36a883f2b260f6caf48bd708462fbaaf4c5150e361c5498c812121920d5c36292a98bd25cea5fdc3ad07622764bc08595297a57a4364884d108a4aa41db95e12b325df498c8bd708462fbc2a6862517f52fbe3128beeabc35c2c4e995e10a9a4c6459b52a993b257a41d683b12f0252f4bc692a92e1653f42a69319168d5e3650494fd0a9a4c6450252a9875a27641d89781297a57a40be85950ae65ebc364884d114650a436a871926324aa433a854d17925e3495d57af979a0d6c9af9319183957a61d683b12f0252f40be8b8513b20b3c98c95e8a52f2ff485b89ff1682084494b55e9aa3621cc44990ef0f065ebc5fe90b713fe2d04af48bf0af5f0edcbc9d86322d62d42bc0c3b1075a49e4badc5150a91530e06d808ea8df0384a3a53d583e6530a5f0c6cf025254844ff4b8587620eb45c286e30a2a5a642cf9792970b1c3c38d83ad07622f84a3789d927aa2e1459889d3166e2cec64782110fce0f241a38a4a970b0eb41d889d917c24f545c283b1075a1c3c38d946f1792551e1dd915d170d2e1638793d52eb6457409486cf0e0e224c9af87cf103a0d64aa38b8507e6559abadc9ef22ba0eec4f153d58e1e1c6ca3793d525925d361db89d4a5930edc5a28b4b168e1b3443c885725922d0c8fe8865169a2d3c30e91a8a593323c42286cd07da136c2a592c90b7a06bc9dc53d5a8de4f52b59c3b707822792a37c51524ba4c1c4328dbd15fa13242119258a7ab0d6c8ae93d5271e43241db89b304b25bba9eac35b26be0edcb594be18e1e2f8443252978d9e4e927abcf571ea21a347b94f578d2a1a2c7ab4be1875a0ec45f04fe98d820e2a5f0cbe127aa1c6c94b85150e2a3fa42d497991aba43527f4c5152f5d303e53f89bf02524dc25f1c6cd0d9e294a5f0d3d50e1e47f4bf2886493b31c3cbc0915d2f8e167c1d683b11fd21994a3789d92e9a2f841db8c0f0a9a304a5f0cbe10a9a2f8a4ecd74d2eb6276460783b717c15d6e60983b717c52766bad958d13b15f663318aa4a8df1c541d683b12f025f1c2d497d90a2a51bcbcc924924f252f46ae93f302e551be38a83ad07625e04be385a92fb21bac28a87192f3211b493c8d5d033a51bc01282f50cb65b3c1c857e588da1c6c38c9259089a129abeac71905d6172c32d49d993e6280c4ec8a1d06b65f52becc5150bc25e646ae93c6afab1b541db939d17c204a44f9548d868e138ca4657c7af020ec41d6871b2f8d277e5bb89df04222d32be8c71531ba0e42be3c51525aa49e49e157bda5ce618ab4ec5152a0a5a7411557b9a1e24d2abd7d71b0aed2e165c983b717095ea694b92730b3e1734276971aaf030eb4bc05793a4f21522bc0c66330f95d865d483bb18295b6628a93072e7636f4aa987d69fd35b6438d83ad076211b428a9813260d0e3e76798171e3a3fa41c78fcaadb31c6cbb0925d0816100cb9d86650a2a1c6cb9483ad0e2a5e045e383bb2db22e12bc0c6650cc65dc61db8c14aeb75d6c5a2576187620eb438d95c72ec15dae32a86c4aec314546de90a32f5a14e2badc3b716695d365f383b718315cf6191831f1f695cee28a97292e5b31b4983571b8a2a4b5493c8894ae33562c4f7570b96765c061db8b4aaddf282c0948c1eaac75a642cf9562adb317a4b7d56cd967a2fb45fc89fb2b1a3002851d0a30af94cae08d81a298db04dc09f802a962331ac6368b6f26562c42a1fc1e5287d0d0e3338342ad7f162443853178cd24c5a974c61f25d15a560f297609e8700d47a151a583ce46929c8c6d327214a5e23492968bb70eb42ed56878cc65f92759c1e71d655a0e03c97feacdf038cbec558f8b1a563a0c2c1ef03094d0e14e9342acb311e4c65435d81fe0d72acec0f72b39591e0719800ac830364bdc4ee9805e3ba22fcc4c10bf155fe0d4975a8047008cabf562d8e4a54926d8c1cb1b6136d60dd8db4ac4f01d4bd756178a1a5fb20d2c1ff034958560799846ac1f50a4b6642c786ce0b1aaecc6cd0f91501636b9404a4c3039c930558f8e1e5c2a172c66b05c955fe00b960eaad7162cb37555386c65762a9ed45b2901247632b865d09a22472a7ac267048d53ce9048656a9d3099c13582372fe553560779294a9a3111c90f53e1a7c2518ca33549781de525aa64c05121fd50fe06d943ea9830cac99d54b18b16175438584a6a9470b4cbe8549d8982625aa4dc07f03fe41ea197c2010222071419754998d9221e4426885711021bc435186a70bea43241f281210a6d52361089486a8a719dc9bf54338ce60e84ab595fea8571ed417354278a1e4b62a0fc13f081614daa0bd35b07454fee2c48afc914b19dc4529406a7ef100c29953e9830658b2992d3250de142be2a790aea79b19cc96e53c58bb2591a9d8c66710e521c69ca850d10e2231a9ccc64121794d66add920aa6af32c427c85cca6a31b0c1b08363033a5c6a9a5c12903650fa62ea889f02e50dce2fb939906e50d7626384fc82470a5c117805d05b200e403a879707d21d143c9872b23ee) (ReplayFast.packedGroup 6 0x1c6c0488f7f1962188485f8d21a04624be38787191a95061606e831903de0cdc387871b01223dfc2e88cb10b5a188438c816d02ce05c485f84c3030a24bc51a8d211a9744f41ed85c92a4a0afc32c868324bd3486b7a8ed91b2651d47e9492f9dbe367c8e98fda830b037418c81ef066e5d7418382352e124b1c4978a351d363fbc0d68184946b01dc2af84bb017e44ac02c8d36925f3b6482b912a8f4f0c6471b8e1d02da059c0b8800d1b96348490180e321ae44ac39e84bb097e455c7148e3b146a37fa048c0910f4e38743b485c50f4e0ec43878e91125d1f0607383490f820862497c17902f61eae0a996e28f4f02442e280770ed218841d887ab00b224bc3d38def1cb25d4c17a830305fe5b8cb0a8f6b1e9e3cf47a981031eca08c401992ab05ad1e9e2d685c501221eac49782cf03ca03843d38d4b1b96480c3b387c322a21e2c10c83c71c220bac17c8e071bea08c415a4d4b8b8a1eac02f80910b5a16942d1892f0f4e05cc02c87690c420ec4167807d2ea60bd418182ff2dc65854079810301aa0c4c6a580771fbe3e5c80390011d8e08c4bd892029a9703840f283c7043245143c58eb9197b1f0c90147a782c6003417a830305fe39d47328e7b05461e9a497c05f0242150c0b947ab812217142d6892f1a961eac86b92031979352e2d685c5012224bc083878b0f121f0c3b992031a9606a487281691a420bd49218d6ea1cb0ec43878d371d22372a3d5c5ad0b8a024449787ab197b352c0f281a9042e039c65e81691b960bfc7634d4b9a9605a475547ab8f56048404885c50b5a0ec4387814503da05cc8728e9102fa0b3c6f78e55042e039c70882eb056a381a872c1ed024205f42d690e51bde395410b80e71c220bac17c8e07046237d2872c121028a05cc1d8870f1d2349f4ab593d0925f188449792030f86435c3c58e9121ca05bc69082f5060635bc1188d58a1cb003417a83031cea08c47324e91a1ca24bc0f6810900b601dc8a1816f1cb23a440738216a2870ec46909753060658546c98d592ede3622748c07702fa0ec472a9753060658547488e652ede3a22872ccbd02de003417f8e7a997b348417f8d76812317143b485ad0c420ec438d870f059e48bc04881ab03ca50fc93b878b006e00bc3e19203125f24bc0b1816f1a6d24be72381691a5d02462e285a30b4a1654048979122ba32f42a180850b8a05f472a84d51d5605cc901910501f2450c3b38399125e3cf43a28f4f01aa47dc9984cbd82c605bc7558d4b24061d9c86b87450e7a32f2048c39502ae3aac901876721ae1dcc3a2911f0e7a02440b78d4b197b21dcb208477085a0fa47b2847f0b923daa1f4d0e52da5024675581ed021232f4042817d1caa39641f4818728ce00dc7b285030122121423f908aa45f48bc1d882cf02a63d7c0d581e524ee00b401b81431d011da61d883ad0e361c5438782cf0a1a4e54b5f9449026e52f42e296150ed2055cbf881610a8a24acb5b8c6d2992443478d8f5f1c3a06ac8d64769a8921c3cb5f85c5272a52f4b0b85ad0ed205bc78d94490b5a585c9ca870f2d7e17143b4816f2c2a3874387939502de5afc2e285ad245f3b3490187c30f1650fc7af4769ac2a1c543b492e89e93036491747698a1a150484e83d32f7e05e409b8f4918da44349a687689e930084040836b06fe1da67a48dcb1c0e1da46ff4f4983de3d2469b8eab005e56c27a4d2030f861e2ca1f8f4f0ed23d22974c1792c2a52f409b850d1d4a3bb46ef81e701b6150484e83d325d24e94010836b06fe4a4cb9753a5826e1c5463694c92f814ba6286871525523cc438194b8a55318149c8529788fa12d433f5167885a01920d9c1b30efe1dec87790f32a012e663029258918f143484f88c6970b4ff49c149d9aa3621cc87794fd252d18861d683b1170a1884954870f0e362e64b4c927902fa167c93989d90a2a1c647bf97a90a924f0c2e68cb10ba242fc0ce86e7222a081c00c82bf2df20294183824922ce308c50792e916a1459e9d28a0d22ce282a9d2d6b52efa4ba49a8c62d16994ba6aee934aa5530eb431083b12d3249e42cf8b8513b214542a493c30dce5ac41db948b2ef92e66ab193948c430eb45c289d917321b9c37596cb2efa2b9c310987ca3070eec610c3b716392fee1e08b1e97331c6c28a8bfb107e2e141d689d9059e2e6461092e925520eec597918317214bc64ff83b513d94aa698c85150e3614cc02983d52e521c5495496faa5d342dc5a886cf10e643bcaaf931898431c6c28a8579170a0ec44ec82cf2a3621cc8778c21252f5e4c85b4c21875a2e14b6e83ad076227645c28595059e308494b951b109a228c2a583b717be108c60186772c1d4a5ea8d887321de31945bd8bfd2e6e28a2610d297076e546c4398befa1de5e4a5ccc71b0a2a2fec2bc859513b21b2436a8b99109a4ba438d851517f615e42ca89d90d922e145f792f1109a228ca148b990a9a3024211867718414bc65f7871b0a2a2fec2bc883f075a2764b94871525e22cc4ade8b81263214cc1ea80530a865b54b9d910d07214bc6978812126314bc65f7871b0a2a2fec41f8715263214cc1ea805325e20d6c4ec90c8a5e31454b94973b078217a4b7d8b1ea5d34bc49d04b9997de2d2c1d68bcd06b60ec4504871b17f6276438a8b9926be30725cccbcd0a2a15e42ca883f0a66))) (q (ReplayFast.packedGroup 6 0x1e2a0bfc70f075a05fc38d85d5040e165431083b10e3206cc4f78b3117962f2434481290a061f143e690f30f0620742b081b90a561174042847f21822f1a0d9c3b10c421c6c38785d5040e0eb42ca81b32d651f0612c8a0a83675ad41e08b1f172e04a40d9468997025d14598417f8e361c3c2ea82070c4216541d882cf22ba05fc85b8a0f16a230acc3181b3830606ca0bfc71b0e1e17542d285a304520bc41d6915d0c420ec40d085950e3205fc06a868901aa055c15f818508d61da432c86750d061e9e56394ea8ed31afc36085e10bd2047c215802b013e10244b746898c421c6417cc5c9057e061632e865b0d820ccc450417f8e06243c45f893d2a6a256201cc62107620eb438d870f0e320b3c64580390b9a17542d1822902fe45740c2868905f242dc59887692e322f223b4c0cb02ae585c9ca944902da0f4cc2c42f98e320eb41d88621191600e4387871b0b9a17542d1822902fe45740c286890b2a068417c871f20f219d415f981d07791c7e8b28b511856618c5c2468983424a6406a89730e0622fc49e895f12da43040c193a112aa3c9c23d8f24830b0edc0c243bd958e190c7f843038606007420e80708607055c17a806d2dca0a2c1c342f982ae08a4b0b9395289205b41e982f501aa5af404087032ec63fc20c2c17f02ae1c3c8ae86eb0e3600e42ea82290b9a168c64583ad030a04840b682f12c2e51241e982f501aa0e2c48595f3129d0bd6065985885e305b40ab83b10e2a5c5cb5e96c52eba050cb7194d3002e5304183418582fe055c387915d0c420eb438d80390baa17342ca83b1191606841679395030a0be433a82f11db63c9c9019111077a1d9c717915105ea0c0c7f6871f1f550be617c907916820c160948bf085f341e44ff42f187620eb416782f105d60bfc17c9627060a12e434481070ed23b0c6e580df035a22dc8994769a40644443b38e071bea45441de871f8462462a344cea51bbe0efc1de810501be44a2182cee31c76444479942f1875a0bc47898ec7202a441438f868b0cee1a1c0d691751806384417a981c85e31a3c34986951e663b8c9d096dd220a04a45a0418582ae39447238e9300ee07b490187c321ae055c723805b030a34bc0b88e80830b1cf4072983731aa3a2474f95611d3a1c0c21f97312cde39ea0bfc71b0e1e00e42ea82290b9a168c2ca83ad0c420ec464581a1059e0614bc894ef02da059c0b8939502fe0edc1788e511a5e391c749807703de016407292030f86435cc6a873d1d3e60dc30492591d110bc61dd8b1d13c604a45c3417f82fe0f044f28b1f172e2e540948b84830301548ff417f83422f244f7893d16622f2c09480d51ca234bc7238e931a620c4c0c0817f25950616387871b0baa081c2e6859505e20c144f78b81166242dc1ac86d903090c161dd8b1d17221b5483c86f30d1255ca178c3b707822e7c4f28b1f0daa0d6c0c2d39d024204a49ca96b481235acc8ec4039875a18841d88c8b0342024478d818505d60eb431083b1191606840488f0b05f20b3c01c837702ae0bc47528ef904623bb40f3814d063e1d9c8a882b680730eb431083b119160684048818505fe377c17c8ef9007203fc2d6871b0e1e0b3c17885d11dda168c0f4927701b639540b1816f2e5e0cac9d342f181220eb431083b1191606840c282eb1e160c7c17f96271bbe03fc924816d02ce05c47978e511d4a42fc7538d3f3082016c49780d90f860bc47924185875a18841d88c8b034202440c281571d4a1c3c8ae83771e261da42d6871b0e2a0b3c78d83190f4e1f0469f80e3228a3be41828ddf03e605343b3874510ee19944ec47c182e205bc7768e5101ce04148e447a7875a18841d88c8b034202443d38d3f02e25b9a3d3c3ad0c420ec464581a101223c4c07183ad0c420ec464581a1012206140ab8ea500b61bac1bb81f32dce053411492490f863cbcbc490bf09860e44497975d1e4a3c2c25d98aa830b0eb431083b1191606840488f130b5a0c6478d81852dce08a4924816d02ce05c479790bf1d4e39447528d3f125e520402d80e31e4a1f0c03d82f1897645220c2c3190e1e0b3c0c2913705e234fc0b48171216a05bc7528eed005a010c0f98ddf1caa49da178c2cf01c6451414e8ef91e060bc484c8333303a536a0c2c319030a3bb40b6816702e239447528d3f29560b5e8929840830b07a43e040918e361c3c04885d1030a0b5c0b38ff70e1e1c6c04885d105ae059c0b2815f02fa47bc17c82ff059e0cac9ae91ac85af0614387871b01223dfc65885ad0c420b3c85f84c3125e0b5c17582ff05f20d4c1898d210f4e113c44f85d326ad1e9e0be8ea70f4e35bc118970324063b7c6e58d3701b228d216bd011200e0b5c76347a79fde3b0c16bc1f11a95061638d870f012217442d6862107620b3c0c2975305ea0c0c0f787a71a4235bc16b8fef1a963b0a6b7cfb11d72352e2af84bb28b6480a16bc231056a1ea439d87c305ae480c69b81711d9934867f58fa71db208c4b8192028f4f059c0b29023063207bc6bf805901c640bc03b855f097602fa0c2c70f0e3602447bf85d1196205f431083b1075a1e9c06e81852e4234846a58ecd02be40bc9ae855f2d6627da6a5c319225612ec8174d21830a352c811870f0122188438a85471a421b042e495251c153486387871b1efe32c46904d4b8e1e) (q (ReplayFast.packedGroup 6 0xeb45f08c070d92548459e4be1875a0ec460380390dda34845f096cc9a430eb41d8871b10e2301c1d683b113ea00e45f5821114ee18eca3f9412980f1c6c1d683b110e200e40909307180e2fac4fa821114ee34841a388ee9a430eb41d88039180e048438d93070cc62fb2603c54d13f204a459d4871824227bc5988129260e2f2218ec31d25ad0c161ca817482ff133423a403982fe0eec01c418596820c144ff403982fe06141d68039076e2e4460388711101301e1d686d52716297a438c3ad163a1b3c426866330f100e61d681852f221b8c38d87150e1e00e42869395289221c422496b70b464964ab090d502260dac9a6981c807305fc1dd9791030a05fc01c83ad076e2c745c38a5f0c3a4784c3c48a9868e29a23d3d17d22dd06160c283b702fd0c0e5ba910713c10616387915d03090bc649789fa830b0eb40c2894f05e2198c4a442f18e065df20c2c3ad05e22a045a086cf030a0484600825906ea1f3ca38418582ae322c181871b0e1e06142ea85a30f4d0bc60ab8c8b06061c6c38781850baa168c17887a782e603e406a871b0e1e175407c862107621c6415f87a72df21974ba985c9060e55ac8f447a78e2a1b042f093f285e31c6c38781850baa0bc4b0b944918b6178484e42f18e2a0ec438d870f030a175464583030b46188438c876905e20094b6283650f4d0bc638d8303030a0ec438785d51916168c3b486210e32050c00d82f10d821e9e2f08c07085613b483d85c9057e196a178c5a30b2a188438c88a905e219d43d342f18cae0bc4b3685c8980f5b3c45048a98b4616543108719115259b483d85c9250e19d4a75896d8c5a5332454c68305e11da6013801d0285061611481848c67198c3328be485e30afc9904185875a0c0c64583b10b460354178816d02ae18840d087190c660f7c15f87690b920612319c3030a7a322c1d892490dd6188438a87190d8a18cc48e85c907b61f5cb6a8409013e42e2319c3031916168c06a82bf0d066072181c62119160bc438d870f0e32173465884eb11510bc61d88c8b02ae25b431992ff06ca5e2460185a305e2035418181769807055c0ba979513b301140a1496d8e361c3c11485d501f25e52319c1570dd6585ca248fe918b505fe1d6817f1806301c31f870f0e2a1c6c31089d9272a0484a2496170c66306c4b68d208c7f0d5c1ac835b1a5d18ce6038c0302fe0eb431f863306ae0d64697d3c9170118ce38787150e360eb4310817f13b20b3c31f90b7272a048460190c9179e18cc334917f178918fe38183ad0c4205fc38787150e36276460394492c2e18fc690d6cb18b74f241e996d48c7f05fc9ca812118060d6c864863f247a316c31a86691509316e3328c148c7f316c31a863f1815316eae88a8c980f300c38787150e360eb4310817f13b24e5460381210e0624f4881896c980f17a42f0817f0d7251241ec8c030e1e1c5438d83ad076218844ec83e5272a0484b0b850d059e00ac0878549213a5b942ea923d040e301c62d8d21291642da690c35b0cca4322603c6cf180e0d6c8b590c90f9a34843c19107268934866158c1b8daa5152603cbcf307e2f42601c621075a1c3c38a871b02fe2764500cb5126a25df43318b4c93b351249ca850d0dc65e44a7797f108920f4c2a496e50c0a4aa49fd96a922ba05b41b585d5269a4254926498d8c3a256660f8a87125f198c90744eb82ce17420bfc4eb075a5ad4275817f0e1e1c6c2e68cb10c422564645871902ae22a685f892f123913ae310817f0e361c3c2e885cd19621c5438c8c8b09d61b8cbc894ef02ce5e2485f844d24ce24bca5a865689d70eb41d88621007205fc454871b0e1e174410382cf09d628044c690b716a2618c883877f21de5cda4c6c54f178a2d0c45bc18302525ee2275c62102fe1c6c38785d12a4a22dc0ab816702ca108c27548bf8d064a1a275c70f0e3617342e884eb1962188445b85c9075a24ac8f582bf0e325f5432d898d089a39bcb688a60916f1c3c38d85cd09d642fc21185c90e324b6a454c70f140e2f2c5a4835b05f230ac2a78c072a4a22fa17ccbcb22ba22da0bfc03913b21c3c8ae817f0c420ec417c88a91856281c60d8b490a9e0d6c60384ed117f3044332935e91530be42ca83b1117e1ab42818a05030622a42b2845d12b21c3c4ec915d18460be42d2817f0b2a1c64601839b0fba22aca1486750cb6195c94382bf07be41ec92f4c0388ba168c158865b030a4902454cb470e1e27648ae8c2305f205fc310859507621c6441a88330fba22a49569429056219d4c0e865b213a5d4c2e4896f0fad22fe17c870f13b24574a8d859507621c6445f8c23168e281436a835b0306158c41788351066218c3ee88a90bae4ab4a1482b12dd522fe17c870f13b24574a8d88bf02fd2806507854f140122fe2ca8039076222fc601854f141e4fa465ec6631869300e1d88a0127d22e563318c0a917f18842d2859509da172445f8a358cca198c60a48bf87621c6442693e91146283c45f942920f60afc9b542f98e1e27648ae83ad007216940bf86210e320b3c85b893d1792153c5e284ed05f241ea4ecc621075a16541d8871913b227bc5c08b3117962f2434486dd0d9e0d6428187c520ee43cc39785610e4611742eb86750cad2766b5983c1163e2e5c5ca81290306140cb30916a916f0f045cb41b3997a) (ReplayFast.packedGroup 6 0x1c6c38788c9076e1b9c37f861d0d962d2c2a5866309c62d1c426870710e64afc92e92a90ff61f7442a83e506ae17ec22287bd0735232638781830e3623245a588cd168e0fc42cb962a919b1b2c92e886525520f94307861d2656198c27190cf1e06293414b92be9193060c38786e70e361c5446488cd0a1a4c1c432910f25525f3c307932b1df23c0c14c816f1a7d233636588cd16d2140c1f892a0923f198c43948cda91a232638783b522ba2922456c6210e1e22b45a48a8910ca18744978c26915b1c3c10680390c420eb438d88ad23fa4574432861d11922fcc1da8bb4919308444648bf5156e2edc1a3952f1342577c63048c98d9e084433188c914f259445ec48c9aa2e22a61da88a8915b1c3c59c915d1c15083623d803907621c3c456820d22ba28a242cc347055d083638783ad076211ec4568943041a47f44ff8a2d0cc621649c7420d8e1e0ec423d891f115a250c4aa88cd1196232450b8949144608345164967adf247ba4aac70f22ba22b24a4c71b0e2a1bd24a1d15d13c124fe1a384e3290d22b638783ad076200e423d891f115a27e41da89e8915b1c3c1d683b108f6247c4568e2913a522b638783ad076211ec48f88ad25e124f63318a2c915b1c3c38d83ad076211ec48f91fd10ca187449e89b106b622b249ec3b1075a0bc41da88af925e27aa456c9b5115e22b44de8663041a4324aef89b6923f275450788650c3a18fe4d99345241e282a2e9c50d0ba517be36c94548ba714cc31f97ee88f711ec2e98be1220618e42f748ef8806102c09b8df48bdf174c1db85ef08f6174c1ad8be12192561c5ca88ef1217198c60f48ef88f62f842e9916b0f9e222c310835b21921c6c38a925d08164c1c91e890b11de247c4b38dba923f19a4abc8955182e178462d490ba2d61f343c187c521e60d6c86483b10db24e743318a0b184e30540c19107036e16c4240856491df2e6c3348b929177137c34f4817810a394a349c15702ea300c08992fe8bdf174c01c85ef076e30b22f7c66308f6174c5f093708ba717bc286847b075a00e42e9869317b618e440b8bf8903f1b24a1d48178cc65262349c50d247a18cc5fc862d293117be23d83ad0072174c5f08beb0bde198c5fc45ef8d922134439888121de206cacb8bf88ba70eb42e98be108f60ec401c86930bde15343768a77177a5b322f7c3b1075a552c4fa82110bdd1a4e2e983ad08f62f84ac38bc88c7f0f4cb7245d3875a11ec5f0871b0e2a174c349863f20e62e0231fc3ad17c211ec38a871b0ba61a4c49e881717a21b5c9ce863f0bd21bca40bc7150e360eb42e9893d0deb1434aa986f38a1a4c1c63686a787a614ca349c93d0a1a15449838533178a0f9491e8403178e2f3c63686692aee56f45e895531701174e28683ad076211ec5f0871b0e2a174c45d86930aa24c1c29989f107ca48f420189f313f631b433495772b7a27f4aa989e28d2722ec2869307026e04fc29992e711021f1c1b8835706b2278c37591411be9174e23d8be10422174c2f7c5ef07921bcc3f386a7280117bea8e86910422547437a888910961a4a2e9c211075a11ec2a885d3127e205c91e83371286252433488ee8ba71c6c98383ad0aa204dc286853300a6084423d8be10d92174c19b83c90fce1fa43e3888306e20dd4353884d0de217bc5ee84031bea559a2e9c5510422174a40bc3ad010201f4381893f060e48f41248943129219a48c345d38a1a1c6c29983e5260e0eb423d8be10e2a36ec2e981b9010a207c373965f102e61f4ade93cb171d207e09b83ad0e2a5adca648c6d269a0c1a40bc3ad247a18ca2e9c77f2bba43bc441837106ea1a9c37885ef2acd11ee5f080390c420eb438d87151c2211ec59d8b311672174c59b850d260e14cc4858dbb07762c722e9c2110a9a4b9498e447b80721b2423d85d31122198c5bb45d3859e1c6438d83ad0762188401c8be11c2211ec48f881716de2da40c186c921e64a7422e881f11021df442681b7010a12042e98b60903f207c37694ff1cc9207e2118e36902f2dbc5b4850303061bb436483e50a56205c40f881d21e61e14449929d0ac606dc22e84810b2a02145b084ad1c8e39d40d18e5129fe153c9b684551a4939d628c8153213d3996b0386f49c8f5b4c28c810f213d247e01c847b16961c6c38a850d260e247c2994e3796ee55e45bc491f923e0ed46dd8b289c170ed4593447b8c42382c7088be1030611ec10885971c6e2d1c2a696749c6f2f84708847b0422243c38d87150a1a4c1c2998bfb1b7704fc28686eb18b60f4c360959318d911ee0c186c9220e36ec3bf877b0f0a206c879884f1c6e0edc5a385970b7215942dd855108f659aa71bc54d270538a61da89d09c230ec41d6974d13a5372e44f97a29a6f20b49b74be19bde00e46e58be11a6e5c042a68dfe9a6f00e46e58be12e02372c5f086211a6e382e1db8b489a6f2f846e58def1bfe0ec469b89d5030654ac9b74dff876e2d1a6fad6d5005617a49e44def8e36577a6e5cd3717c200e41d88dcb0a3e61c409496ef136618d412c94209b97048438d93071a6e307c3319361150d367e3318bb09b271b5c31586f09adf0844a094d4b9f3e3fdc14b8fc69a6f0edc5f04d3181be4a5a697d517271e1c1c95d833704921e1415883071a43021495146938d2616f2603c4e329f52f86090871b260e)))) (q (q (ReplayFast.packedGroup 6 0xb0c2f48246807308341d8847b00720614517820b024a28b44e08623241d049610683b108f624f401cc03908f6083409283ad041e0edc5fe420f88f61884106812504160eb4108820f05f20bc4a0a8aba85f30be40c18125042211ec10683ad1502505410583ad05f2060c23d820d1502083c094851f00720ec41ba82592d990be6105820f024a084423d8621041a0eb49a5877f0ef643bc879936f05e35cdc5fb420f85e20df438d83ad041a11ec4a78125030a083c28685d3260e23bc29942f1824a11ec10683ad2db50836092820b030a0eb438d87150e1e0b3c10682f906be0bc41b9837d2a8d18fe1dd8b8686fb0edc0924373842222dc094850304221b3c1b987cd0f9e1f1c3c1881d0e0e1f9c0dc934b270614ac1e4808501ba05f42a5803b090a4da4047936d0e8e1f0c901837d02da059c0b88d2286fb0df40b1816f1a650df672081691a4d0dce094939706ea457452f82592acd0bc61af812507621c3c38a871b075a0614106820b22ba219430e837305e222bc4d7437386e626da178c3590a060df41da82f086fb26fc36f87bd13790dce432861d125e28821afc1250c420ec438783ad06be27dc8ae83b513cd0d7e38787150e360eb40c2820d024a18841af8be90e1e45741da8bac86bf0be409282110c421c3c1d6820b025245741af88a913410d7e5c48a79068e54ba17cc039075a049438783b722ba2e2a092c20b030a11ec01c83b1075a1c6c38a870f024a2f345048c31185e083460e8129185a176454582590c46198c1b94125824a188438783ad08f60be4615412588f604941af8c230a1a061461b871b04161b3c61a861f307e0f94299435f8e1e1c5438d83ad08f60614092820d22ca0614092870f0e2a1c6c1d6820d2d69049628183b1041606141d6870f024a0d7c37186ff0c3a1a241be863e8d132f448ae8b81179e177e1ac86df0f790df60c188b72e6e16c4b3387c486bf147c23d80390c420ec416790b7141e060cb57932d17de20ba092c20b030a11ec31083b1075a0b3c092835f216e060c507435f859e0eb41d8862108f6061410581250e1e1c6c1af818322ba279450686df06b6140c3de8a0a86bf45741af41258a3e1c6c3878d370fa204948ae871f216d049628186cf06be0d6c5c28129025604942cb8a0d13ca22f499686df105e26cc43182790bbe17741be435f93de21c43448303a70a4e0a105c1850c420eb438d87150e1e082c1068303168e2d245a78b310a06457458f835f0dbe2d343dec663210d0c0e38787150e360eb40c2820b041a00e43de8302841b083443247bd8e1e1ef48ae8a49076a292a3dec70f22ba1fea106d15d0dc6497410696b70f791fee1a387fb115a1f9c1e48211119122b63dd88ac91930ed459448ad876a2caa3fdc34716762cdc10883c90fce323c3318b3c8f7b1124b7247bb8d964802181c3ad0762274c105870f22ba38a2106c6e30a1a2322105c0390c420ec423d83ad0e36082c5a089e116ea060c5a88b7b0422083442285bb09c6137c5ae8b65247a2db43ab866316fd08365a089e116ea060c5a88b7b04221df44168303265a04849838b6c841700e423d862116ea165c5bd418588f6082c1d681850419111610081a0841b2d041db8b50830b11ec10582cf030a42dc10686211856060c01c8c31197a0b3c85b86cf2576224415886a50cea60720c2c47b04160eb41db8185041f0eec5c84185875a082c23d83b7129e25240c2803908f61884105820d075a0edc5fe8bf717e2084410787e707920d1c540420f8a061b3c3e38819109a0dd429585f31801061623d83b104160eb46f783b70309082e38d8039041a22b422287bb0e1e082c38c8621076e1b9c37f861d03060d6c8fe820f22d61f143e690f30f06441c0db80850f7a2a2c4978c2c8f7b4da42d890c9265a158c2b2850108ba242cbf88afd0a924284256420f824204a4983895884171eec222820d115a00e431083b1075a1c6c38a870f0f7a082c0908129260e2634432420b841621941ad861d151630b412c93c10cc64484b228c1c8417060c8ae8b8522d61f343c191070416083cb5a936910ca1b9c28693072fe24aa40b797cf0c1e4cacb9747bd915a08343dd8183088a00e43de87fb21e254223fdc6cf0e1e45748b590ef076a247c5dd47bd841a1eec22280390e361c3c0908129260e1ef48ae83b5175d1ef638d8121260e11141068129115a1eec0c186cf0e1e457469783b51b3d1eee222820d00720eb438782cf0f7a1eec46688650c3a1fea466c86523fa187410886cf119a301c49f866314f9233653a892f17b9232688797f10a911eee5e691fd178a138c49c893b0d9e2f3c3178663125e224c967937f257e212c105820f063648843dd47bd888a1b9c1d6870f0dfe18743de8bcf125e29ca3dec70f0dce1bfc30e844500720eb43de87fb94f624bc5fc47bd8e1e1b9c37f861d26d2111410688ad23fa0eb438d82110d9e1ef453e8a750cc6138c2cb90f88f7b1b3c1a39413246e1fb4331884b17ba152c27185e117da16ec9c897f10b2a5e22222c20d0dce00e41d6870f088a2cec59887bd0dfe18745258b3d068e1b2c33192368f7b2cc410891fd166624fc52544458e1e47f42228b43076a45745904445915a083401c862107620eb42228b4d075a0ec43108039041a1c3c4568445076a457459544458306) (q (ReplayFast.packedGroup 6 0x16c082831924c2053c0758f6c84db302413687070f725bc4ae0906a86ff1744330837f0cde193490f8fa9071e5b5cae094fe86ff174416793cd12aa487ca7f838f2efa31cc9078ac0843717449f386610a76225416793cd243e086c4cb89b12aca2134449888110660dfc2b1975b134126c67128ed51ece4a447454895a7ce1984ab2866f243e086c4268893110220cc2b1889484375b0c10d4895932e0dfcbad8895134310d45498c4526c2310a44acb11208e41021bfce9b1eea5ef20cdc89503365e7c1bf98dc8337225430c877703361c2cc6e86ff06fe0e52136cb1704da4af244ac6130c2e1c4432c93d10e2a05c40b7871303c21adc3888119003205a430b89a1210a0e9494394a71129268638a8711131b142c4c4d79d0621066e30986170cb104669e8816902e205bc30c86170a160a543bb80710182031406180c701f203dc08c80250a320c842a496d52fa2047cc6e87110e26420418884b10b5650dc0cd8245131a04cc6848d0f0d2a33b208cc29502de01c4063861701f21ddc07b80c301824f440b886130a1600ac11f823d1312046418386130c2e4b1c25498dd0e2a1c4ca4881d7131a323409994ad199926366508cab194e00346528efb193d262611e86130c2e256628a9320852b112c1e98959131241b421587d72412034c14a82410cbd2626225804907a6105430c8617304a1434a6f8137221a3b9c015496f80720c424acc049089601c41e9844b0092609406080c72daa10ac1448613128525567708f771c724a4474e494f80ea01ec6ed49498c7646c229cd0710a71250e9329722927f3abc1e38ec88a6f31b429b493d834e529a49cc595127216c475649399db616cc755451b8a3a146c015490ba0661a3c7fb48ef8ce625ba466ca47068a2a4223dd1ef01a611ea464c11529a513ae2c087250a2a53bc371859f09d6152245fc8bf25b522be3cd84cd258522b6026826a915308a40804871863e0ada3fdd57f2e2a01823f0c6710bd20b0c32c47d1875a0b148a647bd8d9e579a3bfc51d023d1dde22898b30c1e00a43f080c5051d1c7e85f96848dbf02044c446898186034427e4545948628f41f88a3886bf0b1c92e87170a1a1b4c32e934d083a31b2163c5e70bd231b20cbc6d3248d052eb7290be8233145438f86df0cb236a4330870b0e221c5c38c86710232052c0cb426d8a9e153457f414b80365bec012971d0a2a1dfc2fe86e729724434863835706ce608422891e526d22bf490d807102e205bc0b490b5018657ec0ce987d0296597c0488c0526be2d0a0a5c5d515ba3714344810510e2052a0cbc6590e221b7c28a871f0232006cb7d870b0cbe1c5c432819704da16a47bf81550af222540cc844b158e25d4b0996d684db1b7c28a871f1b52196438587110e3219c408c801b2df6065c13688652e3a2b1c163807101ee099c123838306ce2b72163c6df0a2a1c7c32f8da90cb21c2c38887170e3219c4238811900365bec0cb826d2e3a01bc2a2835f02ca07841338247058e35742a192d486bf1b7c28a871f0cb2197c6d486710232151498c870b10ca1c440cb87170e32006cb7d826d2e3a19842ae8267048e5e242b9859f212e077c1af45458e161c4438c801b2df614540cb826d004a5c740b5816129ea5e242b9844b2ffa25d40a1438f8fa23dc42d7960c84db2194b8e91ed22c208fc563838307462b720cbd6850dce443208cc65f08e2196433887190e2e1c443858da90a2a1c7c36f87bd032e1b1413481192d0a108c1c7851500d609b4979828b2dfd09b698c828d019e15142b9826c8a8b21949ab978902d25b845d083bb18110e3eb7d8321864201c2136c01900d60354145826c82331b7c32f8471023201b4215426d874e0daa08cc6df0a2a1c7c32c87110cbe36a433884710f7a065c13493190d8a1c2c432971d0e321c5c330855d00565bec08d811904da5a640ef90972ed20d7e563971d0eee0e3ca56835f02e215143fd8df118ea39723fdc5b51d2e3b749e98f2a8a8b5704bbe8b7a86bf0d7cc0b97dc86bf605c1af4269808a60520cbc70b0e321c5c0cb95c710ca1b9c54d86eb0d7a5c7428a829104d215142b9889502ca07841d1971a8a8b1b9c375829115361af4b8e85152d324b541d48545023e00ac0238777071e2e841e08bd715960ef6bf08a80871f0ef474e8e391dc2444479842698a2a0584022816f112a01c4134857301ee37ac1c741978e2e01bc036802b032e035437386eb05221fea431c7211ef91f462d8960c84373a84832904d1ef638f483085b50906086a0cbc1970b524b523dec7bd0dce1b8c32147bd9b521964338971d0e16197c23887190e2e1c4433085150e3e1b7c362877f08a217f4ae387bd2d324b541d385a90fa262cc431802b2df6478c13681030c92052cc3e88718aba07bc56e8dc524061d9c3b9818703124b2412e938e829761f456e8dc51dfa0dec0a593d50eda095488d93d91de5218e03580d50ff70d3419a47d182d24da432447bd8ae65e240b498b326d260823bfc4510c891c7e04197290e2e196a36fc5e708e6197a344c00d1f1e398472f842f1ce5188682f868d2011018601880e100c111ee07f84fc86fb57641b8437395de2c221afca6b14e2153453342f9a2e60aba178c6bd0d82186a107c4ad294a129a106c2590c624482105c66511210616318920e824b) (ReplayFast.packedGroup 6 0x2c5a712c08100fa0c3a70bd3d11ac1384602891969c170964ac84df7933a37d64f78a4b161137c613c8b4e9bdf508cb79874e9bcf56acadb82551599376e07495f49b3f03646cf48a58db62292634c0d929450f8626583e097af10b46344a2f9c862f5a2f2c5e5145d2636331898c9b9f1694975494f80ee253a626cc4d0cb1371602c91389b7f0e74a1943fb80660fea6dec0e31b7d36ee02d90a89b3f00ec9294d5d83e25e1a69fc5152681229631888a49a6f00cc7c84d3383d63d2a697c5151b7915be07398ac84eb07ac13a43e187c215ba634c43f18d1349e338921c9a4b580cbba4d23ac06582a68ed03f20021a3c8254cf9a28232f60298416996b089c0ed46218d8a4504297973486ff0dfc3104b1787ca2c5a653c70b0e1e0c221aac2fb06a9328651e8345150d323652b854d14a5322e0bd810f02f114d629a93f718d931d61dd8a4898b71b6436b8bc08afb06642be857b0d863e222bec1990af9305e60b830896071bb458141978ce6065a622c5a52d7d2e463698b90986f178c30d4c31a6b630c2611c04d00a207825f5d55103c11dfe28c8c2282a3054409a877e95631c2c5f546258c7618945588abe98630a3c1958308985f031406984fa91af4d6c46b4c238dd65c9a60ed6392201305eac4830c98130cacbe94c07818e03441154bd7a6322f5c4ba4139880604e2602c2c52769300e1b0941711412ac62a68ab097fb2b5c585958d16292fdeb8f8cb497e7573c52a4bef809e078229dd7eb005510162c7853b0a6a14cc2028c6c8a77163c288907118da103429d48ad861222b41864beb8e2e17525f4d617082651225eac50f17a92f86a3082e697bf134c19680d497b7108c4b644018802129a5ecc66d264d2f5e2018c6c8eff064c3bf4bd58da64d625e8c6ed12da1bb45e6c423158d2f261d6973e975f145ca5c4b0396062ebc3168bc8975f2ebc5e4c3bb18152c0e5d28b0317592f1e281966322d52f162cf975a977b162c2ea4b8388e6195a5b7c3b10142164c0ee4b1196222e9c1e08bde96232c443168bad16232dbc5ee8b8316222ebe331928a975b198cbbe4b178b262c5a5d0c6810d0603525cac6cb26f520ae4158566972719bc0cb4b918a1a52e25c7c0c524d92e2e06290ac949f293c5c5847d08f2385a5c5d0190906386250bca17288a11e42418d1c949f386c810847f203528e651c8a4e971309748904b858c623e6251cc25d14712e064ce959513dd2c261d88b0896df302c1da8ba4964347cc18446118c224fb2588cb1117bd24be318892e962f0ec405096a703be1174af54a95987e2d54331818515292c463168bdc961319cc050830e960718b45d34b018dae45da57fd04d207a157c7904af1875a262256ec2c52b9a1e6a565d6f923252a6e26991188a37146cbbf802a8fd718543624343a8ee1fac1a142e385620b8a53bc4052e8129ce162879b0d825612525c0fb2a1928be144967c942f3b0468d49f18daa27c2507c29718f128361a38cf89413160c95b49fd875e510a4fcd1350e6e5d424fbc55d08e927d62ae818693e71354c05491190a61f1cc30891093e3198c31691768bdf0d642f749ef876202844f4c67306212796916964093c719a42ec953a936b07ac10b49b18bb258724d0c2a31acd26362ec861f0be9262616283a692b31b2caa1493f8d8a0e84be5493989c6137c5ea48638b2214ea30cc47d10ed15c602280708ac75704c34419b8336392a2a2ce2f035e3db21bfc68b0d2a40521a5c70f03b509a603f95188337379c0d781a91b9d053e4b68cfc8233066c30c86130232053c144815726161adc1348174864319c44b742959c3e06bc7b04269808a09a406080708337053c145811901ea01c400b842926725c820a7d59d27a21ddc285979f052a046485e896d07060c1c0a78321008a3fec741901f261240c42928af0829f1ddc08c814f217a25b4b3b86172f3e184c30c89592219053e06980c727e9046630986170232006c0cd814f2f3e0a340698958829f066c0b4817102de0ddc1c9814f27a2185c28582950eee5e744b6830707062554984853d06fe158c2928894829f066c08c806b27a2185c14a814f0e321c6c94384c904365d742588c8b0d11053e1c9828b06ee066c08c806b27a205a40b8816f0a160a543bb814f0e2e0d2c4c4854486ff003403a837f1d46392472e84bf064e036c396454592da4c242a2434b8c2e1c5c36182cf210a0d2c1d292870ad6117410d896d261214f423b94a10b16218a0a7c39305160ddc9e8816902e205bc30b850b052a1ddc29d814f0e1615c41a59287043611dc25884d5127e24e2431c98d295a39c44d0929f2d860844431493f92da263449f89a1ab6e094412a8b4c927f199c49f8345239e38549478e7c931b3d047338ebb251e37da4b6c96d299653343188a9c92730e4c1bb93d102d205c40b7854512da532c5814545912a255449c85450ac63a3249cc93915b624bc58d49398a9e2b3c5de8b00912b2c3c5688a3d177a2c2a2b8c70b27a226322b1ce271ed24a4476b437f9dca3dec71e92911d4109b67bd85b520c1086e2648d6a829f1ad438e814f0ce242120a7c6b50e3a4f9c30b861903c214ec3618501072e0e940be85710ba2086c1bf87d127ce198415895650cde193490f899720aa1ecc136814f2b823eac34a8f96829f24e4a81960103e6))) (q (ReplayFast.packedGroup 6 0xf9419491ef28452e569b186a917292b66aea8ad897e72fccae7825515a529d61db8a7497ef5e0c27a43878dca1b445fb8386a1a3119cc2149e38d96278a860c3612569052e2f3814a9e7f4d347574e299e7e3eb230dcba10c3506e6276858b0cde129c756845d010a422c71481b8a14f2e84962435186a2429cc1550b78ce60bf419f507185825fea29ac5890a6923be0fe963c8b2348f42c785d28a27198c34f42f38ce2164409e83b12bda509c96c840b08061afc289907105e62bea204c09f081223ba85ad4e329a50bd620e82f4827304e4bc24535a0e214d2856c049082942a620a8e5f2cb542862c9809d2a3d427e2c9809d2871426633790c10cae493404b86de89a7134c32b508788d600aa841c0a1076219bc2c98df5161227bc4ce81dd057e0b0c8f7811106a64e8c9ee84b095370ebc83486bf153514662c3964d0a31106e20f841aa103419ca64507ba95e4b14165802aa0e704ecb2d506988da5a0254dc59308da36a498981950afa2a6a179c6711f525b04179865d0cb21334b085067805254a281ed03d2e1d2ba68418ae8a0cb0eb41628d5f14ee027c691505786ae4ad248fc6cb123d41566af92b5013e57fa826c09f0829412eaef85eea07b0b2c691502f857a03527c2c7f123e93b6633a974a9a435fdc7c293b697cb11b45394b639b524bec33a968a954b0fc47a546358c5a18d419f8249281918d65528635067e09247ed8ed88c6b18d45284aa58c5a19a419f82491db10cfe8178bd113e2356c60a8a1b16c6315c36a977d076e54b43308be506c23484582833f154940be4f88d5b2ec1408e1dd8ba896c7356c4f88b6313e2356c60a8a1b07762ea45e8916f076e2f941b088810f8e408c1ba9643256a2c12811c12102524e546274ab78c762ada751c3671d45406613c8b7ca02b0eec5dd501187762caa803c3bb13d5356e5e88d5a9fe300e41d946038cf2180a295c3f30a553fbe158967a9a430eb436a916f2a5a220419b877d25fa0c440be8d209fd704a41ba85f32ae93fa633b8fd29fbf15742e442dd85ba06e27edc6630cca2d8a7e9c62327893a8e2f491cc8eff009c3bf43e18d7e0f8253bc5e71d4514462888a7686bf0d7c9844cb58d9644721cfc39f2bed2fae2c68cb48a3757f45f545198a32146a106c66304190e3e2ca838e9b7f01fc6df43fb88720fea1a7c0e3069d302660483909f67198c8c34fb18a9e14a252fc35906b6297a7d4c79b115e11d276fcd271dbe4c227d3c6692b653b6676c91769f232f44bbe4f899f1245ba45dc34111753e3e1f985fa9f1356b444048a9999e337414c8c8489e713cc03788a88af74e341f1451980fe020c2bd415b8dd6056c28c963c9e9f3d3c6184bef82762fba7c2c6752e8d3dee28685369eeb0a241c841418b2200640a096c09ed7055c0ba4285850a39d26b5cd6b0cad1bbe1a298048a5304a49c385290ddd3da609496632e893d9ea1587ca997332e47a44d279a4e013c6af4f4fa6b60a145904b83812a026c5d08b829e97153ca494c4d83ea54f257dc2c31899233657d88cc87070204381807d07053cf6040807d0182032c9c043838706353cbb34f33985e47ba798d15306393cbe7d994d70ba93c960b897aa9e431f5c9f6865a9e3741d4aa6854895f70d1c57d4f1382ce1522781c63116350d5602683549dfb199462b4afb86822bea77dc6652fb13006540863118013be6333866314851d662ec87589de70d1c92b49e387e6278a776cc6507e6316258ac66316293b9e333962e9dcb59b48604ee3866e55ea726c6cb237d286627184dd143131465878c510112288a6eccdd91c9a003276fcd270096357a6a3c6151a8e00aa5c1ce61010218545c1802a9db31a8c75344d389a64b6a76bc6630cce2baa58ac66716293b56333866315ed3b3633487069a5734acc394ecbacba3092763cbc3077630d2606c6cb30792e9e60683bb174d3aee07f8eba9d871f5ca794ec18cce4862325c5e90c953aeeb7c83509d233a442e844af8e361c6425884af0d1203e489e464b8c2a192c0408e609a8f351c7514ea5818a031c342464b8c2a194432580cb1d493ae6c18982d2a25106e1ed841b25b53abe8ef83088c7f5ad41db863e9ce319bc9268e710cad31268348c489d5b13b433790b898bb19943318c5c9d571c943804ea78d9655b2752c5e71cc243443424ea388d64932750c47124f53a7e33386650cc62c1274dcecb06f63f12748c4c509f13a3619587789d1717542e785a52fe9365614c8fd49b1b157c6ca4d599b1a356422084350876361a5d7c5e12a662ebc0154e85b01e60ec7424e898bc24e426c6cd591b1a10dc2178d9a9b1b363421e90429b43009c20a4aa389c613745514d599ab23a2421884331b413a266cb843920b9312661d84df18912a76bbe8a9c9d03634c8da80d91c3539ee815901f0906387a73ac1590cb111be23786569ce30cc41664e659cc2172c0ac85e721a1398632c865b010618526acd049207e10fc6c449a1934250446ac829d1f2d26867de89a11f09397e02984149cbb036c8964e539f0237e416a8fb49ca300c4017800c9c97038410c437f86fe419c809868f20b9392607e84fa9c8f1b3443c885707e217d43549362978b1bac0ab8bc49c83199c8bb4e378a9e562a12dc25b014613c42ea4e298b2a5692713d3d106212c5e9c194930242) (q (ReplayFast.packedGroup 6 0x492c70888110e760c647dc80f101ee41446fc4e11a49608247e280d709ca11f423c8df91f8203c47dc831b1c21494e1e289719bf203c44b88fb8a3ef0164408880d0e7609d4000806292e308247e2868f0d2a3f347e586091d490f161048fc51f9212dc92580d700ea0f1475e805b03ea47da1e2c07504123f147e484b701ae031c06280c112e23d1407a98cd1ac23ee402c83c524a5384634a8e111f99494e017924b04123f1406b8737101a0194272868f2686120c7e695611f8125c67e481eb00ea08247e284b72496035c4b891f78ffe02fc406855d09ca11dc23e91f692e3081c925820900b2358403785cf12e1492e1048fc51f8e10f4217843b1ac23f047e580f72ac249267dc92478d1e3f32921ce6b24832a5c7e1523f81ee48be34a8fb8a3ef17247e1512f8fe25962308c1af225e520a104c0d701fe03cc07c8df91ac200bc1048fcd0c22018c7a491f72dd918461048fcd01f2358430891f71f8d48861e98e5ea43b0b3c16991971f6947de21b84411f823846ab08fca8c2303f47a281e90e7a1e3407e8f4501e637e407f8fb901ae184473581af23a92a5e0d381ab1dfe0444a474611952e1842645d36d05a631a63298fb4952f1ce43a287370f4a08247e680f91ac203f47a280f31bf203fc7dc80c30ca63ed418a8c6905a6069c0d582b91dfe0e5c645819c8c231ce43a280f31bf203fc7dc8fc30c22111c7e0847f2506517416782d31f0238447da461184123f3466b8a97004e044c08a8610952f3f0c39e878d0e721d141048fcd01f2358407e8f4501e637e407f8fb9018647dc54b85ad287e53dc77f81a728d947de9a1956123ee3f0254bc0f901fa3f1c7a28179152e48662a185b11f9148563298fc2a3ef0d04941420984123f1a828d6411ac108268288fc101fe3ee418d80f91ac201640798df9005e01d407e8f4501ae10dc648873704123f2425f81eb0ffd082606b80ff01f203cc6fc80fd1e8a41447e08d61005e10dc64882090e721d147dc91f71dfe06ac634808b1dde3ed41678e111cd547de39b80ff1f7203e46b0805901e637e403a80fd1e8a15bc06180c5018212f47e193db0ae659b486e42098e7e1cc439c87450e763ee418d8d6100b24fe47c0947928ba47dc16c8e6b08fe069c0d583491f863bfc104811127be529c25f8fc8a0a3111c06383d321b203fc7dc831b01f235840798df9005e01d407e8f4519ae48542a18ebd20a212f47e1848f212a167c27a505183ce0f4c06b80c11b8a52249fc81030a82414290ac0f91ac203f47a28fc701fe3ee418d805901e637e403a80d701863f242d884bf03d6485405f81a70356157478d8efe92071b2c48151dd8f0e038c2da8347043132ae655871c9fdf1ec47f786588d730c6434c451d81424eec28e846d0ce636a43f0865b0d7e1b0435986b9057e5e648ee98a5233d48160ef82b12ab943960ca8af08a3b064c28e97988bef1b94b5045f58bee17d412490e4a403099c1a68f98a3bb164c3a791dd0aed3b8e10887ef0f0a0f247719544a3ff1c3438583b1012a60e4c4051f5876248128f6c6cd2b05427e75285cb182d13be33984ef213e37ba8f2c671256a0b143608e749ecf199c1a095e504a23d9a8f0c3bb14d93df67be958b14b13df61db8a7d0dda1b242a78a9908462b0c56386771efa0eec1d68c0314d9477e0709214a3b348fc5d04333866641b473a43398e4a173c19c979094c70eec53144819faa402414e8d96867352d49b486e30a2e3c4a159c5732f1509363a48481097601ec06d928d23ce085412682b306720b7a08fc6bf0d82047a8e9c61f169944463659110a39f2d2c1a28ad493631b5c4d89578a39b01e492551c98abe35728dfc1ab1c3d273e4e78adaa3735f8c8dc97e12bae2b6a8dccac52fc22c6a8d8c7072b4645da8d6c36107264bfa647c8190f8e3fac64742ab8c520d0413c82ab2bc9462e8338fa89eeb3d5c8c54b5b8d961b3c5ad46bb8d861aec7ba518b951a0d0457b41cd839a0eca604c6b90d823024b8b4aed95da2b928bfc6c5218e046cbbc517d81c201a2540ca91076e2a028bac317052e516268bc70b1a2d45ce30e8884824708bc0918297309945966f395b7169a094457b5161861e0c448abc329299d454e387870b069a468c8e2830ea2032c2cacf8b6a9473440451c515180fa020c25650998a7a435254dd25f1ab115f62be8a9aa0d34bf4360879a8afb0ebc2c3866f08da41a4989857d0d6a1afc2df909884ab095453851498d9e515a2a0c5410a7a431a8a2c4932ce652da8a1d21b228d235e440887f105a41dc6904285a6b60a1446b4493896a11e444744918922124a8a0c2bf061d44e617e834ca2670d1c4e34a4b9496173a069c0d32371368600c8da0a25b1b947554f7d951a3b9c5214f57868e0d145214f559eae3dc47be868f1ea91e463c884f4a1f70c3c52583109433286450948e98b2e43ec9c1450f91d228bc287801b1e7f431c79f50e98cee1b6c2ca90e8a24b0d94a9846f38b121bca851c58508da428a26dc4db21f1439e2cb90e68ba71bd42e9511d8cce18a433b911ca243199c88ed3652c69444636686cf16d53996b7c8e6489a719c423984d30a31441e1a6896d0c923e62882c6311381273e5878129139d0336a1280cd0192020c03f915d0e1a4464b90510184b2095456750f184b26172872cb0913de) (ReplayFast.packedGroup 6 0x426084fa89e7124c00094d089270004261939f28790f161e683f68743480c77f439982d63d1218dc3311f690c5619684cd23d50b3623b840e84134ddc84040c1897212dc7e697311f9102e62419190811f11f4272400192e200047e4808f1e8a07ac1048fc50b6612dc92580d701821394409878d042e0b34735808f1e8a02e406181a7035649b2060c2091f8a120c0608fc0859b08247e280011f92023c7a285b3096e492c06b8037035e15bc7e080c123020232060c0b904123f14063847708fa4f8c7e1408f80023f241cc80c70186031494c80fb1bf23ee418a8e6b06361dd404782cf05a603047da8eff03e2090c16681ad020e4832047c31b0e8e030c06280c7253237e407a8d61005e02e41048fc501ae49bc30c808f1f823f0c23b93e28637030c06280c7253237e407a92531ac10c5605c80011f920e646da8eff03e20e8418a823904d50c5606180c5018e4a646fc807501ea358401780fb1f7208247e280011f9212dc92593f91f023ba474082d90e720c6c18a87451f9a3ed430c9214874303ec7dc80c3018a031c94c8df901ea358492582091f8a014402993f91f023f0477482d9073f463493740b980020e6436182091f8a157405c839f1dfe15e438b871b0b0a0e846fc81ab035a3d1473580f501f63ee41e2805100a64fe47c083111f820b642418a3a878b0e642ae80b9073e3bfc1d08df9035a39ac0898001297e48421d0c001073215741cf94bf1dfe02e40d380ef1e8a06a473581132dc50e7e05c81a704123f140008fc9096e0e64061811b033a0e840fb8fb5073e37e407680f101de35847dc8f452d0616cc1e3878d1c950e7e1cc80b9034e046c061819d07423ed40008fc903ee08247e284b701ae0e7c7dc80f71ac2016492998aa873f0e6405c81a70236030c0ce83a11f6a01e4b9e80011f9207dc1048fc501ae0cdc169839f1ac203d47a285b309e651421cfc2091f8a00047e484b707321b0435e86c32496035c66b805f00b200bcc698d310cfe4fe47e1848322fe3f0205cc2091f8a00047e49257092637e4000839f01720f121cfc0d704123f1492580011f9212dc2498df9073e3d1407a8d6101f63ee42ce802f107620e439d87451dd20d04045439f84123f140008fc9096e035c1cf456f8906460491844f380023f241048fc50b6612dc92580d70f1e2054272872108fa3f347e186532e7a0f12249c2091f8a00047e484b701ae03bc7a2839f8b6607ac2ce87e50f1e085a060c3990d821af436180c519ae0b3c16984f280030e641048fc500023f040608d61306e1cdc39e874104ae1fc43c688150a863f1c75e92031dfe61040f9811b1cd60e7c7a283b99b6a15742b994b71f850e7e2da94f70926069ca538fc2818300047e0924b04123f1406b80f701da03d47dc8df91e8a150c7e38ebd0b6a079c308868f1cd63f3402280c10e8e1d243e188250f1a480c2a991271dfe147c0d3950681830e6435e82091f8a335c918926f034e06ac1698eff1f6a0e7ca5e400184123f1400080bb097212d47e68fc32ac2150c7e58fc71d7a0304104923f1f8903067e582091f8a031c06280c107723d1499d922e89e724fc7da43b99ac208247e285b507721cdc39e82570f1a052490194f7020624f477f43b99ac2492cb20917d1bf203c47374001818e031406080011bf20ee47a280f526763ee418c84f303e64a0a279cd61005e01d41cc924b01ae46d49fc8239228d0ee67e383b91ac203dc7dc83c7063207a40008df9249608247e285b500ea39744b084f312a10ee60f480011bf201d41cc924b04123f1406b8059005e3f1c2da874d19221cdc39e82570ffe1e34b9e83b9287e53dc0a68eff034e3af41d092788003492c1048fc501ae03b407880ef1ac23ee47a283c703d23f1c44d874d000215ba3a6c5b52e8515be02c81e90ade47721ccc97124863f041cc80c1018e31a406292411e8a4cec7dc874d1ac2492c1048fc52c824db439b82d30fe23ed43478fcd0ca659647e15243873203040638c69018a49047a2933b1f721d346b0924b26da0b3c16c82d31f023ed402a9196a0a312d47e143998182031c63480c524823d1499d8fb904123f14923847718d208247e2847d1f86120c7e083d505663bfc06080c7018a49047a2933b1f721d346b0924b0ca63ed418a82d30732414415c52418e9a35840178fc718d2492c1048fc50b6a324439c873d0e821d143c68815287e3bfc9218fc1248211dc23e925ea483492c1048fc501ae030ca35808d09ca39ac25a9240a4871d346b08fc7005e492c6488741102a1ce43a282091f8a16d463480c3090648c4249946b24851d367e38c69249608247e280d7018603b407a8df91e8a16d493d8fc109061d340d381af035639ac77f8a971b723e167e1855d096a3e14a5b474d81da37e41048fc524f63f042418fc701ea3d142da924b01ae48c43a4874d0f1a205427280bb244d4a0e2a18ebca4f703dc7dc8c6904123f140638cd707a6112c84c9258a4db36e477f52619dfe497ebe48fc298d308247e28fc924ae31a292cc6951f95495e2d78fc6a0a341443d45253a496414639d96409c23124c40788012cb131a64b88fc924a638447e190511ac203dc7dc831b062a31a47e650519c223f0c05c82091f8a12dc92580d720a21cdc3a08837102a531a828d24b2c8138461048fc5096e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11dc23f8fc30b9215740d98eff03da1eb20d9c4c3034e00049ed81bb1f923d147a187e509f104f60d3808f0b5a435c3c69203224e3bfc0dd8f44811f0f14216808f03663f04169813d034e0f0c23b84951bf200ec3f28579ac82036492843c3811e15e4169413d85a6023c000813d092a36ba09ec08f078a1f946fc813d02223bfc1e2842d2c821cdc12b810f0c6904f604782d309820f1409e94d3085a37e4b2087390e8a00047c084fb08ee4db4a2e82cf1ca63ee48d991c485a73f1c1698df9027a0f0c3d583c302c206cc1698df91ac23f040d381cb1e8a3d0c2b742d38cfe3f2c38183c302c206cc1e28d611f823f0c1e6808f085a367cb2080d908fe1cdc9b6941b0fe20b3c2f88f8100a2057c8cb8f451f6a06ac16990171dfe3ee47e681ff0ed519fe047844d0789167618980d48787023c1e2844d1f8606cc7e083c5085a3f2c7e383c3009601140288df91ac23e046c085f128310f0e04783c5089e3af47e181b31f820f14216813d1ac200d41e184d90e6e095c901893e89b3358403396411cde36048aa8df8878706cc7e08035078a10b40d38d9f1bf2072c0e08f451dfe48b464841b3811e111c1e2408f9f8a3f1c04785b51e8a057c75e8fc5011e3f1c2da8f4509b20f0a047c1b31f823f141e2808f02be3af42ce84b51f8611240418fcb018248ba2cec08f07870f0c7e481fd03663f047e283c50002112422584cf1f96358438180e501aa0c4c33f408f83663f041e2844b1f8a3d1407483c31f9206cc7e083c5085a35842ce874d1bf2590431281790e82080c40a8a971f8612d4047474d81d200046d78477092e3f0c25a84e51022203c39d88011922118600384608b3b35847e28f4507863f240d98fc11f8e0f1421681a70c4a37e40e08eff03ca489c3c587c30b3a18d2312c0e9005e590439c873d0e8a1e3404692f7287e11dc930459d878615be2a18fc8878706cc7e08fc71f8a0f141e181a70ade3af40b08d610c4a16747a246258ade24f22cec5af085a07acbac90590f1620942ac863b0c4915be1e181a71f8a12dc7e385af03663f041e2842d03ea1d346b0856f04ae16748ac8f4500063ce23a6c1b31f82112c1e243c39f8a12dc7e385af03663f041e283c31e8a057c75e859d0ade112c6b0456f885a15bc312c4491f9516760fa8257106e480c2ce8eff0aba36d22b7c0e50b5e1cdc41080690c7615621e1c1b31f820f141e18207089605e21e1c1eb1f8a03a425b8fc70b5e06cc7e083c5085a00040b08d6100b20f0c2728477252a37e403a802f2c821d3439b897104e90f0e0f580e91022204c8fb873b0f1a590403497d71c9637e419d8f8122aa3ee20d9cfc71f8a0f1421681b31f9216bc25b86251e8a0f0c75e81611ac260dc7a18741034e20545d1888e878707ac07484b70b5e0f0c77f81092406485c3b781a7102a2e8c27243c38ade2e8c27288111b761f0c1e1814c8adf069c0e0856f1bf118967e281b31f9212dc7e385af02be3af431281f51dfe36d42ae859d02d620ec6b0873b306d18967e2815f1d7a480c86b873d306e0ee60b58d60836706cc7a2816b03663d142a18ebd1f8a3584c1b873704ae1fc41dc83a083674a0c7e28fc70b6a03a41e2842d03662e8c3128eff02220804a538f85033d18967e283c51a6235847e385b5085a04f4901876f1052114421185590c4a3f2a0d9c1e71f8a3f1c0d392270f121d149188df9038206cc77f4d31828a081c634c05f02f12e8e0008477090636bc6fc4a13a2f636024b8c313067a0d4c7dc43c5878a226e324896d1f950f1644d86ed1f8e0f147e0800121623f1421789711ac260dc39b873d04ae209c2ac85b50a863d1475e81fd240608ac0dd8efe91371bb400093690dc61c2c386870f113615c62b88d6091373f247e383c51f82000466b8035086e284c7a2889b0b5e3f145fb86890096072c903489b9f8e3f241e28fc1006a10dc5098f450ab2057c4108ebd2eb6095c44d4a138b624c54648493faa0e3bfa49ec15f1d79124e1dd8214878b014c09e918e836356040bc413d8242147c2498fc51f8e0f1449f8ebd12c22e8c6b080e5127a04f40bc8b591426081c2a98821104e095c39e92032c825f5ca8581b0927b24f41e985310a5e124c7e28ba31ac203947e383c5127e3af44b08cd70b6a16bc7a28fc9099e5b9486c8c691dfe480c86b873d2c825f5c6fc8f8100fa1504b964c6980a601fc0dd8111283a52f249ecba31ac2124c7e28fc7078a24fc75e89610a3e3f044ba98370e6e095c63485b5127931a6bdd983697470f144b8c0010ae12586000842f087a3f046b0805300e125460b08d60927f05846b08fc709263f1421e83c50a3e150c7e485af0aa6057c0ab88251e8a2e8c3c581eb0776392a49ecf451137480c6da8efe8cff44ac77f81bb2a0913ce0af8f44878b124c1e284f28c6b480c75e43c5a47a10b47e2851f000211442248d611f8225d4af68035306e17246d787391f86293c3fa83c489e710b47e384931f8a147c0008fcb0e0604f491e88851b5e37e420e8c6d0c6a209c39e96411ac2112c0b589751e8a16d4279463599ae154c2ab85af067e15047e444f3a4fa17245278c590c6a315a250d83708f20f34a0587388927124c27a84f30cfe3f0c2168fc1079a147c92e84a11bf200ec23f83f70ff21d04b2087e5889e358233fc4930af3) (q (ReplayFast.packedGroup 6 0x39c10b8fc724320c2a1d0c32d027a3ee21ccc3d500921154a3e431b86165d642b7430b840e00ec0ba41bba4561d6a09ec0e723a9043e3908fcc811f11dc23e8411009e37e2046c70300021a543458fb906163f3201dc08f007604f47e0808d1d7a043c0dd8fc5174651240b08d6108c20c6a0ddc13d011e06eca24808d1d7a043c09e8fc11f8e05846b08437073106ee0468ebd027a3f047e3808f0b5a1cf441381bb02c2358421b8559027a3f047e3808d1d7a05846b0843702ae2c0a0ddc7390fea04f47e0803b011e0004216844f09da11346b08daf1f961c1401a8df903760f2c1ed841f1f8611fc62f83f8837711347e58703011e1c14276844f011a3af4087813d1f8200ec66b81bb0d861af4a648f811b020cfc2f88ac48377000401d808f09da36bc6fc873d0f1a023475e85ad02be3d14a1f8eff0a86023475e808f2936043c0ff97f5007649e40af85d10e1e61ba046c13d1f8200ec66b808d004e044c08a81111dfe06ec1d08d61006a0ee47e28571245a13622b8c4c3089a43521dcc3a11ac202340888eff027a3f049169836874302341d083b908a23f2c047816b1e8a3f1407481bb02223bfc0f68fc70b5a480c3b787c310521e2c2a985590432489c31d862d1ef90ee6047816b0b9e044c0138019003e009466b8baf2dc90e860468113004e006400f802519ae2ebc84b41bb822a044c013813d1f823f1c66b842d085e10d40dd408d827a3f047e38001011a10b421b8570811b051409e803b011e02346348d61008a51240a1408d811a3bfc7e3808f0b5a480c3b790d710521cf42a9851f07720e6601d964106375b8c6fc408d80b604f47e083991f9207d41d0816b1ac20c6c7e284b701190c6e01d9271027a36d44ba816b1ac20e5c2ae8001098609a40a18313011e16b402580511bf23e0403a964101b21cdc05f87a5097e40ec18d8fcc87430e640a2808f0002173c0bc80452f350e6603f814500b604f47e0803b0002133c10094a71b7203547e1855d062601ec1cc8f4502f2079c0228071089e3f1425a80e92ca50e6609e8fc1011e16b42e2816b1f8a45146b041b1806a324209ecfc70076023c2d6839903623584225816b2da6058428f8ebd027a3f142e789610aa620846e7859f04ae36e41d0413d836204f46b041b1811e06c47e2844729de226a0d8c1b11bf20e64029846108ee11f47e1808309925bcc3128fcd0d163f2c224921a8c4b0004ab08fcb0d2a3ee419691a301a911867e3843d2c821d0440a873d0f1a036401d808f0b5a139425b84b9096a3f247e68fc3294e020c6458eff1f7250fc0608f4483633f1c01d80011b5e585424b84771f8a3f0c25a86251ac2039421e81b11022203c39d880108c2018a312c0530002112c03843998076023c2d680010206043c0888ebd1dfe016c03b81ed073237e46d796151f8a13cc8ac876f102a06c4ac08d60836300ecb0a8fc5000236bc7e3808f0b5a039421e81b089e7125c7e184b5085a112c2248d611f9603940d88811101a1cec3ff80690626284cb494399821e3af40888eff07a60e64216844b13ca35821ccc10f1d7a044477f81ed022a044c0818fc7011e16b466b91590f86435c3c5873d287e3d140b58d612c8210f422081bb9f8a3f2c26190d4811b00ec04785ad174660dc8d7888e80773f1c047803b1bf218940468fc107323f140e58f4503823bfc0f285ad034e03a410b878f102a1e1c21781bb09e6172427284791f8506ee0468fc107323f1401d8df903963d140e08eff03ca023c2d681a701d2085c3c5873b306e35843c487730aba5f340dd44f3897212d47e684f31f8518960468fc107323f1401d8df903963d140e08eff03ca023c2d681a701d2085c3c788150f0e11dc7e394b1085e139425c8fcd09e7194c251d2451f690e660468fc1007637e40e58f4503823bfc0f2808f034e16b41cc8d61006a038410b878b0e76018c1e2c4371f8d0e6601d8df903823bfc0e981a7011e0004261844f02c23af427c81090b5a335c24a84a31f8616fc7e4855f09763572046c03b1bf20004046849f078906ce44f8d60811b000404698931ac1023601d8df903963d140e08eff03ca023c2d681a71f8a03a410b878f102a1e2c39d81d30b1a000402f808d22fa5f5c7c0913b2aaa06c41aa8e6f089219220d8c477092e4144272408d83663f1201dc08f034e16b401d8fc1036235841cc8f45011a3f140d983c381b25904312873d1f921e344da408d87863bfc0e183991e8a06c46b0803b1f82023c7e381a7000202341e2c4472665023601780d919ae11dc24e808d0b7e1d247e4878d2eb10f0e1cc8f450362358401780d9010a023c2c681a70b5a00040be943f03ba1e2c3c4870f0e761d14b20808d085a11dc748858d0ba90e66112808e85a73f146b081b3887a3f1a0d8c3990366023c01d8fc10002081c0d885ce8377058475e41b18896150c0d841b380763f0409ec00108aa05840b581b0807700ec06c80db0732358201dc03b1f8d02ee261916c807704f475e803b12a23bfc04785ad086e590439e878d287e13ca01dc1bb1e8a04f475e803b034e023c2d680bb08ee02343a4878d042e07ac2b740bb83763d1401d81a7011e16b40d9808d0e861d243f8878d042e02ec0f58fc927b663247e141b3890611fc7e281b31f8504f601d81a7027a1d24918808d1f8a) (ReplayFast.packedGroup 6 0x529c0d0801902364ad40514013810a3f147e380371bf200247e484cb0ae64f947e0842f007639ac292803f0402000404180d5015a3af408292130eb61d8c3d287f90b9211dc1fb8013022e11140de8f450b6a376a08bc313072e0b2415d8fb4815b00247e480371bf200ecbab81bd02f600dc6fc80091f925d5c0e38573034a020c02183db207900260428fc5006e37e47e3845d007639ac2d781bb015a0acc0de8f4503d60f6c07482170f161f0cbaf8ebd03fe045c0048fc1092e0f0c0418001049a0352004c0e90b5e07ac10b878b0ebe1e1c041845d007639ac00092130012002c1e1859d04e90ace05680371bf211740428fc50376010c7e385af0b2a00ec735927d092e12647e0945f0a4a287c2e68725140a288c4db83470c763ee48f18fca815b00dc6fc845d010a3f140dd8fc70b5e12dc01d8e6b034e49f423b84971f8200fc292842f015a139440887f7104a0ffc4f8855a815b02147e28fc7006e37e40d3845d037649f424b8fc1085e00ec735803f08ee452c2d784b702fa02b405580e901d63d147dc816505da455475e8fb51f0208c46268509105506ee6b080e50171021601b8df908ba000466b8495010a3f240dd81a724fa535c6b080b901c603847dc8f450ce20bfc2e19504837706ec2ba8cd7000200dc6fc80851f9212547e382b32dbe07e493e96151e8a35847a18fc0856706ec2b6803b2632335c00080371bf202147e4849509823f1c22e8e6b227a0acc93e80a529ae5854ac48d61017200647e0833f01c606742928a231f720eb4338955526910ace0dd8cd7000200dc6fc80851f921254041845d037a59347a281eb07b609346b080e10171093618980432e3a00ac16782bf045a1f847da82b72d120e820ddc0371bf212542e44085892a15cc10082b32ea6009c00e85e7038e444c0538671258616fc8b140379f8e00ec7358001010a00dc0dd8f4501b606bc2b780111f920c6c77f85730402425489e8fc10a4a093475e95f50b5a50da126c5732eae09340d283af24fe30ba18dc1bb1e8a15bc7e4803b1cd606bc0088fc7020e0794185820301ce1d7c909831b1f821e2484a877313e9039e3c580e6837711740dd841f1f9235847e3803b07323bfc1dc8011034e5d5c0bb43b98b8a50da1ccc3db01b200ec73581ad1dde0e641dc8fc083773f1c01d8e6b0002335c1ed84611f82149433f844f212e61541ea81651d7a189477f81bb28cd18962f0808303f2445431290a705925c4233fc4611f821324042803b1cd6335c7e280110906069c0d68eff03f2059475e86350cfe3f249ed85731d5a16aa33fc0df096e0f2a31ac3db0992436431294a72eb6067a312c7d70106009400c811b175d18468598fc88ae3059475e456f88ba107c01d8e6b006e3f1c00080db03d606bc2d8923b002211dc227985487ab00ec7358fc7000261542478fc10a4a11dc1ed84c921b211741ea8fc92eb613f42d6841f02ca612c7a2441f9ac2036405c43d58aba00ec73585430ae63af477f81ed27c10c567e3803b1cd612542e4931930ae111c226844f1f823f2c6b0852501c63ee41aa8f811aa617c455740b99f8e3f0c01d8e6b1ac200c405c8fc5087a16bc031873d104e0f0c18a92c11f810f0e2648fc2862b3f1c05c8fc50b5e358421e84b7007639ac01880630e822054272847727c61574169cd611f8e3f1421e803b1cd600c40318737106e16bc25b97c281733f1c6b08001098202e427d803b1cd600c40008477092a123c6fc8fc1086e15e40d381af035a3d14a828efe8173358400080b9088e527205cc5ad1f8e00ec73580311f8210dc2929514802302e47dc856f1ac2004420f805505a6487444640b98ade0b4c2b78d610022107c02a803b1cd602e40838eff00fe041475e800902063f1406f8037000215e4b20847708fa1cec7e183d52de60acc11b8fc91f6a12dc1e18f45062a3f340fb91cc883f02140008f81083e0b3c72982d9266a3ee220fcfc5007639ac01b841f0172041475e81651e8a3f1c2da81e924ed107e20f8d6105a6223205cc03b1cd600dc00880b9077215bc6b096410e72447c097851f111a0b3c2bc84770eaa107e16780850002107c99a8e528adf118400844f787aa51ec2e440b9802200ec73580371f8a3f1c7e1847d01723584230c001312502e621e857880233f147e08011085e3f1a008cfc51f8200ec7358fc724621d1c3af80df0a4a484c00880b888ab150c0ba4399807639ac01b96410af211dc2e482b30aba0e6477f441f9ac23e047dc93f92cfd104624b8001252a00eca34849707aa013c20b43c3807639ac0d785b307850ee62168001082256041dc4411885a0f54000841f0b9215b4208949d1f89104626a842d00760b4c98380490821107e2168001091e560416943cb80ea00ec7358001020a07d4894948106261d9c134874528d63d121dccd61077210b41e5848f05a50f2e2e494bf081d0ee621680011f8e10f47e29095091e15ccb4c84f6873300ec73581ad020e1cdc3b881ef030d0936aa6988d034904b60f3803b1cd6041402d81af01b600dc03d800119aa520c30887670f86435c2d68745223e1e2ca35812f025a11dc23f851f1f82012422a841109ee0f2c7e4824d00290c6e01d8e6b0352041c7e3831b242635841cc8fc081cf0004260803b1cd61dd48fd80e71f7247148e340e783ca))) (q (ReplayFast.packedGroup 6 0xfc0308f4500f603a43958767018103a60048fc3079a11fc01d8e6b0a4a00fc08b83fd020a01847a2824f026203a43ad4117807639ac0308f450fe603a612b80c1aebe1842057c0611e8a00247e1803b1cd600c40728e1100c63f043a0881509ca11dc23e94d51bf1029e03090b31e89018603080a71bf202bc7e0804f018200ec1e994de815f030403080a71bf202bc7e285b300123f0c7088e16818302bc0308fc50b6603a40048fc3097600ec735842d01823f0401f83cd08f2139440887f72eaa3f1a060c42d00c2029c6fc80af1f8a16cc0f580091f8601ec01d8e6b0002112c6b08059025e13cc0d39294816311fca30406180c200247e181171f8202bc25d81eb00f63f1c0608d6121263f1c08b8fc100123f0c01d8e6b0a4a02bc0588eff030601ec25d81eb00c203046b0830b025a1574aa681a510c6061c21a8fcb075e081ca62927e830f02bc7e385b1187a5c34a778b031881060e0048fc300f6045c7e080af097607ac03080c10fc904b608b8fc1015e3f1c01d8e6b0a4a16c40968821030610b42a941839f8e00247e180af022e3f0425d83cd000234cc41c880108be130c8e5412d80123f0c05788371a6502c608381a90abe484ca31957e80c30184103803b02f5018622780611d7a00ec73580b1020e3bfc0ff81d081635cf40308ebd06323ee404081bb00123f0c05784bb007639ac3b5835d03fe16b477f81a9239101860048fc3007639aca4180611ac204b4c178df880c3435c39e87c30f1602c4189803b1cd6045c7e0803f015e07ac000806300c210b426184fd0b5a061c10c4117815e07ac01d8e6b022e062475e94830f86435c3c5873d03060c4c0588215113e35840c38060830702bc0c48ebd007639ac0828183085a00247e184bb03d601ec894948901c23ee4ad08d608313045c44f8d6103123bfc03f81ff03663f1a0e8c07f00020c4c06a84c703770c9c7e641b380b200247e180af097607ac03d80010b62130c2ce91de834311047e341899ac2038401d8e6b00b2045c0048fc3015e12ec0f5807b0abe1fecabf91230ee2479c3c38313042a061e19d91ef1f71060e7e38117015e07ac01d8e6b0b6206cc097c0311922456ca7b4117807639ac0d381af2c2a37e2073c059222e3242057cfc9040e02ba060c059086e038488b81b08173041c77f40af80761152054d3d11bf1029e01d8e6b035e0042042c70300021a543458fb917be3f3201bc0cf1f8a35840728059000207cc01b80c1238a62ac7da40379f9648bc7e24009807600dc6fc80af008600247e08497089613da004c0a9034e0f6c26480af00123bfc0428fc903e200ec7358107006e37e47e392130eb6095c3b8975f030e3af42ae8475092a3f1479b80a6815300dc6fc80af008602147e480091dfe3f1c01d8e6b0002029424a84971f8a3f0421785af0a4a154c01d8e6b020e208c410911f04ae484cbaf81a9015102be0428fc9006e37e422e80b9037604ba042c03b010a02b62a1817681533af4053c1651e89021605380371bf202a404f80a1007639ac7e384971f82149401f84951f8a10bca2f8477010a002477f810707b602b47c080af242628443b184510ff23f2c2f883fe815f3f14057845123c652d492440af807639ac7c08fc71f821494a2f8fcb0be22fb40c190eb18c102b605380371bf202a405084951f8a00048aa90c524b23ee2054c267007600dc6fc80a7092e517c7e080011cd6002477f810708ee12547e280a90146069c0738f451f8e484c3b0873d306e358401f842f0a4a1d8c3fc83f7079e0ffc3ad87710b2a117466a8f810be6422c0c3816503da3af2054c03b1cd63f1c292803f085e010c0268d611f0260dc39c87f5223e0ffcacd94e4814f132c01d8e6b00123bfc08380371bf23f1c00080ad1f82045c05480a72e3a069c00e8d6124263bbc23a875b015e15749194117807639ac0568fc1007e132c0048eff006e37e47e38001059e045c00e8043009a11d46b08f810aba10dcb4a8f4512e60c4c15f8fb504620adc3d4873b306e018c097c3151f89045e0568fc1007639ac0048eff020e00dc6fc8fc7000202940d392130eb6039c7a281d1022d039e01d8e6b1f8e002477f810724261d7c0f28f371f8a039c101830a822f069c77f803b000232dc4b982bf094502b601b84111bf1021600480371bf23f1c01d8e6b0002045c04285250159045e00480371bf200ec7358001007e02b67e0849715e24d4a042c397007639ac0048eff020e00dc6fc8001015a3d1408b87750e761d7c042812f1f82069cc364085800225cc04284cb007639ac0048eff020e00dc6fc8fc72426069c0c48d61306e3f1424a85c509f506260418043229649f415e84692bfe437a08bc0850aba0e5c01d8e6b00123bfc08381ef031102161cb84cb00123bfc01b8df91f8e00ec735800127ca3f0401f8525015a3d140428972815b041c0d4946523f5021601d8e6b1f8e00dc6fc84cb27ca3f04292803f072e002477f810706260b247da8085025e1d6c3d28117057208b411882cf21fa3e02042c0371bf200040d38085014a0074bc54085807639ac00480371bf20b247da8fc709964f947e085250106517c23580850d8257fc6d68043013e01347dc8f8127f20b4451e408585920eaa009c01906d24bf40514009806e37e400080091f9215cc1008013034e) (q (ReplayFast.packedGroup 6 0x1c3c386835083eb1b3c333889283e307c4335825d068a0b9c36787c906ea06bcb2a41f18cd626020f7c66719d107b61a0825105f257ba0f2cbf9167624bc53d41d987de19a431b8259289a382a0e8c98d10a621a442890770cc619dc41e940707765dec34c41cf8d2243220ddc92f1575043e0878ae483671c1c95f87ef09aa0f2410397a08343162c9e64189902e4a8a0c3d6f923e106167e988412869060e09491ec82633c748df8f60825f1c6c1d183a706d25fd2096d7dd149228cc12e8a6c822f52b42b1821122c9043e12a8bc2820f144429d40e982663332073c5a725bd03965d0974a81831b343678b248173140c46b40af8a062c5a056c593076202849028b088153026c18640a78b165552047cd83053a3ff2046cb6918c624bc55640878cc610dc21e980680c331947c8866318c500f636787de80770d141a08a4c802b005401d80611759005643a80871eea018401d956504ce0d347cc8ffb22ca0e541bb8015007a023c0548ec9011a05bc0538e7c811b099c7fd80a91d923e641298d791a9e0a240708377015a023403140ad84ce3e6421e85510a9e4afc2b1910127d61bca054c38102d2353a053c2070bfa051443d81730eda017c88d86d50de239044438ad70f42092c15683230505023e77c977c811b1cdc12b91a4807b01841a68f750076099c7cc91650f4e0f2200ac2671f3200541e487e911061bc436b8b192c9e2df200ac377011a00545618ef9160100561338f99002a2c641288b7c802b3fec6bc816f1cfa05a4764887b21ae041402d82671f3200f436b8d93110e21fc3d082ad04e6390456b890125220db400a8e150bba4f44b8e872f080e1414880408d840e3fec1338f9900be016401980e1011a05cc764812103ce023c138935b1fc201e418f80a701522b5c5be86670dae4c949918679087a039a054c23104a22c6436b8d9328aa221c6e386ab10ba180a053cac31df2225c36b86792649023e02f8d4f28ea3efa046c377070257e47df40879eea01841a680870c86404a043cf7500c20d342118649202502162c5858d067d01865e8803b807601847818a4680c30d34466826723723e4c1ca803b1d82265cab2870705be4e3c03087ef0f721f3c1588c0128ee0b9c1ba8361035e0e8c1d79105145900ee13388cd2372441c76095650076021c466834d011a02148c38a5c810b16b4216918716a224944938084811b2b6c0c28a46810f233413391b9069a441c01d85ad085a3b04ab28b1b158a26944d18c35010b1c1c16f9121257e1fbc3d187b9063e12e426a9477055e0b9c99e81e923be021c073403b84ce23348dc9107085a3b04ab2870710f2018404287ef0f461ee43e7873316362dfc5628c7328ee0abc17383751176084401d4085919a46e476095650e0e21e4866918700c21fbc3d187b90e66297456d8b7b28ee0abc173906f04224952030ca9116a224bc61a403b806215e201bcd391de20a7477a4011871e09b4b0640098192080408f802a800300040568fc8800300047e08011088e3f140048fc3006e11f46fc804f08ee01847a294971dfe02a46b080e50abe0b4a01bc0a91ac20044216803b1cd600c40008fc1088e3f1407280630e8220540048fc3096a11247e58fc700c23d1427285af1f9207f404240019f8e0044216803b1cd602a46b0803100c23d140048fc319ae0f3429284a11f8a130c2268fcb07f63e0400087392c82019c26c8df91cde073c91a835503b24ae2000c03b1cd63f1c29280a91ac200247e183cd002200c421684a11f8a11347e583fb1f0201847a280010fea447c1fb847708fe37e4ac481a7037a02e49094011815235840088fc1078a00447e080a900123f0c01d8e6b00023f1c984852502ee151c01b8477011a11e490f8fc4811b3aac6ad8c40806f00ec0088e6b1f823f1c29280a902ee054cc2980091f8602b47e484bb079a358401880611e8a0fdc3f987f90fe21d0422f8e692c82157477f94951bf100460538011011a3f140048fc3006e55847e684bd07a602a46b08fc7087a02b47e485af187202bc87b808e815b02a401d80ac814f02a46b0808d1f8a03940048fc3006e55847e684bd007639ac01884771f8e10f40318741102a13942d780ad1f91004604680611e8a002401d8e6b24e64e540538df90022069c0d68da11b663bfa053c03b272a013c8c7408d8002130c27c8cd7000203046fc84c300123f0c01b95611f9a12f40308f45007639ac23b849b093a023475e85430a7e3f242bb84fd0b5a170c0538eff037e5532053c107035a4722046c001018237e426180091f8600dcab08fcd097a02340538fc8811b02a46b080d9007639ac01881f50796520477f8767035a611201bc0a91ac200047e580371f8a023475e80c11bf2068401d8e6b0152358416b96408183127c999408d89863f2c381803b1cd602a46b0803100c23d140048fc300f600040fd854323d63f2418984bb03ee02343b58fb91cde038c6e2408d821e3f2201bcfcb00c23d1401b8ebd03f6023201bc0a91ac23f2c21f803b1cd600c407280630e6e095c39d84d50e0601847a280012902480c0fa8eff1f92133c01b8268815311847e380a91f8a00247e1803b1cd63f0401f83cd085e11e429283f7225e1fca054c89f00c23d142b88fc71f82113c00091e91f0202a401d8e6b020a016c0048fc3079a) (ReplayFast.packedGroup 6 0xb7cb3494768a771eccb564537a59a249a299d303254d143e40493748a0b2f944c18669134913de30596ce89e7094447144db8dda05aa20dc62d1f110f7e376801487b3199c56b43b9a54a22ca0afc3b90495026604c808302d614449829617272a512405180390a1a1b4c0af86e70bc23a2427b841a82bf02640bf87d6813305ac339939507b201f404c815f0b46169406a82c7117d057e0b59449093e19cc9ca817f0a1a173c0af8549217e1b9c76143d982d619cc01c85890da612b42df858902d619cc2569617289205fc05180390a1a231ca70867315ba0b4c495865d0586041a0b5c4f302fe2be40bf84f307b205ac09083df21ee028ca248c1d02da25d426d89f1049e172499b8a4f0aa2315a1ecc0a3072a0f6226dd5651d8e141426d8ba68a0b092c5df850518b1136e26d85972d5e0eec5dc44db8a1e2e7c4f68bab042219a426d450f877630645a885058cd2586a1ecc4f302fe028c28295c32b8a0f64287879b2d95143e4f8879b30f9141628284f307be43dc0bf944912ea1724287853309ea293a299ca1d1832084462c450f92ea04fc87b833f0a131364135450589e605fc05185050a12093c4f88ba68a1305fcae2944909ea143a282c3df1bd213cc0bf8f5b0a123d7423e85050a1f3d7457c8f59085e3d7a284c17f27f613d2282c24f13e230ea279c17f261243dc98c80a307a617242098055067e29ccb6543df8a0a05fc57c80a321ee14142798db124fa05e409b8daf018e012c03e817f00721434369853312ea1c5c2a38f3f0b9200ac213842b244a0f7c3cd44f3814643dc6d780c31b6e49f40bf80390a1a058c284944912ea36e486e963d2f121b9c1d284f3162114260bf8af88a0b01f40bf9309003e486c02783d3005513e607f84f50ce62fda27bd0c705cf17a417344f38c8e3562278d19b06211396321845a89b300a4265417f814605fc03f808309c905fe0bf8975247a143426c84cb0a6d1366833817f24ba1c5c286941f21ee48f401c8e251d5e0b0c20e8f7a82ff1434a0f90f7247a028c20184d90e1a16242c18531099613c40bf84f3180e434a279c17302ea115c89b44f182a6553401596f309cb41a4495417f884613642c18671080648f485f817f0b92108415f86850cad132e33885e90995136633884030a1a507c91e9307026e0b4c26c8a2f005602040bf44d98ce2100c87b923d00721b4c16187e10cba05fc238850f0dce427a265c2c302fd109601595ff3019050628686a68147028c1b183650282109404183db005510960a080a306c60d9433886c10cba02040158425084e457a205c083210d050609f81408643198c4364141a632028c1b0832102821b042868da5272a19c401c85c90cae19d498480550816013cab0833f06220ae462e8c49066e559434d417f8cb205fc32e4141802e19c401c926901360504add91ff05fe34fa190c0a306ca0d8c33880390642389401583d326110c86051836304d5052e00c80552b765f9c0cf40a386424f242f486710dd600e428686d302ae4c2487b814b0146102c1358e250fd50c8637593c9026e179c2f486710072143436982091c4a31b20cbc727032d028e012801904d61124b0f80250032108c05183651141028e147935b018a0cac05183210029131e14c8fa2894735942da8d4489433d3c450449b8e1a1c3c6e04499a0ce493a23ccd991fae0a748054469847208dcac244618b6238a222ad79f29ce0c22222cda70d5214aa20fc40f082a013c4f4441bad5257fc1b5441184b2094458243fdad1e2cfa1fdd06d29ba56121eac51520e9028e05180a5007247421e7c4d11d61007e00f97ac8797198cb0d43c5965604a44f543c3845213c4bd943b9a2d607921d0d4411af90e66b108a40871f1c1c726836d8f9e61821aed16903c90d56907824a86a324bc15e40eb9c1e03ac06e8d1e803f009400f84051b410cee53b8d228647138c33193bf27790c7e1d892ae863718b4a06403d8cce00f218ac70b21f609ea181c303272d0c363928d2a827b07a409e40a9876202a2185c3931ed50bfe3389140829717840a540cd8726033205ec0f3017906c621b81b08227044ca6940b58d0202d217cc6711705096e025825a85cf19c457d42df8cce4b4216bc5e708350b4e2f0864a857b2a0c15e82b307264bfc1b08a74857b298c54142bb8e1a174a15cd3070e1a219215bc6650d9246c2159c24f12da198c54e42ad806627e48ba42838d9e4ec4128953884eb2f448b7425586ce22b2127cc0b049e0eec5d2424f849e0952136c039014d095613697b721820952136cc4716b609541b08893106609b41088a1513fa5d24621817d26de43dc61f426d96b621343f394131531093e1278255876e2f72127c24f284a312a129c3470365093e1b086d517a245dc95a97b684333ec404641d184322dea0c2c18503a102be40c882d015d09361db81e484972d2c12583bb1651092e04390c12e15021e0438b7915aa295c6b48b76810f08645bd8087049e2d62043c2530bc22ddc31791cf169608645bd8ad514ae0d342b18267049a3e5c7c980870dfa0abc125879f0e323fba129cb770d962d2c56a867504a62d643178ee684a708645bd824f8c8209368e78b7714ae0d342b182671709092e52b8ad516ee158c157879f10a659c49d48b611726023210cc9f116ed085e3318efc83f7)))) (q (q (ReplayFast.packedGroup 6 0x1dc03d8079129e3c1c8cc890911b2094477b418f87263c5a04ac18f0129003e00781a5012b025449d41a5801e063e1db8576801f002c05b800f0af102de00588f7127601dc03c80b6801f002c0c79085001e50dc03b8345072617dc78782432ded063e005807700f2063c47b80b71275063e0079437076e15d403b807907263c1205bc90d21ea094446e4095878224b2013d30f12a5003e013800f016e063c04a81c1037a0c2a0c9cf4d1fc9063e05b8471012902de1dd91a0812b24b41db8928804f003c00586530c9a195401380950ae2063c0de8acb016e23ac7aa837f0b6a418a05bc1c70c9a1b440e4871d0ca6195437e80b6831f002c3298027012a01d471f8e310d1e0d347094095804e19543268653001e13042fc80751c7e002c842818f1d76384c3468e3d089a13d404a84fc831f1a2408e8677090d04763709522804f1c8401340b7837a0704b7481752e3a36a40d240278ca6003c2b880b7037a17e401385b30b62417a05bc5710ca601d405b8e350b5e38ea05bc00f0dc601d42b886550ca602dc6f9911503f230bca598da9034a152205bc65300ea16c471d4095818a36a4aad40279ee616bc7bc400f804e194c013800b00ee01d43268655001e378479a85f91e522b2c3478f14801f009c005800f012a0ca493540ab892a4aca04ac0950bf201dc03a8de51bc61a346ea409580ee01d404a85f91b9a377c2d88570812b002c26085f92a921904170400f804e1954326800b00ee01d404a8ddd1e5a15c45658f110d1a3cac0558eeb01de072c0078e4f10c63c7c793852515de0d144ab40ab80ee16c47934095804e195400585710b66137c055809512a6165c6d4895c815723e46d4859711f9025603a80790aa5009e03b80792c4e3c342fc8f091e1616bc2b8400b80f6009c03a80950016063c716400b823a002c0c98095004e01ec03a894f034a372403c8e051d6202ac05b807b00ea17f430b91bd1bf5063e100818e823b002c0c98095004e0804338807500f601e4702894f01a2444c08e92b10da20cc4328950e8663253c0d290bf0cad009e005802708ce1722013c1930016025427c83310762589c28d85c9276a468c8898027022242944ce84748a370cb48a64331812a080419844f98dc6064c00586530da213e428d92b129665daa28dc201012a01dc03a851c89f30804329809500ee01d427c851b0a3b37843908de48a370ec4a5787e1012a01cc0fc818b294200ac028908289f3002c2e442018016025427c820103fa253c5b785c889f3002cb1d4193832613e40c6821d16dd13e604a81930762164c27c8b6f03be01dc03a816d1bad13e6838819309f20b249da850f865a2f2227cc191012a064c1d886d12ee619bc27c94231bde4284029831489f301cc0c884ef14e6164c24784f90fa1134e1c98e188327025403a807b032601e41628e048327002c04a819288e301d403c83931c010cc603a80791c1a1c8470441939abe2f24327918a831f1c84715400ba1ca43dc005809508e2063c0c98673076201cc03d807500f211b49dd851d2746381419897330ed60b0c277831120ce42a2238c46d129d002e2c38095076214ec126800b03ba17fc4a7807700ea137c2388e491bb9002e03d851b012a01d42698ded24e2143c00544d3840e064c04a84d30a3750dc00544d38b0e0ec40f0807b00ea01cc03c8e050586134c28cc13b0055134e00e85e7084e134a287c57300ea01ec03c80951c0a0afc2c38ea10762146a005c5150dc6064c87b809507621b440d3807300ea5b24239850f1a7e0bfc15f97392992493c005800c8a1f161c7508515012a064c03980c52d4611cc338858707621b4428d813b0a3213c416187e10b960c3c37094c885ef143c987409581420bdc04a857100f601d42ea4095812a132e1d8898885ef02542c384cb0b9a0284872853b01420bdc26f85fe85ef0ec4368807700f601e47918f0905ee0bb432993ff1e223cb43468f190dfa3caa2e6c5f9107d14ee03b807912a624ec33292bb1219132e8728570812b14ec38584cb0b9a063c0c9809501360b4c32b865d05861b7c28c45cd814201ec03a85cd0ae217562ea880325c6254c2ffc3b7128117562ea895d0bbb0edc4a245d5a1e6174e03b807b25dd1736265853b0e16026c0c885a785a61e6a265c4cb0a7650dc385809b0142169cb26851908e20b4c11c92ec8b4f02842e444cb8a761c2c039856f099515c612689628adf025404d80a121ca06340c882c52952039426c82d31cc9132e039853b286e1c2c04d80a10ade132c38582d68adf06f40e08095013615bc23981a52e0915be039853b286e1c2c04d80a1099715bc65384cb0a32034c23a44cb812a028426587e1031e11c48ec85ca8adf06f40e4809b07621b4416182ed0caa00ac83e811b0d8a1bdc37286e10df241b46f596b88a770724368831e839b5e940e6400b8156002c03a80791a32381c3ae8e0285c3121c03b807500f2374c4a790850ca637446f285ff089a378a0e6c53b121a0b8447896ad0ade073448b453b8ae214ea2cec07500f20b7a2b8c3af284a15c447b8579876e23d22b8c07700ea01e42b88577927615d61dd8928839b563c1d7858d0e4a4c1ca2481cd03a6070c2ea9095129d15c695390f50fb209443da82df11b915be366856d80ea01e416f866720fd156e3da82de8aa7) (q (ReplayFast.packedGroup 6 0x1f54953800f0f8e01dc47a80432b22028c49440438faa4a9c039804304b2236203bc7d50f6201d403c82e5008501ce03983df001501ce3e38073058a01dc53b90550492415c1b74077801e136c005400f80ee003c4c54077813a02dc416800b00ee01ec94e811b031e27c44ca418f97ca1f5400589f10085046e03d8077105a4a743ea877d00ea25ec48a92a7259a250487288c0816f1ec40138075016e046c47d93b311bd046e05b87b1004e01d403c811b05ca4ecc469411b91f223c403d8077105a4a7447e87d50efa01d495392cd11ea15f445840b78f62009c03a8079016d02763d8802700ea01e4007809d016f0b7c480409d80f601dc416898b253a11dc3ea80b70492027205bc00b067e26548728042813b24840058bd1056d025604a89f12716239204ac6d50015010e49092a7128d009e4b2800f93e2002e02188dd00862434005892d004e23dc03a8f668017003c005807700ea02540db8121036a081c1854095808624343c18027008607d447b4043804e010c467800b004e010c04e809511fd02760078043004e50941dd88f28087010c04e83bb120d02760058027001e01d403c82df0f6e1e0c9528043010f5094043400b801622cc00588bd0d9e009c2b688b0812b4a9410887830fda504a013c027012a027405b89630236023405181c68237264c03b807b00ea4a7441a8785259a092a05bc095016e25744ca811b075a177208dc0950ce2003c39286d1255e029c2c4897b031e261a05bc00f0e4a0274368807700f602dc08d8039255e1624844898a823701dc03d80750d9619a40c6889111261e148798809036a159424482070b2a13542e740b7823620d43c280390ce2003c03b8075014e02dc9668914823701dc03d929d007202de338800f0e4a1b4495780a70b1225e204ec00b013902ae33a8bc8804f002c013809d917a0eec45a90c10139009e03b807b004e4a943bd90f325de1e1404a81391329009e01c809500e601dc03d8075121a25749778831106a201c3c287dd259a06dc9538957024224ec013840528be11a41734095801e1b440058073016e02542c28be508da1454697883f25f6428c98c811b0b2a009400c8957175e1b3424389650cee1b6c3318734812b02dc0558953261e19944038094831f01ec03a866907e64c7c711418d8d963b3205bc0ab016e4a941db8781100e1e1403d807525c604e44bf8be5128d04e63659470816f02ac005807b00ea02745f288c1118a1b2c33490c325c502ae338800f0da2002c03b8075015622f44b187250b024b7449d890d254e1f6c3c192cd12ae572498c40ab8ce2003c00580ab075a2f9405b897d133619a446186cb00ee01ec03a88790e0e201c3c2848b036e0f941f981211412023205bc5812aa902ae00783b709d6079204ec00b11720edc45e409588322432007c09512d6002c465807700ea01e400789050cce0b7c3db87b50f0606dc09093191c462642007c09512d6027400785050155003e97c80950016232c03b8075036e048498c800e813b1b3c49340958016232c4b5807700ea266404a92a5133e06dc090809d272a264204ec00b119601dc03a8537012b25ac03b807b00ea01e43c0877b0f6a43cc16f929d120a26442e98099133d003e29b89908017002c04e899912d6003c48280950f5e43cc03b807b0ada1a842b340958016003c482859d12d5003e05b90e50016003c4c180b700e601ec03a8999012a20c440382c509b226940c686690136122c1f783f312ee04e44c8418d812a43cc005800f130601d403c8c950415003e05b800b0072003c4b580a1134a06344cc8095105e20c442a87331abe09244768663265e595c76c8486831b0284039819521da2dbc4a79627043e119481740b7801625ac055c3b712990256007800b00ee01ec94e80991321003e005899f124e02744cc85d3106a1f7400792a71299003e0058095120a003c8608936813b002c04a8905013a43944a6409d801625ac49386cf012a241403b8079254e14cc87a87d50fa6048412487e71702082c4c140958016249c005896b00871b3c2b6400f80160eec4b5400b839a003c05b81c7001602dc0d2800f00860eec03b807b11e602544834043877624c2007c043001e50dc1c99720801f01ec03a84d3013a003c02187b301560b2405b800b075e1b4403d81c9037a1c740fd83931eb60f1c7f9404380ee01ec0c7807700ea010c1c98dd680870634368800f06c21b941f1809d059601cc01580ab00865fa20c6c0ab001e064489240ab801e0694055839300ee01ec03a8f171c3206341c240ab801e027416580730da20d8437283e30caa5aa428c409d801e002c0d2839306c20ebc1d481910dca1b4403d807500f23f8c70083e32dfa06f47f382011f1602ac04e8f87032502ae03c8f8b00f63f8c03a8e010156064e0c988ff09e6092a100c0790da20d84372807b1fc60f8c03a8e0100e6013401582352e19069600789fd001e002c2be80b7034a071e1dd8932834b069447888f90d9e0bda0d2c07b00ea01e40d2866705be1edc40492e3083224520d2c07500f2156a05bc00b001e23dc4b180b712ba15f44a9866d29e2243205bc963001623dc486807700f602560fa883325dd003e05b83b7012a1b94007800b00f601d403c88f5034a0e4c70c8fe3037a42147ad8389078e090cb7b8ff2834b) (ReplayFast.packedGroup 6 0xd7608c87150e2208d420c42d1859e099c08c8cef199e0b44671434f86ba0d3c040860f0c2e342c3478d1486bb04641a7860f19dd0d3e08c834f010233ac345861719e10d3e040868d0d2a185c68640818102108c1a7408187c602021a7d82701010c6608c87150da21c441888014855b0ab41bb96768397185c97080290855019e2168066810302040e586d13091072e6428d0f08461c4c38a87090e22093c1c483d900a605960998caa810302041d4985b190a333c08c8cef1a1e42741c48165079e0d3c6714165823232146778ccf1a26345407182a300660c640fb84bf02c902063598711010213141d48119213a0d74c2d8d03190a33bc66780e305460dfc07e90b323b6171427d842d08ee019439c87450fea517464d85f91a0e0f341fb87130e2a1c243888d0f0a4a32ac0e58b8a86ff0464c2d8cef190a0ea466782a301c64274681835d0da233041bf873f0e6244fc167801486ff01940d8837e86bb0d7463f804118ed0ea61dc83a887cf0464150829f18f50ea61d486d1158e108c1f343a987ce0ea438987150e121c442268c85083e32ac08c8cef02c632bcbfc8cdd053a512a20fc3e7089a5b1a20cc8ad04cd0f9e656824f07c632141c4837e87c71b444b643a987520ee467943d98da6111c8c743b980aa046438a86d30e22099c833826b082e127c27843a984921b441338c7d0752612467e4281853a0c5c14097508753046467282cf0da21b4c1549289132e1ce4348874517a22b1455983f30f7a2aa443b89c1014232621c4c441086e340a1bfcd010872343a1aec03500663322193c6d117b504663688119064e1adc95a96cb13e261f2193c6d1072a099c66382cda2ca0eec09641198d6e046419588a0823342941bb835d0da247bc1a991f1299e035c1668423195a25b46608d0b19fa185c1c08d15195e12e41938118859b108c3688015059e1b4c127864912da342c64d8c8508662f5c68188a9059a32e21aec6d10c861b4456396770d661adc38882851141020604080830cb90d466858c85049e48242198d02857b03445f542b3857e5be48a6424f857a093c15942018b1a0802159d537056650941bf835d12260d4415986d105764572127c92f049d0d46127838906a2092a1c4ca9506ba0ea4127838926022d5c5a185030cc60edc59985970eae422c0be845d20d10ea61c4837f26020d745aa8acf16ae2d0c2cb824f0cd60ddc15987570726055c00b826714723ad41db919c87130e24127835104962d0c108838505790e2612782bd06fe24bc4eb8b43076e27f45994385a8261fbc09c437faa6e0d761a8824e867b2d4c12542b3856627c412742b396ba093c49782b28433092c10c8a26866328c45668d6f13850ca6040808324990bde124826885cf1eec3338b0a836b153c0da42e595460af2170c4ff0b710b7e2b18268856f4e6c9bb90b71c490a56ad3841e84df2f848a4426986ba092a121c1c71499087e5c58c0704d24bf2105cf3127b108061d7955483f7187c2ec8275110e217430041f5875e40f2044c25d011107ae3709776839b307c543892f168d072686486ad2329071e6f88b1e837b198c1ec41b78b6a504a0dac551011906961b0828b1141067e3768c6708362c320c9c54b1c8d063e5748b368017002c9114185801636f20bac00b1b8902fe00580be82cb002c8da413180164a1208dc00b268d0466005872c820b002c3ff40b7801609ba058c69519ed02b649c81e4813b536c22a4095868248e2044c66b230d01ee6308a250252306a03cc0c5018e5a6a03bcbf3240101aeb1b962915e501163228884802f199c1089654800f10b43ca4003a7a2387c00b80c301ae03e407b80f520563fec035807702c201140058f611d9e079c02d90310b6a387c67e8003034e04c46dc86350aba409425a847d000e1e243a8833d288d001e400874508be001ca61400383ce49dc8938003230901de00b806b01ea3d8407b80f927a2387c7418077052a4a343a387c300f2520c76740799c3e3a0c94687490f1a40ac818922703d6150c81a40779ff6387c022c2cf05b24eac8cb8fa0802f01e481a8071008a00b400c958127a201dc0d3801680ef407c74190310a4a387c67e807702ca3b3cbaf87671002447ca338f1d03f2067c31a855d204a11fc1e684bb08bd01de80f8e832062149470f8f61052a07ac2d8946124ee02c423b8e7b1ab60b3c81285c909865d945048c50802f01e4038804523d200b400e801727a201dc215811920623e8470f8cfb0bfa00040918ffb206a01ec7b0817503d616c40aa9277238a5c1a03dd55102ca0cb438f407980e201147419581203e47a47d0801d0032005c00d93d100f6133c03c85432dca22147bd8ecf02ea40c42fe8119020a5544112800124260c4ca7f8eb9045e1d6c12c943080f73a0c70f81a7052a06b40fe8f1d033e529c2b492732d3901e60058071008a3a0cac0901f23d23e84016801d002e006c2a196e51ef63b3c818811900b60414292921314420004508875b045e0f9c3944077834e56049e884b3203e387c26484c3204a40ac73d83cd293e48c203ac4f12f4d01ce00586630309010e09080ac804f1b34383400f96ca27840448ada8017002c00788810129003e0398043001e1df40138075049643dc1dc407580161bb404c407380861ec4013807500f20b7c478404380e6))) (q (ReplayFast.packedGroup 6 0xab61a38ff483f706ec1db91ad17e904661248118837706ec4f881fb176e0eec61341fb802a07ec61390c1055907ee00a8305049201ec84181bb03f60924331807b076209d4443873311022f4418d825916922dcc3ce83b7058a2ce218dca551f4e2a82182c1bb04ea221c399888110a62f4403d80150ce20c1418d8b4916e629542f08347141a198c34f86750bf6135432b83e52846172218dc31b03750c160dd84ab04e906363348e4d06da063213fd0f700f509b627390d083d7199c1f8862f1711076626e824e80f701ec0dd827f284a07640f58a69125e2eda0ecc3bb03b107ae0ec827f00f62dd4a1283bb164d07665a4827f00f630aca128b9706b20764127910b1852309ca078a8883b32d2413f807b185650945cb83591512309ca0781d903d630a20ecca89085a2d2413f807b185650945cb872512be281c13681d904b2078432286dd18221ef4451866f0b16073405384050786053c33a8ba10e4616547bf426d84da198c3338b1284db09b403d866318dd09b6330827f0cc619941368c5484670fc4127407b80f60c1413a83b7110622043648f910cc608cc8608bf4860b09d44408327060a281c0e68c8f184d0c9e4f88b70860b1bb400a80a300f509fe13f830516910a068dd884e84ff0a0413f82d1876e2ce2140c27f05020ab61db8bf485030edc4978a7884ff09fc7658281055a0b441dd8305951224bc61342d196922954108838516e10ab6140827f164e2e5c5da82ad14d106261d69585074e0d5c0be818906dd0ab66b787e703c22eda140ca0704fe0eec4f3427f84fe26e44ee892f144909fe140827f21822c4c4978a3e850309fc1b092b515a509fe13f824b1692005c3658b7084ff1b3c13f8c27002e31aa13fc92f03e22a22119c7bb27622c4a0d0c0650341078612c8910837731bc0dd8b7480f727c45db8ab716e20d6403d8b5f0bde0924090942d067d04ce4f883bb02660cfc5a68c150cca0924364880482cb0b2c1b383a2829f17a4012801b0fc241ec1d9413393e20eec50586d9026607345a683590252515431d8a8c8267163c91e824f0c72412c5a64119858a19c41d683a720ca357c2b7833e81d30eec61640b18e165e7cc0d4065823201942288065016205bc08c86d1179a03a208cc6d1195a25b40a7806502de03a607487130e2a1c24388816481d31b44074811912da343a08cccad01d303a4688811919da019409984590d1e3422099c0e91a220464676868d1a1d03a603280b101d205bc0b481710a161ac435b839104fd03a60f08133046603a403284511a1d08ce11980b100ca046436882ad19da3334152817105022a42156c13303c303a4032845101d208cc058806502321c4c38a87090da21c440b78c9f194632ac1528ac50be2112c65240e980ca046438a871103c2389c07441e1b0ca0192074c06527a20194058816f055a08cc389871503c20b4418280e904661b448dc43058232327c65182d900190b4612780650da21b4c58d8b0f139e0fc4c148ca4855b02c40b880648503046467683c7197d09fe03280b102d21b441824233846609fc2ca8675026641e2119c0b100ca1c4c38a87090da21c44119824f02de18e43248caa84672f44058823300ca1c4c38a87090e221144655427f8162019435886b502d21522119c16f00c902c603286d3046633dc058824f04fe10c4c148cf284ff1b1c058c0650bd6046467280b104670194227814f8da21924368814e81d710bc1274081878a2ec2032c2d10102046436882330bfa0194075827f18f633846698cb3229e44d439b8069085a532c3248cee84ff1b440758065046617f4168808102321c5438882ad04ce22b4116827f19660a0466d984d226a1cdc034842d29961924685428185020c66211824e85031b44216864917ad09fe119808106a103ae11982d10da203ac13f8c7907ce607c642427f8da20aa414e981f19b903ae08c82d104661b4466983e7303e33ba032c081023209fc133823723320b3c135805500ca33ac63d8c970502339a032c06504fe08dc135805504ce0b3c8cc82d1010203ac14e8cdb19263364140c48308664db2075c08100ca08cc1688c8318f20f9c18c406584fe4664040823704d601540168267059e08cc1688119064e03ac1a887110e2612c42fe86d3069e336c67f8317152610b403282810e7e1cc41dd8348869f1a54347834f1a061824682434f8ea61ce43a2926f1936182464e4327823233ac63d8c9719ce0e7c3a9427f84660464156827f064e33ba13fc119055a33141688cd3045e31ec0408cb30da20d3c11985fd0c9210b48fc8737226a09fc3049850855b08cc04082ad06a3320c34a83198d1e32143048c86855b08cc1688081055a336c34a868f19ba182466f42ad84661b44168834f055a00cc2fe8081309e44d439b9751085a532c3248d0b06321d4cb328d02855b020466586950d1e0ab4667434f869e0d4463b829d19850d461518a0e869f046463d8cc50532334a156c60919a108ce168808102321b443218ac7190a33bc6858cdd053a1a3c68a8351085a08cc3298d07069e0ab4667434f84ce46641678c9b1dd2463430c42338da22b1c321811919de0a7418b8cb319c608ccb3b8377314d0b4604081190e2a1b443888271069e190c563935b190a33bc68582d106ba333c18482a323722914521868f1361) (q (ReplayFast.packedGroup 6 0x153407387bb30fd039e87b83191805010e13a8881103243dc112808d031e010c073806b0842093c2a782228087093411290f7011a092c0fb827511021f543e38042849b10a40c74223ac96088a0c7d0f7044a063c18c824d00460694aa84319836a0c620c7c22521ee023412581f704ea22043ea87c71806010e0f2826902be0d6c12684710a46063c12c8fa7280a010c553424d844a092c0f290f7011a09d444087d50f8e2f44111841b262e093402183b71825088e11282e1043a088c0fb815709620d8460183a3304610a4bae42e1840e09d4444884b17a20b842ca81570dd64c74259d75b00d507de11290f7040e1c6c1d78039037e07dc20d818f096609361268af489672f44259418f883609d444087c717a21bb4c2f83b705be15340c741f784ea22043e3987f03ee2f4425884b385c2165496a859700d512c61268c2c88e356fc601987f0a9a0932196d4cf2f3a0afc19696f9290a607423843ed87da093a231c58308c512462488c34895708341354191a80601aa054c191058a169c3cd865b01521784bc744958d9e2242248d527002a0eec8608bc289170eb4ab744898a5e397a243c0390315120e275806a88ff45945308a8d149a58fc547447d8d9e5a3223acd3b0abe3612021d16922d60924021406580ca15ea15dc06505750c7e032831e88e30194604446980ca4262233c06509211196032854088c7019437a420980ca082222fc065255d11560328cf8889f0194310444780ca499a217c0650c19107e03291c088330194746440780ca2eba1fbc06512850fc6032977287cf0194a5c43e380ca3f721ecc06530ed0f3e0328462879b0194c5243c580ca5f3a1e1c0652d6d0ee603297da87530194847439f80ca51ca1c8c0652ed90e26032976886ff0194b9c436d80ca5b121aec06524c90d4603293c6869f0194b54432780ca5072191c0652aa50c2e032908c860b019496e42f380ca52ea16bc06522190b46032877884ff01949a6426d80ca4ca2106c065218d07ee03285be832701942e1418b80ca1c720adc0650d89054e42185ba82a34524b0d812c823f1074b6a407da1820052037c15302e205bc0c9806f02d201b4228844b089e01f42e78ab105ae4d9cb6a86ed002a16545e894eb0cea1f841358423007230c4450407d97a21bb403e8267023e57042a6959b2201047e7d28e671e823ebc29285b500c101f6860806504ea22043e38bd10dd6107401c815100fa508c15b96d500121fac29e801102be02340f283b730d5002603280252d8a056c00490be80fb019426c807d0a1200ac19f96c5023e062c0ad4151a1d601f403286710dd6107421080392eb65becb6a85a90bd2185406a826b02a20afc75741f78a9a0b7a0f5c0391805064e225930880fb01fc03e937703ae0cfa0a9c15303ee011c0b8816f26ee064c0f58266832709247c88bd104ea221c3d0805f03262f1433281fb14a221645a241938326294a0fdc06b09da173c2ca8275110220b492d845d089652c20fbc15300da05c403781f709da55ac2e785a50dda005479e81fb057e29dc65396d52f3a22820fdc6ed002a3cf410980d483ef3f6c7c841eb8a6a101c98c84d882a71bb402f806d02de054c00a8f3d0376101c179833e8377092c2a6827511021eec5b541538496153413a88870f422f4412486eb02a632340c9c859168d054e032817f0a1a482a08cc68f1b0502fe03281530a8e43fa057c58500d501ee4f8807780ee01ec5cd90f7026501ee1ef807700f604cc5ce8133126a1bb4162816b0a1a163c8328a772b7257fc95a407ba1ee01de1278077026627ac5958e37176101de03d81cd30fa153c97388810d9201dc76a884c80f740441ef987d004601ec2a78bb10c7204645af407ba5ce220403b83bb176101de40c90e500d642bc057976080d7019405f824f00ee309c0dd827f039a01ac03d84dd09c630446128c530e4a5dcc5e5831f15e607ac5a4406b80ee309c0c98c29017e093c317827f039a0fc42f0866315122d2412c820d03ee601c5e5833700d63ea483394a883ef01dc54480bf049e18bc331807b04b20834c038bcb066e3014035419380ee01ec0c9883d07ca57b40e64193817e093c1f8883c817f01dc0dd8193017e30a4320961e817f01dc6138193151218c4331895b0cee35a44528af3014607dc0e681fb18220fcc8d4883d10a612dc27084df10d21ae405f41fb80f601dc6138a891ad22bcc2ec86310cc61b2c86585f4832701dc613895b00f62e5c0c982cf03f619cc0508423185219dc30f807307ca09b41e08bcb0fa2172c5e441fb80ee309c0fd8c251822137c03d90f7039a0fcc41e8423185107ee0dd807b2f4a064e03b8af3172e2d2401e8a8880ef064c5b8819314aa0eec59386cb0c6201dc1db8b3921823b9c569407783260eec59381bb284a06ec0c9867716e601dc320824f0bc22954318834707762c9c125832316ce0edcae58b3880ef064c33b8b730cea2954318834700ee5d2c168419387760c9c0dd81930c3a587a0c9c1bb064e50940fd807b125e09fc331830b066e0d148c3824915562ad451f819313de093c550961f0c820c12185c1bb03f60c9c3dd83930fce0f2410381390f9e0c2c090837106ae4bfa1a4c66303c318c40f0834727790c9e0fd892f14d107ee1dd81fa8637189c12741fb83f62eda182c9e31571) (ReplayFast.packedGroup 6 0x22043ea87c71106178405c81a31f223f6c1b783710492048419f80850762061cb6082b1057e026c1cd96d502fa0af403c41a38d9218cc4394079a72601e433885e12d362e8423740b9800602d41b0939300320d941b183570d8609d444087c70b0204ec1b78249067e0c7c6d582f9017104ee4f88b4d076e2cf205cc3b106de0dc412481210629006605a86c317a217845b180b50006178419483df0172093c1b0858b06ca1b0c374801901420ec484182092d8102e6337840902765b5200cc275016a0d8405c800307be06f4035858b0d86221c399888110322f440d281a300323d2c22e83e50166469c1a389f2837b27c4c3f41a380d609d4440882d24b6165497940b98006162c2f08329016a0d941b186c3020d000e05a836506c60d8413a887f20ee220441687c7110617843648003065219bc0d182df1ce2351c236806b10e6348405c81bd05ce163c20695588347000c05a84230146093c1b283610d862f444f886ed1d72068c851821909c6439c03541a38dda1c9c1d440b580060f7c0ae80390cde17841a8806b27220db4374815b0a0209d444087c7016a43040d1859301425b0409088d702bd068e43f9077110220b43e389f11a4202341258a270252057a0aec5e10652031406782bf214d02d600183df00721784374815b0cde0ca49c8835106ba0db405a92b50346228414483f70812027c0ae966d1dca42e4bbc8295030e17840ad853d149505760ae85a50012081210fd4d302e502d62c58039016a178419480a12106089ca508c2304be084e0ab86ba83f7151474941f79536093a0f5d311153d06ee8e1806a834b27c454681a5036b0edc53e41a5834a01f6376807c834b27c453689f1033f0eec54641878ce20c240c3830e80f3030c03c40e781ce4eec04f826a8327163cb958538831f19cc256904d094d04f633983ad058a0594456413b89da162c2358400823f4ddc79e40e785861e6203dc6691f1d010e5e083bb1865000e073807b049e0024021815717a20ddc37680150c924f44167816b000606d40b7895481cf010c03d84f5049e1bb4073833f002a1924833816b2b4e3562073c07b21ee103c02184f5049e1bb43248d5880f7108c00486ed002a055c0218bd102d601ec0b980d5034e04843938039059e10b432181eb01ce117c0ea96a481cf09d444087c717a2057c0dd854d103e45acb5540d5a16a0cfa03dc6ed00122f4400a816b00f60b3c0ab837702de01bc211864301aa3ddc74e8ee124fa4a4471c40d5834e1bb40048bd1002a05ac03d806f02de055c1bb86431eee3a7477088e10f861e2c09e8671065a404a03dc15706ee3dac3498179034e04ec17a94cf0846190c7678f611ff6079c0a687c30f1604f2021c6ed002a055c0048213178a17240218dcf0b4a5ed485f84231f22198496d40438dda026401c81570012084c37580e700c21c2c9be807b023e0d84021844701aa620409d970f0582122a08fc0090dd6055c5e280390dda026407380610e164df403d82130b924f3cb4d809b031e4f0c0fd84ab023e0a2c7a7411f91425b5408f83d3049e43849e88d58831f1afc45f407b80f60cfa073c717010a16349be807ba9c6419ca6981730a1652141bf4043834a300a004c6ed0012010c2e385c1002a018601c845e80871bb40048221045201ec5e28157217e4bcc28b804300c23fc4b8f817107be0adc338891d032613242e480d5057e0acc8538f21092e1392030c04300f600245e282210dd63c6c0ab97890dda4bf400a4019954a153c505852916990026004806101ce01ec0ab86eb17a2010c5c5838b2d7a0d8c211824f036a637c818400980c2039c03d815700861bb40b8816d031e00543758c0717163fc428382751112212c44087c7040e0024bad859503fa4cec94c8319233e16e417b40098dd6002436188ef2f1100262838b8b0dd6002400c801b1f2219847f88bd13046067c11581fd0846185cc6f824f036a5b5a0cfc0ef01f603f4188842331be0f346ac824e8013109cb6a800930460a24015418f87be01ec1b08043033e087a030c07b00c207ac0c7419f81de03ec3e8418f83ee010c5c5828f00862e2c03d8c07033e018401c80e704ea222442588810f8e055c10388a1290a0d5c9e1859503fa4cec94c919f049209a41b7818f1bfe2cda0fbc07b06c607dc11a88a083ef01ec1b1804300c200e419f86730941067e030803900860ada030c0e700f609d4440877d0086081c376819f0b2a53e403581f70446165c1258061144e04a416e41f78b2e106c13a888110321f1c5e886ed0496018412689ca833f039c13a88891096220440c87c710a62f4402182070dda089420d81f7033e092c030824d9fd65df20cfc41b0b72063c0cf8ad12b364cba112c27511161fbc444884b11021f1c3768223044a063c5579189039908961258061144e158caa0422397fa27320fbc9c91396063e2a685b881cf01ec0ab86eb0086028cbf7850d03fa58f4721846317aa164419f407b840e010c4f88133173601ec53680e708462f02073cd932376222a021c04313e2039c1d7987c81cf1bb411280e70b261c9c20f40e7808627c407386c130fa010c03d8023084261bcaa840e7808627c4c3e80e70dda008caa882c9002a439433884d92df222b2073c6ed008627c4c3e88af0029010e11290f704ea22040fb804305c2))))) (q (q (q (ReplayFast.packedGroup 6 0x209412b878b08c600dc901943f1b85058613381370a1a032437180a3069a118c230825d02de058437f8d4f0e1a0b4416b8afd0196041a0b0c0c90a1a0d34051846308c209741338161099e05bc13683570c3a05b4322860f13420e746a184210b6a0f5c0f6824a84bb099c1a08f9282c31b8c2a4816302c2011412e888488c745941dd97dc88c3099c051846102c205bc4428f930eee44c403c446184ce04dc06486e3014614342308421073a0b4416b80cb020e2e3a1cec0c90dc614346a793f902c61bf42a484cf04da0e7492e974106a258e41cd439d899e143496c80c915f214c4247849d0d12062c88c839d0765118613380c908c24fe44d0816d07ae350c6a885b52c45118628686e301460e2416882d70196109c63644218192355c7d58f9507a20a747d78f830807183c322435f8812355a064c6e3247a1434201910f10ca058c2a484210892512492e83511fbe0e6c064835e88071b8c286813f0e1a1c3c92e840308c2580cb96934f1a451186386925d02fe1b8c133834d0a1a028c2309399110a0e2422b93f92d7111860bf86e304ce0d3428680a30dfa05bc21183890897353cb5c443fa60e04dc0518d2506d50aeeb4f8b44852b02b49b8833c819b032488c40a3819a1c348ae80a2819b028c92e80cd22ba587c22482ba826719247d740a38146005205cc0b902520352040c31102660a540408a01044210e49c7429582660a541db843f03490e3e3dc838e888f0fcc4ac4361804a00a42f4836088871434bf594ec8883068c1dd8a00871f26a4835436180560b2c730865d051f13344fb418d87e6063209dc3f3071d04ce00a80a98266026495a84cb06c206540be828f105e19c4054845d253a07341dd813a851f43bc1848357099655f433880230ade357a099c13306b61c9c18f41338996110c099844102fa110c21c82e121ee18c4331828f011a17ec42890f32c6229ca221c30902fa110413a8bc90cea1a9424a44418e4e0fc221dc43b2041037e366936481bb037c06e8e78887f24bc170425182b222541288076887b368c6c68d4085b3386c7fa82d91f3910ee814855f1e310e3e365838e88730b8412c8309056d10de21a8a6f0c622f0221ac6290c3e29b218dc31b077a29ba219c4c113ed10b618480b5068a0c4421a800f085a4e241588433040e0edc1dd81a503460d841d1870f0e36174221ac309016a10b4219820706220d142e784d509da25b495f443386120c4442687e728ee02d2216c24b010a0c2400b80b480c710b40314069885a01a2113c42d044d08962168224849f110c127443189ae093a20dc433049d103621f824e881310dc12744018876093a1ffc637049d0fe6218824e87ef10e412743ef89c6093a1efc435049d0f5e21e824e87a3110412743cd8a96093a1dec63d049d0e6e2ae85aa872b1574889406b8afe01aa1c5c46d00d506660cc806a86db11cc03543658ad601aa1b1c5a100d50d762cf806a832b0654035435b8b0e01aa1a8c58300d50cfe2c0806a866b1454035426d84da11a2196c20708c10ace33882b2829701440a543298cc6595a072d39301c9072e1eb848880b713440e5400b80b6002a18cc663300d096e12d8f2e820f163c0834315865241ea184c30914010c4633182e08137165404d4309876e0eec0d290c103450be6317824e85ef0edc05c42f587de093a173c24b03ca158c9c7425d8c1e4fe2104c20504ba08220c9d5891dbd004e1d681650106027c24b802b032604440094255875a095210cc2190782039a001c00330650b86001849085bb000c1de400f8006003a087c003021d0af60018aec856f000c8dc429580062a02147c0031dd90a2e0018c4884eb000c62e426980063b0212fc00330c509360018984844f000c2ab422580061562111c0030aa908860018bd28433000c5d5420980062c1a102c00316c906f60018a1c8377000c51441a580062d020d1c003165d05660018b6c8277000c5d9413380062b02073c00317cd03560018bf08173000c4ff40b580062b6a042c00313c102060018a9080fb000c538407780062aca01fc003144500262c5841e800700fc00483df000601dc0d2863b22de220c01f89f10d92068c988977080ef0ec42c980a1210601dca71826b00aa014407396c080ef19c42f487e105860acc0ac406faf3e5fec148403f8dda00543768003158e27c4321867100fa00241d7809d034a0e5402189a70cee2e6c81b978f1291002604283df000606944f8800918b600fc0998bc10c56440ca2a9057171900fe4f883df001201dc0bf8133010100261ef8039056e028c37580b900120cfc06a94e320ce02d4036837f0a2a1422004c0b904ea221c42e888110321f1c1ef80a317a20ddc00186ed02ae0024349813b016a01bc3218477085a3a747708f7710f61d9c01f844b209100fe3fa8085000627c401f83ff07f214a41e88601145504ee1ef8085000627c4376812102de45ac1b88357256a27ec5f6958d2aea07941f284ed09c902e61ef80a300061bb432380b90ed2397c3bf89d903ed02e61ef800902ae00e4338817327a201d4196919e80eb4f448558074816b055c0048172810b02141ef90c10275026e2cb81ba810b27c40998b2a80f30d1c56f400393e2000c2118076803319c42f082bf2df21a0c19a400387be000c05a8361272600641b2835704ea) (q (ReplayFast.packedGroup 6 0x183c00084092036558481685fd0302463c7ce83a1009e4fbc70d91350e6e3d22022c045000506662688684832f12941cf419380520626aff82c12b09061e595883d165901ce33b807282c319943318ba881730ef433280b882b3000c0ac8161176246b4c3f4161877607320acc159011a0584a12800282c307340b0817f87762c920b5c483000505860ac808d00065e4430e8663039a0eec9078a6682bf198c3188ef282b307340af83bb02b1057e0e682110d9604e41c280170fde0f24c0290c11ced05660e68211164a247c09c81f121de1fbc3c283b715c20f245c38337058a06220a5c66328a504fea77800282670be41de8a58821f0fbca04410781b2459a032c46700ca10ca053c107021e04cc09f83f7014e34f209fd0390abe3c7a099c40d07f211d2087c10f081a0fe46c5410f9b320fdc8204107887a2bfc20d816081cf0ebcb018671058a357c2b783a681cb000c100830b09e90356c3e86232d71032610b8abd18ae02e60ec9510812b1b3c1f78094816b26cc49789d481533a7c1258563230d028eb0d8bba81034784546403f849600564dd892f144d004e3e089b28007003c001401190f221cc42b881b0889000e00a80110102000c12f831126e202d2001c08100221b3c1888003002a004c38387cf0145000e12480150102004c17b80110622004c01f800302521b3c449881d0e0e1f3c9af97370d5a039c29582e08007004436783110e0e1f3c01f8129112620743c2867126be55d400186ad07ca0b8411981b909da0122001c7cf0252004c040800300ef00e4771403f807e02a40098250807f01dc0548011010200fc367831100262254383801717b21fbc3dc83bf04de0f22054c0a901a901de1a380768023280404083b70022069204fc3cd0466027a05ac013044102a61db81cc814b0e2c256401180260042051d16901720dd2001c00302bd027e17c8b9481330fbc2b14093a6fa0f3c11e8287164102164568235194d004e86080a900260b141d68a7317925614327807d1abe1f441598113299e021407d8cba810b1f441d682b306a501f6162958506ce0da45e48a73099a0eb41d3867126ce01f404281990126027c2054093814a00744fb4085858a56141b48bc914e613341d683a70ce20394be285cb0716305a03ec2c52b0a0da41d683a7010a29ca009c2c50ce24d9c1d692b50d820da432e83a700fa004c042c0c301265f141b695fe80fb1b041b386c3075a357c3e882b306a6030c0a5826a802719c40c9846b00250126057838b094d00de1f291ec8023003ca8d8a01085a16540ac8085062202d438387ef0f720eec0d18017068a51dc0e8835d0eae05f40d582e32b5d003e01b80c912da01241338037014600440248269001e4e5409082e10d961c1c86687cf021e4e5c220400f806e09a400784d50192028c286828b0b1e50f4288866f285a5fac00f9151058e041c099807c809300dc0b580390132065a008c3e5001e032401b9449287a0a2a007c01101921434007858f287a5fac00f848f093a0124274936705a6101432e92db0dce09fa024d43d0b1e4c1c0649373080a012401c813e809303242c79373080a00dca1e83e5260e028c13482c70cba0b2c03e400f8022032427a8037001e05fc102400fa8920f9487b8049006e0b84365817f0612003c9dc417fa8920f949ca8121009200dc17086cb263504fe3398e2505860b1c18784970cb904ce33780a32bfe0c547518b91066501f6170813f21990046008858f260e048401b82e1014604cc15b843906120f2c03e4133819200dc099413f821e0af41e082dc809300dc13a4011802200dc064864880230324008835115f900467ef90531f5e00dc170801102d60822008c011006e0b8406482f507a6410a008c0110192110a008d0f701923ebc01b82e101461c5c38d80112612410c09f82f5041209347578c6d05820862008d0f701922fa401b82e10a625eb42098e970092013c7198187037a06ec0088669040e05fa008c1730a8600420bfc2e10d963dc40bf8f2b0abe43e20c3c1af035a3dc4795817f83f25f120b0cf2b20c2157c82941419a5a3a4c1e88e96826f386c78c81ad1cfd03260bf8015006f00dc15c9309089200dc15c80c90c8903364ea83bb13a1032601b942d26120ae498383510e2e55847ef928680ff0f5c6a840378a1a1b8c01b807f023e109c6368137027e178c01c83c504fe061a03fc50d01921b8c03f85112e4a058c02240a79b22157c6cc407f81921b8c32286ff0e1a2bf201bc037026e04fc28680c90dc6028c053807f110a1bfc0b1870b0e1a152492e8afd099e0f4c9b9909b064e5ae203fc07f0a1a032437187170e1a0d442c7910f02c61524267826d1fbe191436086090cad01fe09f850d01921b8c92e8645019a4da4387807f0a920504214956117322be4217843f269e4b1203fc0370a1a032432280a724ba04fc05184cf07a610bc03f95ff2d710336064850d0c8a058c21380a70dc61524267807f18da4974ab0860515fa09fc962407f80fe020c06640a7806e04dc09f850d25b2032409086e30e4a5ddca77944927f618740b683e50a222ef4322849d014e0ecc19388d511ce513c468403784ce04dc28692d90dc6028c28f81610b5a1c94bbb94ef28921624622825b1e4a5afc0b1816d0b460d741a697c52ec626846a182231042) (ReplayFast.packedGroup 6 0x2d3411981bb01e30ffc12740cd80061b8c097804b0062043405f85b70b2a165c25940bf800601040dd83cd0d9a108c05f85250a4239140668e970dfa04440788b4e8223046c1dd8b2b02be0fcc4e883f1164503c636d8b1f038e2d341bc86770eb1033621b83bb23a62d3a05fc18707762d3c41e8b4c806301040b380bf009604bc08680cd0062150c82d403181e200c42a18e948063046c0c8817d26de20b442290bb03d20f340208169034e150c6cc80e10062018c39e878d042a0eec3ab8663165503c602081bb02d2046c1d781d7074e0b24bcf91f10a8611e2066c5970322046a05fc04b025e01040b3806b02d202fc06181e3040607fc06680f10b32049c0c2811081e33dbc74a81a91e5102fe07880cd023606ec05f8211050216ea05fc0410d9a059c48785431ede3a5482d81a9035e0f3472d8f291c62013c1ea841d084602fc22481451a9903c62cc859b0082059c06681270222061407881fb079a5bc42118ea4830b1c840c291d720bd06168eb96f0824f1c8409398752de1049ec3a905e822304442d8821109022932088cf511cae3d1c6a481270309012e0018121025e01041c9816f02c605b40dc810d0376012c6cb8edb11d206f458f837b1faa5e7c7f681d103e20eacac2811104ca2b34b718fab05aa38ba0f8c6c30d7a044c20c8fab054640220e8c3af032a0e9a0decf6d07760f1c108900913a20ebc0ca835b074e077416482ed232506ee63a8a4c8097000c0208393021a04bc1e686cd037205bc0b68163037619040258ea9008206f47a3814529ce0d1c7a841bd86f6090c1c28b2a8097000c0978041072604341e6816f037206ec32086fd0df6187436681630b5a012c69a81bd03a2006c02882911d6e0a6475f41bd87e201bc7ed8ebf2a22090a0ddc45b00a60f4c0dd802303e906ee22d83d300a6541cb02870f226d012e001812f0b6201041c9810d079a1b340dc85ad0c3a1bec37e8641037a277c0e8801b00a6012c14881bb07e60aec254845d03da107c057894b24b507b638c95a883a3277c0a19507069e0da42eb92fd022e198c75341bd800604bc0208393021a0f3432086fd02de05b40d383f100de11240dd81bd09460dec5958b2d088e2c8a0dec1e901c206c439b873d04ae1e34249814c83773f3c1bd81868373000c0208393023506b622a909104cd068e8048fd51b2e3b6c240944a830301040bf8fd9054e05bc6b2417f80820a6c14c816f1b3504be0018041025e092a09bd791000504be1c980032cf201ac3668725023604dc524817f23fa2cb488e8ac9075a117c2ed82c525d604ba0bfc0032cf22924366817f165a44745648181179105fe00186e103465ddc595812d0cc6187411990cc826f000c08d967900d60eec0bf81370dc25ddc5a6861d0466068c8b290ce8347000cb3c974b0303176c19c413780062d3cb3c806b149a1b3409b800300821c94121817f2cf201ac0d083fb168a0fb47e791431a4d05fe00180412cf201ac366872523fa2d3c89b861d02962d320a2cb4f149a0fec09bd11d1599046e8c19690821b05fc0e6406b82b2276a024c66f0091011638c8e748083000c020804502ee190409b8f9d02360434816978f0ce23fd414b806b0001046e09b8f9d069a0ab48b2410d808a05dc09b80410cea19c43f081b9000601140bb8641026e00e4618406d96320edc5e48bfe80d713dcbcb824105090106001804502ee190430e813719ea010437287010e161c3c0358ac3151a19dc7738a43035a5af2035c00f0006198c02280410dca1c04387870b03020ddc81381770c82187409b8cf528a6296c55f808915de4dfc0d681bb04160002020c003008a05dc320861d19ea0104536814b14dd0106001804526d21c3c385902702ee190409b8f9d0dba01b40d182cf035a051400081371f3a08bc0bb806b02fa011467a844908a2406c6be804100ce1cdc39c873d0f26209c1308263044e0d642f6852507d61484357810d0235068e001870f0e1601140bb8641026e3e7403681ad1d3505de4428002826f000c00780450dc604dc815806b0892114480d8d7d034609ac106853f02ee5864a8341a3806a0114813804d00a2386c73f80d90a4a018c9868226826f45cc001406b800601ac442406d87764592035c003008a4e6467a861d00da3e74035834d22ca3fd47ab8663068a514c56c406b800601b40229399026e3f949ad800103460afc0dd902d0ca6202c162843b00d65aecb5c41bb80063f9402293990cee0b1454783b714fd068e7ce82970742455c7fa413780da011409b81a30373000422883a08347000c0368045273219c401c81ac826f000c15882cf00da01149cc81370002068c380870b0e1e06b67a7809c8347000c35e86e521be5ae209bc04500da3e740d2873700ce11446be40678066019a036c04526ee419ca718267059e01b4015822d046e08d47f28001034635f409b81a50e6e01a47a480e31c360bec7fa41a58f4a0c720d1c451008904de16780451e3235f4ae98ff505f6386c06c802f056a46dc031406d808a409c78c806d00aa01340288d7d2036386c09b8e7f01b23bba0c0d12d0005011600180450dc21c04385870f03024f4403a9161000601140c086e10e021c2c38780751f3a4f4475590bd204e0d342b182d9079a003c1b9407580ea099a0c0c00f0006011485e90271afa))) (q (ReplayFast.packedGroup 6 0x7600186410c3a001c00e802d285e21a434f869d0cc60662016ca5b14b2198cb24932e803b00743c9873900cd007611780330c3a001c00e8263059e0d340f7401d8c3a001c33186cb257d001e016800f003a02fc078800706b20a74071803322ce1ce43c98737226a061c16d837c809b2194001401d801e00b400680e3053a010405f80690e6e44d40b18317066e0134028929320ce538c1338143045a0074a11827d1df656d2026c0e3053a51d475b4007853a038c019800722e900b60078003066e0034020802d009e014c03b80252da60e4c0b68103017e013411e810723fa329c77c8150820f000c006802d009e014c03b80252da601041c9816d020600a4083804d017e069c0a0806f14be073a0a0cfaf1a6e3dc2083c00307ca0cdc30e8641082e27bc7ba8ef908fe0d146068a44820700a415482a31f5e3e0c120823d21b64b1420b4077809e00b403b82a9054611247d74077809e1124006804f00a600b4071833700be010403b8f83070600cc8b3873704ae058c0b68ebf1e8e0f4c01580cb8206052203bc00300820364001800d00a601043708393051a032c1e98613069e00aa027c05f08b6000c016804f00ee038c00680410c82041c7e78f831faa00d48b3873d104e0e4c0b68f470282043429081a5035229345468a610be6586a0d4c211044906964df89bd135a177c4d74141808205b47a381a71a6d041e001804101b30e4c14840778006038c02082a905463ebc7c18fa30c8200d4148837707023adc0f993f100c5013e012801b005a0034020814302da069c02782a31f563e0c7d18f3b1e860f647d6404f8006017c006845b0c82009400d8143008205b41c9802d009a01bcb5c404d834e3e0c69b8f46805b00340208051005a4a4cbfc94e302da3f3c7a381431faa069c7a184651fad00b6006833720ce0076028929304ce538c20b8237276a050a008c0030df61bf494983c5047206b4464400d80060074007804f0c82050416780110492036473c8077034a34b4071826b228e00b40268e87001a00e4083829d1cda4d6c8a64107a2ce02fc07887390e8a21dc04584850f7901de00e804f0352004411b8e73046a39b4014801b035e3a3c06c8e7902820b3c00e800f053a01dc743841708ee125c0068e5110ee463408341af81b239e40088141059e0074007845d034a34b483381af003608ec11a82371cda39cc03b8e87249a105a03bc29d01c600d403b9166835f007400881a51a5a036473c80e308ba0504167826b228e00b40268e87001a603c43b87470e76018a0d2c01d08a2013a06cc01d009e06a4008814105f6003400e8e5101b2018c001801d009e004432093551cda05041748e73059e01de0d287368023398c03b80111cf2000c00e804f02821904bc786710c0e39b414c81a988a234b2008c00300ee39e400e804f0c825e3c0088e99033319dc5614187806608bc8ba933f0796098a03bc003066e398c0a0801d009e19040078041017e01dc14b82591cda0e4c1fd987c80ef05040088a8d295206d2008c003003a013c00780f1017e050432080410dfa1874654801102962a3a008c6630022052c55381871bee19cc55f89bf00ee04e20c3caa71bee068460741418006007402786411d2618740078ca9069a39e47ba82671cc601c48b2866319420d140088ad914622bbc51d95db21d258b2038c34722c9013e0018e97028201c473c80d3234601041c9804f1d2a1c0c371979107360cd420c8e6d05420a6c6968e6320ce538c1bf414180063a5c007801d00820e4c05f80dd151a0f2c53040dd877610d42118a6e809f3a5c00e804f01ba050472b85b11d2505060388e79008242940b8832b1a5a0a8473640dd8c62000cbc88629084631c2038c29f05520a947368d2d0a16398a027c04f00e2000cbc88abc80e3000c2ca80410dc63a4c2d885971cae0cd4789404f803a3a5c30f8663009e04dc2118abe809f3a4c00780bf01e2007402085b11cae05c401b845a803b00741e9804f2dca3a540a08e972ac21c8474c404f801e050474b860f1cda17f400e805d1a5a558474c83d319521054ad3840f009e398c23b800d0532048c9f78e790f2e0d343a282cf10ed01761e9800f21590076001804102823a5c7498e87081234b43bb8e6d030e39e418b93d1001a037402e86fb003a05c403881691cae031472281e703520f741ed8e8f1d0a06bc74c8609033106be94d84bd0e864a04a2e82cf0772398a0d4c0030082050474b8e931d0e10246968071018e1ddc73681871cf24f4400686fd195210ac2fe81231cc6099ca748060803b061c73c81411d2e3a4c74384091a5a4f4400687771cda32a400e8047296a398c74c86770245061e7438e93081234b49e880f721560d341a9803905fd05060d7861d030e39e4ad08140830f061c0d48e870c3a48242fe86171cda0a7c0a0804102d24f5472241af9d0e06a61ef8e92830f1a3474c418587a6003c20a415facf2000a0a2c1cd03c21b3c9b2810d0d3e0c7c650412f800659e4086412786b60182078c0cd017e07341dd80f082230564510410d82b226da078ca67125e2ec2066c0030726010205fc00300820e4c018c04b025e00c408680bf019a211c42487fd10c21ccc08883bb0376049c595823301e1049e2118b2b165a19dc1944111817e2c7c08881bb08462d347f48b4e8223) (q (ReplayFast.packedGroup 6 0x3f3c017829d22723ffa01bc02b011a001c02086610496024c11980a280670044002402b801e03c40038041001a05bc005804d000a024c28f83cd1b2e00ac81f8011016e183c2409139006500ae9148fab05460a648048fd52ad245e2002c00f000a0034003802b0ed2397a002c00f0082024c0af800b000a00dc535808d04964e5c3e6881d019a5c4c1f2802a819b2a2c1ad818b075e0ed40f24037801e057c0068041000a002c0b1816f006e365c76d80d50316074c0e180cc81ab01040b18edb03aa0714066ce2f1e4e1d947a44037800e01040af800b009a18740078be301260f345298a67039a4e5c3e590ef0e6641bc51e83a903d50016330800700820034385804d019a05b40b180f1006e0012066c0410126003c01840b7800e1c2c322804c806b01c45de81050b9e163419f832f099e1da47ef90d908560134302860f04da0d3c08996e3005e00cc50b8d1f0466352469e81ab143500ae020800d000e00ac049816302da01c400291368057001c020800d0016058c0b6804d000b01040b786450bfa1824307802b1b0e3d8c8228ed11f9e079c07083250cf602dc0028174805701040b7802b006a35246b28d9d03ce0c9433d80cd016e600c06d8d751a3e0d340a382cf10de35b2066c22d045e4a4c6ab4035881200d47b68fd520be079c07083250cf605d2008c0410126003c008402b9a6a102476d40118022001c0158069809640fc31f83cd1a55012e31f823330f900ce2048d951f5500ae0068041000e05bc005913700da00443228605069e183c304802b29a600bcba5834d059a0d7c240402d805a0732017cd87098e3f3a016c23307da3052015c00b06160ebc0c5835b1fbe195a008c041000e0034005913700da397c20795691b420f8c1b5830b0ed1002e0058007001a010403b800f077a01040b780108017003c020800700ee00340b7800b0023366c82e84092442410a005c0f1001a01040b1809300d2001c0b7800b079a365c47483f70a5a206442285b70b2a12ca005ca8b077629aa003c041000e002c066801100ee366c049842300650046005800d0022013430e81030082024c0b685cf177a165477d97df005d0046007800b001a012c00380cd17c6010402680dd1b2e1874008809302da35242d880810cc65a1cb0d8a6e80232af40a58abe8017003c006804102de002c016800d000e00ac008401d875a014483394e305fa534c21281c5031500466b28397008200746ba82971aae0144949906729c64ddc133801129a6109411682371b0e069c0e08d6d0e96347a015c02d001a001c01580d300b2172c1a68bc9001500ae6b2817f1aae538c133802b29a5002e016800d000e01040668d650126058c0b68d351a9218fcc3e81510016366c06a842315cd002e1bd987d03ce01648d1834d15ce0b3c13984491b0e0fd41f983eb029a002c3b381090e8a34f4a6193d71a3d0546640801d0c3a01640a58ae6819b00340b78040805b0034020816f001a001c007802d0082054402c805f06565fe4066979f01161c2c38791f30699054604994e68007094c0014087810e000a08ec11d000505261868002828306cc0014135870e000a08ad15d0005042ebbb8002820f5e940014105af42000a081d10b000503768fe800281b3248c00140cba6d2000a05fd0bd0005024e1c9800281171bfc00140778dfa000a038c725000501b637d800280d31be400140638dc6000a02fc6e1000501663208002805b000c02097f91aae35d41528d9b0c8201c401680030c824d6c18391f52dc500b6001802501b100766cd8d65053e35d2003c00d00be0074016800700b2018c034802b00a2538c007814280d306047c182a11f5d00ae00191a326f2010422d805307a6013439286f9001e32f43a7816302da04d45b7802b286e064ca59854880c70d340034059819a0074006804102da058c016842300663f647b8946f1db900ce06e8a8d0c3e2a3a003c02d003a001c02f800d008240347dd82a1019a058c0b6845b1d8a3d44b2383e503ce01a439b873d04ae1e34007804b01e203740a691591d66042c7b4402d800600740038041005a0e4c001805f29ce45e43708025047e1bfc385870f069a024c22d402da01a0334211827129b65e5c016900f054e19dc017ca8f077629ba00ec003000e0034020801d0726000c32080410dfa1bec0b1816d00b23eec75f8f4723460d34070802f078a003c016803300c61cdc39c82570e8a032c00180e100821bf403696e303a60754180818a80db0b3c6fe808b034e06ac7808d5f0fc500be7dd834d059e038408a806d05f637f4007802f29a6018c0d392d280db3eec1a680e1234600b401980630e6e1ce43d2874500da0b3c17682ef05d637f40c5808b034e06ac78097c506c901b61678fb7046221c202cc0030c82010437d805929ce5fe49ad90db07120a4c7ca8ec52c8e403c189803303e6018c39b8105253612fc80283e1201500b67c194e71f290076003800d003a00b400182990c82010430e804f023e03340e3816d00ce198c18c869f10d2214c9978b2d00da0ed4028906707fa6064aff958480db071c16782991f563cec0d887370f4a0c741da8f8d058a0ff2033d0191655013e1a682671f2900b600e82990082001cb4b861d0a26000c320802d186609e41c98b9a805b000c30e869d0cea1904837867700d9) (ReplayFast.packedGroup 6 0x4fc26184fd2a9203cc006896f04d601440bd402b8042032c38593d1004a00ac4b7870f00e900ae133800f027e032c38581770e1a372c02081d927a2345c19e861d0c8a17f40158d4b082203ac7cd402580ba05dc30e813f001e008491493f917c60054065870b004a010424f896f000200bc7fb8f9f1c3a0e64091809b021d00be010800f02ee48a49fc80cb0e1604fc01280150082127c4b78be30c3a00bc33a937f0cce2bbc520402f827e0084007817724524fe400a804101961c2c012848f250e191200ac17709aa00bc1eb80152ac20462017d56112150086065813f001e00bc23d80410042006c9148da12ad2103c1a680cb0e1e1c340298df517de37ba029c13f001e21f4b69817a8043034c010402f805e003c888833702ee187433b886d00525e3c029802f0cee40cc0008279066e05dc331805b2d7a2e6a02dc663000209e409f8063076e016c5dd891b03c9016e33b861d00b6501c032c5af089a010202dc8a711561ccc3f781b70d39014e017833702ee1874435804b951a5af48f0402f805200bc022ca8f07765af4537402f805200bc61996bd00670eec5e0402f80525e3c1a6892f169e0edc5e48b3e8053016405f402585ca13d4020402181ee42ac9e891528037006c07583d71af5006e80e841b1afd005602083d71ae100460068011003600bc049802900425b543bb838c8023003401780f9002a003c01280c3002200cc014801b004257fc025861d01da031c062826d00ba44440c4826702ca0b342578fab1e760cb405480a2802b03140618011001a03b407c8033001e014c012802900360084aff804b005e031c215842f00ba0624022826702ca0f5416684af03360052029c025003601140a1404b820a1c6cbfa83a4808b00a4010801b03e900d605780a4806700cc017800f001a03b407c801101ae00a4012803502de05a485687770c7e012c0228d2b079a40fc7b28ed31fa210c4098404582be3a2c6ec8090806b032c019c02f001e003407680f701f200a4385870f00e201dc2788041215a444468b8e9f0e0e1f3c1f782de805f031c014842b006605dc0068093004a003c0b780ed0022030c02f808b04f6067413d8091005e3952019c177001a006c012816f01da004401480212bfe00d402f85e30116056c387827b00660e9201ac0c5006900561f78a18801b003400a8644806b00a400d80212bfe009430a82cb008a0e8a00fc6cd0d9e01aa006c015005200340fb4015806a19bc01a87190052008400d80152bfe0b2c1d14015806a1c6438b870b003e0084012801b0bc6017c01494b5002a13d4658853d07220d7419180650cbd0056014800f003e006c20980350e2e1984010802500222ac402d832307ce01a41ab8295067a02b40298121271e150c025904701320234c40935f0029016e007860f0d8614fcc11806900a7016c0b94035806a0a2400d802900425b5445040358022009401a853f001e55a40298097069a040405391092dc605ca053c01f006a00a406394b50042009400d85e31ad5025e014801f296a1f8202dc1210529014e07f80f300a6007c0088035005214fc307817900ee135429e94b5066a003c36185010042009400d85e3018a099c0b982470242050c07280d9048a13d422e805b013601b658a82e680b744442b0908b105e2c5476a8ed721de4bd41da916b079a2c92029c03909e100d6014805f04fe007ca5a981a803f0084012801b0bc6017c014808b0e161c3c00f832305ae056c13f820d2bfe0314590834d0895007e109805f01161c2c00f80330d8601c43868021004a006c06380c3066a0e6c029823d046e30dc0c281250ca600d2029c00f0d86007c01080250036178c0088053048e14fc10f405380be022c385805b303500d63c880a68067030c1ea401f8022017c01080250036178c00f8335018600941ca805f01161c3c385802100360b2c19d8360803f1b0c045870f0e1a076c0ee80f3012e113c29e821b014e0cd2008c0ef01f6031c0148011296a013400781370856185c07e80f5003d00be0a483cd0c7d007e387870b09e255a41338d171a9e3a8c74f8a9305ce0b9481f83cd01e100461148011006a00cc3308029018e03bc07d80fd01ea10ac307800f2ad2007c8888053005e092411c8237022a0e8c034833d271e02b2017c029018e03bc07d80fd01ea10ac307800f2ad218742fe802e80a7004401a866f006500de1e6800a80572f8c01540358052031c07780fb01fa03d4215860f001e55a430e85fd03da00e4114911104ce00be017802a806708a400880c7005210ac07780fb01fa03d4307800f2ad2007c0c584f10c3a17f48888267005e00ac77c84a92c120594057845d021a54fc173402f934200bc07583d71aaa346c6b981231ac500be00280f10a4a00ba015ca9305ca38847ff8fcf02463e8a00fc70b0e1e01c403b8d1709e2010413393f905c9004601480c721b210ac01280210036013461b85e501610036007956880170fbc0d14007879a4d8a002c041001a001c0b7816d000a002c0388bbd02be5ecc1f4803501e1002e002800d0082001c005804d0c3a01b4015824b0d9e00441f280530066198405b81cb003e00dc08f867305e60d5c1b887cb10ae5d3c051c0c9185900de2b19625009d00460028011001a01040b7800b009a001405b860f0146003c01b40a39b0e)))) (q (q (ReplayFast.packedGroup 6 0x480400c811722ca005caf1866315ad00d602882ba805f0144832811a8057419c83981f4805318c45a64027826e092a00cd4ad2401002e005987d0032308458f4019925e5ae2005c6770cea002c5e08b9b16565d2c096800f15c62ec433387bd13d60ebc01387cf2be20e3a005c675001e00a402f80190c3a0be4318808b0162002a014c67714de24bc59640198032292458f8b252e960d1c096920100b2013a00cc663179204b48c3400b8cee19d453785e10239001e0578060800301dc0004003801e00040018057005201640b8840f0c1e001c00c802f0056002c6b983d71ffd00be7e783d71ac500ae0008007005201640b880570006103c304802b1b0e1a3c6c7402b80020064003802900b2015c001840f01c60f5c14e816728ea3b4200cc001000e00a402c817100ae000c207860f0c1236247e8801900b60a7480040198052183c0054007800200a402c81710006183c03580070032106c0058d768033001c0148059000601ac02b860f2012002e1a680192149001e014805900ae03ac002852501e1000e0008007000600a403b800b0b163fc420f400b8002001c001800f00ae00a40b8820710fa059c049802f0096016402f802b079a183c005402b8ce6092c0f2803f116e02bc1c5802a8007003c001887d180e2e2c01783ad00e900be000802910fa015c02c8171005e00dc0238059006a158c8b283ef15de00148048129008500d602c861d006a3dd4027c233219d011e4d594ad226600d201bc159139100be000802900ae05c4103911100960164333884d0fce51dc8b28035005e01a2001c00100520164007805702e201dc0d08229008e000c333803500c60d1401d83410f7a26ca01ac267069a017402740038002024c01b81592222000c01a4037938a0eec4e340038b16000c3308ed5041e00441c540038c3a000c3de8acc806b04bc4d58a311df21ef2003c001005201dc1f88001000e00a403b83a900ae057c02c83ef00d9001e000800f0052016401b8da100a201dc0cb95690752164c02b820702be0fc41b58007085e198458a8501095a00d422e809b02a5001e0008037005201dc1d4800f00b201446d0956907ca015c0af836b085e1404078800700d9017603f8f96806f000401480770b2600dc0df841e806f00040b6859300ae00dc0f681de806f0004014807700ae057c1f8800f075205c40b38207073e1984888860f069a0164173803700b901ae54983470059015e01480fd00ae02ea032c06b028a044202bc00101fa00a402c80770986498c02b889d090d015e13380010052016403b90b30c1203f4261954902e2059c0b680d92f1202cc0418453017a119c02b814f080d01760e680632bc500a602f808b0e1e01c402e806510fa301c5c5802900eb1f441629571253101a612587bd007d00a6000805f011601c4032887d02da05c4028805d0e1a5ae4048811b005234a4094930702b1019eb5c892f30f9019602f808b00ba0144014800102da017402f808b0e1e1c2c9be8167043a1c34afd805f0bc2186a02ec00f00b9005600a95e280c71bbc0e6405d8846017c045807100ba130caa4405d80a2017c000808b00e2081c1a6817100ba018c1f7962480c70d3402e803101e21b3cb1283cd20ba16f442286911099017602e8063201a0f446ba406387ae10046bc405d9aee4024206901280b7103c5498d1c80a7137c5a2405181260002022c04507760734501818d1415004e009804587762752009c3bb002500460088045000208cc049895902661eec33190cf10d209241dd8b2d025a0edc01c879d058a2c72022c0010022024c808401187760004049801100a20fb409486cd00e201145d48a6d0b16000c14183b70cc22b8c1828b8c80a304a4281807123da3da45e3866517522e3433381a115c50046094801080970434035892f0221011e00080930599011600080930c3a0c6c02f810a80870d141a38a3080831c341a5402b894e0f0c0c740298e1e1c2cbcf8085065645c45904025868201e2010c4df1645006e48c8a48802308cc33191ec801b47a4023801104d500060008177001a100a00ac347077628ca006c0cb001a0004031802907121c2cbcf817721b61afc32c400d82ae05dc000860f01961c2cb8b828480030034000845102ed000600091a302ee04fc01080590d12010400a801a8043008400080cf01961c3c0aa813502f207f40fc9789074a5ae2010c00101a2033c34291a327f2099c3f0826b00a2614a000c00d02ee11440068029004205dc30e80cb0e1e1c2c012937d00565bb49fc800120ce0114025805300ce010c13c867708fa2e6a029c02902ee187409f805300ca22949078b4f068e0edc7fc8b3f15e250dc539405382ee187409f8354808b0034010802b27f2419c00080cb0e161c3c012937d008a012e1c6815719125b52022c0cb0e161c3c9be804b008a538c05093b509e20afc277404b82c20eec51a4045a9c600a409f800f29a605ec5c58c0704561a1407e808f0d0e0102015c02b0cc6012a015c00d00520114007911102ee187402585d9109a217c3004025801e00348888029004205dc30e826727f23be4426885f10d2009433b86991eea1764300402594b62b0c0448a44801b0084012802b003600340bb861d027e003c888826727f23be495f8399194200be04f8f74801b006c02080cb0e16) (q (ReplayFast.packedGroup 6 0x40178023004e00941d48c150bfa005c5cd8279185a137c51a800d00420ec400c809d03163f541ad8f3308b23ef44d08d670546419c9c7843314e62f3a012c00f004600bc00c802b039a282c01383772e8a43bc2fe86cf10e661f40128a348057008c017802a806319941f68182805f0144011800d0c3a005c01385fd003219dc1dd847d30f200940b040278032005400c802700461b3c028911d15c500ae0288b9a804f008c00c83bb05562bda000c0010019008e00c892f002d006600c801680431914006401980a2006459583bb00410066006861d004e00840218663003200ac02c802280570084365886d0776027c043800a8047008401386cb077601440114019801e009c331834d04ce0084021800d0c3a1b2c8788f97003216b41dd80871649009e3318021068e003430e86cb10da008433a8677004e0edc010800d00021b2c5e48b35167e037405c40278cea00841a3800d00020ea41db80271792274a013c663001a000430e86cb00424afc1c284d5040e0844013402395924474596402180460084014c059001900865268b4f00422b346b48b4c80472d340078a4d077a07341198021159a19ac6f385fb10a621a442d87a304ce0d341a08f97055e0f5c34f4021801e2d340108a4d039a00343318023046601645a780df131d00968f2850f0279008e5a68663001a0084526802300b22d3c4c693af131d008e006864500463b640128b30804f2ef4125402580a22fea011c00f001a19142f08003169a198c30e86710042073434c886910ce214c40c907729b21a8c35487230b2a008c1e6824b00a203642e7811b12ce01f43e84023801e149c0e6402180462d3c0288020804729342fe8025068e008c0288b1e80470d1c5a78341066e00bc13c8acd004625a2010c00f002e0d1c58f86dd06822b340e68337001a016401782330236198c02c80030c3a3b6401085fb00470924a5440218c3a2144429907710d21c8c34b859509aa0fbc2e7824a803700440b54017802a29341dd8016803348dc125401580a2005400d9165001e29841ac81cd002a0924546866326be00644d9401b801a0eec00d800f17c618741e3800b064229b200fc4d521d1006e00680150776092430e801b14de19dc1a196b9146629b40078a670c3a278c8328a648037003c00680150776299c124805914da04b43318233030626bc00cc0e72d71005600a83bb149a003c0e6801506b200649af8663151900660078015004e0b3c46d81cd001a000430e801b00322a341f98fa700f601cc434885b151e1f3c02c955703b204ac34b848d063219f444c401b949a1994013801993660ea45424015802a005e0288a48802b003430e80511f6629b2006c051002a092400b800d0032006c3318a6d00a200541248017001a006400d8663033d006600f800d003204dc00b80150492008c1dd802720ce3b6401040278d9e28dc3df95908047003c00b800d00a2299c00c83af0046007c0018015049200ac5368efb02762992010c00f0dba0eec0e680271515006e007810d0d9e1c1c8a487cf2b22006a00fc019002a007c133400d80320054133800d003f19c41628bc92f1e0954ac2400d803200541338ed9001e04dc00b8015049200341dd81cd06b21b74001801904ce0eb48339377004230b4331863100d2007c01581951826493c28183f3196a413c2eb828f0f35008600b8015049200840064027875a007c0ca817d0b2e553c9b7402187761b7436795910f8a1f3c83b87070e46026c51a400d8032005413383ad20ce4ddc09b801704920144005892f177600348d1827722e2561469183a706ae0bc402a817d275a0dbc3b581610f8a1a94024400d80420d1c00a842300190086028804b002d00360079229077a400c809800d081235e200cc05100ce005e01380510032003c01080171fb60054133911126fe02ac01240178b5a008402880530776005a010c0510042046a012c05102350086007801520ce099c2d68051075a00841f7803108f626246df92b48043108c00a8267027a0054133978f1791007e871801f0936013200fc0232e1d005600a8051004a007c01080810c5230ca010c015003e01440108080803f009400a801f001e0734028863105f2187c33196b914c22a3c1ac800301ba040c9af8a8b1366240cb0d90f302420104b198190804b005402883bb004a10dc21182f8804b014404080150776014421b80150043108c1de401f80a200660dd8029077618c45954015826e007c00c801500a2039c033401f8032005402880e70235006600c834d003e0eec8b28acd00763e6200fc019003e0eec76a401f8d9e006443983bb21de4594ac8401980a200641a6812d1f323dd40128663230e292200cc00f00a2002c060801521060584436937f066e52a400b804b2d1a46aa00bc0210495005600a824b00a2006400b803e803329ac4978bba802f003c046824b0252586c33180e8802b003c00f8019006e00d4094804d0e1e1c2c02880470016012c00b83b7002a2b8c5368b8d2d1a41940b040158422005c028866302723b8c00a404b94c224bc5cd404782520eecb0d86631daa28d4832987a806b006402383bb00a200d2023c0b5141500de007804a806b26bc49789ea8033006401d833700a200bc3dd87e7066252a408d402f94b20d1c5a64019801e007c93a8035005e) (ReplayFast.packedGroup 4 0x41d44013801e313a008c00f16150026011800f0222002400c801100a200c4bb0401180a227ac007801300890026004801100a2401c0034011801e001c004811100220f34028801b202900460078019000e00240888021002e04a400181c927d600741088007003204a40e486670776000402893eb00062b8c5dd815d0b1600445de85d106c659b200ec001001e001c00c811102520d1ca098e591ea61f9c1a687c700a2559c00e906480130084000800f0012162c006861d000e00640018017177a135400f866300c9007e12c800d0c3a08ccc334009801a187400c8007002e0964027800f011a0fbc1a4400780320054003892f0031001e00080051866000c00c86cf00a22a3400f800d0c3a01640038bbd09aa002401c8f751daa4afa003c00f00022e6c0e68c2d007a0f3457b83a9141604a41818006803f003c0e68c1500a22e6c1ac8a8d001a28d402c803d26be00b420781d915ee282c0838c2d09ea0f3481f400580a217f40118025000a01bcc3e40058002003c01781cd003e008c0138025075230545cd8107185a17f400b82790042137c00c802b000a1494026861d0d9e3f3c22b8d65006a3e0c1519274806b003c24c402b800217f4010844d0099007e0008027004a0ea4017800d146a187401580d9003e057a015c0270ce2))) (q (ReplayFast.packedGroup 2 0x1c36780b90506004400d81070002315c1e683ef11d10046582801d076e2baa007c0090032001c367800d002a1874011801f001e02e404a80130036004200fc023001216340128667003e0042012c00d0b1a001c00c8015068e1874367814080030004093401f80020c7a007c00f0119007600083f08037) (q (ReplayFast.packedGroup 1 0x8400b80030012006400386cf0172003c003801700321b3c02883bb001a1874571800b2241003e0038121133a014481140018046005c00780090032) (ReplayFast.packedGroup 0 0x1440038019000a000400b8029125e00ca000c0010046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40504 : (runProg 6 (evenMask 217) (s40504,get4 s40504 0) p40504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h56 h63 h64 h76 h84 h90 h96 h99 h107 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u95 := (R u31 Z1553 31)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40504 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,(R Z7708 u108 108),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R Z4979 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1739,(R Z5575 u114 114),Z1739,Z1739⟩,⟨(R Z2634 u35 35),(R Z6972 u28 28),(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3859,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z942,(R Z5113 u84 84),Z942,Z942⟩,⟨Z1934,Z6009,Z1934,Z1934⟩,⟨(R u117 Z2863 117),(R (R Z7133 u28 28) u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z386,(R Z4231 u114 114),Z386,Z386⟩,⟨Z1118,(R Z5252 u114 114),Z1118,Z1118⟩,⟨Z2083,(R Z6614 u108 108),Z2083,Z2083⟩,⟨(R Z3120 u108 108),Z7327,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z606,Z4535,Z606,Z606⟩,⟨Z1375,(R Z5418 u96 96),Z1375,Z1375⟩,⟨(R u126 Z2377 126),(R Z6846 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3455,(R Z7491 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3725,(R Z7754 u28 28),(R u65 Z29 65)⟩,⟨(R u76 Z791 76),(R Z5015 u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z5612 u96 96),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨Z2668,Z7011,Z2668,Z2668⟩⟩,⟨⟨Z293,Z3881,Z293,Z293⟩,⟨Z980,(R Z5140 u84 84),Z980,Z980⟩,⟨Z1965,Z6122,Z1965,Z1965⟩,⟨(R u57 Z2936 57),Z7170,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z440,(R (R Z4291 u90 90) u114 114),Z440,Z440⟩,⟨(R u7 Z1145 7),(R Z5315 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2138,(R Z6727 u108 108),Z2138,Z2138⟩,⟨(R u63 (R u31 Z3231 31) 63),Z7375,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z649,(R Z4675 u114 114),Z649,Z649⟩,⟨Z1490,Z5444,Z1490,Z1490⟩,⟨Z2431,(R Z6879 u108 108),Z2431,Z2431⟩,⟨Z3512,(R Z7529 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3757,Z7809,(R u1 Z45 1)⟩,⟨(R u65 Z853 65),(R Z5066 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,Z5670,Z1838,Z1838⟩,⟨Z2700,Z7037,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z318 71),Z4079,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1054,(R Z5176 u84 84),Z1054,Z1054⟩,⟨(R u71 Z2007 71),Z6342,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z7227,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z484,Z4379,Z484,Z484⟩,⟨(R u56 Z1195 56),(R Z5338 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6777,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3359,Z7409,Z3359,Z3359⟩⟩,⟨⟨Z683,(R Z4919 u84 84),Z683,Z683⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5494 u114 114),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2484,Z6900,Z2484,Z2484⟩,⟨Z3548,(R Z7589 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3787,Z7846,(R Z162 u12 12)⟩,⟨Z885,(R (R Z5089 u84 84) u96 96),Z885,Z885⟩,⟨(R Z1894 u53 53),(R Z5762 u114 114),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2772,Z7087,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z339 7),(R Z4152 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1099,Z5212,Z1099,Z1099⟩,⟨(R u56 Z2046 56),Z6450,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z3046 121),(R Z7288 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4441 u96 96),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1274 121),(R Z5366 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6808 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3417,(R Z7451 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z704,(R Z4950 u90 90),Z704,Z704⟩,⟨(R u65 Z1703 65),Z5532,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6929,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3610,Z7641,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3677,(R Z7723 u108 108),(R u1 Z9 1)⟩,⟨Z761,(R Z4984 u96 96),Z761,Z761⟩,⟨Z1751,(R Z5591 u96 96),Z1751,Z1751⟩,⟨(R u99 Z2645 99),Z6979,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨Z267,Z3863,Z267,Z267⟩,⟨Z958,(R (R Z5119 u84 84) u96 96),Z958,Z958⟩,⟨(R Z1948 u46 46),Z6029,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2882 56),(R Z7148 u108 108),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4259 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1124,Z5270,Z1124,Z1124⟩,⟨(R u57 Z2100 57),(R Z6674 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3200 126),Z7338,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z625,Z4563,Z625,Z625⟩,⟨(R Z1389 u95 95),Z5423,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u126 Z2386 126),(R Z6859 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3470,Z7499,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3732,(R Z7760 u28 28),(R u65 Z33 65)⟩,⟨(R u76 Z802 76),Z5040,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z5627 u96 96),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u56 Z2673 56),(R Z7023 u108 108),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z297,Z3885,Z297,Z297⟩,⟨Z989,(R Z5146 u84 84),Z989,Z989⟩,⟨Z1972,Z6149,Z1972,Z1972⟩,⟨(R u57 Z2945 57),Z7197,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z459,Z4315,Z459,Z459⟩,⟨(R u71 Z1158 71),(R Z5320 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2159 u46 46),Z6735,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3317,Z7389,Z3317,Z3317⟩⟩,⟨⟨Z653,Z4703,Z653,Z653⟩,⟨(R Z1498 u125 125),(R Z5458 u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u107 Z2440 107),Z6886,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3521,Z7555,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R Z7813 u108 108),(R u65 Z65 65)⟩,⟨Z864,(R (R Z5073 u84 84) u90 90),Z864,Z864⟩,⟨(R u99 Z1847 99),Z5691,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z7051,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4113,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u117 Z1064 117),(R Z5193 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6370,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7246,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4400 u114 114),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1203,(R (R Z5344 u90 90) u96 96),Z1203,Z1203⟩,⟨(R (R u107 Z2238 107) u108 108),Z6788,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3376,(R Z7419 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z687,Z4927,Z687,Z687⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5511 u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2495,Z6911,Z2495,Z2495⟩,⟨Z3566,(R Z7594 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3827,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5094 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1902,(R Z5777 u114 114),Z1902,Z1902⟩,⟨(R u62 Z2789 62),Z7096,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4171 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1103,Z5225,Z1103,Z1103⟩,⟨Z2058,Z6513,Z2058,Z2058⟩,⟨(R u121 Z3059 121),Z7299,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4451 u96 96),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u121 Z1280 121),(R Z5375 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2325,Z6815,Z2325,Z2325⟩,⟨Z3425,Z7466,Z3425,Z3425⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4959,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1718,Z5543,Z1718,Z1718⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6936 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3616,(R Z7650 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R Z7727 u108 108),(R u1 Z16 1)⟩,⟨Z774,Z4992,Z774,Z774⟩,⟨Z1760,(R Z5600 u96 96),Z1760,Z1760⟩,⟨(R u99 Z2651 99),(R Z6988 u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z272,Z3873,Z272,Z272⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5125 u84 84) u96 96),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1952,Z6046,Z1952,Z1952⟩,⟨(R u56 Z2891 56),(R Z7159 u108 108),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4267 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1128,Z5285,Z1128,Z1128⟩,⟨(R u121 Z2117 121),(R Z6698 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3204 126),Z7348,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z631,Z4583,Z631,Z631⟩,⟨(R Z1393 u95 95),Z5429,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 Z2393 126),Z6869,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3488,Z7510,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,(R (R Z7764 u28 28) u108 108),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),(R (R Z5057 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,(R Z5636 u96 96),Z1830,Z1830⟩,⟨(R u56 Z2679 56),Z7028,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4055,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1023,(R Z5152 u84 84),Z1023,Z1023⟩,⟨Z1976,Z6234,Z1976,Z1976⟩,⟨(R u121 Z2949 121),Z7203,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z464 u12 12),Z4339,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u71 Z1171 71),(R (R Z5327 u90 90) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,Z6746,Z2180,Z2180⟩,⟨Z3326,(R Z7393 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z673 u30 30),(R Z4907 u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1546 126),(R Z5467 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2461,Z6890,Z2461,Z2461⟩,⟨Z3528,(R Z7561 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3775,(R Z7833 u108 108),(R u65 Z69 65)⟩,⟨Z875,(R (R Z5077 u84 84) u90 90),Z875,Z875⟩,⟨(R u99 Z1854 99),Z5715,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u117 Z2758 117),(R Z7064 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4124 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1077,(R Z5198 u90 90),Z1077,Z1077⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6398,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7267,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4421 u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5350 u90 90) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2259,Z6795,Z2259,Z2259⟩,⟨Z3384,Z7439,Z3384,Z3384⟩⟩,⟨⟨Z693,(R Z4937 u90 90),Z693,Z693⟩,⟨(R u1 Z1669 1),(R Z5516 u96 96),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2503 u108 108),Z6919,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3574,(R Z7608 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3832,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z917,(R Z5100 u84 84),Z917,Z917⟩,⟨(R u117 Z1911 117),(R Z5838 u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7110,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4191 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1107,(R Z5237 u96 96),Z1107,Z1107⟩,⟨Z2071,Z6530,Z2071,Z2071⟩,⟨(R (R Z3093 u28 28) u64 64),Z7307,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z589 76),Z4485,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5391 u90 90) u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2334,(R Z6829 u28 28),Z2334,Z2334⟩,⟨Z3441,Z7481,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),Z4967,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,Z5549,Z1726,Z1726⟩,⟨Z2576,Z6944,Z2576,Z2576⟩,⟨Z3620,(R Z7683 u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R Z7742 u28 28),(R u65 Z21 65)⟩,⟨(R Z783 u12 12),Z5005,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1764 u114 114),(R Z5606 u96 96),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u99 Z2659 99),(R Z6995 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z289,Z3877,Z289,Z289⟩,⟨Z973,(R (R Z5132 u84 84) u114 114),Z973,Z973⟩,⟨Z1959,(R Z6062 u28 28),Z1959,Z1959⟩,⟨(R (R u56 Z2900 56) u64 64),Z7166,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4276 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5298 u114 114),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6719,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3208 126),(R Z7357 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z641,Z4643,Z641,Z641⟩,⟨(R u31 Z1461 31),(R Z5436 u96 96),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u63 Z2409 63),Z6875,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3501,Z7520,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3752,Z7803,(R u1 Z41 1)⟩,⟨(R u65 Z845 65),(R Z5061 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,Z5656,Z1834,Z1834⟩,⟨(R u56 Z2683 56),(R Z7032 u108 108),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z314 7),Z4067,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1047 u53 53),(R Z5167 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1987 7),Z6294,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),(R Z7211 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z473,(R Z4369 u96 96),Z473,Z473⟩,⟨Z1184,(R Z5332 u90 90),Z1184,Z1184⟩,⟨Z2187,Z6765,Z2187,Z2187⟩,⟨Z3352,Z7400,Z3352,Z3352⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4913 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u31 Z1558 31),Z5486,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6896,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3534,(R Z7578 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3782,(R Z7839 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z879,(R (R (R Z5082 u84 84) u90 90) u114 114),Z879,Z879⟩,⟨Z1863,Z5736,Z1863,Z1863⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7078 u108 108),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4135 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1088,(R Z5203 u90 90),Z1088,Z1088⟩,⟨(R u56 Z2038 56),Z6418,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z3022 57),(R Z7279 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z531,(R Z4432 u96 96),Z531,Z531⟩,⟨(R u57 Z1239 57),(R Z5356 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6802 u108 108),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3410,(R Z7445 u28 28),Z3410,Z3410⟩⟩,⟨⟨Z700,(R Z4941 u90 90),Z700,Z700⟩,⟨(R u65 Z1695 65),Z5524,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z6924,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3594,Z7625,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3839,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z926,(R Z5107 u84 84),Z926,Z926⟩,⟨Z1925,Z5978,Z1925,Z1925⟩,⟨(R u56 Z2831 56),Z7123,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z367 71),Z4211,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1113,(R Z5242 u96 96),Z1113,Z1113⟩,⟨(R Z2079 u120 120),(R Z6558 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3104,(R Z7316 u108 108),Z3104,Z3104⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4515,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u31 Z1353 31),(R Z5398 u90 90),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R Z2344 u125 125),Z6837,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3447,(R Z7485 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z733 71),Z4972,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1735,(R Z5566 u114 114),Z1735,Z1735⟩,⟨Z2585,(R Z6961 u28 28),Z2585,Z2585⟩,⟨Z3641,(R Z7694 u28 28),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,Z7710,(R u1 Z5 1)⟩,⟨(R u71 Z749 71),(R Z4980 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,Z5579,Z1740,Z1740⟩,⟨Z2635,Z6974,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3860,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z943,(R (R Z5115 u84 84) u96 96),Z943,Z943⟩,⟨Z1937,Z6010,Z1937,Z1937⟩,⟨(R u117 Z2864 117),(R Z7135 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z387,Z4235,Z387,Z387⟩,⟨Z1119,Z5256,Z1119,Z1119⟩,⟨(R u57 Z2089 57),Z6622,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3121 u108 108),(R Z7328 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z609,Z4547,Z609,Z609⟩,⟨Z1376,Z5419,Z1376,Z1376⟩,⟨(R u126 Z2380 126),(R Z6847 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,Z7496,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3726,(R (R Z7755 u28 28) u108 108),(R u65 Z30 65)⟩,⟨(R u76 Z795 76),Z5019,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z5615 u96 96),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2670,(R Z7012 u108 108),Z2670,Z2670⟩⟩,⟨⟨Z294,Z3882,Z294,Z294⟩,⟨Z982,(R Z5141 u84 84),Z982,Z982⟩,⟨Z1966,Z6126,Z1966,Z1966⟩,⟨(R u57 Z2939 57),Z7172,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z446,(R Z4295 u90 90),Z446,Z446⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5316 u90 90),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2140,Z6731,Z2140,Z2140⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7383,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z650,(R Z4685 u114 114),Z650,Z650⟩,⟨(R (R Z1495 u95 95) u125 125),Z5447,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u107 Z2432 107),Z6881,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3515,Z7541,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,Z7810,(R u65 Z62 65)⟩,⟨(R u65 Z854 65),(R (R Z5067 u84 84) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1839 u35 35),(R Z5681 u114 114),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7038,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4095,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 Z1056 117),(R (R Z5178 u84 84) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6350,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2963 121),(R Z7234 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4380,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1196,(R (R Z5340 u90 90) u96 96),Z1196,Z1196⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6779,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3372,Z7412,Z3372,Z3372⟩⟩,⟨⟨Z684,(R Z4921 u90 90),Z684,Z684⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z5497 u114 114),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2488,Z6903,Z2488,Z2488⟩,⟨Z3550,(R Z7591 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3789,Z7847,(R Z163 u12 12)⟩,⟨Z887,(R Z5090 u84 84),Z887,Z887⟩,⟨(R Z1897 u53 53),(R Z5768 u114 114),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7090,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4163 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1100 u30 30),(R Z5216 u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u56 Z2047 56),Z6486,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7289 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4443 u96 96),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u121 Z1276 121),(R (R Z5367 u90 90) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6810,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3420,Z7463,Z3420,Z3420⟩⟩,⟨⟨Z705,Z4952,Z705,Z705⟩,⟨(R u65 Z1704 65),Z5535,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z6930,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3611,(R Z7646 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3679,Z7724,(R u1 Z12 1)⟩,⟨Z762,(R (R Z4985 u96 96) u114 114),Z762,Z762⟩,⟨Z1753,(R (R Z5592 u96 96) u114 114),Z1753,Z1753⟩,⟨Z2646,Z6980,Z2646,Z2646⟩⟩,⟨⟨Z268,Z3864,Z268,Z268⟩,⟨Z961,(R (R Z5120 u84 84) u96 96),Z961,Z961⟩,⟨(R Z1949 u46 46),Z6030,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2884 56),Z7149,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4260 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1125,(R Z5271 u114 114),Z1125,Z1125⟩,⟨(R u57 Z2102 57),Z6682,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3201 126),(R Z7339 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z626,(R Z4567 u114 114),Z626,Z626⟩,⟨(R Z1390 u95 95),Z5424,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u126 Z2388 126),Z6860,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,(R Z7502 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3733,(R Z7761 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z808 u96 96),(R Z5042 u114 114),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5630 u96 96),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2675,Z7024,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z302 7),Z3886,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z992 u28 28),(R Z5149 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1973,Z6162,Z1973,Z1973⟩,⟨(R u57 Z2946 57),(R Z7198 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z460,Z4316,Z460,Z460⟩,⟨(R u71 Z1161 71),(R (R Z5321 u90 90) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2161 u46 46),Z6737,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3319,Z7390,Z3319,Z3319⟩⟩,⟨⟨Z654,(R Z4904 u84 84),Z654,Z654⟩,⟨(R (R Z1499 u95 95) u125 125),Z5462,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z2451 u127 127),Z6887,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3522,(R Z7557 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R Z7814 u108 108),(R u65 Z66 65)⟩,⟨Z866,(R (R Z5074 u84 84) u90 90),Z866,Z866⟩,⟨(R u99 Z1848 99),(R Z5696 u114 114),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u117 Z2746 117),Z7054,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z325 71),Z4115,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u117 Z1067 117),(R Z5194 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2018 71),Z6382,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7252 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4403,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5345 u90 90) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2253,(R Z6789 u108 108),Z2253,Z2253⟩,⟨Z3378,Z7421,Z3378,Z3378⟩⟩,⟨⟨Z689,Z4930,Z689,Z689⟩,⟨Z1659,(R Z5513 u96 96),Z1659,Z1659⟩,⟨Z2500,(R Z6913 u108 108),Z2500,Z2500⟩,⟨Z3568,(R Z7595 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3828,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5095 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1903 117),(R Z5817 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 Z2790 62),(R Z7097 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4172 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1104,(R Z5229 u114 114),Z1104,Z1104⟩,⟨Z2061,Z6514,Z2061,Z2061⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7302,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4463 u96 96),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1282 u90 90),(R (R Z5376 u90 90) u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2328,Z6816,Z2328,Z2328⟩,⟨Z3427,(R Z7475 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),(R Z4960 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1720,Z5544,Z1720,Z1720⟩,⟨Z2567,Z6938,Z2567,Z2567⟩,⟨Z3617,(R Z7674 u108 108),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3692,(R Z7728 u108 108),(R u1 Z17 1)⟩,⟨Z778,Z4995,Z778,Z778⟩,⟨(R Z1761 u114 114),(R Z5601 u96 96),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u99 Z2655 99),Z6989,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z285,Z3874,Z285,Z285⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5127 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1953,Z6050,Z1953,Z1953⟩,⟨(R u56 Z2894 56),(R Z7163 u108 108),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4268 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1129,(R Z5286 u114 114),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z6702,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3205 126),(R Z7349 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z632,Z4623,Z632,Z632⟩,⟨(R u76 Z1430 76),(R Z5432 u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2394 126),(R Z6870 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3489,(R Z7512 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R (R Z7765 u28 28) u108 108),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R Z5058 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,(R (R Z5638 u96 96) u114 114),Z1831,Z1831⟩,⟨Z2680,Z7029,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z306 7),(R Z4059 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1024,(R Z5155 u84 84),Z1024,Z1024⟩,⟨Z1977,(R Z6254 u28 28),Z1977,Z1977⟩,⟨(R u121 Z2951 121),Z7204,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z466 u12 12),Z4343,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u71 Z1174 71),(R Z5328 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2183 u108 108),Z6749,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3335,(R Z7394 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4908 u84 84) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5471,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2463,(R Z6891 u28 28),Z2463,Z2463⟩,⟨Z3530,Z7564,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3776,Z7835,(R u65 Z70 65)⟩,⟨Z876,(R (R Z5078 u84 84) u90 90),Z876,Z876⟩,⟨Z1856,Z5725,Z1856,Z1856⟩,⟨(R u117 Z2761 117),Z7068,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4127 u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1079,(R Z5200 u90 90),Z1079,Z1079⟩,⟨(R u71 Z2023 71),Z6406,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7268 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4427 u96 96),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5352 u90 90),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6796 u28 28),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3385,(R Z7440 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z695,(R Z4938 u90 90),Z695,Z695⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5519 u96 96),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2505 u108 108),Z6920,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3589,(R Z7619 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z194,Z3833,Z194,Z194⟩,⟨Z921,(R (R Z5102 u84 84) u96 96),Z921,Z921⟩,⟨(R u117 Z1914 117),(R Z5841 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 Z2818 126),Z7113,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4195,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1108,(R Z5239 u96 96),Z1108,Z1108⟩,⟨Z2074,(R Z6538 u28 28),Z2074,Z2074⟩,⟨(R (R Z3094 u28 28) u64 64),Z7308,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4487,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R Z1312 u28 28),(R Z5392 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2336,Z6831,Z2336,Z2336⟩,⟨Z3443,Z7482,Z3443,Z3443⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4968,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1729,Z5559,Z1729,Z1729⟩,⟨Z2579,Z6945,Z2579,Z2579⟩,⟨Z3632,(R Z7691 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R Z7743 u28 28),(R u65 Z22 65)⟩,⟨(R Z784 u12 12),(R Z5006 u114 114),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u99 Z1792 99),(R Z5609 u96 96),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2661,(R Z6996 u28 28),Z2661,Z2661⟩⟩,⟨⟨Z290,Z3878,Z290,Z290⟩,⟨Z974,(R Z5133 u84 84),Z974,Z974⟩,⟨Z1961,Z6094,Z1961,Z1961⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7167 u108 108),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4283 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1139 7),(R Z5301 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z6723,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),(R (R Z7358 u28 28) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z644,(R Z4651 u114 114),Z644,Z644⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5437 u96 96) u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 Z2411 63),Z6876,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3503,(R Z7523 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3753,(R Z7804 u108 108),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),(R Z5062 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1835,Z5661,Z1835,Z1835⟩,⟨(R u56 Z2684 56),(R Z7033 u108 108),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4068,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1049 u53 53),(R Z5170 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1992 7),Z6318,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z7213,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4371 u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1187,(R Z5333 u90 90),Z1187,Z1187⟩,⟨(R Z2188 u108 108),Z6771,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3353,Z7406,Z3353,Z3353⟩⟩,⟨⟨Z679,(R Z4914 u84 84),Z679,Z679⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5488 u114 114),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6897 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3545,Z7583,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3783,(R Z7843 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z880,(R (R Z5083 u84 84) u90 90),Z880,Z880⟩,⟨(R Z1870 u108 108),(R Z5738 u114 114),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7079,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4137 u84 84) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1089,(R Z5206 u90 90),Z1089,Z1089⟩,⟨Z2041,Z6430,Z2041,Z2041⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7283 u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4437 u96 96),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u57 Z1242 57),(R (R Z5357 u90 90) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2268 u12 12),Z6803,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3412,(R Z7447 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z701,(R Z4942 u90 90),Z701,Z701⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5525,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u57 Z2515 57),Z6926,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3595,(R Z7627 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3841,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z935,(R Z5108 u84 84),Z935,Z935⟩,⟨Z1927,Z5986,Z1927,Z1927⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7124 u108 108),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 Z368 71),Z4215,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,(R Z5245 u96 96),Z1114,Z1114⟩,⟨(R Z2080 u120 120),(R Z6561 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3106,Z7318,Z3106,Z3106⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4523,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u31 Z1358 31),(R Z5401 u90 90),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R Z2345 u125 125),(R Z6840 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3451,Z7486,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z736 71),(R Z4973 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1736,Z5567,Z1736,Z1736⟩,⟨Z2586,Z6965,Z2586,Z2586⟩,⟨Z3653,(R Z7695 u28 28),Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3674,Z7718,(R u1 Z6 1)⟩,⟨(R Z754 u95 95),(R Z4981 u96 96),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1743,(R Z5588 u96 96),Z1743,Z1743⟩,⟨(R u99 Z2642 99),Z6976,(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z954,(R (R Z5116 u84 84) u96 96),Z954,Z954⟩,⟨Z1943,Z6022,Z1943,Z1943⟩,⟨(R (R Z2876 u120 120) u127 127),Z7146,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4247,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1121,(R Z5262 u114 114),Z1121,Z1121⟩,⟨(R u57 Z2091 57),Z6626,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3123 u108 108),(R Z7333 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z620,Z4548,Z620,Z620⟩,⟨Z1381,Z5420,Z1381,Z1381⟩,⟨(R u126 Z2382 126),Z6857,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3458,(R Z7497 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3727,(R Z7757 u28 28),(R u65 Z31 65)⟩,⟨(R u76 Z797 76),(R Z5030 u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u107 (R u99 Z1802 99) 107),(R Z5625 u96 96),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨(R u56 Z2671 56),Z7013,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z295,Z3883,Z295,Z295⟩,⟨Z983,(R (R Z5142 u84 84) u114 114),Z983,Z983⟩,⟨Z1969,Z6138,Z1969,Z1969⟩,⟨(R u57 Z2940 57),(R Z7184 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z450,(R Z4305 u90 90),Z450,Z450⟩,⟨(R u7 Z1148 7),(R Z5317 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,Z6732,Z2151,Z2151⟩,⟨(R u126 Z3302 126),(R Z7384 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z651,(R Z4687 u114 114),Z651,Z651⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5448 u114 114),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u107 Z2434 107),Z6884,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3517,Z7544,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,Z7811,(R u65 Z63 65)⟩,⟨(R u65 Z856 65),(R Z5068 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1841 u35 35),Z5685,(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z7048,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4099 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u117 Z1058 117),(R (R Z5181 u84 84) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2012 71),Z6358,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7243,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z493,Z4391,Z493,Z493⟩,⟨(R u56 Z1197 56),(R (R Z5341 u90 90) u96 96),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u107 Z2234 107),Z6780,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3373,(R Z7413 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z685,Z4922,Z685,Z685⟩,⟨(R u31 Z1574 31),(R Z5509 u96 96),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2489,Z6905,Z2489,Z2489⟩,⟨Z3563,(R Z7592 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z164,Z3823,(R Z7849 u108 108),Z164⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5091 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1899,Z5772,Z1899,Z1899⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7091 u108 108),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4167 u84 84) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1101 u30 30),Z5220,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2052,(R Z6494 u28 28),Z2052,Z2052⟩,⟨(R u121 Z3048 121),Z7290,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4447 u96 96) u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1277 121),(R Z5371 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6813,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3422,(R Z7464 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z707 7),(R Z4953 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z5536 u114 114),Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z6931,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,(R Z7647 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,Z7725,(R u1 Z13 1)⟩,⟨Z768,(R Z4986 u96 96),Z768,Z768⟩,⟨Z1756,(R Z5596 u96 96),Z1756,Z1756⟩,⟨(R u99 Z2647 99),Z6981,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨Z269,Z3866,Z269,Z269⟩,⟨(R (R Z964 u67 67) u84 84),(R (R (R Z5121 u84 84) u96 96) u114 114),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1950 u46 46),Z6038,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2885 56),Z7150,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z410,(R (R Z4263 u90 90) u96 96),Z410,Z410⟩,⟨Z1126,Z5272,Z1126,Z1126⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6686,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3202 126),Z7340,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z628,(R Z4568 u114 114),Z628,Z628⟩,⟨Z1391,(R Z5425 u114 114),Z1391,Z1391⟩,⟨(R u126 Z2390 126),Z6861,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3472,Z7507,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3735,(R Z7762 u28 28),Z35⟩,⟨Z811,(R Z5045 u114 114),Z811,Z811⟩,⟨Z1818,(R (R Z5632 u96 96) u114 114),Z1818,Z1818⟩,⟨(R u56 Z2677 56),Z7026,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4049 u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z995 u28 28),(R Z5150 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1974,Z6178,Z1974,Z1974⟩,⟨(R u57 Z2947 57),Z7199,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4319 u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1165 71),(R Z5322 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2162 u46 46),Z6743,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3322,Z7391,Z3322,Z3322⟩⟩,⟨⟨Z657,(R (R Z4905 u84 84) u90 90),Z657,Z657⟩,⟨(R u126 Z1535 126),Z5465,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,Z6888,Z2454,Z2454⟩,⟨Z3524,Z7558,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,Z7815,(R u65 Z67 65)⟩,⟨Z869,(R (R (R Z5075 u84 84) u90 90) u96 96),Z869,Z869⟩,⟨(R u99 Z1850 99),Z5700,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u117 Z2755 117),Z7060,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z326 71),Z4116,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1070,(R (R Z5195 u90 90) u96 96),Z1070,Z1070⟩,⟨(R u71 Z2019 71),(R Z6386 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7253 u28 28) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4415,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z5346 u90 90) u96 96) u114 114),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2254,Z6791,Z2254,Z2254⟩,⟨Z3380,(R Z7424 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z690,(R Z4931 u114 114),Z690,Z690⟩,⟨(R u1 Z1666 1),(R Z5514 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2501 u108 108),Z6917,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3569,(R Z7596 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3829,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5096 u84 84) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u117 Z1905 117),Z5821,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 Z2792 62),Z7102,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4183 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1105,Z5233,Z1105,Z1105⟩,⟨Z2067,(R Z6518 u108 108),Z2067,Z2067⟩,⟨Z3071,(R Z7303 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z584 76),(R Z4464 u96 96),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1296,(R Z5380 u90 90),Z1296,Z1296⟩,⟨Z2330,Z6824,Z2330,Z2330⟩,⟨Z3428,(R Z7479 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),Z4964,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R Z5545 u114 114),Z1723,Z1723⟩,⟨Z2570,Z6940,Z2570,Z2570⟩,⟨Z3618,(R Z7678 u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R Z7729 u108 108),(R u1 Z18 1)⟩,⟨(R Z779 u12 12),(R Z4996 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1762 u114 114),(R (R Z5602 u96 96) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u99 Z2656 99),Z6990,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z287,Z3875,Z287,Z287⟩,⟨(R Z969 u67 67),(R Z5128 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1954,Z6053,Z1954,Z1954⟩,⟨(R u56 Z2897 56),Z7164,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4271 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1132 7),(R Z5292 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6710,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3206 126),Z7350,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z635,(R Z4627 u114 114),Z635,Z635⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5433 u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2401,Z6872,Z2401,Z2401⟩,⟨Z3498,Z7517,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R Z7766 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),(R Z5059 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1832,(R (R Z5641 u96 96) u114 114),Z1832,Z1832⟩,⟨Z2681,Z7030,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z309 7),Z4063,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1044,(R Z5165 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1981 7),Z6269,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),(R Z7205 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4348 u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1177 u95 95),(R Z5329 u90 90),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2185 u108 108),Z6759,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3341,Z7396,Z3341,Z3341⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4909 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u31 Z1554 31),Z5481,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2472,Z6893,Z2472,Z2472⟩,⟨Z3531,(R Z7568 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3778,Z7836,(R u65 Z71 65)⟩,⟨Z877,(R (R Z5080 u84 84) u90 90),Z877,Z877⟩,⟨Z1857,(R Z5726 u114 114),Z1857,Z1857⟩,⟨(R u117 Z2764 117),Z7074,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4128 u84 84) u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1082,(R Z5201 u90 90),Z1082,Z1082⟩,⟨Z2030,(R Z6409 u28 28),Z2030,Z2030⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7269,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4428 u96 96),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5353 u90 90),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2265 u12 12) u43 43),Z6798,(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨Z3386,Z7442,Z3386,Z3386⟩⟩,⟨⟨Z696,(R (R Z4939 u90 90) u96 96),Z696,Z696⟩,⟨(R u65 Z1692 65),Z5521,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2506 u108 108),Z6921,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3591,(R Z7623 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3835,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z922,(R Z5103 u84 84),Z922,Z922⟩,⟨Z1919,(R Z5855 u114 114),Z1919,Z1919⟩,⟨Z2825,(R Z7114 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z365 71),Z4199,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1110,(R Z5240 u96 96),Z1110,Z1110⟩,⟨(R Z2077 u120 120),(R Z6549 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7309,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4495,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5395 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2339,Z6834,Z2339,Z2339⟩,⟨Z3445,(R Z7483 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),Z4969,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1732,(R Z5560 u114 114),Z1732,Z1732⟩,⟨Z2581,(R Z6955 u108 108),Z2581,Z2581⟩,⟨Z3633,(R Z7692 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R (R Z7744 u28 28) u108 108),(R u65 Z23 65)⟩,⟨(R u76 Z785 76),Z5010,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z5610 u96 96),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2666,(R (R Z6997 u28 28) u108 108),Z2666,Z2666⟩⟩,⟨⟨Z291,Z3879,Z291,Z291⟩,⟨Z976,(R Z5136 u84 84),Z976,Z976⟩,⟨Z1962,Z6098,Z1962,Z1962⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7168 u108 108),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4287 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1141 7),(R Z5313 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z6725,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7360 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z646,Z4655,Z646,Z646⟩,⟨Z1479,(R Z5438 u96 96),Z1479,Z1479⟩,⟨(R Z2423 u43 43),Z6877,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3505,(R Z7526 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3754,Z7806,(R u1 Z43 1)⟩,⟨(R u65 Z849 65),(R Z5063 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,Z5665,Z1836,Z1836⟩,⟨(R u56 Z2685 56),Z7034,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4071 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1051,(R (R Z5172 u84 84) u114 114),Z1051,Z1051⟩,⟨(R u7 Z1993 7),(R Z6333 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),(R Z7217 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4372 u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u56 Z1191 56),(R (R Z5334 u90 90) u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6774,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3355,(R Z7407 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z680,(R (R Z4915 u84 84) u114 114),Z680,Z680⟩,⟨(R u63 (R u31 Z1562 31) 63),Z5489,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6898,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3546,(R Z7584 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3784,(R Z7844 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,(R (R Z5086 u84 84) u90 90),Z882,Z882⟩,⟨Z1871,(R Z5741 u114 114),Z1871,Z1871⟩,⟨(R (R u117 Z2770 117) u125 125),Z7080,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4139 u84 84) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1095,Z5208,Z1095,Z1095⟩,⟨(R u56 Z2042 56),Z6442,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7285,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4439 u96 96),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u57 Z1245 57),(R Z5361 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2295,Z6804,Z2295,Z2295⟩,⟨Z3413,(R Z7448 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z702,(R Z4944 u90 90),Z702,Z702⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5526 u114 114),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u57 Z2521 57),Z6927,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3596,Z7630,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3854,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z938,(R (R Z5109 u84 84) u114 114),Z938,Z938⟩,⟨Z1928,(R Z5990 u28 28),Z1928,Z1928⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7126,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 Z369 71),Z4223,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1115,Z5248,Z1115,Z1115⟩,⟨(R Z2081 u120 120),(R Z6562 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3115,Z7320,Z3115,Z3115⟩⟩,⟨⟨Z599,Z4527,Z599,Z599⟩,⟨(R Z1365 u28 28),(R (R Z5403 u90 90) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2346 u125 125),(R Z6843 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3452,Z7488,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z740 71),Z4974,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1737,Z5570,Z1737,Z1737⟩,⟨Z2613,Z6966,Z2613,Z2613⟩,⟨Z3654,(R Z7696 u28 28),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,(R Z7719 u108 108),(R u1 Z7 1)⟩,⟨Z758,(R Z4983 u96 96),Z758,Z758⟩,⟨Z1749,(R Z5590 u96 96),Z1749,Z1749⟩,⟨Z2643,(R Z6978 u108 108),Z2643,Z2643⟩⟩,⟨⟨Z264,Z3862,Z264,Z264⟩,⟨Z956,(R (R Z5117 u84 84) u96 96),Z956,Z956⟩,⟨(R Z1946 u46 46),Z6026,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u56 Z2881 56),Z7147,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4255 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1123,Z5266,Z1123,Z1123⟩,⟨(R u57 Z2093 57),Z6666,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z7337,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z621,Z4559,Z621,Z621⟩,⟨(R Z1388 u95 95),Z5421,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u126 Z2384 126),Z6858,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,Z7498,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,(R (R Z7759 u28 28) u108 108),(R u65 Z32 65)⟩,⟨Z799,(R Z5036 u114 114),Z799,Z799⟩,⟨(R u107 (R u99 Z1805 99) 107),(R (R Z5626 u96 96) u114 114),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u56 Z2672 56),Z7014,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z296,Z3884,Z296,Z296⟩,⟨Z986,(R Z5143 u84 84),Z986,Z986⟩,⟨Z1971,Z6146,Z1971,Z1971⟩,⟨(R u57 Z2941 57),Z7185,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z458,(R Z4307 u90 90),Z458,Z458⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5319 u90 90),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R Z2157 u46 46),Z6733,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7388 u108 108),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z652,(R Z4688 u114 114),Z652,Z652⟩,⟨(R (R Z1497 u95 95) u125 125),Z5452,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u107 Z2438 107),Z6885,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3519,(R Z7553 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R Z7812 u108 108),(R u65 Z64 65)⟩,⟨Z859,(R Z5071 u84 84),Z859,Z859⟩,⟨(R u99 Z1845 99),(R Z5687 u114 114),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7049 u108 108),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z322 71),Z4103,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1060,(R Z5185 u84 84),Z1060,Z1060⟩,⟨(R u71 Z2013 71),(R Z6362 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2965,(R Z7244 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R Z514 u12 12),(R Z4399 u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u56 Z1200 56),(R (R Z5342 u90 90) u96 96),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u107 (R u99 Z2235 99) 107),Z6782,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3375,Z7418,Z3375,Z3375⟩⟩,⟨⟨Z686,(R Z4924 u96 96),Z686,Z686⟩,⟨(R u31 Z1614 31),(R Z5510 u96 96),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2490,Z6906,Z2490,Z2490⟩,⟨Z3564,(R (R Z7593 u28 28) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3826,(R Z7851 u108 108),(R Z165 u12 12)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5092 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1900 117),(R Z5774 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7093,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4168 u84 84) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1102 u30 30),(R Z5222 u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2057,Z6502,Z2057,Z2057⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7293,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4448 u96 96) u114 114),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1279 121),(R Z5374 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6814 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3424,Z7465,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z710 7),Z4958,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1715,Z5540,Z1715,Z1715⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6932,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3615,(R Z7649 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,Z7726,(R u1 Z15 1)⟩,⟨Z773,(R Z4989 u96 96),Z773,Z773⟩,⟨(R Z1759 u114 114),(R Z5598 u96 96),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u99 Z2649 99),Z6987,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨Z270,Z3868,Z270,Z270⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5122 u84 84) u96 96),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1951,Z6042,Z1951,Z1951⟩,⟨(R u56 Z2888 56),Z7158,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4264 u90 90) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1127,Z5275,Z1127,Z1127⟩,⟨(R u121 Z2115 121),(R Z6694 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3203 126),(R Z7343 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z629,Z4571,Z629,Z629⟩,⟨(R Z1392 u95 95),Z5426,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u126 Z2391 126),Z6862,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3475,(R Z7508 u108 108),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,(R (R Z7763 u28 28) u108 108),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),Z5049,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,(R Z5633 u96 96),Z1829,Z1829⟩,⟨(R u56 Z2678 56),(R Z7027 u108 108),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4051 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z996 u28 28),(R (R Z5151 u84 84) u114 114),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1975,Z6226,Z1975,Z1975⟩,⟨(R (R u57 Z2948 57) u61 61),Z7200,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4320 u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u71 Z1167 71),(R Z5325 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2171,(R Z6744 u108 108),Z2171,Z2171⟩,⟨Z3323,(R Z7392 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z663,(R Z4906 u84 84),Z663,Z663⟩,⟨(R u126 Z1536 126),Z5466,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2459,Z6889,Z2459,Z2459⟩,⟨Z3527,Z7559,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,Z7817,(R u65 Z68 65)⟩,⟨Z873,(R (R Z5076 u84 84) u90 90),Z873,Z873⟩,⟨(R u99 Z1851 99),(R Z5711 u114 114),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u117 Z2757 117),Z7063,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4123 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1076,(R Z5196 u90 90),Z1076,Z1076⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6394,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7255 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),Z4416,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5347 u90 90) u96 96),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2256,Z6793,Z2256,Z2256⟩,⟨Z3382,(R Z7430 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z692,Z4935,Z692,Z692⟩,⟨(R u1 Z1668 1),(R (R Z5515 u96 96) u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2502 u108 108),Z6918,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3570,Z7607,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3830,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5097 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1909 117),(R Z5826 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7105,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4184 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1106,(R Z5235 u96 96),Z1106,Z1106⟩,⟨Z2069,Z6526,Z2069,Z2069⟩,⟨(R Z3092 u64 64),Z7305,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z586 76),Z4469,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5390 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2332,(R Z6825 u108 108),Z2332,Z2332⟩,⟨Z3430,Z7480,Z3430,Z3430⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4966 u96 96),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1724,Z5546,Z1724,Z1724⟩,⟨Z2573,(R Z6942 u108 108),Z2573,Z2573⟩,⟨Z3619,(R Z7682 u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,Z7730,(R u65 Z20 65)⟩,⟨(R Z780 u12 12),Z5000,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1763 u114 114),(R Z5603 u96 96),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u99 Z2658 99),(R Z6993 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z288,Z3876,Z288,Z288⟩,⟨Z971,(R Z5131 u84 84),Z971,Z971⟩,⟨Z1957,Z6058,Z1957,Z1957⟩,⟨(R (R u56 Z2899 56) u64 64),Z7165,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4275 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1135 7),Z5296,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6713,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3207 126),(R Z7356 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z638,Z4631,Z638,Z638⟩,⟨Z1447,(R Z5435 u96 96),Z1447,Z1447⟩,⟨(R u63 Z2404 63),(R Z6874 u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3500,(R Z7518 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3750,(R Z7768 u28 28),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),(R (R Z5060 u84 84) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,(R Z5645 u96 96),Z1833,Z1833⟩,⟨Z2682,(R Z7031 u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z310 7),Z4065,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1046 u53 53),(R (R Z5166 u84 84) u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1986 7),Z6273,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),Z7210,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4363,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1182,(R Z5330 u90 90),Z1182,Z1182⟩,⟨(R Z2186 u108 108),(R Z6760 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3351,Z7398,Z3351,Z3351⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4911 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5482 u114 114),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6895,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3533,Z7573,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z87,Z3780,(R Z7837 u108 108),Z87⟩,⟨Z878,(R (R Z5081 u84 84) u90 90),Z878,Z878⟩,⟨Z1860,(R Z5732 u114 114),Z1860,Z1860⟩,⟨(R (R u117 Z2766 117) u125 125),Z7077,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z334,(R Z4131 u84 84),Z334,Z334⟩,⟨Z1083,(R (R Z5202 u90 90) u114 114),Z1083,Z1083⟩,⟨Z2035,(R Z6410 u28 28),Z2035,Z2035⟩,⟨(R u57 Z3020 57),Z7270,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4431 u96 96),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1235,(R Z5355 u90 90),Z1235,Z1235⟩,⟨(R (R Z2266 u12 12) u43 43),Z6801,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3388,Z7443,Z3388,Z3388⟩⟩,⟨⟨Z699,(R Z4940 u90 90),Z699,Z699⟩,⟨(R u65 Z1694 65),Z5522,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R Z6922 u28 28),Z2507,Z2507⟩,⟨Z3593,Z7624,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3837,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z924,(R Z5105 u84 84),Z924,Z924⟩,⟨Z1924,Z5974,Z1924,Z1924⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7120,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4203 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1112,(R (R Z5241 u96 96) u114 114),Z1112,Z1112⟩,⟨Z2078,(R Z6550 u28 28),Z2078,Z2078⟩,⟨Z3102,Z7314,Z3102,Z3102⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4507,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1341,(R (R Z5397 u90 90) u114 114),Z1341,Z1341⟩,⟨(R Z2342 u125 125),(R Z6835 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3446,(R Z7484 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4971,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1734,Z5564,Z1734,Z1734⟩,⟨Z2582,Z6957,Z2582,Z2582⟩,⟨Z3635,(R (R Z7693 u28 28) u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,(R Z7746 u28 28),(R u65 Z28 65)⟩,⟨Z788,Z5014,Z788,Z788⟩,⟨(R u99 Z1794 99),(R (R Z5611 u96 96) u114 114),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u56 Z2667 56),(R Z6999 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z292,Z3880,Z292,Z292⟩,⟨Z977,(R Z5138 u84 84),Z977,Z977⟩,⟨Z1963,Z6114,Z1963,Z1963⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7169 u108 108),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z436,(R Z4288 u90 90),Z436,Z436⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z5314 u90 90) u96 96),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2136,Z6726,Z2136,Z2136⟩,⟨(R u63 (R u31 Z3229 31) 63),Z7372,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨Z647,Z4667,Z647,Z647⟩,⟨Z1481,(R Z5441 u96 96),Z1481,Z1481⟩,⟨(R u107 Z2428 107),(R Z6878 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3509,(R (R Z7527 u28 28) u108 108),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R Z7808 u108 108),(R u1 Z44 1)⟩,⟨(R u65 Z851 65),(R Z5065 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,(R Z5666 u114 114),Z1837,Z1837⟩,⟨Z2686,Z7035,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z317 7),(R Z4072 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1053 117),(R Z5173 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1997 7),(R Z6334 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7222,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4376,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1193,(R Z5335 u90 90),Z1193,Z1193⟩,⟨(R u107 (R u99 Z2230 99) 107),(R Z6775 u108 108),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3357,Z7408,Z3357,Z3357⟩⟩,⟨⟨Z681,(R Z4916 u84 84),Z681,Z681⟩,⟨(R u63 (R u31 Z1563 31) 63),Z5492,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2482,Z6899,Z2482,Z2482⟩,⟨Z3547,Z7586,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z141,Z3786,(R Z7845 u108 108),Z141⟩,⟨Z884,(R Z5088 u84 84),Z884,Z884⟩,⟨Z1893,Z5745,Z1893,Z1893⟩,⟨(R (R u117 Z2771 117) u125 125),Z7084,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4151 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1098 u30 30),(R Z5209 u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 Z2044 56),Z6446,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3033 57),(R Z7287 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4440 u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1248 57),(R Z5363 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,Z6807,Z2310,Z2310⟩,⟨Z3415,(R (R Z7449 u28 28) u108 108),Z3415,Z3415⟩⟩,⟨⟨Z703,(R (R Z4946 u90 90) u114 114),Z703,Z703⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5530,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u57 Z2522 57),(R Z6928 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3609,(R Z7639 u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3858,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z940,(R Z5110 u84 84),Z940,Z940⟩,⟨Z1931,Z5998,Z1931,Z1931⟩,⟨(R u63 Z2842 63),(R Z7132 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4227,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1116,Z5251,Z1116,Z1116⟩,⟨(R Z2082 u120 120),Z6610,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3118 u108 108),(R Z7322 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z603,(R Z4531 u114 114),Z603,Z603⟩,⟨Z1369,(R (R Z5406 u90 90) u114 114),Z1369,Z1369⟩,⟨(R Z2347 u125 125),(R (R Z6844 u28 28) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3454,Z7490,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z742 71),Z4977,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1738,(R Z5572 u114 114),Z1738,Z1738⟩,⟨Z2620,(R Z6967 u108 108),Z2620,Z2620⟩,⟨Z3661,Z7707,Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40504 ok40504)
