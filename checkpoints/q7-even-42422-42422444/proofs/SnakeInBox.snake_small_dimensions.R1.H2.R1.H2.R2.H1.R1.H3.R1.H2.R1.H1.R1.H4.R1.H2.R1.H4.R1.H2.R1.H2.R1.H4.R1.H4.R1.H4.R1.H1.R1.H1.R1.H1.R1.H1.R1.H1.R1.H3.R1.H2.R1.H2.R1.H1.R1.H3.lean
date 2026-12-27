import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s35711 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195235) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 10469310492) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979623499) (lf 1008916274136842312) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962059) (lf 7010456384819777716246) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95117487743109) (lf 954848892238331932) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390243469) (lf 5771804712) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 126458467762266) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161204) (lf 7453376403172240179226) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7748434236364146507923) (lf 116553870114827) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 5100716084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321749) (lf 1044949471014486096) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 1044936279626416164) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186381) (lf 1008916276754251848) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231119024) (lf 1035944469373550646) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1908963) (lf 972886380558991372) (lf 1908963) (lf 1908963)) (node (lf 3522869) (lf 7453376415266868084784) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138823) (lf 3424627) (lf 1138823) (lf 1138823)) (node (lf 57727649128485) (lf 8633913981795782049820) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249124504285802504266) (lf 9150639012831959007304) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1941677) (lf 972868789043773462) (lf 1941677) (lf 1941677))) (node (node (lf 647215) (lf 94567328481320) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 622632) (lf 3154468903) (lf 3154468903)) (node (lf 14832804051) (lf 909804098395127820) (lf 14832804051) (lf 14832804051)) (node (lf 2105565) (lf 909818389160312864) (lf 2105565) (lf 2105565))) (node (node (lf 47830836371475) (lf 109960223064118) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015911276699) (lf 109956934729780) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034719) (lf 8191020978444014092300) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277079) (lf 7453277330577507614758) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 622603) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 1117019159478976566) (lf 15235375299) (lf 15235375299)) (node (lf 108203214755541699262988326) (lf 7010456383720266088468) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408193) (lf 118760544862278) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 102816082649251) (lf 85767678951452) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448519) (lf 15033172044) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 8560226081394077073430) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 123151745089547) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 1053936877918650412) (lf 1450033) (lf 1450033)) (node (lf 16711885013) (lf 909817292534661156) (lf 16711885013) (lf 16711885013)) (node (lf 140753998954686) (lf 118760543928352) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 32437673631771) (lf 442379) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738356244527) (lf 1035947767908483124) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332555735073) (lf 8781343810401557757964) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277089) (lf 972886382303821862) (lf 3277089) (lf 3277089))) (node (node (lf 10625756950164884652048) (lf 119852807929867) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687883331) (lf 8486484160886587736122) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143297191) (lf 7674584206371291693076) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244363) (lf 1044953873557291070) (lf 3244363) (lf 3244363)))) (node (node (node (lf 145140367032336) (lf 85765396856843) (lf 145140367032336) (lf 145140367032336)) (node (lf 26941055082509) (lf 123155772080156) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 128657088397396) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991349) (lf 6494019610548032061466) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 981879286095626284) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 1116987273641558060) (lf 3691421747) (lf 3691421747)) (node (lf 122610379350171) (lf 111063023394890) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293443) (lf 8560036937906308562980) (lf 3293443) (lf 3293443))) (node (node (lf 8043492070650799079562) (lf 1053944576715079738) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 864796144299262110) (lf 1053944574500094006) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1153045214564909264) (lf 828755799320117260) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260715) (lf 999900283755282474) (lf 3260715) (lf 3260715))) (node (node (lf 15235080355) (lf 15033491552) (lf 15235080355) (lf 15235080355)) (node (lf 7047094345) (lf 1053947873035124800) (lf 7047094345) (lf 7047094345)) (node (lf 15638257865) (lf 7305766418486741418004) (lf 15638257865) (lf 15638257865)) (lf 3359063)))) (node (node (node (node (lf 155659) (lf 3359083) (lf 155659) (lf 155659)) (node (lf 10847144912193109418018) (lf 864776894657495068) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 120410416439491) (lf 116561655005256) (lf 120410416439491) (lf 120410416439491)) (node (lf 1071986469458690250) (lf 891795194289324054) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 702640716170477700) (lf 981870489734168604) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130303739076749) (lf 1053944574500093992) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 126458870415456) (lf 14698586323) (lf 14698586323)) (node (lf 136904835801273) (lf 8560199061995336056858) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 46732801122309) (lf 119852807651339) (lf 46732801122309) (lf 46732801122309)) (node (lf 16711688377) (lf 442420) (lf 16711688377) (lf 16711688377)) (node (lf 6241820701) (lf 5682263784414951669772) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 972886382169604132) (lf 3244303) (lf 3244303))) (node (node (lf 846763051944411276) (lf 1117002667811340360) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5570617411) (lf 119852807929910) (lf 5570617411) (lf 5570617411)) (node (lf 15906709669) (lf 8781559983183671934988) (lf 15906709669) (lf 15906709669)) (node (lf 3522871) (lf 7674755358550294872112) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 8265006121918684200988) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1035944469373550668) (lf 1695823) (lf 1695823)) (node (lf 13503516619794991923246) (lf 7453277321781414592534) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302673) (lf 105557411561483) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 1053958868151468072) (lf 7449468967) (lf 7449468967)) (node (lf 14832803989) (lf 118757188919316) (lf 14832803989) (lf 14832803989)) (node (lf 1810621) (lf 1044926379994693664) (lf 1810621) (lf 1810621))) (node (node (lf 1252047979033116695) (lf 116557561364534) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 855787295844221082) (lf 123151745384500) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12913153249393488019486) (lf 7305586270103599759372) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244315) (lf 8560081975002093977638) (lf 3244315) (lf 3244315))) (node (node (lf 6375858207) (lf 116557561380948) (lf 6375858207) (lf 6375858207)) (node (lf 1646725) (lf 102260353368122) (lf 1646725) (lf 1646725)) (node (lf 128108608643239) (lf 8559982885914686996500) (lf 128108608643239) (lf 128108608643239)) (node (lf 3547567) (lf 118760813297738) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155205) (lf 3539325) (lf 1155205) (lf 1155205)) (node (lf 6862972516324592599178) (lf 10469605404) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972619) (lf 1117021358502264908) (lf 14966972619) (lf 14966972619)) (node (lf 1007667) (lf 101165404782618) (lf 1007667) (lf 1007667))) (node (node (lf 3288473613) (lf 327691) (lf 3288473613) (lf 3288473613)) (node (lf 35737416572945) (lf 1008900880973873196) (lf 35737416572945) (lf 35737416572945)) (node (lf 16711885001) (lf 101166210834470) (lf 16711885001) (lf 16711885001)) (node (lf 2105569) (lf 999910174259494944) (lf 2105569) (lf 2105569))) (node (node (lf 85231410240267290920763402) (lf 900822189115768890) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148511) (lf 1053965465221333044) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401323032608) (lf 855760899175350284) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3260709) (lf 8560199068592405823526) (lf 3260709) (lf 3260709))) (node (node (lf 2617548835) (lf 1106006) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504854511682) (lf 123157785346106) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8781695141208057757862) (lf 7453232284685629177876) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490125) (lf 1044953874094161990) (lf 3490125) (lf 3490125)))) (node (node (node (lf 352267) (lf 85771235541020) (lf 352267) (lf 352267)) (node (lf 11068262641749675245580) (lf 128653330300956) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 123709085573321) (lf 14630469718) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147495) (lf 7453250302382673575962) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570207763) (lf 11543863340) (lf 5570207763) (lf 5570207763)) (node (lf 12550824099) (lf 11543429164) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 122058139721822) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 972870989006585892) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236565) (lf 900825487650652224) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028256) (lf 109956934729782) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913024067) (lf 7305703363693911605260) (lf 6913024067) (lf 6913024067)) (node (lf 3457325) (lf 972888581595545642) (lf 3457325) (lf 3457325))) (node (node (lf 1351717) (lf 15436144742) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 116561118134336) (lf 15638012103) (lf 15638012103)) (node (lf 1925227) (lf 972886381095862292) (lf 1925227) (lf 1925227)) (lf 3391835)))) (node (node (node (node (lf 548883) (lf 3162479) (lf 548883) (lf 548883)) (node (lf 126455045701766) (lf 10469408796) (lf 126455045701766) (lf 126455045701766)) (node (lf 981897982089117834) (lf 8634058121173113978952) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1071985919098699946) (lf 1071939182068498454) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 139275) (lf 1008892087766876188) (lf 139275) (lf 139275)) (node (lf 8707709976289488486540) (lf 1053947873035026472) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569875) (lf 128658296356966) (lf 14698569875) (lf 14698569875)) (node (lf 1007723) (lf 792723697592205344) (lf 1007723) (lf 1007723))) (node (node (lf 10537312403) (lf 1105972) (lf 10537312403) (lf 10537312403)) (node (lf 32439015923739) (lf 981886979388424244) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 6272559594774731063308) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 8560226089090658467876) (lf 3178773) (lf 3178773))) (node (node (lf 8117414155484147122316) (lf 119855827861580) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630403) (lf 136347495612470) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 8781587004781436207116) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 972891880533131312) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 7822320292945868685340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 704588) (lf 7449747535) (lf 7449747535)) (node (lf 16040943847) (lf 118759605059606) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433739) (lf 9328754728) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 1053962166686400552) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 909811794976522266) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248936127) (lf 909823886718533664) (lf 17248936127) (lf 17248936127))) (node (node (lf 14563860629) (lf 119855827861558) (lf 14563860629) (lf 14563860629)) (node (lf 12685107373) (lf 116554004594740) (lf 12685107373) (lf 12685107373)) (node (lf 15101321423) (lf 6272586616372495335436) (lf 15101321423) (lf 15101321423)) (node (lf 3375389) (lf 936849888703545382) (lf 3375389) (lf 3375389))) (node (node (lf 12819095703) (lf 1008922874092453972) (lf 12819095703) (lf 12819095703)) (node (lf 43435608825923) (lf 12482871354) (lf 43435608825923) (lf 43435608825923)) (node (lf 135805324288199) (lf 855765297221861396) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227975) (lf 127557845844072) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 102263641554955) (lf 1237127) (lf 1237127)) (node (lf 8633913991695749628042) (lf 8634031075386093895708) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040845519) (lf 8265123246295321624660) (lf 16040845519) (lf 16040845519)) (node (lf 111830139851395718072385586) (lf 936833390257373210) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 663569) (lf 94567328546860) (lf 663569) (lf 663569)) (node (lf 106114751783085) (lf 102266124582956) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909905947) (lf 101166479269930) (lf 52232909905947) (lf 52232909905947)) (node (lf 17248821441) (lf 127557845188640) (lf 17248821441) (lf 17248821441))) (node (node (lf 102815008792731) (lf 954865381221548043) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732412989545260630046) (lf 15704342580) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 141302345490649) (lf 6272631652368769122316) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227943) (lf 8781587019075087368230) (lf 3227943) (lf 3227943))) (node (node (lf 3422871587) (lf 1008926169741606923) (lf 3422871587) (lf 3422871587)) (node (lf 8486430125394151096454) (lf 136351925076026) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 7453250299084138692628) (lf 1908841) (lf 1908841)) (node (lf 3260753) (lf 1044953874765250640) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1400971) (lf 864776899690758172) (lf 1400971) (lf 1400971)) (node (lf 11068532859376786243596) (lf 1053936877918584872) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912791167120) (lf 1117015860944044118) (lf 114912791167120) (lf 114912791167120)) (node (lf 7986798647) (lf 7453277323980437848090) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 102263909990452) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703204) (lf 9150566939844758159404) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 999920078253801626) (lf 118760007491646) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211529) (lf 7674638258362913259556) (lf 3211529) (lf 3211529))) (node (node (lf 51129505521685) (lf 981890280943468608) (lf 51129505521685) (lf 51129505521685)) (node (lf 141300197744825) (lf 5771984950) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892579) (lf 909828289194442764) (lf 1892579) (lf 1892579)) (node (lf 3211569) (lf 1044953872215113770) (lf 3211569) (lf 3211569))) (node (node (lf 10773096719422698307588) (lf 15704342539) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14564335817) (lf 119859653066816) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133265261609034) (lf 972888580119150612) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3162463)))) (node (node (node (node (lf 1138821) (lf 3342703) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 981870486713974812) (lf 2751782949) (lf 2751782949)) (node (lf 8634058124478159274122) (lf 123158724870216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315497005) (lf 828753600967917590) (lf 7315497005) (lf 7315497005))) (node (node (lf 253963) (lf 10470088732) (lf 253963) (lf 253963)) (node (lf 3288719403) (lf 13422362664) (lf 3288719403) (lf 3288719403)) (node (lf 1531287651155091538) (lf 666609718919331852) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1007709) (lf 765703198936973344) (lf 1007709) (lf 1007709))) (node (node (lf 14295474325) (lf 102263641554998) (lf 14295474325) (lf 14295474325)) (node (lf 105016045559987) (lf 954868679756480564) (lf 105016045559987) (lf 105016045559987)) (node (lf 1008927827197329564) (lf 7305577262904345001996) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293461) (lf 7453250308979743342630) (lf 3293461) (lf 3293461))) (node (node (lf 2214846487) (lf 123154631229516) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 1053965465221333046) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 7674521155976508391444) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277119) (lf 891817192172601406) (lf 3277119) (lf 3277119)))) (node (node (node (lf 106501) (lf 3187075) (lf 106501) (lf 106501)) (node (lf 129204361732267) (lf 8633977032190565351452) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989319) (lf 14630469708) (lf 6375989319) (lf 6375989319)) (node (lf 16040911055) (lf 972886381230080022) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695879) (lf 5771689995) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 15704342568) (lf 16040452267) (lf 16040452267)) (node (lf 12618104419007622332438) (lf 111058526748704) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577716415) (lf 891817184522125344) (lf 16577716415) (lf 16577716415))) (node (node (lf 14496743572) (lf 126452897726518) (lf 14496743572) (lf 14496743572)) (node (lf 12684992669) (lf 119852807929908) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708908190) (lf 7305604284502109274124) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522845) (lf 1071957877524906022) (lf 3522845) (lf 3522845))) (node (node (lf 53330676293663) (lf 14227767307) (lf 53330676293663) (lf 53330676293663)) (node (lf 56630151028807) (lf 1008908577555529786) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526567) (lf 6125057704176870785044) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408201) (lf 8560199081786545356862) (lf 3408201) (lf 3408201)))) (node (node (node (lf 145138219352068) (lf 85771235426332) (lf 145138219352068) (lf 145138219352068)) (node (lf 59926672416811) (lf 10469687324) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750412361) (lf 8486511196778003169364) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859795) (lf 6272640667264605274138) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 954857688062918700) (lf 11879456909) (lf 11879456909)) (node (lf 97318457409680) (lf 109962706092076) (lf 97318457409680) (lf 97318457409680)) (node (lf 104576584825608357357961242) (lf 909823889604427824) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227907) (lf 7305658340891777351716) (lf 3227907) (lf 3227907))) (node (node (lf 120409073885339) (lf 981886982408585274) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575599) (lf 954865381221548086) (lf 12953575599) (lf 12953575599)) (node (lf 9445746397716005191888) (lf 828753600296828940) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457321) (lf 7453277332776530870314) (lf 3457321) (lf 3457321))) (node (node (lf 12013838499) (lf 14630469643) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 954868679756578880) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 7453277320681902964756) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424597) (lf 1071984269159415912) (lf 3424597) (lf 3424597)))) (node (node (node (lf 80999653353768227677749252) (lf 85767007469579) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 5771788328) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 16643981398) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 936849887898239002) (lf 2023655) (lf 2023655))) (node (node (lf 12013723795) (lf 109955995041803) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 128654404042796) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321755) (lf 118760812798026) (lf 6510321755) (lf 6510321755)) (node (lf 3326217) (lf 891813892295540772) (lf 3326217) (lf 3326217))) (node (node (lf 10478164982626875768844) (lf 1116998269764829248) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 869299194305118384) (lf 622646) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15772475619) (lf 7305766414088694906892) (lf 15772475619) (lf 15772475619)) (node (lf 3391797) (lf 999900284157935664) (lf 3391797) (lf 3391797))) (node (node (lf 1368103) (lf 16644137080) (lf 1368103) (lf 1368103)) (node (lf 1044953874766045382) (lf 128655746220096) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 131407546245323) (lf 8560226080294565445652) (lf 131407546245323) (lf 131407546245323)) (lf 3440993))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (node (lf 10846928735012546469922) (lf 1116978477548240924) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 58829174300739) (lf 1053952271081635912) (lf 58829174300739) (lf 58829174300739)) (node (lf 131407411962027) (lf 7453178242589612261398) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 95118293082253) (lf 85770967367708) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 442408) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839151171) (lf 128657491050586) (lf 5839151171) (lf 5839151171)) (node (lf 206716307144808) (lf 972886381498515482) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1220629) (lf 116557561364532) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 5771804724) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321741) (lf 122060287205470) (lf 6510321741) (lf 6510321741)) (node (lf 3326221) (lf 7453340379872779288612) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230797) (lf 13422878792) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620096901296) (lf 1053958868151468086) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1941731) (lf 7674755338759085572108) (lf 1941731) (lf 1941731)) (node (lf 3359031) (lf 7674737344151785357360) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 102265050841116) (lf 7046766629) (lf 7046766629)) (node (lf 12249052440094493458444) (lf 136352864600136) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1957999) (lf 8560036930209727168534) (lf 1957999) (lf 1957999))) (node (node (lf 9961593105864873607178) (lf 9060122664) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 4228243499) (lf 136347495530536) (lf 4228243499) (lf 4228243499)) (node (lf 14295916693) (lf 909804098797781004) (lf 14295916693) (lf 14295916693)) (node (lf 2105533) (lf 936839987327189024) (lf 2105533) (lf 2105533))) (node (node (lf 47832447049751) (lf 5100716043) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911211163) (lf 13422362676) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690001999) (lf 8559955859918876213260) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293463) (lf 7674638259462424887334) (lf 3293463) (lf 3293463))) (node (node (lf 6375596059) (lf 1138764) (lf 6375596059) (lf 6375596059)) (node (lf 1646787) (lf 15704342582) (lf 1646787) (lf 1646787)) (node (lf 108203214782563847118569510) (lf 7305604288900155785236) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3440961) (lf 1044943977549987910) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (node (lf 129204361715875) (lf 981870486714155036) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966989007) (lf 1117015860944044108) (lf 14966989007) (lf 14966989007)) (node (lf 974931) (lf 999917874599149590) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 126453166161960) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 11543150636) (lf 35737416622125) (lf 35737416622125)) (node (lf 136904298930377) (lf 909817292937314340) (lf 136904298930377) (lf 136904298930377)) (node (lf 140753462083774) (lf 1044943972181000224) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 50031738724379) (lf 1138742) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356211759) (lf 1053962166686400564) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401457348688) (lf 747674506507845644) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326241) (lf 8560181054193896308774) (lf 3326241) (lf 3326241))) (node (node (lf 87046201075363972919820304) (lf 119856096297046) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12027664488512367419458) (lf 8634058113476532584506) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 135805189808295) (lf 6494001592850987663380) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342667) (lf 972891882009526342) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1138699) (lf 85771235524636) (lf 1138699) (lf 1138699)) (node (lf 59926672416805) (lf 9150593952646429409308) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396576851988690042896) (lf 9150639019429028773972) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958549) (lf 828755800259641370) (lf 958549) (lf 958549))) (node (node (lf 1543675923) (lf 1008900880973791243) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 8634031084182186917932) (lf 3959857203) (lf 3959857203)) (node (lf 121510733373595) (lf 111063023444042) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 6494019616045590200356) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539944263818) (lf 12483354682) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1581121) (lf 12482723894) (lf 1581121) (lf 1581121)) (node (lf 1153045214430691536) (lf 7305676342096147333132) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3309867) (lf 7453340383171314171946) (lf 3309867) (lf 3309867))) (node (node (lf 12013887651) (lf 15033171979) (lf 12013887651) (lf 12013887651)) (node (lf 1477237857751474246) (lf 12885524544) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 136904835915977) (lf 7453340371076686266388) (lf 136904835915977) (lf 136904835915977)) (lf 3408215)))) (node (node (node (node (lf 286731) (lf 3441003) (lf 286731) (lf 286731)) (node (lf 127005338427555) (lf 85767007666204) (lf 127005338427555) (lf 127005338427555)) (node (lf 129206509461699) (lf 1053952271081717832) (lf 129206509461699) (lf 129206509461699)) (node (lf 1071986469458690218) (lf 909809593067241494) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 774698310208405636) (lf 981870486713761803) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 12482723880) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916739) (lf 128657893703776) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410315186392) (lf 1044953871141371930) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10182836931262867980292) (lf 119856096297012) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16644571321) (lf 136347495350324) (lf 16644571321) (lf 16644571321)) (node (lf 6241755165) (lf 666609712812425228) (lf 6241755165) (lf 6241755165)) (node (lf 3260687) (lf 7674755351953225105444) (lf 3260687) (lf 3260687))) (node (node (lf 990878240020267148) (lf 116557292929100) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6644359235) (lf 123151745466422) (lf 6644359235) (lf 6644359235)) (node (lf 1908901) (lf 972891878117212172) (lf 1908901) (lf 1908901)) (node (lf 3359035) (lf 972888581998198832) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (node (lf 32438747504683) (lf 8633941003393546321948) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465227) (lf 1053958868151468108) (lf 5436465227) (lf 5436465227)) (node (lf 1648378493627121710) (lf 7674638250666331865110) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1433745) (lf 109960491499560) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 14227767336) (lf 7449600047) (lf 7449600047)) (node (lf 990910679573217428) (lf 101165137092630) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140753327849660) (lf 891806189405683744) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 10256777044239291965458) (lf 9060401206) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 855787295844155546) (lf 128649974612020) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025195727) (lf 7453160222693544607756) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277083) (lf 855785095410728998) (lf 3277083) (lf 3277083))) (node (node (lf 10671579287) (lf 981901276059746388) (lf 10671579287) (lf 10671579287)) (node (lf 1745029) (lf 981886979388571706) (lf 1745029) (lf 1745029)) (node (lf 135805726957799) (lf 747678904554356756) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457347) (lf 1044946176573243466) (lf 3457347) (lf 3457347)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 1116978477548535836) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714443) (lf 16643981388) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 855768595756744730) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 1138728) (lf 5435957261) (lf 5435957261)) (node (lf 91880723694654925561987088) (lf 1053936877918666796) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1117015867454554312) (lf 909818392046288934) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2105537) (lf 1071967769371164704) (lf 2105537) (lf 2105537))) (node (node (lf 85232590831888008332066826) (lf 900822184887795723) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96111964126363120197550110) (lf 15033172020) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025212121) (lf 891789696731185164) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309861) (lf 8781559997477323096102) (lf 3309861) (lf 3309861))) (node (node (lf 2885984291) (lf 704523) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 126456320278586) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076843046387410583718) (lf 7674593213570546450452) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178833) (lf 972891882277961802) (lf 3178833) (lf 3178833)))) (node (node (node (lf 614411) (lf 837755296490422283) (lf 614411) (lf 614411)) (node (lf 11068532859376786292772) (lf 136349911810076) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085524113) (lf 1117012562409111638) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147479) (lf 7674611231267590848538) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 9060139060) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 1116987273641639980) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 909831586185822270) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 828759099465662500) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 954868683179196480) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 1008916274136809526) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913024035) (lf 7453277316283856453644) (lf 6913024035) (lf 6913024035)) (node (lf 3506477) (lf 8191264189316566958122) (lf 3506477) (lf 3506477))) (node (node (lf 29139809902627) (lf 15435874315) (lf 29139809902627) (lf 29139809902627)) (node (lf 119311039013063) (lf 1053947873035206720) (lf 119311039013063) (lf 119311039013063)) (node (lf 59930565173323) (lf 8191246162823429537812) (lf 59930565173323) (lf 59930565173323)) (lf 3440987)))) (node (node (node (node (lf 548899) (lf 3244399) (lf 548899) (lf 548899)) (node (lf 126455515504774) (lf 837755296490635292) (lf 126455515504774) (lf 126455515504774)) (node (lf 1053955576127045770) (lf 119860189937736) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 6272631657866327261206) (lf 1941613) (lf 1941613))) (node (node (lf 253969) (lf 1035913685531148316) (lf 253969) (lf 253969)) (node (lf 8707709974640019669132) (lf 12885426216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 981901281160872082) (lf 136354877866086) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007707) (lf 891802890870751264) (lf 1007707) (lf 1007707))) (node (node (lf 14295408787) (lf 425995) (lf 14295408787) (lf 14295408787)) (node (lf 11585104751532957909034) (lf 1035930175722176564) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305045) (lf 6493920523659648335884) (lf 15101305045) (lf 15101305045)) (node (lf 3195157) (lf 1044953871812460580) (lf 3195157) (lf 3195157))) (node (node (lf 990895282651824268) (lf 119852807847947) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1663171) (lf 1008926169741606966) (lf 1663171) (lf 1663171)) (node (lf 57731273482311) (lf 1044953870201847820) (lf 57731273482311) (lf 57731273482311)) (node (lf 3522875) (lf 8560226095687728234544) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3473785) (lf 1597603) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 900805693153017884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 136347495612492) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994831) (lf 7453340372176197894166) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695883) (lf 116557292929064) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 14630469672) (lf 16040468655) (lf 16040468655)) (node (lf 65426780905495) (lf 909811795379175450) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248805055) (lf 108863999754272) (lf 17248805055) (lf 17248805055))) (node (node (lf 14564139159) (lf 119852807667723) (lf 14564139159) (lf 14564139159)) (node (lf 12685107357) (lf 1008922871206674484) (lf 12685107357) (lf 12685107357)) (node (lf 15101321375) (lf 6493947545257412608012) (lf 15101321375) (lf 15101321375)) (node (lf 3391773) (lf 118759605190694) (lf 3391773) (lf 3391773))) (node (node (lf 14966579351) (lf 1035944471588290644) (lf 14966579351) (lf 14966579351)) (node (lf 47833655337027) (lf 954865381355978810) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805324288167) (lf 891794094777696276) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260743) (lf 7453376422963449479230) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 123154362793995) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 116558702215196) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 8634058127770183745620) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023651) (lf 6272631660065350516762) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 94561624227851) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 7822284272944942678060) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 909820591069544490) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 6272640672762163413028) (lf 3162371) (lf 3162371))) (node (node (lf 120407194837147) (lf 954865384912748602) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691405487) (lf 1117021358502264884) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345490641) (lf 7674584201973245181964) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260711) (lf 999917875672891430) (lf 3260711) (lf 3260711))) (node (node (lf 6644097059) (lf 1035947770123173978) (lf 6644097059) (lf 6644097059)) (node (lf 1035937878814244998) (lf 8633977051981774651456) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500755017) (lf 7674611227969055965204) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342673) (lf 1071975472529522768) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1663115) (lf 900805696441352220) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 11543085096) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159329751184) (lf 15435874390) (lf 123159329751184) (lf 123159329751184)) (node (lf 7986667575) (lf 855785094605422618) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 105562176487476) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461703188) (lf 8634085127377715462188) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 990912328639266970) (lf 118760544362566) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227913) (lf 972874287541518372) (lf 3227913) (lf 3227913))) (node (node (lf 10478164982626875818004) (lf 981890277923356683) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 141300197744817) (lf 119852807847990) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925347) (lf 936849886958714892) (lf 1925347) (lf 1925347)) (node (lf 3244337) (lf 909828291610361904) (lf 3244337) (lf 3244337))) (node (node (lf 11611185315) (lf 15704612970) (lf 11611185315) (lf 11611185315)) (node (lf 15638077641) (lf 8634085138372831739968) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133265261609002) (lf 8560199058696801173524) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 1008892084880850972) (lf 3288670247) (lf 3288670247)) (node (lf 59928820162635) (lf 9150593976835685220424) (lf 59928820162635) (lf 59928820162635)) (node (lf 1639370194860736556) (lf 7305658333195195957270) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 385035) (lf 10469212171) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 116553870311464) (lf 3288719399) (lf 3288719399)) (node (lf 12544308438262509879316) (lf 792710508485935116) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 893021) (lf 792724797103849504) (lf 893021) (lf 893021))) (node (node (lf 14295408773) (lf 102258474139659) (lf 14295408773) (lf 14295408773)) (node (lf 105016045559979) (lf 12885426228) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826911) (lf 7453151215494289850380) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 972870989140803622) (lf 3162391) (lf 3162391))) (node (node (lf 4228128799) (lf 128651921014860) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 15033172022) (lf 14161600707) (lf 14161600707)) (node (lf 56631493189671) (lf 6125012668180596998164) (lf 56631493189671) (lf 56631493189671)) (node (lf 3309887) (lf 909831590682116158) (lf 3309887) (lf 3309887)))) (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (node (lf 102815948431523) (lf 109961632350236) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 1117012562409111628) (lf 7449731143) (lf 7449731143)) (node (lf 16040911023) (lf 8560181045397803286550) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433759) (lf 119855827861544) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 16643981352) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930389) (lf 111058929401888) (lf 136904298930389) (lf 136904298930389)) (node (lf 16040845503) (lf 909831583300042784) (lf 16040845503) (lf 16040845503))) (node (node (lf 14497022102) (lf 128651921014838) (lf 14497022102) (lf 14497022102)) (node (lf 864795044787617948) (lf 123151745466420) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1843297) (lf 7453178237092054122508) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 7453340380972290916390) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293661) (lf 14228217940) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687899719) (lf 1053944574500323386) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008828350631) (lf 6493992585651732906004) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457353) (lf 972891881472655422) (lf 3457353) (lf 3457353)))) (node (node (node (lf 145140366835716) (lf 774704906874748956) (lf 145140366835716) (lf 145140366835716)) (node (lf 24741897609229) (lf 8634058096983858167836) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 123159530176596) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 828753601236353050) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 954857684640038923) (lf 14026940557) (lf 14026940557)) (node (lf 105564995960976) (lf 94563771973676) (lf 105564995960976) (lf 105564995960976)) (node (lf 104576584825608357357895706) (lf 909823890007081008) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3252619) (lf 7453232293481722200100) (lf 3252619) (lf 3252619))) (node (node (lf 120409073901723) (lf 981886979388424203) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575583) (lf 102260353220662) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764496) (lf 7305658327697637818380) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162411) (lf 972874287944171562) (lf 3162411) (lf 3162411))) (node (node (lf 15235063971) (lf 14630871130) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 981890277923455040) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621353597059530792) (lf 7674638249566820237332) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3473749))) (node (node (node (lf 81000833945388945089052676) (lf 85771235721244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 119852807651368) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 8634085152666482901082) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 999900282681540634) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 5100699659) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 9150638997438796218412) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869909) (lf 1044946172076949578) (lf 6241869909) (lf 6241869909)) (node (lf 3178765) (lf 909828290805055524) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 954873081225707592) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595545776) (lf 116554004594742) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007331) (lf 7453340366678639755276) (lf 15504007331) (lf 15504007331)) (node (lf 3424565) (lf 1044936280431722544) (lf 3424565) (lf 3424565))) (node (node (lf 30239321546787) (lf 85767007567900) (lf 30239321546787) (lf 30239321546787)) (node (lf 1663051) (lf 136352327729216) (lf 1663051) (lf 1663051)) (node (lf 131407546245291) (lf 1044953870738718740) (lf 131407546245291) (lf 131407546245291)) (lf 3490145))))) (node (node (node (node (node (lf 286725) (lf 3228009) (lf 286725) (lf 286725)) (node (lf 10847144907794660253730) (lf 8633850931400998748188) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 99739700883462732043010058) (lf 13422395464) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411765419) (lf 8191048005539336503318) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95118293049477) (lf 85767678558219) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 102260353220648) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151123) (lf 9150639022727563657306) (lf 5839151123) (lf 5839151123)) (node (lf 136905775456441) (lf 7674755346455666966554) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46732801122323) (lf 9060401204) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512780695877238806) (lf 119852807667764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321693) (lf 127557845344360) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 972881984123027492) (lf 3162383) (lf 3162383))) (node (node (lf 103914386137229) (lf 13422362635) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 14227767350) (lf 1597507) (lf 1597507)) (node (lf 1859749) (lf 972888579582279692) (lf 1859749) (lf 1859749)) (node (lf 3408183) (lf 972886382974910512) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (node (lf 7046832169) (lf 864776895462899740) (lf 7046832169) (lf 7046832169)) (node (lf 12249124504285601153036) (lf 981901273039798348) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 61030076833839) (lf 7453250300183650320406) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187979) (lf 3624206347) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 116554004594728) (lf 7449468971) (lf 7449468971)) (node (lf 14832836821) (lf 936825696562053132) (lf 14832836821) (lf 14832836821)) (node (lf 1941725) (lf 118758396182560) (lf 1941725) (lf 1941725))) (node (node (lf 1252030385236402194) (lf 116557292929078) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 102816351084699) (lf 116553870311476) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690001951) (lf 8781316788803793485836) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162395) (lf 972874287675736102) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 116557292945492) (lf 4228112407) (lf 4228112407)) (node (lf 1745091) (lf 16643981366) (lf 1745091) (lf 1745091)) (node (lf 131407277777123) (lf 7453178241490100633620) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506497) (lf 1071965575314260038) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 129205167055019) (lf 1008892084881031196) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040730831) (lf 15435874380) (lf 16040730831) (lf 16040730831)) (node (lf 974899) (lf 747682203089240090) (lf 974899) (lf 974899))) (node (node (lf 139277) (lf 128652189450280) (lf 139277) (lf 139277)) (node (lf 35737416622121) (lf 94563100704812) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101272265) (lf 118758262661156) (lf 15101272265) (lf 15101272265)) (node (lf 135255903944894) (lf 936859778536783904) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 32437673615379) (lf 136348502523958) (lf 32437673615379) (lf 32437673615379)) (node (lf 35738356211743) (lf 14630469684) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457348640) (lf 765688905285763084) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195173) (lf 7674755353052736733222) (lf 3195173) (lf 3195173))) (node (node (lf 10625756967207516225552) (lf 123154631229526) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12027736546106405347394) (lf 119859250413626) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 9076870068535266394310) (lf 828753600833699860) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391821) (lf 8560226107782356140102) (lf 3391821) (lf 3391821)))) (node (node (node (lf 106507) (lf 85770967105564) (lf 106507) (lf 106507)) (node (lf 59926672416781) (lf 8634112140179386712092) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396644407632502292496) (lf 136353669906516) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958517) (lf 7010528444612839030810) (lf 958517) (lf 958517))) (node (node (lf 1812111379) (lf 1008900883859898412) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 116559775957036) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066955) (lf 114361558327376) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 7010528450110397169700) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539877081226) (lf 12483387450) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356162593) (lf 1116994970222805046) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 7453250294686092181516) (lf 1859683) (lf 1859683)) (node (lf 3375405) (lf 7453376411968333201450) (lf 3375405) (lf 3375405))) (node (node (lf 15235113123) (lf 15033524320) (lf 15235113123) (lf 15235113123)) (node (lf 14027399367) (lf 8043735284817523802176) (lf 14027399367) (lf 14027399367)) (node (lf 16712016073) (lf 7453376399873705295892) (lf 16712016073) (lf 16712016073)) (lf 3424599)))) (node (node (node (node (lf 548875) (lf 3457387) (lf 548875) (lf 548875)) (node (lf 95668720124038) (lf 954848888547082268) (lf 95668720124038) (lf 95668720124038)) (node (lf 129207314800843) (lf 13422477384) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071986469458493610) (lf 936831191234117654) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 774704907479523466) (lf 981870490002604060) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707709976289488486564) (lf 1116994970222805032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916691) (lf 9150639026026098540640) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315186360) (lf 747687700647411744) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10182981046450943836164) (lf 126452897726516) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1531963) (lf 864793387331960884) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 6051198665889813790732) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 972888581192892452) (lf 3293455) (lf 3293455))) (node (node (lf 990895282651873428) (lf 116553870311435) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 6644392003) (lf 126450683002934) (lf 6644392003) (lf 6644392003)) (node (lf 1941669) (lf 8191291194421656813580) (lf 1941669) (lf 1941669)) (node (lf 3391803) (lf 8560199074089963962416) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3408249) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 105563585773596) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 14227767372) (lf 5436465223) (lf 5436465223)) (node (lf 1648378493358686254) (lf 855785094336987158) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695889) (lf 9060319272) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 1117009263874179112) (lf 11879702699) (lf 11879702699)) (node (lf 52232641470535) (lf 118757323137046) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249001663) (lf 909820588183601184) (lf 17249001663) (lf 17249001663))) (node (node (lf 86871553228934) (lf 5771804683) (lf 86871553228934) (lf 86871553228934)) (node (lf 846779546229620890) (lf 622644) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101321435) (lf 7674521151578461880332) (lf 15101321435) (lf 15101321435)) (node (lf 3293467) (lf 891813892429758502) (lf 3293467) (lf 3293467))) (node (node (lf 12819095707) (lf 981901273039798283) (lf 12819095707) (lf 12819095707)) (node (lf 116561655906436) (lf 1008908577555447866) (lf 116561655906436) (lf 116561655906436)) (node (lf 131407277777095) (lf 765693303332274196) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162439) (lf 118761215950928) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1220741) (lf 85770966892555) (lf 1220741) (lf 1220741)) (node (lf 8633913991695816810634) (lf 8043735265026314502172) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972615) (lf 14227783764) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 891797393312579610) (lf 811059) (lf 811059))) (node (node (lf 270353) (lf 136348502523944) (lf 270353) (lf 270353)) (node (lf 11215841098488869093392) (lf 11543167020) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794139) (lf 909818392448942118) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 118761215098912) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590957989897477251082) (lf 102259682131979) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732417495893935505438) (lf 1117015860944044084) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025212113) (lf 909804095509102604) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162407) (lf 972891879862042662) (lf 3162407) (lf 3162407))) (node (node (lf 6644080675) (lf 1138774) (lf 6644080675) (lf 6644080675)) (node (lf 127007486173379) (lf 128655343566906) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266164902) (lf 8560036929110215540756) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211601) (lf 1044953874362597450) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1155211) (lf 837755301926486044) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786292748) (lf 94563771711528) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 123159329751240) (lf 1053965465221333078) (lf 123159329751240) (lf 123159329751240)) (node (lf 8121147447) (lf 8191120065332397817882) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 3624304651) (lf 5570256915) (lf 5570256915)) (node (lf 102266595197074) (lf 8634058105779951190060) (lf 102266595197074) (lf 102266595197074)) (node (lf 999920078253867210) (lf 909831586588475454) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3383707) (lf 7305703376888051138596) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 954868679756480523) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421873) (lf 13422362678) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181459523) (lf 972874285930905612) (lf 7181459523) (lf 7181459523)) (node (lf 3522861) (lf 8560199070791429079082) (lf 3522861) (lf 3522861))) (node (node (lf 29140078338083) (lf 15436177510) (lf 29140078338083) (lf 29140078338083)) (node (lf 128107132035271) (lf 12885606464) (lf 128107132035271) (lf 128107132035271)) (node (lf 61030076604459) (lf 8560181044298291658772) (lf 61030076604459) (lf 61030076604459)) (lf 3490139)))) (node (node (node (node (lf 9518817198302440800260) (lf 3285391) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1035923583015338118) (lf 85767007682588) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173398212746) (lf 8486511190180933402696) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7315742797) (lf 7453223278585886048278) (lf 7315742797) (lf 7315742797))) (node (node (lf 385041) (lf 1053928081825431563) (lf 385041) (lf 385041)) (node (lf 8707709976289488437388) (lf 1008916274136809512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1744981) (lf 136355146301546) (lf 1744981) (lf 1744981)) (node (lf 1007675) (lf 909817289648668704) (lf 1007675) (lf 1007675))) (node (node (lf 117108525670547) (lf 1138740) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104751532957909018) (lf 12482723892) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101304989) (lf 828743704692031500) (lf 15101304989) (lf 15101304989)) (node (lf 3227925) (lf 6494019617145101828134) (lf 3227925) (lf 3227925))) (node (node (lf 1302559) (lf 119856096297036) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 1053962166686400566) (lf 1728707) (lf 1728707)) (node (lf 61029942616135) (lf 7305586274501646270484) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211583) (lf 999917876343980080) (lf 3211583) (lf 3211583)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 8043681221830785957916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 1008926169741606988) (lf 6375989323) (lf 6375989323)) (node (lf 16040943823) (lf 8191210135125922136086) (lf 16040943823) (lf 16040943823))) (node (node (lf 1302663) (lf 116553870016523) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 15033172008) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248672326) (lf 118757591572506) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577847519) (lf 111063023042592) (lf 16577847519) (lf 16577847519))) (node (node (lf 14564139157) (lf 119856096297014) (lf 14564139157) (lf 14564139157)) (node (lf 12953559213) (lf 14227767348) (lf 12953559213) (lf 12953559213)) (node (lf 14967070927) (lf 828747003226963980) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 999900283486847014) (lf 3440925) (lf 3440925))) (node (node (lf 14966841503) (lf 1053958870097805396) (lf 14966841503) (lf 14966841503)) (node (lf 56629748359235) (lf 8634031091878768312378) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608413863) (lf 909808493555613716) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293511) (lf 7674755366246876266558) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1630343) (lf 85770966990876) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 9150539909450900865052) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 119860995244116) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 7453223280784909303834) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 837764092583575563) (lf 5436088337) (lf 5436088337)) (node (lf 864788446912544912) (lf 8633941012189639344172) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 50033349713947) (lf 909820591472197674) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 6494001601647080685604) (lf 3187075) (lf 3187075))) (node (node (lf 102814874558611) (lf 102263641784378) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405471) (lf 16643981364) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709890961617) (lf 972867688861040652) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309863) (lf 1044953871946678310) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 1053962168901124186) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278150) (lf 109964048269376) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500754985) (lf 828759098391920660) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375445) (lf 8781695128555888640080) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1155085) (lf 900805692213133323) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 1116987273641295912) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322158224) (lf 1117019159478976598) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2040055) (lf 891813891624452122) (lf 2040055) (lf 2040055))) (node (node (lf 14161191059) (lf 105557411659787) (lf 14161191059) (lf 14161191059)) (node (lf 11363716796102272647188) (lf 123156845821996) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 999919527894007962) (lf 936859781019861066) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260681) (lf 8191147092427720228900) (lf 3260681) (lf 3260681))) (node (node (lf 10478164982626875817996) (lf 1008911876090232843) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115557171377) (lf 123151745384502) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859779) (lf 118759604977676) (lf 1859779) (lf 1859779)) (node (lf 3309873) (lf 936849889374634032) (lf 3309873) (lf 3309873))) (node (node (lf 11611185285) (lf 16644104312) (lf 11611185285) (lf 11611185285)) (node (lf 15638143177) (lf 123158187999296) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133265261412394) (lf 972891878654083092) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (node (lf 7046766631) (lf 10469425180) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921869) (lf 126457259802696) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941739) (lf 7453232285785140805654) (lf 1941739) (lf 1941739))) (node (node (lf 385055) (lf 10470121500) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 5771984936) (lf 4228259887) (lf 4228259887)) (node (lf 1531287651155091476) (lf 891789699885613068) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 1711434936395595868) (lf 101166210138144) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 954848892909928580) (lf 105562176487478) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399583387) (lf 109956263641140) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690034775) (lf 7674512144379207122956) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 828759099599880230) (lf 3211543) (lf 3211543))) (node (node (lf 6375612447) (lf 128652189450316) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 1117015860944044086) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 6272586620770541846548) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 118760007991358) (lf 3350935) (lf 3350935)))) (node (node (node (lf 303109) (lf 3375485) (lf 303109) (lf 303109)) (node (lf 129204227498147) (lf 9150485866255372320796) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 1035951066443415628) (lf 7449862223) (lf 7449862223)) (node (lf 1076488969238724782) (lf 7674755344256643710998) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695903) (lf 119856096297000) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 94561624293420) (lf 16040452263) (lf 16040452263)) (node (lf 15101272277) (lf 14496522272) (lf 15101272277) (lf 15101272277)) (node (lf 140753999085790) (lf 909835981346619424) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 14497022100) (lf 128652189450294) (lf 14497022100) (lf 14497022100)) (node (lf 1564735) (lf 704564) (lf 1564735) (lf 1564735)) (node (lf 53332690051105) (lf 7674539165976971395084) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211553) (lf 7453376409769309945894) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293649) (lf 1117009264881107028) (lf 53330676293649) (lf 53330676293649)) (node (lf 47834057990211) (lf 12482953274) (lf 47834057990211) (lf 47834057990211)) (node (lf 135805726941383) (lf 7305649324896429572116) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162443) (lf 8191291221909447508030) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1188989886728896516) (lf 774704907143184412) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 59926403964965) (lf 119857237147676) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395921) (lf 9150593983432754987092) (lf 53331750395921) (lf 53331750395921)) (node (lf 1728691) (lf 7453232287984164061210) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 94567328825388) (lf 14027202705) (lf 14027202705)) (node (lf 105564995944592) (lf 1053936877918847020) (lf 105564995944592) (lf 105564995944592)) (node (lf 104576584816600607743361050) (lf 936845487771353136) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260675) (lf 7674593222366639472676) (lf 3260675) (lf 3260675))) (node (node (lf 120409073868947) (lf 1035930177937129530) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325103) (lf 981886979388424246) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214564942040) (lf 7453232280287582666764) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195179) (lf 855785095679164458) (lf 3195179) (lf 3195179))) (node (node (lf 11476983971) (lf 1117012563415990362) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 1008911876090331200) (lf 5436416071) (lf 5436416071)) (node (lf 13282196222757367775272) (lf 909828289731313684) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3490133))) (node (node (node (lf 81000834017446539126980612) (lf 954848891969896476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 128649974415400) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107603027) (lf 123159932829786) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583272) (lf 7453340374375221149722) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013756563) (lf 9328754740) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 136350985551916) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869901) (lf 1044946172479602762) (lf 6241869901) (lf 6241869901)) (node (lf 3195149) (lf 936849888569327652) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186389) (lf 109960223178824) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620231151800) (lf 981901273039798326) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15772442819) (lf 7674701295563557027852) (lf 15772442819) (lf 15772442819)) (node (lf 3473717) (lf 7305766433879904206896) (lf 3473717) (lf 3473717))) (node (node (lf 30239724216359) (lf 1008892084880736284) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081294923) (lf 954873077803089992) (lf 50033081294923) (lf 50033081294923)) (node (lf 130307900334283) (lf 8560289130689348747284) (lf 130307900334283) (lf 130307900334283)) (lf 3514795))))) (node (node (node (node (node (lf 548869) (lf 3309929) (lf 548869) (lf 548869)) (node (lf 10847144912193109426215) (lf 94568469331996) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 99740291233317385788735498) (lf 954873077937373256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207851638955) (lf 747680004065984534) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 6346382602072256233604) (lf 85771235803164) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 981886979388424232) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586627) (lf 136354072559706) (lf 6107586627) (lf 6107586627)) (node (lf 141303956185273) (lf 972888580521803802) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46732801187861) (lf 5771788299) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503480342) (lf 123151745204276) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241820749) (lf 5534689831825006821388) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 7453376408669798318116) (lf 3211535) (lf 3211535))) (node (node (lf 121506572181645) (lf 13422911560) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033746499) (lf 1117009263874179126) (lf 5033746499) (lf 5033746499)) (node (lf 1941737) (lf 8191264172823892541452) (lf 1941737) (lf 1941737)) (node (lf 3424567) (lf 8560181059691454447664) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (node (lf 10920940892388331929636) (lf 8043645193033766928412) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12249124504285802504204) (lf 1008922871206674508) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1648378493627318350) (lf 7305703369191469744150) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1187975) (lf 102263641554984) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 1008922871206674472) (lf 4228243495) (lf 4228243495)) (node (lf 14564368533) (lf 118756652048396) (lf 14564368533) (lf 14564368533)) (node (lf 1941693) (lf 999890383049900064) (lf 1941693) (lf 1941693))) (node (node (lf 1252047977422446610) (lf 116553870131211) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 855787295844221098) (lf 119852807847988) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12913153249393756454942) (lf 5682272791614206427148) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195163) (lf 8191147093527231856678) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 116554004594699) (lf 6375596055) (lf 6375596055)) (node (lf 1745097) (lf 109963645616186) (lf 1745097) (lf 1745097)) (node (lf 128108608643271) (lf 7674539170375017906196) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522881) (lf 936859785516154954) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 129205167022243) (lf 1053928081825824796) (lf 129205167022243) (lf 129205167022243)) (node (lf 13893198023) (lf 15704342604) (lf 13893198023) (lf 13893198023)) (node (lf 1007699) (lf 765696601867157530) (lf 1007699) (lf 1007699))) (node (node (lf 2214731789) (lf 1105960) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605737) (lf 94563771793452) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711950553) (lf 101166210785318) (lf 16711950553) (lf 16711950553)) (node (lf 2105593) (lf 118760812396576) (lf 2105593) (lf 2105593))) (node (node (lf 50031738740763) (lf 864793387331960843) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148527) (lf 1117012562409111604) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401457250336) (lf 101164465258508) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227941) (lf 972888581327110182) (lf 3227941) (lf 3227941))) (node (node (lf 1335331) (lf 126452897726550) (lf 1335331) (lf 1335331)) (node (lf 12027736550504854519879) (lf 8634085135074296856634) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 9076870068535266394278) (lf 7305658332095684329492) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457357) (lf 8781587036667273412678) (lf 3457357) (lf 3457357)))) (node (node (node (lf 221195) (lf 85765531074571) (lf 221195) (lf 221195)) (node (lf 59926403915789) (lf 126454307012636) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396644407632502259728) (lf 1053962166686400598) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023543) (lf 7305676349792728727578) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 11543085067) (lf 3422724115) (lf 3422724115)) (node (lf 3691405347) (lf 1053936877918928940) (lf 3691405347) (lf 3691405347)) (node (lf 122610245066907) (lf 14497022075) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 7453250307880231714852) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 1116994971229945914) (lf 1286173) (lf 1286173)) (node (lf 175926223028272) (lf 12885426230) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 972870987395973132) (lf 7181492323) (lf 7181492323)) (node (lf 3440941) (lf 7674755355251759988778) (lf 3440941) (lf 3440941))) (node (node (lf 8338730055520019054755) (lf 1117015861950873696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 8634031095177303195712) (lf 14564270279) (lf 14564270279)) (node (lf 136355080093896) (lf 7674737328758622568468) (lf 136355080093896) (lf 136355080093896)) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3178861) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 1008892084880834588) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314768067) (lf 8265123239698251857992) (lf 129207314768067) (lf 129207314768067)) (node (lf 1062978719843958954) (lf 118757322391574) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 774704907278172292) (lf 1008892084880637963) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707655931444491223180) (lf 954868679756480552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569923) (lf 136354475212896) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315055288) (lf 765702099425329184) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10182981059645083369476) (lf 128652189450292) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638576050203) (lf 102260353220660) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 6124985642184786214924) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 972891879727824932) (lf 3326223) (lf 3326223))) (node (node (lf 990895282651873420) (lf 116557561364556) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11880144581317376917571) (lf 704566) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 129757943185572) (lf 8560226075896518934540) (lf 129757943185572) (lf 129757943185572)) (node (lf 3440955) (lf 8781560002974881234992) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 900805692481929244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 1117009263874179148) (lf 6376005711) (lf 6376005711)) (node (lf 13503516619794991923246) (lf 891813891356016662) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302667) (lf 5100601355) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 704552) (lf 11879702695) (lf 11879702695)) (node (lf 47834326425623) (lf 765696606900404250) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248936159) (lf 891809487940616224) (lf 17248936159) (lf 17248936159))) (node (node (lf 12416376981) (lf 9328836662) (lf 12416376981) (lf 12416376981)) (node (lf 12953559227) (lf 136347495530548) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195679) (lf 6125012663782550487052) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326235) (lf 909828290939273254) (lf 3326235) (lf 3326235))) (node (node (lf 14966579355) (lf 981901276328181844) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 1053944574500241466) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 101165002129428) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211591) (lf 1044949475108126800) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1351813) (lf 9060024331) (lf 1351813) (lf 1351813)) (node (lf 8633913990596238000266) (lf 8265096193911231774748) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714439) (lf 1117009263874195540) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 909811792090497050) (lf 679987) (lf 679987))) (node (node (lf 401425) (lf 94561490010123) (lf 401425) (lf 401425)) (node (lf 11215908654132681310224) (lf 8633913990591875072044) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52233044189259) (lf 118758396878886) (lf 52233044189259) (lf 52233044189259)) (node (lf 17249018049) (lf 1044949469739221024) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590957989897410068490) (lf 954865384644313146) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893667069982) (lf 15435874356) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025179345) (lf 936825693675978764) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211559) (lf 8560226090190170095654) (lf 3211559) (lf 3211559))) (node (node (lf 2886000675) (lf 136348502523990) (lf 2886000675) (lf 2886000675)) (node (lf 927851487757353094) (lf 9150639005135377612858) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870067985174806694) (lf 7305676346494193844244) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 999917878491463760) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1269899) (lf 864776894657298443) (lf 1269899) (lf 1269899)) (node (lf 11068532857727317475340) (lf 1035922479140667432) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008921229322158224) (lf 15033172054) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798679) (lf 8781415875692177211418) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 102263641554996) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 119858310889516) (lf 29140480991253) (lf 29140480991253)) (node (lf 999920078253867162) (lf 936853184352747582) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178761) (lf 7453277329477995986980) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 105562176667712) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 116553870311478) (lf 106115691389105) (lf 106115691389105)) (node (lf 13060772241828601151522) (lf 891813890684928012) (lf 13060772241828601151522) (lf 13060772241828601151522)) (node (lf 3178801) (lf 8781559999676346351658) (lf 3178801) (lf 3178801))) (node (node (lf 29140078370853) (lf 1117019160485757030) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906183) (lf 8634058116775067467840) (lf 128107668906183) (lf 128107668906183)) (node (lf 58830516477995) (lf 7674755343157132083220) (lf 58830516477995) (lf 58830516477995)) (lf 3539291)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 954848888547098652) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173196812426) (lf 8634085142770878251080) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742765) (lf 7674584207470803320854) (lf 7315742765) (lf 7315742765))) (node (node (lf 647185) (lf 1053928084040663068) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 1053952271081603112) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 666609718516678668) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007725) (lf 936838887815544864) (lf 1007725) (lf 1007725))) (node (node (lf 10537312389) (lf 136348502523956) (lf 10537312389) (lf 10537312389)) (node (lf 11585104749883086422042) (lf 105558217064500) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832803997) (lf 7010429357724455305228) (lf 14832803997) (lf 14832803997)) (node (lf 3277077) (lf 828755801064947750) (lf 3277077) (lf 3277077))) (node (node (lf 2214846491) (lf 123151745384459) (lf 2214846491) (lf 2214846491)) (node (lf 1859779) (lf 14630469686) (lf 1859779) (lf 1859779)) (node (lf 61029942616103) (lf 7453160227091591118868) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244351) (lf 1044953872617766960) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 8265042150715703230492) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731147) (lf 1053962166686400588) (lf 7449731147) (lf 7449731147)) (node (lf 16040943791) (lf 7674737329858134196246) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433735) (lf 9060401192) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 15435874344) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856248672278) (lf 12349038624) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577847487) (lf 114361557975072) (lf 16577847487) (lf 16577847487))) (node (node (lf 12349259924) (lf 123151745204235) (lf 12349259924) (lf 12349259924)) (node (lf 12953559197) (lf 1117009263874179124) (lf 12953559197) (lf 12953559197)) (node (lf 14967070879) (lf 7010456379322219577356) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 1044936279760633894) (lf 3490077) (lf 3490077))) (node (node (lf 999903581552459926) (lf 14228185172) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 47834058006599) (lf 116560715481146) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526599) (lf 936830091722489876) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342663) (lf 972888582937722942) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4899282949) (lf 85764591550475) (lf 4899282949) (lf 4899282949)) (node (lf 26941055131661) (lf 1053928081825906716) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 9150566961834990714964) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023603) (lf 7674584209669826576410) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 94567060308012) (lf 5436219409) (lf 5436219409)) (node (lf 105564995961004) (lf 105564659515436) (lf 105564995961004) (lf 105564995961004)) (node (lf 104576584825608357357961290) (lf 118758665314346) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195139) (lf 828753601907441700) (lf 3195139) (lf 3195139))) (node (node (lf 120407060603027) (lf 102260353220619) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575611) (lf 102259682132022) (lf 12953575611) (lf 12953575611)) (node (lf 141302345441489) (lf 6272640659568023879692) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326247) (lf 7305703380186586021930) (lf 3326247) (lf 3326247))) (node (node (lf 11476967587) (lf 14630838362) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 9150485886046581620800) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273269289) (lf 7305703368091958116372) (lf 57731273269289) (lf 57731273269289)) (node (lf 3391829) (lf 1044957173837004894) (lf 3391829) (lf 3391829)))) (node (node (node (lf 42334217805837) (lf 900805696709787676) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577771) (lf 102258474123304) (lf 130304007577771) (lf 130304007577771)) (node (lf 123159329702032) (lf 15704342614) (lf 123159329702032) (lf 123159329702032)) (node (lf 16712130791) (lf 909828290133966874) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 109960223064116) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461588500) (lf 126455380754476) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1810525) (lf 936859781422514250) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 8560081973902582349860) (lf 3293449) (lf 3293449))) (node (node (lf 10478164980977407000588) (lf 12885426187) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197695665) (lf 128649974612022) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859747) (lf 999900281742016524) (lf 1859747) (lf 1859747)) (node (lf 3375413) (lf 118759605272624) (lf 3375413) (lf 3375413))) (node (node (lf 94569074278532) (lf 16643981323) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668971721) (lf 126456722931776) (lf 128107668971721) (lf 128107668971721)) (node (lf 109412288167125515646877738) (lf 8191291198819703324692) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (node (lf 3288670245) (lf 1116978477548355612) (lf 3288670245) (lf 3288670245)) (node (lf 59928820162573) (lf 128656283091016) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726061) (lf 7674593214670058078230) (lf 15906726061) (lf 15906726061))) (node (node (lf 647199) (lf 1116978478555529244) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 123151745384488) (lf 7449485359) (lf 7449485359)) (node (lf 14564368595) (lf 891789700288266252) (lf 14564368595) (lf 14564368595)) (node (lf 2105581) (lf 891803990382395424) (lf 2105581) (lf 2105581))) (node (node (lf 1237015) (lf 105557411676171) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 954873077803057204) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034767) (lf 972858892767887372) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227927) (lf 7305703377987562766374) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 1105996) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 15435874358) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 828747003763834900) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375425) (lf 936857586492899398) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 129205167038635) (lf 954848888547278876) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448523) (lf 1053965465221333068) (lf 14027448523) (lf 14027448523)) (node (lf 1007735) (lf 972891878788300822) (lf 1007735) (lf 1007735))) (node (node (lf 1695919) (lf 123154362794024) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 94563100688428) (lf 16040583343) (lf 16040583343)) (node (lf 14564368585) (lf 792723702625468452) (lf 14564368585) (lf 14564368585)) (node (lf 140753999085758) (lf 936857579513495584) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 1269787) (lf 1105974) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 136347495612468) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332689952801) (lf 8559982881516640485388) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244321) (lf 7674737338654227218470) (lf 3244321) (lf 3244321))) (node (node (lf 10625612834976808796176) (lf 119855827861590) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630151012419) (lf 8265123232001670463546) (lf 56630151012419) (lf 56630151012419)) (node (lf 135805726941351) (lf 7453223277486374420500) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195211) (lf 999917877283504190) (lf 3195211) (lf 3195211)))) (node (node (node (lf 145140367032324) (lf 85770967089180) (lf 145140367032324) (lf 145140367032324)) (node (lf 59926403964941) (lf 8634085118581622439964) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750363153) (lf 126458065109076) (lf 53331750363153) (lf 53331750363153)) (node (lf 135255098540210) (lf 8191102050933888303130) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 114361021636748) (lf 981879282806915083) (lf 114361021636748) (lf 114361021636748)) (node (lf 1466419) (lf 11543347244) (lf 1466419) (lf 1466419)) (node (lf 122610379350219) (lf 108864000188486) (lf 122610379350219) (lf 122610379350219)) (node (lf 3285391) (lf 972868789983297572) (lf 3285391) (lf 3285391))) (node (node (lf 6862900449933387776138) (lf 1053944576446644282) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325087) (lf 1008908577555300406) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214564942032) (lf 7674593209172499939340) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244331) (lf 909828291207708714) (lf 3244331) (lf 3244331))) (node (node (lf 12013854883) (lf 1053965467436007520) (lf 12013854883) (lf 12013854883)) (node (lf 7047028807) (lf 1035933474257207360) (lf 7047028807) (lf 7047028807)) (node (lf 16712016103) (lf 936849887495585812) (lf 16712016103) (lf 16712016103)) (lf 3539285))) (node (node (node (lf 86321394720901) (lf 954848888546885643) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915728511141) (lf 426024) (lf 103915728511141) (lf 103915728511141)) (node (lf 5704933443) (lf 9150593986731289870426) (lf 5704933443) (lf 5704933443)) (node (lf 1693419988264583272) (lf 8191210137324945391642) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161240211) (lf 116557292929076) (lf 14161240211) (lf 14161240211)) (node (lf 11437260579116744491030) (lf 102258474139700) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6241869853) (lf 118761215451216) (lf 6241869853) (lf 6241869853)) (node (lf 3244301) (lf 118759605174308) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230805) (lf 981894678989979720) (lf 121506572230805) (lf 121506572230805)) (node (lf 1153027620231151792) (lf 1008922871206674486) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15772442787) (lf 7453376395475658784780) (lf 15772442787) (lf 15772442787)) (node (lf 3506485) (lf 7453340386469849055280) (lf 3506485) (lf 3506485))) (node (node (lf 56628540153895) (lf 1053928081825529884) (lf 56628540153895) (lf 56628540153895)) (node (lf 50032947060803) (lf 981894675969966152) (lf 50032947060803) (lf 50032947060803)) (node (lf 130307900137643) (lf 828747003898052630) (lf 130307900137643) (lf 130307900137643)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p35711 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fc16c516b808e023a8b4c2fb0ea9459e11a800f02911c36051870d22cb1fcc40b862ca2c702b416d5161a1da1d7a8a6c0cf086645328afc42b070e45761ee83c48e13028c38490ed00b9456e14090be8dc300f40e586e104694566003805a8e1f1c3c051515784a60b628aac0a901760b628a9c5ed080d454619f81bea29f02ec05a820ca29b08941ef86daa2971c140515093a126081240fc841103e19428a4c8290e3e44928a3c391094e0eb28a2c219007a01628a1d0ed0ee5422e8458060a283033410d829b0ea943361b282cea13f14fc2334755a19a1fcc3aa8203001e001484f50cd8dee1c8c8664799902a1e62852c0a3214a071289fc25305a91c8639082d4a27b0a0416e50a9802a028c85486d6a2771fcc3b150ab80e242aa89cc0bf08e9403629f842f20191ede3ce87b6a26f0dbc16d50d9a1b2028a89ac04704f644ce0eb81f6a2631c1c051500d8146119c8068704a25f036416a512d82ce06fa895d0ef037d43e602590f8a253031403c805b224f43b437f512581d60492117c30f045d448e27c84810a3a1362881c0532205448605d9118a23f01a4117511d858e0daa3c6c8410f19446e40a8760a23302a416d511781b2442a381c7d30f3a1c0a88ac05508820f3e1c883cea2271d8c3f98700a223036414082d4a21f0abc16d50e180da036414090e0a21b20bc3d146e38dc61f4a370c763002a1fcc370510b85020b62884c2af041919fe33f91078d3a20b4420883ea20b1df43acc81b0eb11ba637487dca2070abc843507588ee15123f4c8410fd11e2e83a878a905f20c441751018e1a028a3ebc8410fad43fe33282e305e540de3ad9037059543760e790dd211d1bb61b386ed0f1543f617182f0a1f7111406050f983aa07da873c66505c6439a87bc0a321521d7287ac8390eb543ce0e7859d041143c64148750a1df1cfc876c8290de5438e10d90e2a1d70d8c16750e98146430c09550e785e2419418a50e590961e2a20ac073082943263ae90c90599438e01d80588dfb20ec37e476f8ede0b327fec6510d3a3ff440e41478e0a1d6c0518147046943860238086a1bf01a40e790d121bb08c43a790db90761d7286cc70510721bea86bc0c904c20b32372c7b70dc7028c372870e8dab1d343aa86d50dc61bbc3da90d68f631c2405146db81461c1438486d50db61bbc3d890d7a182017286ac8290f61434e3a690d1839e0812867c38709620f22866c05900060492865c6fd219320ec3b850c780e610fc06046df8dbe028a862c8290e3d430e38f88290e111b7e36f870a8eeb1b8c3ba50c1800e0f1285fc04703ed42f641c871aa17700f406690b980b2422e051908b0ddd42de15d90b580a60832859c8150e551c861b181be8dbf1b7c3908124811301b4044509ba1361d32858c19f024942be41c874ca15b20ec39350ab83ae09423d6c8390f5942a641d8706a14f1cec0e050a5a1161cea0b1c06f02c5428e05482d4a1431c8440a8752a13f049402c909d8e36426e41c86eea1331cf484bc83b0e2542460389090a12b1b8c3aa50938eaa028c371870ca1230adc126416580de0592847c1cf0405059607b8164a11b0b2c3b7c0a30ede422e41c8704a113014c15d908783aa0832842c05507220f4a841c01f006607da41ec83d0d391e2603781648ab311342ac46eb8dd61e22832d0650f1542060ef81e10cbd41fe2f1868a8dd31ba441a507d820604e282bd0570f1541ee416877990821de2373c82f0dce1e8c1b350798daa1f2c23150778cde0eec25a479f8ff61ba43d283688ddb1bb43cf50758dda1e7c1b4507386d20c0c838c79f0f07212c3c1506f83fe3d32836c54320d71f5c42087f6a0d306ec1b45067823206323bdc77b06d21b9c3d1506590961dda831c2f3203f1a7480f877a8d031984340506185c207fc1804821904219423ecc8310fb11f9e3f3884b0e61417e33a86bea0bb1fb43fe8790a0b71f5482cc84b0fcd415e425882a8fc3212c3f0505586520cac174824aa0a71cd4828c8310ef5413e0f282b90495413619b86aaa0970adc1245049856a092a823c67d0ff3150c23bc82f10621fe2236c46d015a11da822c6c70d19410e331847b0931410600d8031075940fe0ec81d7065940f6194832d00e2075c15b824aa077075c13c8248a0730d5c194500b8732402a81bc8390edd40d6198832ca06702a4818c0ad0a7140be365902d866a1aaa815c055079d40a63d99027902a1c82812c3d10b63169c2d8865ea04706cc0965021816602e401a501f9062210a80ec1d903b6197a80dc055088e0f3a80ccafd06622f4280bc4510181405607a8492a02710ac23247f190721fc2808c6750d1d403e2218474a01b20e43e5500b80e6111c20845538aa61534355500780e60e4c8035009888201541f2839107a1401e21f8410a00b1a741b3883f10821e82801c4fd0d26100430a900189ae3ffe34e87e71ffb212c41e45fb8bf63fee15c824c9ff3077412445f58d26185420085f49fef09ac7fac69d0ed2206c4224ff38d2613f420084dc9fe3170410a4fef89f213627f6c46908d603027f5c0ff02c13fa633085d90d053f9e330866d0d01122e245848d00693f9633086810c8a0bc27f1c69505ca0cfc189421583ba0ad410a4fe189f21a4c28e848109ad3f7e22d8fda9fbb07fc113467d8cc219f27edc3bb07c5) (ReplayFast.packedGroup 6 0x1ea43c0476d8f521db239cc7a90e711fee3fe87fa8fdb1ff43f647dd8ffa1f723e4c7fd0f911cde3fe8736871f206c1c7480d90362032401c81b10051f1e40d87c68f77206c3dd46dd90961b72404c84b10111e763ce88188fa71e743e947f38fe6205a403c7f3100d1d2e3f9874a8e8320543a0456f907615ba36bc83b0dad1d1641d87448d3b212434e4825908e1a72411c83f0d392076422869c901f210c34e4651904e1942400c8250ca11eae41186508dbb2074328461b901e186a2b7c8010add0e3e3d5838e802b1b7400a46d98db2005236bc6d700291b4e3698014a1630334869508f861e0684151834a8ebb065c3ae506781d642c2827c51720cd1dc60cb8770a097014c88450498cca43f281dc693224540de038904ea03701c48244ff980e2412a7f8c071207510460398410811f01b4047408b80da022a7f5c0531fe1104e0398412882f01cc20b421180a60842107c053041d084e029821284a301c4128424980e20922125c07104950936038824c9eff01c47fc424f80e2093a2fdc0710bf50f4602a83d0825b0144096408780da021a046c06d01191d6e0378fea82c301bc0b0415f80de057a1e9c05507a50f5602a83d48e9b0e6480d421580a60852392c6c90d55051e15f90fa8147051c0518f3b1efe3aec73e8f6319da33ac3798de3025e3e6a389d03704611bce10d80d3032e073c033829b01ca05a401d90e30dde1bc43798839107620a436987250e9a1d6c389873f002a1dc40a590d1211e08c408681c10ad2121c188867104b214047fe50d3a256016285fc25303ed1d8e3af88290de6062a051c147014639c47908f5900ce068418782a7039e08d43b187f30e5a3dcc7588771025e37623b8c06701ca05a40a440a3828e028c7348f1903423ab41b2875d1ba204bc7af47698afa00d23aec0cf02d244ac871475184de1c1e3be838190361da2051c1470ea2028c72787071b4a04bc73b40a3839e01a414e8051061e028c11a875d10761dc485f812f1d6a0e0406690cca17f0a748694751853a397475080cf03420c3c1b290bf1b9204bc79747078436033c14e90e30de620a43b990cc81470a7403481cf061e08d43ae883b0e0e1d7c41487510de61b640d080e50e3605a4067821b0076028c868801500ba10a42c88385076a0f641e88ebca1a736d4067821b219942fe0b48fb987ae06fa0c5c0cf21c506260c586a903111cae395816b02d2346a395cd4d02da36d2393c29d01a60d94165471b80d2068418791a102910f5e03487410e7a205441d87610e4e459a1e7c217059908ce0d082fb2249051e86e82331e763dfc73e8f631c661cac06781cf00ce086c14d83d7028e378c022819f019e073c033821b053633b467581671d761c6c8a28061079e3c0c06d8fb507c21e562c58fb88e3703ac0cf80cf00ce1bbc379883910521c6c3ad873f024e08c40e082591fc213e47ff43cf819e01841ec83bf04621d7441d87070e7a028c0e084290a76116423a8fb4877f01b4129808a828f03ac06781cf00ce086c14d803b21c61bbc41c86d30e9a051c00a820508520e141df8fb300aa0f3a395c0cf039e019c10d829b1d761c7c0b383d7a34a01b4129825522d63c0a1e7c3cf07ae1bbc2c8883921a50f3e03083d9079d1c7e075819f00ce052c3948727105220ec379871f0ea21c1c39e8061024e081405181c1076e164422c91a2846743748a48f211e32397470e829d00d20c3c0d080eb0e560524750836502d23724119875d10761e541a64233808a01a414e82350466071c0e5825303ee3b6a395c30f00d20a7439588150ec208d411981c70396094c85f8edaa2930a9c8a482fb1c0638a471280670436033c18781cf046a1d7441d8771219a382a8a4c2a7229239c470180cf043646628a4c2a700ce06848d581a1054e467c7ac50dda34e43748a48f211e3239746ae829d00d20c3c067803904ae08cc3b187f30e0201e48cec16b1d41452617d919d1c0543768d390dd234e019c0d091a91e423c6470e8d5d053a0c3c12b823322921d7a8d4c1a100ce0a9c8d48f591c5235ac18781cf01d6031401c82350ebe1d74414883b0db21d4438380150412028c8d8c385077e164421491af9f0246b602a83d6a3530a9c0d08067235246ae18781cf046a1d7441d879506a146a615381a1233f389410d919ea34f3cec7bf8e7d1ec635ec14d8067039e086c0678257234b432411851a39f6640247da50dd9cba39c469d8e69054e086c032825721b9468688d8234a33f033c3aa511ba2361caa8cec067054e0bec7148e251a56086c067830f039e095c86482348f371fcc3cd519b8d421aa41bd438184363dca1bcc3810d460de28ccc1a50ea91f0e3ce87c2a32f20e4392519580ca0324130804100f10836029802f0419464e0718124a3230a4c8c7c0d905b5421e0299086a31b075415e90b4a1ef43dc11a4ffb80e23fea385c70b0145462e06e84410181462606e84430181436686c807ca30f0acc16d4717902a1c5a8c2c253059941e606d81928e0b028c83c8704a3071eb437746e580d61b948af5181a15a1eba8bfc0ab08e1454e1c39152a2fb0a84847517b81ba45da8bcc7af0f7f20ec3df517780e20ab4060517581461c1441c86ef00ba001484950c38146430c093517380b6001c1e1441980e610628b8c053055e03028b7c0ad22db)) (q (ReplayFast.packedGroup 6 0x1440d8812f0f0a03046ec87e9057e03940b4810d1f1e1b4c0a5847f087a13ec26b4a7d80ce03ac53e4cb181b60a840e780370116094c11888230ebe436c2c890ed2262402403083b91f0129f615081cf00b21bbc85787fd0da646c48684171819a065c0b88e2902663e2a0b8c1710ec7086410e8eef0b163e323aec3e9205505c6075806702e200ec1b8cdd9026a3e2a0b8c2a1039e016437790af0ffa1b4c8688429085a0e140b84287824e428410441c3a04e00520b8c591235d050605181411e3239a414d80670436033c3ae8dd1008a04bc712819f01d63ab41438f6701b605c43b18ee714fa3db41b881c3010e16240c286aa94fb0114067821b053629f437b8775230a453253ec04500c20f641ef8f69228e3d923b1c1c9228a00f442486ef0de21b5c21490bd215e0e140938205078216448d68f64850f04bc7128e69033e019c14387fd10921bbc773806107c2162c7b6475d819e39a4033829b067a039401d8ead032e05a40c586ef0de21bd48cb87fd212e1d043b8814b021604340e082e3062611f427d851f0f221fb426b4287886210bc7b786bb1ed505068d5821b0281070e14482870d5505c606d8187011105060b880db2356028c19e8141038633f46d28045025e380c0cc875c83b7439441e41c382e205048d581c303b51d761df80d301b6073c14c806904621d7c86d90ed22620184214825987b211c20e1c0450385076e3b180470387036c1df911a82e346ac10d8d97018646ac0e780a3067a05043ae8cb119663a140b88da5008a434c6f890c91caa3a24129881b03b2076c2c4808f0c1e061481e8a7d10422a220b8c0c3015202ac0e78299067a062c37786f5215e43d48cf874104064344118823506c619c412c82e5062a1e3c8728787107a0c0c2a081710332070a3aecd97028246ac05190d30eba04d47e58df11f9a162c786475d8eba33d46f88cfb1bca047c67b4de5832e379409c475d815202ac14c875d03160d8c8cf86ee9bcb030c056829900d246d437790af0ffa43442168591213e37928dac0c3015a01841ec83dd1bca46ce1c8902aa1d70e441d64df1818602a4055829907c2018437790eb0ded365e8d5821b2356028c19e8d9719fa369409a8e869b2f05048d5915d008a011c3b14cf79be204cc6cb4cf599ea33dc3798dee828305047274cfd839e0a6401d818b21a61bbc3788e55215e43d484b80470406434411882350ce2094c41082e5010e0c540b3878f02161e1c07183028ec7434c3b181691b7d33ee67e8cfb0de637ca8d5cf471cb946a6258812aa14f1ff4853515d877e45728d3c54f08e94576069915ca1d71dd4875919ea317462c1b051a59e8e086c0a051a3872246b28b3c02503ed05067a381cf019e05048b38d4ca343016401c8d70a33f073c87a823523330c341b0511b819e4572763c775059d05060a08eb5026a3b1a65dc591235932e60a4911b046905068698e95008e32ec65c80cf1e8e073c14c8069014636d4072818b00761bbc37890af21ea1b4c84b820321a208c411a85690ce2094c1888cc102ce050404387fd01b6464e7628431085e3b2c35d8ec89987113c1ea4cc18216464c0864763839e0a64034876304aa36fc6608cc301ca062c01d86ef0de242bc87a86d3212e080c86882350ad2042c08686710622464e824847f0dba1dda3b1c0cf039e0a648a482310ec636fa8c5c2bf0d7945ae05f8360a2cf095c864428f889e0302145c28f0d4e0a2a8b0c047011545760e790c9853243227a3cf47044a3d2410f858b1db5454e023868781b602221b8c3710d0d3d1e7508f471e5d45060cb8169007642c27a3d1411b9204d47a3514d81b6022a8a5c3e10b163d228a4c1cb007a08c48b08058a283034c0cb8ccd19960a64034816901ca00ec02c86ef0de21bd437b91970ffa425c3a08775029604340e0847d09f6147c26b9059107a0964166512988b20702892c61f0521448e02081cb221301e488982308e2701a412a81cb0e2543f634e87a706d1439e1cb83950cbd438e02c909d20cd437e023828901151a1e343830a88c710c423150118d8e404286ec30121b31e0c3bb50d3819e433e14c8255039643268648230a19b1d1c3af50bb904a1fec2a1509f87de0f52812c6890bcd1c4e14c8712a047019486c4fef80aa4092370c0690dc1212e035914c8dcb10cc3724849833242ea38dc2a30e3508be034822e908f10bc84f4845853a4332421c06b22a5210621a90ce907f0194894483b8332464a41cc055231520c60cc8126905306648a04827885a4572411c2a121bd208634a90e69037012c0fb481980a2408a2fbc6910bed17ce34885f28be31a442f844db8d26136a26bc69309ad0526033814880fb019403e423180d208c20a5c0670295053e033814e80f3019403c414d80ce0532202c06b080901ee032807a85eb199417a42f38cca0bca17bc66505ed1276331849c8937198c24d42f18cca0bc211ac0690469101e035840686271a5418944dd8d26137226cc69309b1205e3498fee862f1a5418b43158d2a0c52341c6610d0512663318498902b20c441047e590621f923c3c8310f0d204642088228f8b21043e2473390821cca36cc8290db1201641488048e8f20a43a3471590521c523fec83922951b4e41c86d28f7b20e440847a990721ef23d3c7a90f4d1e4e3d487928f03) (ReplayFast.packedGroup 6 0x1c04777800301ca016c38f872b025e3ad48948fa68e57382c8948e3c8e3f36d48948dee8e031cac6cb8d2b02d6382a1d8c22b07610ef63e98466876303b41d8821d04320ef43ca8f02877b028c07683b104320ef415081cf00d20c3c11a875f0ec2436c89d90ed218a42cc3a091310e0208cc214871f1982365c777800300b60f640978d711d6a01ec0e0845b0a7611bc7d34d97825e37246b84cc1885234ac705803902d6070402d853b08b20f642378e3c8e3f1cac777800301ca016c68d8db507b201ec0e0845b0a7611bc6f743bd877a3c0c22bc28122c10ef615081cf00d20c3c11a875f0ec2436c87690c521661d04898823308ae1c7c777800301ca016c1de8cc106c644f41ec84291d2a070429d845908ea3c2a660c30f1b2e1d560978eb4877b36d46df81bf05020ef238fc16721c23bec74a8169025e36fa22bce1521c20a040b38e0b037e0ef61b182dc876308ac07682a1039e01a41d883b9046a0c3c6bd803900b21bbc37886f50ffa1bf43a084291d7605ac03d81c10a76115c2398fb487730a84034875f21b643b4878913100b20184868842900720f641dc859107aa35fa1d8c0a301da0ec41de8f9b077a3aec6768ceb090e04bc6f1451fa0e20d9a243c2a1039e01a4072803b02d2016465c86ef0de21bd41889197215e1b4c84b8741029645f486885690382121c338851f19810ef615081cf00d20c3c7a3823502ce1d7c86d90e121da43c4898914500c2434421483d9077216441ea8f0687630a840e783b11c660c3c7a3823502ce1d7c876914500b2385401c8f1887630ec415081cf05821d5417d8ceb19da3aec1de8d7b007205ac02c8ca30e3e097c6c243bd85420ec43aa82fb01d60ef47818f0d22790ef6150875505f6073c034803d228a1bbc85e90af0ffa1b4c09390d108520e141de8591235a3eca786c3630542073c7868e33061e3d1c11a81670ebe43b4705914519b2385478cd0e11a553c361b182a10eaa0bec75d91411bc633646bd8edb04a60a048a48f029db701140454e1d8c6a1af26e4c16b1d6933360d882b106de0d82665c197033e382a370c4f9101d0f5e15982d8876306840cf8e32845706840cb8eba81db028c6658e5d199a3c641d88d5d007203141eb82b1233a3a840cb8dc90dc20a947a582db015a03747a28e1d00b620fc37786f10dea097c11591970dfa1d040a4814d00f6070407684fd0a7e400270ec3d907c20f747a48f3d072216b41e846e18146397478c83b11aba3a840cb919d018a00e40338cfd1db61b8406e8f452296016c37786f10dea1ff437e874100f6115c0e046e181461b841eb4dc986de3cba37dc2a50f610f5e1d88d5d018a00e478c8e5d01463cec151830f0342372467e8f0d07ae3b6c37d86ef00f2016c12983d922963d1406e8ea11b2e07041b1853b22720b526e4ce5d076246746ae471b899a053a1d8c0a301b20ec4370c2b1226e3cba1d8c3b11e32397479d871b1cba3c647508f3b05460ec4066830f1b2e0d8c0cb83d703823c3437780a301b2019c02d86e1227a3b6a370c3d90a76072c11a90db226210a422c84751e890ec605180d91e5e3ac405180d902ce397475081691b9201140438253019a065c8708edb1e5e00f478c81cb00ce3cec151830f045e1d7c86d90ed2262016c1d880eb025e38721d8c3d908523c643708385076240ac79e4f59836a0d8228fc4f90ffa452428f825d20013d1e78686ef00b21c6e00180050e353c3618782a3232e43d4777800f04693bbe18781a102913ac61b782b105b50d561aa80c09be30ac40da91889bcb06d43884dd9839608c486681f09b2f065c7dc41418c3e0a4a051c14101463dca67ac0ef0259338e02783ac828f06c4028814699b71bf439e40a38282028c7af4cd9807205ac85847ab889a46b21c7c38f0f551c4615f901684cb11341ea41718ae6183a051c1411cee05c40e7829b0146095c8d2816b1945028e0a08e77028235c48d281710282099405146f3a1de0702132c21b21a63bec13280db1f4e37c41b8c58b1f550996132804504364572132cce119c61bcc6ee4141814605041328f211ce23d646b58eb106e20a840e7816b1946097c01c80c719fa065c0338cdb19b20cf40728cb906221c448cb86d30ffa052c1c284291b0a016c1ec83b119e9361606386f10dea1bf43a0807b037e13f48024cfd84b6448a651c039018a44223b1c16d01ca00e406281cf00ce0a8402c86ef0de242bc87a86d3212e45f48688231046a19c42b4825b06223302132c141014605c414d876301a609947348d3b039e095c118875f21da086c53ec03900b1099653e8d65007205ac6698cd50436065c069833d2162016437786f10dea465c37e90970e8201e403d81c104ca140c34e8793194637440978e2501d620a47f18148994703943b8810b19430b8c1894a7d8536073c650803914f932866508ca30de6346c09a8d8499f74124832831299ef41643fa854294fb034c0b5825722111d8e0b881410ec639a469d81cf04ae032410d90c88ec7469475641719cba3d1c78c4141814605047908e711eb23ac40b88f890ec629f267ad02b1f0132ce220902a8e231c4439d810b037e32c617887790f420d9a53ec0db019a065c03382a1039e01b419e8cb100b21bbc3789197215e43d43fe909722fa434411a842905ca19c453e8e290606))) (q (q (ReplayFast.packedGroup 6 0x207440685f69e0f1e3c82890fe9e0708fc81a4efb8ae61822777c51102b213ba773c7dd106a1a02765c7d909353b2641686809d8b20bc24d86430d0115d62bb85750069378e2828de29d7b12242764ebb86621aaa6e4c4fb1b913ad688683689d5b04642554e95820e05da73fc80d103938f687287309c6b08fc3054e33826a0632712c69d0c7e1a0270ac83d05c6439418b4e0b847e0c9a702c2e3062d380e0eb824a9c03441c3404def8d720ca26f1c06700ca37760dd81749ba340ec3f5882f0d01372623e84dc9b7f1ed486a90951b6b1ec400582049b4b01ac21b87fc9b2f006c0fb4d8987220f9c8154cdb837e336c03c4d85809202226c1cd85033e360a6c2cd851c02069c73f4d85834a06840d48e049b07068c0d08e349af70e1c1ef8d71878a33f68c1805c99db12c44209029025533ae0b7807899c30a741b2834a99ab15e43044cd38a2a064a666d18300b5332e6c4859d1afd32e61598ca3888a18f23cac1ab01ee057a3adc4e70eb51da626285618ac21a842ad476185620b6223fc1a505f60492087c21b21a60a840e780690076062c07186ef0de21b4c85790f5212e45f486882350ce20be417d856910420c54087878f08fe20520b8c61d02e11d560af816301fe13b2388c2d9017e11c2380c3f7204916de06e82d888af15fc3b4439d899a14e21cdc59b103d0e1601880f301ea46b41b9c5b70b7a197a1b8c5170d5503b61ce839b0cbd027e03482a3061e43da049c09f0126033475640a3a1360812049c09f019a393c04f80c5019a353404f80d1019a028c1b88093013e033407681cf012a3aec18782350ebe431411987551c15024e04f80a30126034406683719d8a3ad41b6c2b106de0ee2177d0e70759024e04f80d1019a03b40e78091012602540518ebb1b6a3b1418780e5007608d465c875f02ce43b487886d921c20e1474a821900be43441ec83b50b223af4135c44107a105161b683730d55042e142808a813f03b4051809f028a042c7af412f88fa135a085c26b067a39a46698cd50582042c6e8812f1c4a067c07582ef1aca00e402c86ef0de2465c37e837100f201ec0a586191b0a3ab2177cdd1025e3894075819f06de0ac406c9111008a3b9c0e4803d228a1bbc37886f5217a465c3a28741024e0bbc0a4814b061a0d840da8f6b1d5a14740e042ef82ce021c12981f0821739a401d80590dde465c0858d6502da1c4471290e305f21c02085c03b00b21bc484b86ef232e39a4072836f05624444773845702160bbc3808e250e233334756830d0ee11c0601d80590dea1d043779197217a039419e819f024e05240a583130f221fb47568fe10381115e0b48eac828b027c7af809f01da028c0a2826b843208741358f6c86e305ac756426b8b163b9a115c0d908ad05167348f6303420a9c8b48e2504d6359401c80590de21bf4380807900f6186411580590de2425c3779197054e068416080e506e2042c0a4833f090e0512380c16d045509ae7b182a71cd206848b48e2504d608aa243c1c9228a426c101426b854e06848b48e2504d6039401d80590dde465c857814906e20cfc10181c70392456c7734371a2823ab2135cead02d208ae0978dd0828b4124383826a813f03b4051822b013e051469d879506e10ee606e82da86e300e402c86ef1cee073c15090f50462094c158836f2146467a0a2c09f0562051410c8e551cee0dbc8884145813e39dc06c82b106de444472a82b1054244fc8a4409f86e2065c75a8371032e067c04f8219028a0ac415081cf06de35343808ca2828b0ee475a409f86e2068c0cb82a1039e01a404f8d4d1d9200e402c86ef215e43d486882350b22051436986bb070a3b2c2ce87ab1d79027e1b880d900da068c0cb809f032a0ac41508ccb1d9201443b187111be211347658ec51d7a16741ee86d521a10ee61b782b122223a521b8c2a1039e121c1dc8219043a1d841b88efa99b30fa41e84cc182d606fa3b0c76106de0ac403491012276336411847619d6203741b782b10ec233040b58ca39946336612982d6998303748c947619b0610c42178d890d76361a1dcc48707711c8621787fc8773073c15083b904621c8411a833d0d2a468437a87410de21bf41608d711d6a00e466c825f02d6070403d850319c24012390c1cf05420ee41188253046a0c34158836f05aa1c7e0548360890f0ac438f86f50e82121c10c918f06c60dbc77d8eb5225a4382243c2a10e3e1bbc0e790f50462094c11a86950dea1d043b08eb50e42377467084868e430ac406c8045010e059c390476380a206c406047618e3e1bbc15081cf21ea08c412980d905620dbc16a471f81b20ac48a2918f06de442c77d422b845639f43b1822b014603b438f8e7d0ec21e5610e8e890432162c72a47619a7600e415081cf077245a402c82351c061bbc857917d067e39dc72790b102de1d8238fce7d0e3e1d8e0cd8e4e8e3f036473e8e4f0e3e086422b8e548e3f39dc15091691c06073c38f87630dde1bd485790f50e8245f48a882348ec7016401d8761825e369238fc0d90542059c8708e552292094c04643b186ea1aaa115c0ed01460ec406c80dd045635ec75d816b054233f4781871f043a1e52395d12700f51c7e7cd8ced19d61d8c6f181351f6d08ae11582a1039e01a418782350ebe1d8486d90ed218a42cc3a091310466) (ReplayFast.packedGroup 6 0x99e1d686cf09921a3a12fc6631e76410a12ec2ed0cbd076e86485448127250c72288b111d209744688093113a384c33080b100da01c4015806f09fe050c17286951cc634d46ff825f0d3a1e4c18a82fb216a396a049c8e904ba234444e80931376185c28486610d2a4422049c25d00e601c4049817113bd024e474825d11a2024c44e89a3116201b403780771a6a050c6ce89da812722c4474825d11a201cc038893d0a1a024c11681db111a3d7c43d41db85ca1984116861709ee1a546d0869d03b60cf43b6919b1d1d024e474825d1162234449e850d09ee1a94172866d0cc21a54049807300e2099c440888d112e11f430785651ff9024e172869500da01bc049899d13aa3b8a049c66d0cc202c4039806d00e200ac037860f0aca15e410780931216186403b8ffd1a6a13544ed490b9216263c7fe847d132924f64588891133201dc039806d00e23584116817112793d7e2008f5ea34301cc038817093cb2004497c7dd093124a62838e0091a30ffc4f2425d91d201b403788d104ba24a419b892e925323a4468825d23aa223427c86610d2a099c41e905900e601c40b8889710f6221c47ec4011fc1099e03980710c2e05c444b425d925223f445889290cda198434a806d00e2220428088630d0220b43bc88112092099c12e8d6091fb0b94330869500da01bc19b818f031213dc288810311fa0bcc3c08daf0d3924a6330869500da01bc8dc8869066e3c544948501104a1f740c781890a22040c8eb4f15866e24d6036806f125f145c0c748d191d2198434a850511a23c548dc8929107a475482c8935028640ec4974f159e2a23a28cec5390d85466e8cd8077058209b278ac66d0a0a198434a8daf1c013b8e03b8d349b5f186448548d191d222c42828daf0fba12540b3869500da00a400c88d1020e047424d86430d0234548ce882c91a301cc03881710a0a198434a89431fce20b446888109b5f198434a8835104a3f9c8dc4d9f9b5e367c0b58d149aa320b43bc90fe91630c244fc88b112ca35444744ed3820e394e69b82f29aa30cd40368071128619b4310829303d224546a2d0491a6f1e0441b8680920701b40388621052122f617082f2916322c44b243ff866e46d21fec3fd07fe42a2458c30913f23914036807100de240c8d08d3710b235148dd91d5117a22c40a180771a6134de0158253003207dc69b80b1005642d40388ed31aa2086c7714d5180de01c472980b1005642d41b78d509a6f02c401590b504a602940388219043e0b6478a4d279a4e34bc17d8d36927b13dc34a8661127a19b44ce86191c014686116807300e205c44f94ee5a03e4122709d1d513b535467098d5110d13a3e43d8143132936b6416877920913676039806f0a5a13c26a2c0711b3a35140b5816d1b5935166ce806d00e234440b48d449aa301b40388d5102d63a3a4eac9d5112d3b162808661104a203c3ee8ec4921701cc03886172341240e19b806d00de06240c78103023213dc28888fd21fe1dfc3c087dd1206263c8ec899492071a5433091dc91fb1a5433088fd1206242c30c91ae9c273b9470982fb1da5477630c869ca3b7100426b51d988fa126a8ebc49b08fa24d28eac07300de143c8e451d38a06203a8e8c4010bed473e24d91cd85e6472e3c087dea393122427951c7803200ac0fb4e45815e00a409645a58b4a197a657c06d00de39146cd816f1a5d076e34a807100de0c5c65781daa38b1aa4350837e9b3b01b4038806f1a62391c0b78d9ca3870a448e0c0b1014a0b6a6bdc4331af539fe73f85f2a37f46f433e51a182e226724eac14313a9243e34a881091a3234430b890ea32727cc30b88e89b431a548c94d4980da01bc6a48da09b6319b48df4d49a34236c40b68d489c971e343c24da19b42392a8d2c781234946fe1818681237b1bac41b51bb8052006408e51b980e601c430b8171127946de1719062a36b01b40378515031d46c6374849a91e3041c4784d3d82de05a469e51af88fa3b2e765880ea3573cec24c51a5906e19f26d0cda102de34da8d0c16902d6345a8cfc0490115467633287791022099c17b51938c2e08b441e90e5062545e60f181e50cbd45860348299220145760ea820ea2b7453419c8088a2a310cc1c383c922f2101a8a5c0dd08e51b4e0e486d299b30e4466c5149886e0e1c2ce83c8a28f03ac861514180d610d43fe513d844a3cda89cc2a703521ec2896c0d904ea022a894c1ad0646057a893c2ad05b1448e2208470a2370ab4139911183ae0922188c6950622207a885c6612213441c7f34ccd999a0f0a67ec4110c210c1e21683dd19fa0f1a17fc2ff0c8a0c1a87bc5ed219d438e01c841d00f5434e0cf80eb029143361588360a1931fec41250a381a210ac861509f8bda18aa80bc071056e03027e5c0e301d634227dcc0fd0f113ede36b86f09f6b095c0e7911e9f67013c01a4fab8d921af27d3c299039609541184f9b887616541e24f8f83563e3607b812c9e93111c7a44f8b835a0c8c15b83609f130c8c7fc4f818fee1f5c24e42dd850a036404542d785ba02ac16b4f73a0a21e8a7b7c55d0abe13142384f6d88f6126a7b5c4c71ed314542ae4f6781e2057a7b2c2b91fe13d8e06d84729e970c243474f4987320f427a3c66510393d160248f3d87260eb279dc7dd10493c6627c85449e1b143c24484aa9e17)) (q (ReplayFast.packedGroup 6 0xb0410d8ed8a46748cc2b1523f87b2074a91ed0f1040948ee1ba83b8a473085c8f252378cea1a2a91ad1a5117948ce013801709520eb2918c0b7014e0b62917c61f0825476627d91d8a45b489c2e64d379a6e43fa379c6f3228948ae10c8efc8b9b17344f04df78c8a0bca6f5c82d1bd31de445e4dd38b1637dc7844dcf80aa014c7a04dc19f860f847e445518b9a01540298dc11b8e374c6f383e11bda15442c58df71b7915466e080551ba6379c1f08ded1bd203446f580511b2a014c6e385cd014e005c2a585511b6606642c585871b7a1aac01e81c90432451437886f50e8a1d040f881c1038a094c0b383630676021c68c816b04b6368c18e8dcea3d301549138de8a34f009c00b84bd0759374e02a8dc11bd601449158dcb87b247a26e0c3d90172029c1ee83df1b8237ec6fc91a71bf937062e683d91ba647a41ee8dcb0b1637026e5c0531b9637de10c88be9ba70f641ee85cd014e014c02880171bee48b46cc8dcb1bea152c2a88db7019a06642c585871b821aac01e81c90432451437886f50e8a1d040f881c1038a094c0b38363010e0cec68e816b04b6369c18e8dd2a45b0144915c54f027137de6fb81d38172029c23841d183a6074436e5227897a0f648f545cd8a7617323d9c7b321aa409c3d88009024d23360ff88cca41f15c42c750b1913e06ec4bc4fbb816e029c3fcc62105b117362e687f9026a489a3fcc7f90ba248641ec922b0d0620d43fd85470a8614142c58fba8f7f1efc3a74fcf854e45a27ddc0cd017202dc053805300a23f3c23a8e3f1e9a3c3c0cc803d0432072402c90b10dde0d8c857920f00a63d340288e3f053620a47dd8204a4571fe490c83d91e3e02e4053805308ea3d342c58f0f043223323fcc5cd244e48641ec80b9014e01543fc813508ea3f0a3fcc3df0b9a489c90c83d90172029c09a84751fa1173690c83d90172029c3fc85cd07be11d46fc52298ef20bda2e6d21907b202e40538055245117262e686530b9148a623a8de68ff348641ec91e900a6372c2e88f1f0b16370410c88cd115a1a0c28187f8a44f48641ec80b9014e489c23a8ddea44f014409d83d91e3e129c2655225821a12542655223814e005c0444e4da44639340b68d4aa44705bc0b48d38a4433c7c2654405870e10128a3c19f228d487e08e8136a43b20b43bc82f0a437141444c52038a0215126b8c013000a35c2822c67520893f4e19992029e3f3f4c78f84c913c2260c90cc45b133d41de23d9076a41b483445952178c4240ba90ac6210d553c7e7e986750d8e1a2c78f88c6a427451437782010ff93c7e02a805324260f7478f8f40a42717944c151f186124042658c2e119613c7e2ef91f09db301540298ed9043e3c7a908c0531dba087c79151f1927e07fc4f44fd38cea47c4363868b241617949084fbb80aa014471f8fc305f616747dd86bb1fa5484605c80b7014e014c16d84751e9a3e4410d88c6a41f0b6c7c8520d936607fc492520b861248268f890109f9f02e405384751f9d481e4e3892b03fe22da902c61d0825480e288920182b206328ffc0b7014e0b6a8fec27305a947ee1ab91f9865e0dfa8fbc5110d5547d68e590fea3e7086c10c8eeaa3e3132426091eaa3df015402991ed8ae2172a8f5c027002e0eb23fac47b20ee150c3f087f4a3d302e40538474a2e71bd43d983dd22e5479e30286070b8933860cd8ce0a3cb0a6c84951e38daa0812839c19f034241ca8f0c6590cba079a8efc331065147762888192a3af07248ddc2a9040946e681083d0a35f113c1e8519b8af21842864c6330af21712816c2b504ee0b627b2c3930821139e27387889ec3420485a4f5f89a6053a79ec1a905560d42095c19f01d604aa772c1a722013b8e1d0865e9db70a841044e8f81f604b273dc49b0fb21e8a731c0f10f11391622586010742104a709c66b0cda2e3a6ffc051027136be029820f005603026cec7e702e935de19786aa9ac319e435e49df8da240b24eac6430c8a473a4e2c5150abd270e353869f06fd26c635386a5031e3b6c0c649a98ae605c47b28608933b163c0278f3c933315cc11c860a92870e8c1d48034927b12f4786490b8092023a472c6651dc92386058802b216a22c4059807300e205c431e8943119627b44f981ff1e2e3cbc2f68f3891bb19dc367868c8d1f1b3c260868e91a301b403781888147028c02e409381262592133c7e1096d024e45882670da2024c446c675098e1a3a049c09313f1221e338885d8ace3ff226ac33d0d7d099e04989f909aa099c78a83370d2a23744e289a91b5e01b4037888708fa21744e148878a02198c43dc06d00de20943ee81890206126a133c88d09aa22c413391d5110e02cc057806f138614e443d4267916200b400c867504cd223645886cf0cea1a3428d807300e205c436780b30162177c31e86bc910301cc037851109e1135626a833711621b3c05980af014a19d444085390d7a0f5c1c14881866e01b4037885d8a22063a26ac6750d9e22c434784c1116202cc05784d50a7201bc42e8881136222344d7487b828639ea42ec8b109aa217436780b3015e14e423d88d110f614744ed48d180da35dc05280711ec2095c7bc83d70d79224601590b490bb02cc057853900de239442e88e1111b050c28e8e7a90f7224428486630d2a36bc8d544d5916219d48ea802d0032) (q (ReplayFast.packedGroup 6 0xcdc3a2c6cb06f915b63a2874e8847019c075819f21510efe281842283a70b847fe40e78b3a46ea04ec56d013a039c91381d307b202e4053847507ba014470641d3a44e027471f80e703a60f6406683df07ba00ec02880b9014e014c013801708de387c72083ad094a162c6ca8e171c5608640e491450de21bf43a2827f03e20efc696427f82de09fa42ac0a7002e022a41dc6e30d051c7627d847d09311b8e41686d389f611f4414455b839248e22aac54f07390ede2748160876b11d417ec55505f90d2e18d8ff085fb155c35542f982de062e0638cda813b48fc07383df07ba074c01d856d1c7e014c913855b05fa033404e818b1e9e0d2c02c8d950dc5062e06683dd03160be41a5914507690d2e1ec803b01c60d2a17cc18b07ba0f7c053858b21be3e4c1408dca8317066406680e30316086c14d86ef21da42f4857883107760edc6da409d87ba0f7c04e82f90b16363a17cc3df07ba014c17c83b38b163d3a17cc16f00ca033401d83d9002e009417c805907661c7437e90bf00f10ece0cc80cd0076038c41d883103fa07ec1d983b72151027606683df07ba00ec071805310aa1b4c7a7809d1e21215606683dd00a6357c6a98219228a1bbc85e90af080620c423f8d8d077635f48eb86bb1b211b4e34480cd07b20f7401d80e302de1b4c42a80590de2425c91248559b2a4842369c0cd07b20f7401d80e3013a0be40c583b59b2a3bc217cc16f05f10276032809c85fb0f641ee83df0076038c0298ea31d9e0bf46a78065018a162c74b809d839202748a283b31f6d0bf617e858b1d2d0bf60298ea3007608640e482fc813b072410c8065018a451437790bd215e1b4c09383b5013a08122adc56d07b2156a414c7d709311d7e48283bb12191c664598855020e228a371c58b242115b60e981031bfd0bf6053801701160bf412987190e9607c2241c58b1df9100e0d3838f8962049a1a5c6f1212e0bf60538027002e02241d68167080509fe1308078821f09fc6eb40e783a6015402980e71d663a7c0878eaf05fa48c414282811d2608640538017011201541ec80b90dc622b428a846f117e116c75f42fd80aa014470480e300a63a7c01d83d9004e005c6a580c506960bf437f807904a6375c74991450de2425c1c742fd80aa352c06280531d3e00ec17e434b80aa352c06280511c12038c0298e9f007602dc05a80a70046059c726815f061a15b475c81a5054e0bec23f91690e4608643cd8e9306960d8c16a825304e6120c755456d804602d40af830d016e029c02a836f22523aac89f848380a6015474f81cf0542031488f875f05fb43b402c9145043a3a4c2c58ec2821f074c02a805101ce382407180531d3e02d4011818b05361bbc87a90bd08fe3ae4087816705fa352c726912902be3aac1868fb485fb074c0738055021e059c0298e9f03161bdc3ba829b0436033c0538017230a021a087c05500a2382407180531d3e062c378909700760f64086849523d5039e0e9803b07b201540298051247e043c17e8483013a06640cd8e2f1c3638dc71383e12432062c10d8e391c761bbc3788689215e425c8f58495021a003c07382031b6212f44f3448383a60f6402a805300a2120c79f8e371f06062c17c8fc28907074c066803b00aa014c1f0921903821cfc87680591bc2120c0c5858b1e85120e02a858b1f0d100e24a810c871f043424a83ac85fb074c0818051026e04e41ec855b1b290be60cc80e3019a00ec37886f5212e1d0408681c1092a14ec910410f83a605bc0b38055014e014400b810f011234a2087c16703a605bc02a80a700a6005c08780891ab5043e0cc81d301c6059c0118ed902d205bc066803b00aa0f649118c9f193a35bc6c0855b1b2a35a4776818b043620a48b486ef0de20bf417c8d79217a44a44188d6300d2043c6de87fd0906100c2b6838e9ddb0154011829b054e0a847be91291ead3b660b38055014e005c0448e4c9c7f074c6e9c1031ba5378692080551db208647764dd7802e459a6e5c0b7014e0ec416a4d9982de36626dec069039e1b5a6ccc0c700f5214e08687150e51154617d882880fb098403e41d383a60f640138017075a129c2a888530172029c02883dd08e2490c6cc4d959f761b8e8ff83b186ee0ec2232c6e308c9214e71f855100aa372c7d08de710a614fc6d9485380aa0f846f68dd7085e01446ca80531b8e36cc8f4858b10a636f410c88489baf014c02a8dc705360a9c6eb8de106de47fa7d0ce3f026a074a7c2c22d1fc5372e0e983d9234e372a71fc3d9004e005c1d681d3094e374e02881368ab7009c00b84a50759074e0e983d9004e005c2ad85130759373e33586808ab7372c2a8851b00aa15842ad8dcf1b823f0c760853f1ba5156e916805300a20f747a68e3f0b1612c47878219116d074e2a881d3247e3e8402a8dc11b9e146c0288fc31f0a38e4217821b0536162c784855b1d8214fc42988489f43014c02883dd1e9a38fc7d08f90a48b19f483d82f2a467033c10d829b0ffa430c377800300b13e86258821b116d074e2a881d324663e841ba91fea4671a8c28d83d90172029c2ae847483a70f6491981d31f4301547d083dd1f5948ce919837723fd490e25889c8a4673eec355522d87ba0f7c7e845cd839e424a2a8c5510b9a48b4364923f07b248ca868c2a121a1121e10c8486a483) (ReplayFast.packedGroup 6 0x30ce64a8c871fe640ec6194c858d261a4464252ef8d261a445f752eda5724ba4975925f0cd62e3a975c6930d222e52712c8371c494ba628184f916e54b9e156824aa58b06bc96250558d960d5c82a832b25cb0ae435f4b8b8cd619b45c552e38d3e1afa970c3271db2197a96fc0d32133043484c81c0a5bb1b2c1ab86c0a5b7199432282e117263802636cc3f18f631b427e869325694b6617485770cbd4b5e28e8cf71fc14ae695c86150c2e2b7a96ac45b1825312622d8c1e95f72bec30a861715c12bee57d861918914b4e95c861518714b4608c8192a59f195424f868aa59b07bc17852cb8c2e2bd2964c5cb0b8e4b1e227902aa58b02ec0da9054a587040c72952c18a0613e461c4b93972613f45ba52bfa03a07da95ec1ef24e54aee336925ea5171a4c9454d298cf234a295ccc470c322be2942c5050a06291a93ac6c724e940de19790370d964a1295bc393082d4ad6335925ea1e743cc31f86491ca54ace28184f9186d4ac608192af89823c32956c6650e6a1ce4828869d2557192417952a98a06497a81ec50520794a9e24084d698ff31fc27e84f9188531fe63f850318754a962bd865ea5470cb419482b7049543ce33090f2a5430b84729529f8cc2380294ec45b0a854a6e27c850317b519fe330867ea21b06ec88652998cb60c9a94bd0750d014a5608188bca1e7497c407864521e5298e94a8a4b0a06298a94ac50b0a0a310a5eec4bf095528a694a8bdd0a1628a294ac5030a0a28924fec50b13f9283e94a8b290a16283a94ac5030a0a282a373c6e70cf9313e7f08c4ea52712046274c6b88f631aa944c78125114a463318ffea51f185c412528d827e08a4196528b88fa46aa764c2e1103e3b22944c64505e130d627d85070a0230d2943c4b11a414a161ab8e38a507473424e528183de2aa20adc15b06be13bc32a86c0a4ff11ec911527d85c219c436e515ba2b63df293dd223117913ae275865ea357198c8d5521da43a3f9a93cc3330d5549de03a8178a4eb19d435e408f808e023a939c2e105e13a5e28883331d2d3b8e1cf8ee2957f185c30a8abe8f9319542774425904a1f242125271820e489a527d27124e628fc2818a4ea4e714142858c26a4e3141c2808509148949be0238088a1fb06ec87e526d85820a32913c9d5244d49ae34886631c0147a608389d523d149a60f482f0a4cf12440ae84eea4cb195c77d5263887e104a930c77f0f021f7434e86470935448e0839122a4bf19947004f0b8c2a3c2a79dcf3b0939497622384129c7338e4360525ba06a0c9c0d68160930302744c05259861604da90ec2e1243947a68f48680a4af151423b867ca4ab1b1c80d4989813a26224b4c09d12d1494e3308665122d49463358e00a49f0ab4128524d9fc23132925c33d0601492636686aaa48f1b2c35e524388f631a2920c6790ae2173a832d065194146de34a8665236d48b622582b9245948fe7ff8dc8a47319e42e7523783ca075c2c7522d84a200cc20c5229835603dc0b052278d023fc641687790fae3fc2912c64f0935488e8e5849aa4434874341503786ae40da6fbc811101e20b48288df70cf947ae2ef857123d548660dd8178a3d719dc2e24f0b8ace3c2a8f4d2291059416e23e8dc920b612628f1c8bd1ee60daa886c36b221a19f28ddd0510fd536d66da813aa06f1b2c81b51a79c0a41948245185820e3df22f1c5cf0b8e178c8155173823e12da8b3c5e30b8d37ae6f58fe6a2b71f7c891c78111793ad675a8fe6a20f29ac0838c64a1e7414417950df8cc2198c59b50bfa0a222f2785c6911e1542a604e88f6a0bf041c24e91cb05ed40f60dd8172a07311ec0e950378d861b0433c8d90a03719d43604ffd83762fea7f8c49b0c9e0bca70ac6951c2906868838682813f068404f427f81a609fa7e1c0d122e53eee06681c0860f03441834ced834e33b21c2c44f07091b9606886e4917f187c45f407d808201f24d4c6a713513d7e0d18f5e9f6b03748914ceb807e33aa117c2a3045d211e06a8846908b034c42248438866210a7d0c2a521e520fe01c883e9d5714447554e378a1e38da7c3c1df04213e0e15789e69eff06bc1db4d99807e36624ccc61f13311a3e184868e9efb14047b64f5781b6456a085c0db02153bee19790389ddb187477d44e7835e139a1a5c2b706953b6e36392368eb706bc3ad4ed98c0640da767c6c720bd3b0e15a8f7e9d73142c4cb49f193e23ae4045426f8c3a09ba75fc39308253ae600e801f049602fc2094eaf8b3a363a755c15909e13a5e0ac8e9389de19741964e4180ce01a470249f1815602b41258033082509be4f8826f1225207622882b9018109be33286210d22184c473881d00ca01a41c0826f03de232271fc32306fd38ee3328695103938e632b83269c6f05646a54e2ba0b21372713c5df0d16171470fc44d1b11385e1ab86be9bc30abc1094dd783aa08426e5c65b0b9537062b9861d0b1d36f6178864f093136d667a813c9b2b036c046472784aa1c9a6c8c44b0572181431e4d8f9ae2478a6c6c1cf1db535f636486c09af3012c08e4a4389f614242838a429ad3144c2554d63865a09cc81e4d5ba45a3702273c0ff09cd354e0e482a70405352e24484ee9a5b032c21890229a53197c873857b0069336e2d691ae993f077480d4c9d835a3e324f3c5af042522fe11f828c915b))))) (q (q (q (ReplayFast.packedGroup 6 0x100475084d715ca318c56c4ea198be3074631c47d1d45135e20086650d2220f440488250fda1a743c085671e1617c431192751d9e146c19e84d7200a193c12a82f098bb2b7c5bc92bd154106e60dc8c4fa572199434e878115f22ae495e8ba2986b38449514b9d8ace19c481c4b8985be49a25a9d2cd15652d36017803309252cee57d815917392cbe704866501d2322c3488b2f0d3a1e0457a8b9b05c22e222fbc5f716aa03a42fb90df25722cec5a48b510d22313a5a4c5030a022c9259dc0e90bee2d243488b331652141c86f92b916752bee1ab90548bef03a42fb8afb169a2d4c63249f190221fdc0ac85110666150c28d818f1d2627c42784b538a02325463c869104bd2d362fb8c8e968f112420945f78bee03a495c8b4d16a614045a34b53a57226045a34b4d8bee4ae461a8c410a0e2d1e0ac8511066643cc59cc10303192cde2808980965f316c565c507188126062818c2c8bef03a46138acb21be17dc4c08b4715e2494459c498181d22b2c62e8b37165e2d3486f847d16a626048014c5d959603a486f80e9184e2bc42fb8c4fa2122c2259dd25116752e2617881ef15692b2e5658b89190d2e56170906297132e240748c271d412e260748c27190a199457d88250fda31746318c2f0802313a565cacb01d2309c9698b950d224aec92f866b17112e569698665172a2bb41708e250f020bc40f78ab09707075c9734acb970603a46138aca9c0f146c3604b838d2603a46138e07186a3bd45c184010cca1a4c41287ed1fc24aec5bd4b839c0e19945718b8305c2203c828928105e13bd60748c2c802b039400a4c3581d2316a613cc35184d3b9e156837e9d4f11f42008ea388b6126421087db8f8e1f6a750cafb25152b2e9458ac1029319b40a44ac19582186430a8aca95832ddc30b8ac482933b9c38e4015829242cc00a4abf8d4a06322fbcabf0bee2b0271bc0e91669205e23e88169c5311f47f94e11803a00cc1d64e0d8fae2044628c6470931309e613850309f23092613cc2709fa3142700c64323551916712878105e219243228e009c134b2c61f861915e5381e630861715c933de24c87df0fba1e0441a8fe499df1a4c3488c52970319b43348b80993f0b843368300991b196c2bb92a298ff0b1c1b34c6d89f6416a619cfd11da214fc7eb4b8b8a520c9a2f9c4f9171503a61d3824101d217cc5a542418a2e090260ac4491d7d2e7633a835725ba3b3c2288539015e4b122f9c5f3167a2cb45a28b511646100422d92d6971740ec28e8cf69687105459fc449089649d2595caeb253d2c9e95c929e95e31a4c3488b4295d719b43358b02930719b433f49818a3a2cfa47ecb3d165a2d1447e8b508dd71bac53f476d94fe176459146eb8baa2d3a0d0c661034117de30c8b2a8be7140c27c8b2681d3145c0748241891238dc0ac85351d7e13ca074c3ab074a0ccc28b824101d114f6194832b00e214a2136c06f00e20caa074c0e90a2e04641368bf517f64a6c136c3330d960d5c0c9837f01b2467a074c3ab074a145c19980e904831b1c33a86ab0b0e3b6c96784a725b22602074c517023203a41998193031a467c0a8903081d30ccc28b8119099e0e941d383ab03b64bcc0aa8f8f006a03a409c41db813a260a074c6eb093e0ccc28b83a70482046495c82e925b20ca41938667027e08a4074853d0d221994199819300ea17cc63f869d107a1db482c85f704da0d940ed8c870a3a31e22fbcaf120762baa2f9d2c124bd14f695c92b3192a497c0dcc693190503a62368b8b0d22046495c86650a2e12540b38193233e030c29e8c7f200a1a7441e87a70f0241644048369186606e4325864f0bee17cc97782f100d610dc14f80e900864be229ed2b925da497c75a85410a7a3ef25c5d2b92566325492f869319de4b5461b46eb8a2e04641d583a513021bac19192f293030ccc2678193031a467c0aa80a700691bae19e849f0cca0ccc28b824102320e9495c83ab004a0ba42bb92d925e6199c356813f0d5616340f381f91302321463f869d107a1bac82c8c330c9e0c045d24981991a4bb2120c3330a2e046426783ab074e0e944c08ef50a520ca47c781390666145c08c84cf130214a41948155006a0c9c95c8c6d0d2212540b3849f25b62e2c8bc824105c24bd2294c2e905d600d2267c06f00da0642120d2b918da1a445c58981082e0ccc194832700de05547c78c9f006a34a412081d707a60d0c1a2846d2572059c0c9919f01b202b4061863d099e14a45ce8ea68a530bec2948e0d1c120f7460a4b9d9d463a7c7038ea10962038c03590a28a530bec704859d1c21133e1b28529099e38a417d8f2097172e745c98b8b24bd4b6e6478b8b0d022e6c96d882d106e36c475a8e530ef21e9c071819924e60d9c02192de9deb0e9c28b898102320eac1d28c8f17162e6c646c2e1067a0ccc340882d10561de43c18193031a49cc180806d02aa0c8419181e903f200d4379c57703cd14a61b2819b1e4e1bcc77a44cf886a1a440ce81c10e761fc42948527191e133c95a4c6d98da323282ac32b065201c432b9054a5f3043484b9130a0c719948315265a4ca4b72977c66505e64bbc3c090510c7e20dc4078c7f1fce4ba297bc35706f94bd633392ef8cca0bcc729905118fe3214407529ba572199494d8b670cda4bbc70052f38666413a978c01d0115) (ReplayFast.packedGroup 6 0x4d4a9b2c8eb0cf2243474fc1ff1145371e02a8053026a371c74f810702124d8e06681bf21de016a9b0c67513e94d7e28b904ca6bb02d40118d770d560cdc0af52978a024a5a9adc50909394d667db805ca36346c433e535785ca0cfc180535583d208a41465353905a4d463eb90429c170cc4705534f9c6a08fc94c4e358c3e38d213fc03f04fd4bde36592f6a21314448844c8d8a2e32329a6c6d1138948b6302922c917f0cc445f407d819201f27b5c6cd1ed53ed61f68fb499d7031c675501b8d8e406a658c51119614c86310932083a719940e948878d22221a1fec06b07f941ce0cb907295e319dc578534b83324c527e1c7530dea333602c8005040920c67e183dd204e20c4008800319993cee3318f3aa6930b4c16880c0a68f13f440753338d921434999501b8cea1af415f901aa68b19e431d86bea68732e43615341820e43fa99fc50720852236364888ca67b01341d65053a0a643fa99dc6bf05723f9419580fd02c14ce625e8d68a66f0d6c1ac80c093871b241ac86bf0566270a99ac4bd0ab94cce296855ea5ef0cbc97b5331837614142a2532f8bb22ae2996cc950c2a312a995c27306de0caa5f2c6550cae04025eccbd917b6141c5f2499589f6141c4ca528b89f64a2a994d0ad0de14c9e19b8cd2a64b140c7905323891212343c441158a2e045401a53218aee07cc2c74155806a055429e4f139e2608647aa5317823212f42ae818909ce12aa70ac22d1c292f6627d84fd17b14c2e08c893ca5af07bc9854bbf84aa0d9a5d6c4f925ad2eae5d58bbf09fa2eb25d5c4f90a062eaa7adc6190c2e2f82774c06f00e20cb26b6c6a30325359e03993169aab35547ad8d6d04b63bca6aacd5504aa09846b34d559aaa095c774531f8a021522658c15719614c7615682b30c154bee2b9858f009e4bea59dc1d7049d07660ec8b3aa63706b43c45319845a469a6cbc02f1b2d3e567a9821b1f294c5e1c98034a62b038c0935313856e0942118c5ed04614c461cf8410a61f0cf43bdc77b05e113463c6881f09a20c5286fc66521bd4c3615d820ea28f12c48a3530b98fe3dcc8244c6b8a2212440ab8c6b26132d1c2794c6b8a224b14277841302ae408262bcff318d6315a983c15309dd045608a8333260b05540c6530388b6109a980c03b00b54bb630c8270a3e74bb48f98ed6844f07bc11352ff83de412297ec0fb0cbd4bee2b9860f2266163a97cc04922994bb610f92ec9e4f08741128f26a5eb0af410752f38a06116c2a44f7b9ef6086c79b52ef8a2e122c01a811509554bb68f98f1ca5cf0bb487352498a2a4922972c0f301ea197a96fc4c90d154b6e07f865ea5a7145c0c952cf844a087478e52cb953230742ea8c22907f20fc6c952c58a2213b2959c44b082132c624884ee96270cfc65849298cc224a253bcb1314ee07fc57f4e93867215cc30f823f0c164acc0ac85111d261aec19552b38ae6187c11f929b8c16183c2258f64a5272cb422d8b22a51f0ce4946c5150e490d561a98354a5030ce404182d3052149a67778eab2487123c20951c985661afa8cec47d09f627c2884c15909e543ce23e9242a14713ec5cb506d89f6141c61b505b85720caa82ac52d1ddd27c64f8883ca07319dc36684c320fd3d2e36684c71e9530ee61d84fb09fa30ba61dcc570a0e30ea818c33306be05441944ff388fa4a4a7f2c35d25ca0c9a7dec51709553c8633092509deb01d40c94ec99c1a40ea133c26710551c0e38184609d4f18e42294ea38cda3b22594c50716513a869468ff29c6f27c43bb4e33a0861f6c2134e278d8e406c61a85389ba3145c6e84e0d827e06326e8c68f0caa323608c84c109552bb6349869115d9318e34986911905317615c8ece989f07fc2cf4c358d8e3b3c228901a902f112429c428f80aa0a3a26bc4d7102d304628b815923912e762608eda96e30ae41254b53857a3d8259dc04f03ed06e62648b5281d303a40dc8e3681d306e45a581b916a203a40dc8ac30a02198c288815906662cec3ee818d02063df459e4b538bca3b6a59dc691251d23f63358dd081d303a40dc8b4b184e23f459a4af18ae2389a47ec66315e24ae441e905911f92cbe05f82b9165d2cde2288538965f1b2c8ce4abf8cf21afa20ac449082927c682c84d88bef116c2f8d06d0e39135e3f587d90e3906e62fb81b906662cea0dcc5f7066606e4288815909ae41147198eda89af03a459785f70372179459b846d2572199426b85f10d221a743c08c5d13e2116c54c8b6d10134af456c45f1989e311c6248cfe89af03a459785f70372179459b85df2572199434484d70d2227c434e878118ba116c5b68c1d181a2e7460444d7966e11b46278c47189233920dcc5f7165e03a461381b9257217c426b869110112a7619e92549013199434e878116a5135e76d866518a62fbc57684c909ad17c676d8b710992199495c8693107a202441287ed157e04fc2f886650d2620943f6903b0d3a1e0454e4abf8cca1a743c08333191a30d416f906305e2040c0f48abf0b1d2dc695c928b18c117c62008ff309b6192c28d85f115b7188c93a4a9d95b62dc495e8a9c89af30dc7068c110f421fdc22d85430a36495419e8c7f156106e661385e50bbe4ae433281b90d221a743c084d716a72e5c57782e116a5135e26b8be917c63a9c5ea44d78cca1a4434e878118ba)) (q (ReplayFast.packedGroup 6 0x14421190a912420b849398e53020612142a3885f092a132c09c4547906e1e9c41a87fb037a151c45dc0d706d512160718485096d217e021809d021a1c5c37a805a884727843338681106a1fec2f79331139220b43eb81d10caa22ec42f8423116623fa211c67b084522ee4f08667139217bc32a81d10d0220d43fd93310c9a216c453c1030cf6228e028925891130cf419f894f06660ca409f8159207626aa42dc681105a1f5c7be8e5305c22492326c051097e0bfc432813905c24b0a2f7c9c913c20744333805111e624744b482e10bde25ac25f907d1ca517be33d8681105a1f5c211c0511efa0e2e081925885ff145c75642018c0a104a0e8c20105fe4d844f080b9016a1b2c0e885390d720e2c211864d0cce17ba38cc6950d22257a2f7c681106a1fec05380170112486c2a2893f05c2394c2f788988c9b13849ae44238d4e1b2c0e886b913c24d8417f80b5017214e41c5837f0846187c91844238d4e1a9432b8655017202dc05a80270046009420984f302be0c9c310824a87170cdc36585110d561ad43338681105a1de432b8655071613cc884813f12c6184c3c686610ca61a5470288110452140c3088621133608b446b438b8a220cdc05c80a7004e005c2748efb12c643fc0818191245e022a0e8c66726c2278417f86790d0220b43c686cb040219541c581d10846144496284ef26ba04fc47586c3067a12e44b1442383a2195405a80a70046005c0af84ef09ea1a94354850f0112199c33c8681105a1f5c211892b11de2194769892488470b840118017023a1b2c028921d1ca607a409b871903de108c14a829306de3644361442391b2041c42d41d18cce1a0441687e9014e005c2118335066e021c0e8892b1262246443284ad828640ea0e8c09d0cce1a0441a87fb095a15142a180d5016a008c3c4882b0fc20d8c170921d1ca6010c0e8833d033617bc4448883090212dc17d88f68bdf014c028816902de349a256c4f90a0a22220e8c6670cf21a044158783106a1fec4168363114613e42a180d503a1108e33386790d0220d43fd882b0f0620b43308363095a0cf435b864d0a86151406a88a303a21a4c3f4878d0cce194c495891909023f841718ca1103e0fec2f782290c2224ea0e8c09d0d261f843c187e90f1a1de433082e106020c0c45389c712ba12047f0903b21fe412465084b503a20e1c21980430542108a453c1ff03321fa43bc80610dde1bd485e8741037e22f40b4903b2629228e49889d305c2228c180464d89f2140c4c844ad895a1b2c918837e895b02d4011878900a2360c36586c30cce19e434088350ff620b43eb877906c622ec81784f7095a150c2a280d5013a2724326895d1232229c4a781ff1efa042447b464d813a43fc82480430c9a23de0298e5f00b605a489548bb817202dc30f863c895b0144340882d0ef20df425684a5027119369039043241912b60298051020604d487f8f531c863efc17d891887171b2c33c832f06ae38e43618357065e1b2c05c80b7014e0dfc1eb823f0c79080617f89e126c208041c586670cf21a0441687d70a3a1b2c28d84ad13a619344d988b78a02410a428c107117912b628e86cb095a1404281851b116e19344c544ad813a199c33c86811066200c41687790962147436581a70a36194c02a8053095a214445b864d12f6253c34a90491e4207a4309920d0b1e0fd47a048b7813a25fc1d389aa90a3027432a80b500464994428816112fe26ac459c51702322f72428c6cb06ae1b0c31186790cce214428788b3241a17542d148518caa1d7e81b84ec895b1f5c7be81070ebe12b2426c84d1c823bbc42844ad8caa24c443285111dde0cdc35589190c2612b23afc09d0f1a0d8c32a805500a6374c3af81ff1b8e3d023afc103092a0d8c028871911761444777813909de229c6e3813f05f612e21c5c6cb0cf22784333892b05c21a04416883310561f5c40187830ade2694280809d1256271c0d3851b116e481c2ea8301067a1b0c31185a30b3e10e4325838b09360f0c81493148adf02741d3897c89730b8c18a44ad8d2a3c821a6c4bf1e19080617f93610cce19e4100892b138e0b8445b92070baa46fc18242018d9619e428d82ff13c24d8433086670a4a147429182011272274c1708dcf1b6220b4415833d0ef21e0c3618305069a11ec3af89b2869b0d8c1a687e1013a02e405b84b903a21b741c583c50f5e15bc2f4863c869b0a9c34a82f1069a08640e4923d0f2d08064f0852526c20bfc33083630cce12b4340882b0f061f8425c83bb127e0b841828db10b3607fc1008ea30d2a394c1a6803b0f2e43b402f48ef8d96195432482e312320cbc77788650a0a3c8430986ab0a1e461449248eb817202dc2fc863c895b278428e86790a360154029805108f612b470d88eb0ebe4832475c05500a2014c70d8931114707fc45d475f8d96193632a80b9004e143c27684ef240a4d7217fc9050ebe4d8428d86cb0cce1a04419882b10061e0c477936511d619e44868667060a0bfc326833d0d86188c451859e91df199c33c890d11d6146c2588e9f0d0220ac3c18833100623dc19e835711de4d9e172830091ef1b2c36186230b46228e2ea88a28ebf4d84482866700aa014c9b2875f1e8242a46e784bf105623fc3f0847b09691d7e333936113c2241433c875f11ee1a041d388ff0a02) (q (ReplayFast.packedGroup 6 0x120426c4d5780da01c40378e591aae05ac74c4d43995e254c0b4816d1a8539363bc92729a8f39346a3535d80da01c4310935c9127421c907487790b2224c2eb8876a6c319e42e5535d86620a429abc0b1015e024c1b04dcb8cae372a9a8c16b03814c56038806f23030cbc1954841908246047af52e791d227cc1168964a59f00cc01882eca30b15c48c252c38d2218542858810a54b19e49524e3f866238fc148526d8ae600c411f82eb1c6a05c481a844b02ba1042917c23f066222fc90dc29324270364044520d8a0a2042903c66d234a49ca1dec3bd0df136c606d8db0a40b0b8c1168316a20b187c2bc860a989f19c46274227a20a089a901c5790c62182a8edc33f1fc60d9c114926ca37f1a5480251a986720dc267dc2e319f546164b885cea2870e7c272841889ab188c26a512b847640d2410c1431041442615d8f60a16318842c74af18d8e2bc493a50a98c6249d2794c6790c62171a77bc1ff26cd3b86770821b04323bda770cee1043e3ca284cc0cf05321c2a82ec0330056009400e83331715371e6b4821f1b8d411e28786aaa05349d46f88ecea04b19ac28e90469f7f05bc01f80c700f218646cc4f9d81c6066484c4f7f8a1a14540b04f7b808e453278cc48123b513ae275832c9c93187c11f832b064e196c07e8f7f0c1d34d678c8e491a693c7e3b982cc81eb03c407a84ee9e3305bc69a4ed382de05a46974eaf88763aba6d9c63d08a21b026d5c2b904a1368e33881ff26ad1bb67f1833f0dd9366e36593370d81351e6cd8d1892a7351c68748f191e2254a6cdcdb302d6368a6a3cd9b02d636aa69acd4702d234d2724c16d1c91224644880c09ad300f46b44ead844a0182751c03d00b53a7e2b180dd1cbf157422184709ca700e403c414b81d6052a721c337031d38be8bc82489c3711242748f649c1f11247b24e0783324d8a6f7d1791ff1371e8a182ca9b6310fc2384d83853a42926b4c21f00b1352e1f291149a4f0e1c21983c4997b00e402d4bdd815202f42384a9d8da2144c25e855d027212ac0d98e8e93df10fc75f499b8a26266a18ac2e50629274e56190ff15a1271e0d7815e9367013c1d28034933712f42b1498980d2019c698473da15a1cf2389cd131a1a1c4c688497f806600c4973497d85320b3a4bdc6cd0ac525e62b885df0b1d25c60ee82b5216925be2238399235925ae6df83c500270034009909292d30fd4812491d89e63054277484d8c3a21320e1c1c31239258e286852d09dd257e15e821292bb041c28492269293147478c46e98dd2373a49dc82b1b9d24e63328ea29243040c6b443a18cb213bc27983a1168d24761808305034a049a488c4490821243620784ec91ef0b942828ddd067e1cc4872831491e7013c6b348ef8d9a130c34548eba0ba136246bc51b153a0da2466d2cf1ef522de55c88a78c2a2a82122c245046e03a2450c07100da0a2c45048a38b6a336244cc03b01ca05a4066814b2652016a444c071056a0302439c433070e0f0a432c0e5032e052a0f2c24d04920794304485f834e46a242dc54f201d21362b9860a8c9b143c6a545ef899240422d1c1ff0b45166e3eb87b889af3ccc17d8f9c890b43fc8e58f7c88470cf4703439b819e01721c5c5791c690d3632e832883a31404913409d83a202742118f1f24a6245c2f7838b1e3e195433389e1069a19e44f78989128a0b841cd89bd08f6140424290b126a21e14326859b1e3e2514333865713c24d5c1808967067a0ccc25a832913ba04fc26b459b85c2166c4f244b58cae195425a464d8cae1954349869513ba259c25ac1591dde0ccc6f744858a02480c9a887f687373c7c4f0805300a212fc17f8a632162383c2a28ea5197a12bc1cd87f68717027478f81d113121954242809d08463c7c48b894505c207442f7866700a226f423d84b50fc61de41c582f28bdf027478f89ce884702742118675139d108e33a809d03a219e44f786550616108a2b7d21324e512164f08055097e0bfc8588ec0884725144f0851d13ba146c05b80b500aa014c02884231c5e3cb417d848506c23bbc8588eb28847014c02884b1119a38621a6c67512f102760e8809d11e6108c4f086670ade25bc48e89690d0220b43eb82e11ca6040c45b834d12d515be4f089710a3a25ba04ec42313c2199c340882d0fae027428e856f0e3a269204ec09d1222199c33d81d112620b847298103114502760e8809d0a1e144433d8023002e0474451409d93c2108c488866703a2195428d84ef027e21340ce81bd0376027417088a71ca502764f086550a36199c340882d0e661e342f78779013a198449585231242219442f8eef0c9a2464492885b0d2a0b8c25c90490682381423d810502121ec40e5881f0ad21b62426c93f08462784488884d0a0a14043338681106e1e9c1b4882d0fd2027428d86570caa0cfc44c888911ae21cc777894891af244433386550c992226444887c9133220c777895490bf19e449c484d8cce278434088370f4e0dac41a87fb0a92035c1b4829d035210bc32a851b105a1ccc3c685ef0ffa1bbc277813f013a213444c8ddd207a00fc02d484d8cce1a0441b87a706d2146c32a8eef127e0cfc4b145ef9bc621322a3c6570caa13bc3548328890b01540288e2d09623e62211c9e10cce1a0441a87fb0bde4cc44e4882b0fc220b43bc809d0cf6) (ReplayFast.packedGroup 6 0x10ec1ef86db036f453c11181d51a19047e08f813f036e019c9b880bd0c46453c01981e103aa077468691ad0446170c4249081086e46d468d537181760a9468881dd21694a9615484290c59258601793728daf06d468589611a4104860ee8d1100d207546868d0726ee0aec2588d21036a071c2c883071a4a10ec36b92a51a36048468e80dd1a16344c10f8848a54b02b40ee81df0af600cc95291b589ca33f48a146d79a1a341c2588d21038e00ac01280c10886112468e8d1b02430e1c01e915f0dca1ebc09086d6860f077468881d51a1a00ac01293710b820c1c8da8d18a6e300cc4b293711a314dde0ee8d1103aa3434019802b004a0a94692936b1bca34842588d1926eb17044b2536b854a349414c8d13060e4daa973d2e70b22257a9b9c1b102594b9e04a93731a26440c9738d0ca6e70a649b6c9711a214bf62248d2080130024092516587b20f52780c591056a34441578d13057a349414b916522c10a1e004800b050d04ae10490a102550c1e2e08d190b5e348c061803d07be088c02e86ef0dee0c1c3ba8d130b730a6412a82cc860f037468e8307085a10c468c85c11a490c1e68580dd1a3a030c054803d0b2201a49b68d19060e3c0415182a51a2e34942dc85bf25fa341c9b8c4b126df1aec69052fd825a03e497e4f0190923c043fe536d81ba347401e85b51a460f848cd85910dde1bdc857880726da343c2da8d2304460f842ed536d83960a8410c8204a6d7037468e936d0186037468e8d0b26d6343c05593711a324dbc10753719a16066403480dd1a3a030c1ee883109623a8c69086ef21da1ff494382a526d2345a9b7c033015a46b29b6c42b085a346c4b78d18a6d701a40cc82a1043221247e7842f0862345c69093698d7634929b3c4b123f94d961ec80c31a3a0fb47568d22a6c34224686535d84e60b5a995c3dd1a3a153c68f530783360a743fe528780d20a8c3d8517b85360a84689917b1a21426e84d80609f67439c7d94d43834e068c6a151519a26087c06b829f042a0b3481ac2551a21109621284669f0707740ea83310526187c35281df206a0a2c688820b0b2200cc017802b00a6064c0b084cd1f06347406e918924c622446908d1b088a04b46928d070bda12c48a84f8383be077481a802f0662075414986a50326058468582531a220c340e3842d01aa3e0c69282a5250d3e0e19881dd03aa0a2c686859103be07847c185bf1a4613ac68d92e7844600f46bd52a386de3452943c069223e436c898819923fb04b468351b59bca4a1a8cdc0d100b9464e06b8466879f09541e74c979dc2343c0ea80d70f7a1f2c40990d508760f7423384250b220842212c3dd0876209c8af83c7084a346c2928c971a4145a68438d0ca2b302b415b91fc8b9b01a42e650fd9a22415e7c58d089e03065c6a1cd431a0d3b8606b82a90436372e1ee8eae8ab70a6c84991010ab61dbc0e381cf0fe634341298d110c520d2c7c48ff90bd20c7c95140a38002002c0514d9f80d610ac8ba4c99a2d2341a64bce0f09d234240cf87059a92341a212c00d053e035c216870f0e0a1f4c3ce84670c56140c1c38c971932185421243db844a0a7c2ca842d07b6204c31643db8b2a0f6c40285da9aaf34540998d1e9a93342c0cb8d439f1e34222d5cf0709710a0614092f88b4b16ac2d24d3587d2336a657c3390106064a63fcc7f1ee64b325e1c4ab05fe3d9a3a4c6910e912c4e69a8d9e93db144498347498d261a545e14235861e08d238bc7170e91276e8ac8826935f011408e498f809a04724b2c44f2359258621e884892a7430c3d9801180220f0a48ac9151e02086479b4915843a088c76b48e9898e1a2a468c65f063e183a44ec0fd02bd21ee76a8ee085ab137c7074021935e1a4c16a86612342276c0109193134613f44dd89f308fa1004468896110f62272468c8e9137601cc03680290032254c48a811d113a01dc4684953866646d4074402185aa00844ed91a1135e1a4c266866101620294036807105b60a2c9ae81e912a6268c4f98615101e414448a904912c900864c785d113da2c4c2b880b3016202bc01080a507ce22449b04b138c4201b4038833505220a4c58980af005204b409d4b13866a01bc99588b093db0b5446585d513d9276e1d3898f930e263c16a49298cd624a24e6c5030d223c824d7c9db05aa46844d189f30c2a1a448ea89bb0a0e3c844e6496191d24b9c4b089a2932b3f9c82b8fe292c301cc036807100de01dc6b28d310802050c4b0498f8bb2232a4a9c995135e13f44c742d593f202cc01682d520561744478c4c91db523460838d1a90ef0cbc774487180e601c48cd486d8cae196c2e2486980ee109a431c50521f9216619a832f01250b564fc936705aa218c434885900da01bc2e886750d8e4b7c45583df1a8d21a646888638ba204d476d42d5a6ce4d942e8821d044a088c76d82d5016202bc1b0802101660294448806d00de130409a818910ee21c443688691626218a43bc06d00de355c6a48caf12a60c3c47842d58d8e174476d8675043a4d9c01080af01660294058889126ca01b4038806f25be04d40c482d5206a372c6a1887685ab02c4052801900560b540fb8ed4a6cf008405780b3014a02c444893650ba202c405282db119a232a9b2c5d126ca22c446e88e0a6cb0d5c98a4ed5843a08941118ed49d33)))) (q (q (ReplayFast.packedGroup 6 0x944139830d0646343468481c91ebe1ca401e86d8a1f70aa4692800f088a45ea4b0c6b70c07180c32f43ef8d7a194c30441c7806646b44b7896507a6113468d8d2500d6071c68783ef03ba344415281d51a1a34840688d23044600f409381a70352341c4b08d16838f071c1f787571a4540360ce900c8eaf165c154821d040a1d5c3ce92a487df0fbc68f4209805e003c8fe843101a2164401990e70412343c0ee8d1100d20a9488087f30c5217a42f6925d1a35082687380d1038e0aa410480691a22075c6868219040a42bc377914484130aa421880d1038e003c3d8910121e244ec10482fb1a2a345c158836f06c20c3416b82530476447c68850e78332342a095c2a90962167409550c1886210ec21b8d1d1a32346c0398838a13b45749b84fcb81a2439c02d83d907ba0f8468c8d230b6a0f4a7e1c43105561ec26a9cd1100d21bbc3fe8cdb9a2e276e0cd8d0a92d70ab44b5439b84360e6a423c2b321f51ed6066805a8f67350c21d82a500d21ecc3da859d069d1ed603482a50876034438787b70ffa1bbc1ee89da8f67034438787b70ffa1bbc1ee859113b51dbe2168449013e346c8af87b50fe625c468882a50ebb17b431747279a22071c118c2a50461027e2c8809f069f3784687409f8b2210b4068800f0b3a349422882b30c7a1aec2f48d17001245dc0608d1100de073c04f8d0880130a9c0288d07034a0bec8ff8363069e1e5c3cc90c500121c2a12ac06904aa1dba119c7b30785003e00787271a31065637c87d3108d047e1c8875c801f003c68e811f1a1e10b40ca8d070362345c68582a701aa0f741198d1f1aa6166466d4d539b1e087466dc3f51a450ed6860805a8467047c68781951a0e06c468b82a7001e347468580d507ba10b41198d8f0432087411acd0d0b16348a119c1951a0e047c68781b1036616442cc8d2324aa179a0cac00f1a3a10b408f8d0f032a342c06a8233096234840da81af1a2e34247e582a705f608d2119c00f1a3a342c094c42d01aa20c2007c00f1a460fcc09491151a3104a60948d17035a34240338d0b019a06d469081b11a0e3f2c08f8d0f032a02ec21c84b1080648cc8a390271a260a8437a8d11228a25ac6864129801e348c08f8d0f032a02f405480bb054e04a468381ab036634246908d0b00ce03341198d131aa6336c39d83b499b706548a087fd1a3610f421c8d251a320fb41cc8cda9aa70d8c1dc42339a1603340078d23023e343c0ca80bd0152086c1b28233076b071429d8475060f0fdc68f42338252341c68580cd0356342403381b31a42047c68782a7032a1cec3a087fd1f8610e42c883071a3104a608f8d0f05f60a9c0ca80bd015202ec6a982330252342468581af019a154469084871a2612c468a8d0d0b6e48ec68f8d1905060fac1da4d53823e343c17d82a7032a02ec391879b212a354c10d8d1307720d8c1a74d53823e343c17d819501763f3c6a9917d019e34346888d1312d709cc2db400f801e07860668d0a801f003c08f8d0f043a06543938d190b320f7c4b582a71a2e078484e80608e4f02f46c48d1e8b8f0f943a6438fa2f20942103c5790c0a171a007c11f1a1e087405e80a904b2081c6928097071e348421c8d19001e1b5e3778060871f047c6878195036606d46838fcf1a2d081e04b80a1023e343c0ca843d1a4206cc0da8c991a2d003e85791970142047c687838f0b22434410282071a22071c00786d71a0e0bec68b81b51a4210d438dcd1b0e9a1c361f58d1e8daf065405e80bb035606cc6848d21086a346c1cc860504a21064186871a871f025c08f8d0f032a0e3c68b83071a4206cc7e78d06871f06d46908307886a25bc68d412787c2049a0f0c195036206b40da8d071f960e3c69041b7819e35a208fc1e1023e342c06681ab1a1206c468b81b7015202ec02c86ef0dee43d43ba90b512e2071c0ea8d111a1a1c9c11791571a25078605d803d22d105062da820e823f341c08f8d0a824f10bc384411f836e03340f08d25229e07540ee8d0d1a2200f402c86ef0dee42f43ba81271a2e047c3938140824f06540d683071f96049a0f0c6d7036f02ec10981b71a4606542c885af0b6a349468c843b03c2341c0d881ab1a2e342468582ab00ce033438641e1815202ec85a81d51a1a087c68982db1a2a087c689836f03c2342a0a0cd230282344a424c43b086210dc68c8d1d1a360fac3a646d7817642d44b881d51a22343403482a50dae25c468882a500d202ec85a81d51a1a084c08f88491a4610ec2da8d1883c3047c69180cd1a2e065405d9087216a25c41098d0d003a00cc0f081df1a2216d42d985af0cbe3464692843b250e43b475183d91a3e127c1d64141817a02a405d85af07ae0b6c31e8215066a050211ac0670dbd047e05d937f2702047c69280cd1a2e065405e80bb2206343401e895f216a25c402c85910b7e17040e38d110dde43b48408d1905464a1c87a8d7b0872346c6909143035e17a411a8d08a703047c69280bb1a264df61128d1706ca0a7406690871a1a00f46e3825304aa34440ee8feb042a092c68c85910c0a35ec68d411f819a345c05d811f1a2608944228773210e43b49b8cd691a19047e066811f1a1206bc9b880bb26fa4dfe1119168a6fb348421e91031a1a4dee424937992e201a4688537784e60b6208fd371032a019c08f8d190b2a) (ReplayFast.packedGroup 6 0x1a40358d111a360ae40cfc44b0c0a09440ae8418829f355c6838373034e0b3c68c84b101c2430a009cdbf00260f22095c2cf1a32355c683837300ce067c68980cf0256348421c91468257053c68b812b26d1053e0cf814f1a25067e0958d2506a2343c6ab8d07033e019c1678d1906e603840118029001e0acc2e1830f0182037468e842d228e1b7c3a98d20861f04ac6928d571a0e067c03382cf1a320dcc214844b08a211143878d1b1a4234743db838709620f741e1414f86a2343c6ab8d070aa2342a095c3511a1e355c683819f059e34641b9859d087617140958d13019e156c17d870d1a2d04ae2e280bf059e34641a88d0f1aae341c0cf80e1001e0ab41588d111a2e073c18782fb02563e842ad8d211a3e1d3c06890ad1a3a15540a745c5859e34641a88d0f0b3a355c68380e1004600a400785c50186034406785a50182347468982fb088610fc68b8d151a42346c1b79199108117161678d1908760d446878d571a0e067c0338373220242542e28d130436039c317c005217117166ab8d0706a2343c2ad8d1505f6345c1678d190876067c1b980670e1e1edc88087f3226242b42ce80e10062003c1b78361061a18bc0a785e9099a0b6c1dc80ad1a3a10642d4d15f1a35156e167855b1a3116961678d191aae341c07080230052003c06180d101823474221843f1a4233b468d435186a20e6e017821086a300bc85b85911a2e0d4469185a90b5e0e6a2adc43b1aae341c033819f08ff03841b986de87370b3c68c8d250876355c683819f00ce0dcc0708031005e1cb468980cf216a25c48989101017e344485687f3061e053c2668cfd083244521a8cd57059e04fc2e88351057a08321a8cbe510da171432c8100859f355c68390e71aae341c1cd83511a1e345417d8d170b4a11fc2c883730062006c0118029001e1c341678d1310720dbc68e836101a219e4294855b043a08646918d0d0b4e16b432f8d2501fe342403391010fe618bc2f482d70662358a2adc0310052355c683839b05f6345c1b9847f0b221694386800f1a2a0b3c689836f1072347406885cd1a223e2c6848067212645d40e483d91a1a456481542cf8b4a11fc2c883730062033c10d82cf089e40ac1ec80a322e90b3e1b980cf0b4a11fc2c8821b0b9a34446ab8d0707360bec68b8d250ab60b3c033836320ad0b3e067855b059e002c91e87728e1b0ac415b8d131a22033c10d85cc86a3169423f839b1aae341c01785b5209625c485a8d231a26344415d80cf044a345c0d2835122c20cfc3ba897c8b4b0e6c6ab8d070e1a3474218842f1a4a34842d28d0f0ea70bec391c6bb1a2d1c3601884290e1a40aa2e0cd571a0e008c014800f1be2037468b917105f6343a23fc03107a60f9c68f439b873611346908d571a0e10a40d384411a3a03440708373088e346c03586de873700c481583d90ea6409c37a839b1a1e11fc68980cf1d5a228c69145a588621694692447f805e003c23f82af0b810e6e3a990270dea1c8c84a83d906e60e6c3cb8d13012e11fa3cbc3d906e61e5c10e879b87d2348a3cbc79700b90e6e10d839b0f2f001410147538b76355c68380e1024911fe6ab8d0706e60384018879705660abc15882ad1a4a343c68b8d11034a01a43a987b101a2347481583ed1a46165c6c690950e4611fa3ccd0a11b191e5e6ab8d0706e6038401880230052003c0608839018634746858199024a1b7c813806700021bd4684805b01fa03fc1ec83e11fde348a2ddcd5721ce341a1a8c3511a2616ec3968d0e8b83430469285c1041d1cb6157820c8b77355c68381a500d20dcc17d879708521134227870b1a4234943cc8f3c86a3355c68381a506e600c42dd8d0f05f60d44214844d089e4584690879b1a4916ee3968d0901fe03f401785bb197602fc107479b8f363cf265dc72d1a1203f407f85bb1ebd1e5e6ab8d07034a0dcc01882fb06a31d4c3cb83508ea743c465d8d8c8e5b03846ab8d07034a1cb40a784cd211e402468782fb006246b42c88d8d0ea61e646708d0aa11f11342238d2109a6346a804c3731aae341c0d2900922c21fcc018908f1a4a3d7c2c8900b222b1d7468d5009806210a4804908f8b8246b2804cd25086e402c68d472d9aae341c0d2806906e61ca485990ed0e161cb4687908f057a34942188d1d201210a401885b51a4640ac1ec8eaca11f10a401880230052003c06091ad0b823494218936520551cb6396879b22761ca487881cf05f608bc10182c7211d3d7e01891ac8f870db468a472f843a01822e1c0230052003c06180d10182111468e424b84a2477c12545bb8b76170c32f4373852e00bc85a83728b4b00c49ba4373812a0a5c07080310036008c0148d0f05520a9c14d82a11a4a345c6898d11222a450c186852906460c6c684872f1ac6343435d863d007a086469086b706e6124420c8d1b228a4ca47af43738b22025432f83730b4a34646918d7b1c8a346a397cd0f054e345c1548d2526de343c1508d11055234943028d1b0bd20a9c68b9143064634241868d0b0142038401884d31ebe1ca439790ed0f86101c00383871a324b1c1ec87b4a287343c14d8d13001e00a414b9115054e345c01180c1054234440178ff905a60d8288acd0f055234942258d1b089e34641c384511a420a84688829b1a260a9c68b809b052e038401786350496)) (q (ReplayFast.packedGroup 6 0x34446868069039608646878d1506de342c0c98d17019a066c15191011bc2412c89d8f83045e0e6a104c0bf07a1039e04f8d190412347407383d7230e112c68d915f0f6e1be4095803d1a1a0a0c1e640e78852346404f82091a3a03441ee86d51ae202fc69280e71a1e0f1c68d84491a421ecc688902d07a30b6c1e6c3b11a290f1e2148d19013e082468e83dd01a235c436a8d2501ce343c1fd876f08a5082602f809f085202fc05c80b31a46003c1069189087e349416c8d211a3608241a7c03d03c10826129834f1a1e0824686896b1a2217b44114209a3ae15b4104434f870e0d3c1e487af21b6412c4b88726869f00a400793668413094c0e481f082570f748cd409f813e461c692812b1a1e167468c85910412421204fc12b1a1e164402f8d23013e0f5c16c8d25017e167466c8d188413017c3cd409f813e017c0958d0f05a2082468e83d904a6017c691828f03c3162c686409f80be04ac68782d1041234742c88d230bce078468c809f25464952147c219039200f48cd81f10e961bda0f0c05f1a4616442f3800f03c2113456d844f1a49078602a81e1018108262c88d23001e0834692859d1a32110441c83ed03c300b41e8412b8b22378202fc05f0b220d3c02f8021001e165c2cc8d251a320acc147405f9a2a017c09580b7226d04ae0298d0f043a01440f08d17054e0c3a02fc05f043a088c2e08d0e80bf170c69280210ba2003c314805f1a1e17243039177018234440f082b100d2434468b90f11a3e387c42491391a41017e31485c31a4a00840079171041234641ef83c71a3a10fc68d838702561edc37c91031a1a00f402f43c781a20f1c2e04209855e0084014800f10720f3468e85db006e082481045db855e008400788391a3a0f848cd86f7100e176a314c629069d0f1e1ef803d085200a40078d7b00ba346c37784490f5a34849b383c68c53170c692800f0552181c8bb8d1103c2434485786ef0c52346421d85c48c53459403046078552008400780bf085207842e28d19107211342238d1d1a42346c1f08d9f0eae068c0d481cf1a12345c68883232236072468645c587be363a2e1c021001e0acc060800f0042038468e844b1a36113c68c915f0f6e1be41f080d10e5e343c02d803d0b83440c68645a5872200d22adcd131a1a155615693768aa30a7c3d8447f85b2094c1184419a5fa346a1cdc15f1a11095668c8d0f053603442148029001e3b84692844b08a2346c690806b070e0f746a187b121aa4d9c1e142219a4a114469080d1085207540ee8d0d1a220a646a18254838f344c067844f088e349468d820f03aa07746868d11044243da0a0c1c702810dce70f8d1e86a3086c06790ed00c10c3e68381a519310a1e01e829f019e3abc02e8d0f0dde014c87a800f053e3e9c7578d111112343a106c20d050e344c691830f1a1e086c14d80cf06a216442c58d0d0392081485786ef1ad10d466918d150e02347a187c0ab13cd0b3e1c88d34850f0374106cd23088a07ee1f98470833f25c468890f50bda067c7d39360833f10dc2f687bd1a2637842c8862882570f7c7cd410f833a4502070c0dd108d025e68580e10256344c1a880970142014c68780b7014e10a417d84871a1a0b6408782830aa611ca070c14f001e03841599188829f00a40158019005a01cc0108d1b1a4610cc68c85ad07da46e2095c0530256343a070cd0b1a2604ac68786bb1a2e0d94070809701424df48438d231a1a16bc6e38215206904ae2a8872281c30af415f8d0f0aa2345a014c031059e34640958d09005210a421c84331a42346c274841080530834687814f1a420b3c68c800f1a3e038406880cf0052347468980bf0a9e170415982ad0a723494688859d1b1a1efc14340e19aae341c873820d1a1e0b3c68c80e11a2e067c15882b7057e344c6888d2500d2073c2ce821b23c9067e0fd819f083234920fdc20d1a1e0c3c68a80e11a2e0b3c68c814f1a4204ac6848373001e44c486d839b08fe07ec10d8d1306de3e2c1b08d11061a447c12982d688ff0834687812b1a120dcc01785cd212634440e483231f123e2c686911b04a60d8c8468d12873716749b4430f873611fc692819f061d03866ab8d07041a343c1b980e105f60e6c23f8d25033e1b7a23fcd571a0e0dcc07086df08330b3c68c820d1a1e1674311814f1a4204ac684803100d201ac4f58d111a36112427484190c0e48e21cdc20d1a1e053c690812b1a120b3c68c8031017e0c3c034806b1a22346c15c84e908323494303859d247227aa187cd5708fe341a106c20d07360abc68980cf1aae341c15d8d17034a3c02143c12b1a120b3c68c84cd09d2210c68d4029804600a400780c301a203042218d1c829f053c687872d1a26033c6ab8d07034e00bc1088f012169053e6ab8d07029e0bec2ad8d16829f053c68982cf1a320c3c692859d0aaa355c68381a709620dcc07085a5050e43a22adcd0b029e344c1678d19025634246ab8d0706e6038468a836f1f16344403480cd034e12c48614555859e34646ab8d0701c20ab41588d111a2e0bec3cc885e86a31f0c68b430f829e344c6ab8d07034e0b3c68c84b106e6038415985c32186067e0958d09006200bc034806b1a22067c68d40138b3a086c009414f819e355c68381a7059e3464258812b1a120dcc018802f0436004c2ce8d25029e) (q (ReplayFast.packedGroup 6 0x4c68c8055029e379202ec009006e343c14d80cf0436355c1878d170026346402a800f085e10f421a8d1d1a4a346c15f90c6802716ec014800f025a017468e8009006e343c14d821b019e341c02f85910026349410685c50872025e04b8d208027002401b8d0f1a0e017468e829b0436033c757843b00260f642588d1f10b6348202fc009006e343c14d821b019e017c692859d087627ac073c62f2125017e02e8d1d001200dc687829b0436033c106859907be212c68d8d911a22426c868405d875e002401b8d0f0536086c067800f1dc209541ee842d1a4a01746888071057203040288d0700be213c845405f834a039c68b405d806e343c0048ee11a4a0ebc12a805d1a2e0afc02f80e71a0e1d8c0378d0903464dba073c1a726dd02c6270816080bf00dc6878069085a0f74004829b0436033c845405d806e343c034842d07ba002414d821b019e276c84540378012033c02f8297057a0ad46928d11033e347421880371a320f7402e8d0d192e02c42c8862c81630024067805f056a34440cf8d1d006e34641ee805d1bae343201bc05f017e228c01b8009033e3474691822507c22a6201bc05f057a3494004819f1a3a0ad468880690576345c14b80b100a6033c1ec805d1a1a07540e480e71a320fa469181c7005206a409380370b49039e07385911bad039e1ed8d2301ce05020e4c009013f089404f8d22838f0dcc690419f80be00240cf81c7044a0c1c69141c7852e0af469282b51a2207241ec80cf038e1b5c3de862a838f0af4692843b07ca346202ec03d043e017437b87750b71067e02f82b51a220af46928009019e067c6918225038e343486781c98bd217b44f78d1a838f067c69180530052075447981d50012089402f82b51a220af469280b100a600a468d85ed009e00d41c883971a3218441ef8a96833f017c15a82bd033e346c42689ee833f017c15a8d11057a34942f682bb1a2e002406782c1013e162c38983651a15027e10f81e080bf014c004800f00be34748638d1b033e34640e4809e833f017c68e8053001e1104060802d0042348c2da83ed04d5027e02f8d1d00a60024007809f1a42110c44480c11a2200841068d250bda067c1ec82871a1a457443888c4833f110c23a932b1155027e02f8d1d0012027c1ef820d1a4a350c14f8387086601ac0678029001e1ec486a819f26ce0f220cfc29f019e369437785912139027e219806b00be34740298009019e027c1068d25053e067c36d87090b2200f48ae8d0c833f06a468b819f0dad027e004800f004203042228d250b2a0a7c6a1884a80bf014c00482c1001e017c6918021044a030404f81c71a320f6c110820e813f348c1f08009044a027c68c83cb1531027e2c883e10012033c1ed8d250896346c8af87b70df23ab202fc00900be346404f85910b5e349407381410393087c8b44141869e04aa073c42d07ba033c37786f90f5a1f4c212409f80be346400482c1001e4574686803d043e04ac37b877522a2083c1108dae80bf16d40a040099a26017c6918009013e343c2da8de0813f039c68e8d130012015400781cf013e10c42158d251a360acc03980c0813f073c68a8d1300120154007809f1a4a0acc8c380c111620dbc98a409f9a26027c0e48d110542039c68e80d103f601a43d890f11b1a073c00480550052003c1048d1b00e6030415882831a2d0826689809f0392344415080e71a3a03440fd80690e1e1e743ae41fb9a2a344c7588cda839f072468881cf0542039c68e80d11a26002405f8429089a111c2278d211a3634946a18069220244ec23f41c9839208642ad41c981ce34740688d130012015404f800f041245dc0fd8429089a111c2278d0d1a42346c69281c900d6475c154909504ee424a104c0e71a3a0344689800900aa027c02f8d23001e344403482a121a243c484a823104120304214844d2202348413bcd491dca341a104cd1100e6230c1048d1a8463344403480d105660ac46928d1719b63f0a104c5a70b5a184469285ed118907ee2aa8d1281cf344c02f8d231f6a002602f8d2301ce07ec0738d19013e003c68e80091a3608c4688807122ee45c4687820900a2341c87386e5054e0f1a118cd19013e34740048d1b04620a8c68782a104ee1c1437242a381ce003c02982af112108c60048d1b1a323474118910f1a1d08c604f915f0f5e436c0e782a10dca461c6928cdb04620ac489f40099a32347421680d101ce00a4007807322e2343c00482091a220b6c8c382b11a4a345c66d928721e23e84141c2fb23f9082600791ff22ed0026073800f00e645c46878d19085a034404f82091a4a0acc060802500a2341c13b8d110c0a09441ab80091a2d09de21680d11a2a0dbc68b8cdb05f64a1c8788d8c841310b41ee80d1013e0aa414182191a1a34541b78d0b1a2e066c2aa8d111aa64a1c86a83b481cf346405f80e705b645b4214809f00be08246878d0b019a0a8c68e839b1a4a114422582771a42346c86a806b22720f1e9518d1687370aa414182191a1a3454139836f1a22336c3d986e508310a8e68580cd085202fc05c80b30052003c1069189087e43ec6928d211a36067403587b121aa4d9c8a4428381a2372a13bc20d089616a468e4209a2da1aa4352897122060a4a073cd19017e039c16c8429017e00a4007825304121a9c16d82770506) (ReplayFast.packedGroup 6 0xf5a322c6d107c918be3688f688c5711ac3b446298af23ca2308c0c51979181e21f8f628bef05a443242cd8d920b322f6c50f1d79178e032898882cb06ac0b245db81b63612268c69509a117361ae933a8b93198c92845c78cc627920aac33302a9171633286448b87198471245c18cc649822dfc50923d116ee33b85e28b73006c63545b58a2a4c5a2d9c11925a516be1ac8b2e8b5314042fb45a7865e2bea0adc53702b516962889278838f13a40e34257818e4d420bfc2571ca502c60d780f102fe02c22d1c2b90c0a380a293c5270fe21cea15dc2bb042515ee2808e010cfd11fe2eb847e8adb19c477b455ba0ea373a2a8c67723d647b48c6920e8a5f19ac28093530d01121e8d183f888ff19cc1dd85a288a7144c25d8e8f19ea12aa133c2670cf910de25e82fe885713fc0a189f0885314542b144258206383220cc50723550fbe19f831502d23ad21f2c51326690f6e083935a82e7041c284817287af111423a43d18a6e0f4427884ed035a195436243cf879e0f4635286a107dd0f3e27884ed0eaa195432c92dd0d8a3e2c30843cd8a6a18d4923427180ee142c7fa8270879715e42bd82508793186490643c79b2e35e21dac24703cd0e6e33a868e86e7198c7654371a0e20c021a8c69505ca207a1a7c50325390c3e1fb846c860f16bc4af42cd8cf214c431c86bc856b03b481542af85763d62154c50920bd0a9e3688d76854719e43604287a3161b02141c18f008a063213bc04b008e0642135c331047e49b4749925a84ab03c40b04235808a1a1a118c0450111088696a8c38841b14bc4f642098412087c10c8e9a84133a4410d8e8c840b0c8c27342038d2a4a7a0fdc61f047e0cc414941e18cca40120e7c33903190726354837c838f06bc40b41a7a5ea182a0d2c6651c29067e19b832f02bd004e0298012829f037480741418a12041c8fa849c824f09a438382f08243370448e411fa03e4af2073c2471285028e30f823f0c1d028606d8086813f0ccc1b840978d26198c8ce405f81a6154202ec33706fd00de3508d6c801f035439040098092359a002c0d904ea449a001c00f1a1e355c6838003001200148818d0d26d64db2002c00f1a1e000c0048d1301be0a7c14c80051a4a344468c820d042a4b9c2e885bf1a36479c4f7400f9a2a355c00182a71a2e0a6c689836f001e00a618586890271003e685800900060a6c68982a71a2e0dbc00782a91a4a029c87d8d1d1a460f8435d86b10616348435b92df11d214fc54a400f8006003c687829b054e0a8410c8d131a2e34446868d1506de4d72007c0030142003c68b829d00be344a007c0030142003a002c0030532344414f8d2505363fac6874003800600dc00480df000a346c01485c71a3100166ab8d07086e10d400240378006002406e8d1d0052346421781c68053355c683842d087610e468e8005812e3492001c0370006343c002800f9aae341c00480c3015642d410990891a1a087c1118d131a4603742da8d1d1a1634640908830800b355c68390e7006e000c68780050012030c02e90b8800b0024014800f00d201ac0338d111a3634240ee832322523e243c484e3195d000e00180090186027c68980a306c6001476386f6800b000c00480c300b216ec0008004814700dc6ab8d0701ce439c002c09f1a26000c6ab8d070012030c05687fd0f6242e491986ef21e20014030820507b20eec2c883d51a31027e00180371a2a0dbc0738d571a0e0024685819901ba347406180ad0ffa1bbc04f8060800700dc6ab8d070012030c056821b043a344c6918d1501ba0dbc68e8d0b0332039c3fe87b10dde4354051800700061b7c0ff8827023e3462073c06900ce43f2051c009018602b402d809f87ba347c6c48d18806f355c68380090186345c0d280371a1e0bec7e7821d090e08d201bcd571a0e00dc6898d0b1a2e440c686937b00bf440c686803d001237846ab8d0701ba34740d280c30446412c4b88d2303be34442d9928721da3f2a01bc09f0012030c6ab8d071a2e069401b8fcf1a1d00de01b805d807a34340ea8009015642d201bcd571a0e345c0d28009018642e468b8d571a0e002405580690002002c68880371a1a075c02f805d0dde42bc05190871a1d028e17d820280bf0024055821b216a343a02ec0090186016201bcd571a0e345c10f93791a1e0bec452401383aa3eca004c0131a320174004844d1a863482004c0131a32002401b8d0f043601746ab8d07034a345c0078055202e344414d80cf00be1bbc37b90af0eea434416683cf0b22094c68690832359017e0098d19001200dc687821b019e01841ec91b280bb049c688807100ba004c68c8055001200dc687829b0436033c007839100be1ec40358d1b088e030415c8d2501ce164405183d90e99039e0098d1900d6346c22380371a1e33644f585971a45017e0098d1901ce40ac07380131a32111c68d806b07a6164402f412780ba004c68c8009006e343c14d821b019e01a42e691610f6216443f9839101ce3d248d78d1b213e3492073c009006e343c1ec835080bf017400480371a1e0a6c10d80cf01cd017602e805f1a39017602e8d21001200dc687829b019e086c6ab830f1a2e004c68c8055086210ac6928d1b00e6379202fc0131a32017c69284370e35017e02e8d21001200dc687829b019e086c6ab830f1a2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbb4340865f105a159405b86930e320b8c26840b7926226ac4df895908f60d42029c9d71a0e021c49f8519016e027435486a10d4a02e405a8053004e008c01286930a72124c49586c125ba1a0419e836f05da20b467e8f270cbe1e3409a856510be215438c82e306264d5444c4719929e24644aa847b127102de043893f13c202dc68380b500a236d409b92f7097e040c69143f788f60dd6083927a816f342425f8d0712561a0441687d700a2348409b92f70a22040c4c888ff1a6e253a053c9a5120a49c44414087874e24fc38c89e107b2341c05a80a700a6008c00b8d251a2204d404e86cb13ea0fdc05b8335033e0dd404389c904123b543fc8d0c816f341c36589f5016e029c02988d91a663b5246cc93f13c21c646928d11026a341c04e86cb13ea0fdc1ec8d0d0a0a23644e789a524e2241246cc8d9137a251448b810722b52366341882d0ef21ba449288ff257a485446c4d0d9a0e0d8c44f887d110619ac341847b1a1a20b441587d70fc23df425b803b1c0d0fde68386cb07b20d8c05a80530046146c96e86c102be0dbc4e4820910f600ec29f819d07ee4d8c90881690432395a699d21505b1349638c8d2180a2008c00b921e9a231c640288023002e34423fcc16f02d23b4c10d8d328e33341c36589f50e320cdc3fc8135242a341c19b885503251fe6683833702ce0f6405b80a71a421aac19e87f906fd27d600b802513ea07da690cd0706c6014c0288d211dbe3884752803d1c0d348610c821b1e0a0dbc77947199a0e24fc365833713c2014445692f7026e0cf40818d230d56341c19b83830c2648c430f82850e32063c09f8d211d8a2492691c917137a273c24289669a433f9c416878d1d8a23fc25c894e8787187c30541fd85ca07f41a3830087130f0c1c484989393014c4e48219043e370a4facd07133f0cd490a493f933e24fa4e4c0531b72086c6dd49b78a261c924cfc3a7133e20b47f389f4933f13143eb8dff020626dc4cf85071eda272268fc47b0b8d34762708e38932347644c843c3885a0f0a68dc62123512efe19f8bbf1fc534660c68f57031127a66e081e905e21e0441b87b313d1341e68381da9a1f1a4c9a34d079a0e17946874d079a0e3b6c6874d17867218849244d079a0e13241854d158c2a221a689c4c9139d2afe3648abe9a23047409c46e98dd214248214d0f8616341e6838d0f1a2226946e7882d0ef2014409b810311fe22f44924d1183b6014425f813a9a0f482468389171a2227840ed84c51a1134466888d071209344623d85011b9e20b43eb8dd30935341e0288d07020604da687d20913e9343649592969a1706740e04d07a412076c6838d0980a204ea683cd07244e140426289e09a0f273c26289e11efa1f7c3c088bd1289135e26b8e30932326fc4c885071ed933f60298f9499eb18c491c4ced8cba1244670c2470659336e30f823f1e060cac32d86ab0d6238d25a9c65f064a38ba495c66b0cda24aa436c5350c99172e32d86570cba172c5a9886c99b3182430782b91c5d32ee77586891de532663188af0992f43641824c6b8aee07542c74c4f867e3bdc8de87b2965f2cbc0b6816b1b6d2cbe00181691a9d2bee0c480e90f11254e923836084670f6c0838706801b254c006823295b701940358d3a952f197c316c4e508924c42218c431053e18b254ac331064d29f61638afc948301a4032806b1ac927964f28538946303548064a238d924d124f7c65f092312444f749fd8a2a073a4f7c48f0069279e5d28bfb067e2f424f2c6c90d7d172651f8a4b1482290c2e449db94d2185452444a3894640524c4c6c90ab925f6051844b1c6925ae28189fc923b02a4055852d06c21b0a475cbd5147606ec60c48c58bee4ca402c48c38c3e15fc11e860a91570cc411f91248e4f1c9c5248505188108062258200820305742488100903b01c440e48a5835a0c8444e48a38afa15fc08948999b5a19f2448c35711130cbc19348718a16141c5184865822206222fec6590bfa13ca425c84b0311217e0c481930a224c6a02cc03b019a0162427c2d71ee9212e8ee8164909301a414c87b088eb037423a48478d4a1a7c2b148438d960d5c02e459ba086166c1f14841867229aa41cc23d03cd0dc61b883689063472c8ec451f867e147c6d148238e46392c6d14807835e058a3c5c33f0f161c8a3f9cd511fd11fc68d290fe80fb0a7403e90cb21ad1f0e3308df68f7f146c99847b78c6233523d9c6690baa19f23d7c5e1241d1e76630861518591e6e19c8a3a8f33159c627479780da0a2a2acc6a90d4611042ac476f8c2a2cb23b1c031003e04720b9c143020e05ca3aed32112851d5e0a18e3721fd0c5647583148ea72bfc509810716b11d3e820898e8e97031453e472fa3ea4762396c69503411c9e281850b14c11c8e19f831482e7414c0b947218e422eda38dc71b16a11c86511810716291c6e510810717691c4e85f87348e1f323c7fe8a6a8e1b0a646ec47099c8a13b2383d1cb05e91c1607c9372816710045d64055897e40ac22692c70cae1b1425f902b089a4b1c32b8055248e0eac05e80bf016614a41b041138226046c01a4257832e095a380c19711311be61988e488dcb13f478c46df80d2426236dc0cf1d5916e601785b88b5f02ec2d746d78a123a5236ac5051bb91a1e10d913c880b10cc20243d781ba) (ReplayFast.packedGroup 6 0x250a3b0c76106f928ce06f893e93eb4d5c49f49ef8a6618f436149e9a6361e242998d7c93c31e2472144cf899e030483c898a93bb19947ff49d78232145c36484bd03264be42b1486d8a2e0564608886d063a3afa4e7c5290cbd272627c9024937f18c47fd49bd847a183a4dad19105190ad696782b49367271406080db19a516d628b85b5086e046425e85630aba01242738d1893570d5c36592dd166e1afa4d2c657112126463ad816105d64b8212dc52d04b5262e28a88fe811b03640464017802e33b240ec0171039259e00b89ee8923005c2484113802e044a3aec0170eb9039e00b80e68013005c00448f3802e23ca070c01701c115d600b857492b3005c6cd4955802e40a24a7c0171365251600b8b8a9287005c9a4493f802e4cda0aac01702a9045600b811486ab005c1aa4931802e4bba294c0170a5124ae00b8d28924b005c4a14919802e405a48bc0171bc9030600b80c0921b005c7f64035802e00d2245c0170915241622b8e348ab714742ad48ff8d92158a475c52d12c6490c27848d9820e1212463c6151251228e3a685ce913f186499248838a12141c517487d8eaa13c2404cbdd138902e628680b88fc346ac321929e8e33005c33c82cd1b351b4e263897a8b8709446d582b70d7d151e03a81888a7b1954988862d1c3912de19a838286a3036c238431d8662336a189c65b0d76182a117c23f2532028a05ac01706660564608840f0a79010698e912e801b12dc02086c7001a0c4c11780b5063a146c296861d0b4a2c8c5ea8c09183228ec34c8647020e1c6218ec00d1812010405a83130d8e17fc34c86490c8e28ec5918107239d010625b80410cf218c4776884d05f71d348c240418fc20c4c05a82fb0a8e0c7435780410d52179c1a8431d8ae61874006879f1dd9010617d88090fc2187405a86af1d761aac00b83130a6a14dc8d086370182030c05a83330a8e33c4006846d19fe41044c78e11121632a4653831d09d236444798cb519ae33140b68040863b02d4199817119f20c7420e8cb502da28ba2a3c61d0d661aec776884d09be1b4a17dc7e1001a0c4c05a85c310fa1a8435486c10d8638e410a854719863e3c17d487d862602d493391a10ae618740068e110c7e013c2f3858e90131f8400684ca8fc315cc30e800d062614b4364850d023a170c6be865509da1e7e2f3899c8c7f005c248890d006917fe75585a50bfe3a5a080c4570cbd00363cf831309124ce478684c1001a040460d8fe716d50406006863f0d02005c05a822f062647543cf8f0d098221f41d28489075615cc294865f061612d45eb8a3d037632da006cc0d002e20ac3f0831323aa143c3cf83ab016a0e94294887d0c8e18fc0068247006a499c080851b22e5003600b80b5045e0c4c8ea879f1e1a130443e83a509120eac2b985290cbe0c2c30e860b001a1ad42a38f8f101232aa43ec79f0626122499c8f0d098208bc05a86990d222f4c6108c0b182e373c41a87fb10fa12d46018a39037631242a4487d816a005c244850f23aa0e941d592d90a5200d432f815d07411e7e18980b50f3e12dc00b86750912046c8ea88a30cbe0e9429448558a1e12ec05c4457802e115a3fcc50f0a5a1b2499a479f845e0c2c2538ce68b8708bc185800d8f3e02d41af833d06261a6431f869719ce308c2e186810f4e1e04416836706d21f5c3fc885519d20034265850d2666499c0968cab10fa12c466f874d1966123c276487d96d22c845198851180d0036674819d01a602d41af8313045e143c933864d0bda04b47c5874d1956334466f8809053210e400648558f3e0cf434c86970b861e9c1b48313045e14b4475480999d217b4258874d19bd1fe605a86990c92191c7e9810305e6126c08c8b1e8f3f08bc5ea438b8c620e2a3afc52d1f551c6624d906b26611b4e18d86aa89a30d7431b86be845f1a4c60980b525ee0c246118017045e14dc29a80b506ae4c5419786cb0d321a5c2e1878106fe4d245b68b2310122a6225bc691183d0fde18492f686a302d430e8dc10d56411c027851109be132c37c846d12160eb467c8cff194e1d8c20e8ca9163a2ff40838a2e845f02d4189825b016a0d5c36592550d860a8c66192651f1e0cbc71c8215045e0bee2658d0319e2333c6798cad09620bec5b443138d26304a12dd2dd0caa14343af422fa06e17b20edc5e7023b18c46b040b98a5a262205bc61f0d5502d634a8ba6814f1e7c2a4409d802e3a5c777823b0921021e2bc86310c161a7c6b040798d264002029c32302c50106020825b039601e4889822e802f341c905801680a318fc32391b0804f11ec1b9402583d2487200bc017118d008e36883370705005e0ed808700a2008c00b80250a1e144408e8139127e021c012850f09ee1444013892b0d0220b43eb80a7013a494c1fa91ef208623fc492898b10fa0b8496189e91369009e4a28917137a227c1fb89ce804b24fc04389e1004e009448b88ff0a5e2412013c4bf095237fa012c025137a2774013877f0fba1c72013cd07004a24fc04e80b9016a014c87f802712cd014e0128d07128a26f442880530fee1f8c4ee847d127e27841ec836300a2040c08481391a2619cc28e89491c0e12da029c02513ba1b4c4de4025927e021c3509253004a014a013c53925b9009604e8d07004e008c012851b0d824b74249892b067a)) (q (ReplayFast.packedGroup 6 0x353e19b84c50a2a34d60c68c919f1e04e24e6cb5116962cf44e68b2c92532d4459e876f12522cb22eacab90baa3242612cd19102103be09d80ef26e52a063368a80804f06941d3802714163092692c4c51a49009e0d283a7004e33fc66a8b7f020e37aa013cb49004d349636885629a471b2c1ab82a2984b2d443b78b090cda49ac59a4175827e05d23d7d04314b1009e0d286611c26009c90e868103d220b43d78613171a2042013cb85143a2de45d18b8f020e185434880268b93290c2e4850b141b13fc6124a0b9a4628342838a0a9a4714242858b24949b29345288507148d2936284850b1855172634c8a43149a172266fd34306fd335650085d514cd2dfe5bf8a82944749cc5c2471988d211ac49f87190a66288c4864cb5888611144a94c77a1e633525c6c6911746318469a8b5096ff17545cf4b759862185463b40ef827a03bc09d4b6f85c22d8a5a4cd23185a142c52941b1836606c43604b338d2a1a445444b298cd22e3254fcb4916522cca50dca1b16ea141c5bf4a1b8a0614045b749fb943614142858b7492d725ac54f850513f5286e50a8503143530f69428a5e942f30f45b7850b142d30f6284850714292e36335866d171906960d285d2981f0ce49824b8b801a4aea119c50d0465220e65a828c908f142408392828e13159c60f42338ca61c220d2c1a5187a17442b890b103d2211c3b641a5971606941198882971730f444185d1034a008466f8b8b09120eac1d285b9006a19e48408cf097174b045c58c0e910735440d28c3d0ae2337c4418679059a349266fcc3d19be19b46a74d5199be19b461e8a371a9f34cc006929e99bf2db461ecc3d0bb217442b890b1150600943b64c3d987a069466f82338ae200842e884bd046610dc1d2920f0756195449881d5259135266a48a4909fa29726a4c50b09fe30e2692c5131a49337e2ec92b91506337c5508a010a16442a6a1cb790a162872119c4bd023208ca692c52d11d630444528d7c9a430cbc368867906ae169c12d92dd0d7e26460d78990987b17645418ab919be30f4550876d0cda229c9544b7396f24c945c7487187c20f7c7cf48098a1613fc5b941a58ae206942e8876d101215c485881e9108f48745b648098ba242c40f485d90fc3487454141a5834a30240d285d91555125e4f481530a5a0a1a119c6a7108e4be466941a58eda06941198d330fc22db456c849703de48723f0c871101108ce0d285d104661db42ec84978ba21f8427b85071c261a0441688370f1a1f5c3d38a83243a4a840f48103092e483c353818d19aa2f8c56f8159177e2ec24d9c0e919162fd45cd8af51a262f223f0d22702061f846318fd31a311f864d9866d17462b3430b87e09a331a543488bcc93671a0441687d70ef24a7c309920f03d236f2119cd19046607a490786131a46242c3a78d351a49202600687e0834b1db4690880903d248745d186910349202669083370d9619e401085d1241e184c9458d43059a384c4e18681105a1f5c628850716f230e4950852d020620244d94c5198a21f826a1c5d1241e1a9419b867901d225fc1d6933d182d34862e88d209a7725fc1d64d25959a28746928b789a43348468ccb511612284456186911a31348611981e9241e184c6904233a43a08cc69bc691174534866918d35174628743488d209a6b19b495d92a10d22041c5344d33983e185c56c41a5866e48745d18acd034a34a62838b78834b185c9458b970a223cec0818fd3031a2d8c09f81a4846708cc90e864f17462b3450e861706e714241b94233a43a08cc50e4d2580ee041c0014d238a12141c5244b7d96fa13f45b74d21a3563cec23d81071605346630b85092215344e11689949a2304d41be4d0d874a24c265bc585196d342634a8691159d1c2632c852d0e121d7a4b2c33924291eae4b287ab0d79341e06c82309a0721340b88635082133fe55585d518bd33f64a1833506fd33e63b78b5099e7011c025819299e315c48f68391259133b667485d5116d33a664886151889337e348932f001930f661e8c1899b71454368904c959718844ef49819596260462d4acb8a022b2a66bc48b1851335638e849919a3141c61c4ccf8a1a485262cc031154d174e2e98a990baa30722e9c5d90ba62ada60dcc1b155530f62ec8ab49853044c99c41a7842a069a553c02112492a6e5538c290a02140c2ea8a9a954f2a9c60d85070baa30f24ccc20f25ea2662553cc590baa2a9a662c1bb25e532de24f865e996b49bc1484cb38cb607642c749298d2224a2614c5010a0630a21b9c10706e532b6281929e995714343554ca98036022a653c33725a13086141808b1c8507960f2860c983714042838a9e949b13f45264c178092064a608c4890cbd302e1c892c6980f4b0c6878a4c8ab713e42ad4bfd89021d5a138c61904e11d5e27f8756963f13143648b6b121a158a204c52b09da4d34204840d24c528d631d863901811c1e23d81070e0e126a517c331269d220e58f8a2f146921c6441887117f9300e207860898031b4402e4bff820e4912319c6332192111c66a48a3914633525ebc53724aa06b43264b8b89fa30025b5c5330ab9275e19989d6924311e44904b699b3a137259bcdb30d7d2c8624584aa963f13fc2858bfe945f13f45174a37946e142c2828c00946f28dc2818a2e963b012416e4a3d82a2) (q (ReplayFast.packedGroup 6 0xeac5348027240e07a4336867d105a1de445e82e110561e0c3c689f303f20fbc5e6492b804e035c5a8866d0cfa20b43bc892b12722654428879c932b24ac06b81490cda009c33e882d12721a6c3eb8a512086295a49cc71701ae05241d38c4714d2322c33680270cfa20d43fd81bb25e6307a495c14901ae009c4958a4d171a260a495c0d7188e1c5c01380d70cda19f41d38149106a1fec41987bb105e198468788970a16260c645892983764bcc0064897804e225c52b8a5f187a296c790850f09121a541d283a7075628846b88529147205744958fdf14c905265ef814890db19b4013867d105a1e3409f872301ae1f5c41786611a1e363c5da815918a5052606b871710da24a461f8501029124a6436871701ae141c0a4c6210cda009c33e882d0ef22c3441b87a70fae1e3419c8b51240e07a48ed814920862eec7e98c6690db1c5c06b8c610c4219b4013867d106e1e9c41687c50f1a20bc19c8119074e2d4490381e923b6311c013886d16ea322c5e68c491fa62724641486d8672145c3308d0f10da140c494486d978e21b463d492998923bd42134921905a1f5c99f471781ae2fe22e4c07100da0a4a24bc615180d0d0e1708bfe83971a6c2e441a58d92125a0bac1e923b5035e06b80270d2205d40d28a0b0ede260a0d2c17501ae19b45a481ca82eb035c494817501ae19b40d280270cfa20b43bc8691117a040c1a192b924be1c5c2838cd115be3f4c6898bb08e2f30b462c84fd1fa631521a1c67b0cda19f44168779117a040c4fe417581ae19b40ba8a4f139a072e348925f0c2a1e744ae8a4882eb035c33680270d2205d495c89810cfd05d606b866d034a009c3488175153e1dbc33f41758672188433680270cfa20dc3d3882d0f1a481c0f491db130224e206bc02701ae05d469a866d0cfa20b43308a1125862cb20bac9cd01af19b4013867d105a1de4348867b117a040c06b84bd1a6a24f449083a5082e05d46a4925e82eb17ac1858fa881af06940e58727004e481c336867d105a1de445e804310561e0c17088370f4e20d43fd87330d22497c30b861516ea292462081232662443483481bb0a36148c28e83430a9230e406b864d204605d2356c4811a9d072e33681a5004e19f490381e905c21254415878302ce0e940e58939132a1c5c07483330c4246a449a83ab0d5926560d28027092a059c0e589390d361a444ca80e917624c944d949958cda009c33e920703d212540b381cb12720e94170882b0f06188419c8935075626545d5809f0d5b07e408a92d904761ab482e49958d36145c1d28d7102b22ec43489325179124e633680270cfa20b43bc88bd02061fa4348925f0c2a2dd46208bb11fa630e42408fe10bd624e238bcba90a062ee20e5d2070cda19f44168779117a010c170882b0f061e34689833f0e462654373830301d6072c0f88717021927f64fe8a099f1e49621a2ca1109fe2d12091c34502460c0a490c8bd124224e20d2c1a5004e2a2451481a5004e19b433e882f105a19846ce8a8f1412122451292c309fe2f6a512ca251a1e289a547cd9d159d28263bc9339151e040c96188bd14112a3e99c8103117a2c5a544cb1b0cda19f44168779145a21445f44a29834a009c33686911452367433f41a59b6e34d40138a8f0cda19f44168ad317be367c5ec8fd315122fb428a866d0cc2069458c4bd98d222f6494f4bdf867218849464b198fae1a4423d881f0ace4cfc5ef4ad38cda19f4081882d0ef222f458d4a8f9a6a2c646dc8ad3151e487269acd350d460ccc2da4db9867234d45f44a8f83de2a3a69ac515023212f469a4db797ea36743368691253e140c5f14d7189124c243264b0da52a2d42567c66d0d2219fa0fcc48b0cba35c411d81f924962a52544c2e1161929c6939802714e21b9c95e8ace94e329c45df8a88993f140c5cd46e78cda49cc3738217193d36d61638ae89b5f4af45724dad8526493c14a4dab8a0a06826d2caf325e62b726cfc61715ad367630a8be2961b0b945864d9b8c32363e2838c50985730ac6878c529b1b18545bc4d7b810603026b8c48b047647824e6c76f13992dae33292c293eb1b245b5488186ae27d204ec8810139313e3348c4e82ff03140bf4d638892358a214c6d1085135b6368899a80a706b402946d38a2a1b4a117c331045d128e1ca84a28bfb1a942fe4adb80ce2b6a215c695085535a63488e7e9acf140433f48e98d9a23a22e6c0bb0b9915462ef855081cf01c407340d381a64c1a007c19d001d358e1cf91b497874c8c5e14d578c3e48ba6a7c66524f9239634a88e49a33187497d494584da2512567c33f159d33b668281a098b32fa45c28c6115ca344c5db4b6196c2296c27e8a4696c313fc2858c3695374a1461e850b187d231e3658357166d175628a932701e2390a2dcc6950d222d820d2c6c9059a19e4296926911d6054c1434027918e17540d280271a9e00842e88a9b18c6346407493210eba31642dc45d58baa1744309920f03d2487467c4a9b9a9e06941d38981221517560d283a71a9e1754348866d19da2a6c94f4d4f9a9e231e5d181a5171e0e9c5c28691118e2de26a9c69f0d460a32668c4fb19a1354608c8a9c9a9f06941d3867b1a9e0694262830b125204f40818dea9a9f009c0d284c500421b442148d4f02061c646a8492992522cd26a8cdeb0dd5) (ReplayFast.packedGroup 6 0x2bb633d8aed01ad2fae06b8dc10cf60fd42f342e59c0a0c5c1728b08907327fc41c45ad8b5a402c7764be7847628e2118ca39046202ac12843b59b8227fc1da4be18da232aa5edc5d11b82009a5d5c2d723e52b465d58ad0948b06340c98047148929f653e8aba84cf19ac13348a18ee635544504bd397a6197a5eccbbb051a036414946c58d8a093a5e9c1e709152f3e318884c979b46845dd4bc79b2a158a221c44508861b0a53ac1c7206d280e5018aa300ee29d2451c579114529f653e8bfa8b6315e431886290b6248e2103c5730c3a19e431882071145152e2a581389103144430f888123ed2eee31b86350181220631f86af08ad13561168da109aa35a238cc3ff0d964d3438c846b08d228344408c010d8618dc16c4bb9a572009c3a48c270cfd2ebe616861915c92eae30c8bb08b9f19e431880870f6e402c2e74ba9a2f2170a5d0c6cb06b24d12043c63112e244140434b93862e37245c8c229171b0fec0b84b83959a18645bc4ad58cf2187c31887b715aa40ba5bec631139a27fc9204a818cd62a025bacd8923d9081e4268eed0bc225c41034b738bc227325b0c1bb0f152c660dd83708cdf2c645c8866f17412c66338867318e92c5e30e821113fe31aa586ca730c322a82579c77312e23552576c5e71b812b9e3c1856c95c704b409c4add8286208a56ac4df248d28ce3658a3306fd27be36580bb017a0d6c4f74a7194e22bf255fc5af2221295e0c98a5703192a6e3648631220a047455f823915352a5e33c861f0af2047454b87b6865b08fc1964ad3a03618f2558c60f0c1218dc8884aa99a060e4c0b846e7841e4c343734a9b8a660d82548c6950d222f3a4f2cffb21221afa488c9110d791b161248ff9017602fc31b89e50d892a3e305860d0afa1042544c163035a06bc3604a718c32312a4f6c53713d9102e20583d18c6a18221e7c3d1079d293638e8c2c892f2934521882d105e125a095c03d0255299635a89110c1128ae2088e0f1455115e4ca807108ae300c01a4a5f82861372043c5790c6219e476180870c160abc9714a578092291200bc4b502b2005c32f432d865a295c12a4a5b9e8a05c2106c20d0181295e19381ad0659291e7a48cc30c1115662ac83d4948b064c04580a90f1128fe0ac8511091e103c2794a39a4360a32515c6350d8528a6224924688eb45bc23a4a2780ee4bb2512d0eb1ab5288655a845b1541286601b885f06fd28562279246941b24fc66f4a058e9a330c77649ff92e20c1c42649fd93fa165c2cc8fa493fb3cb42ca8f3885970b2c7aa49f39e5a0f7479849cd8e9a16b477649b3857209224cac60b0c1a01cc22b4939a09642dc1bf47738ee6086410d8ef28ee73c9410f8ede818f031c85242cb84363e5a067c0cf05360b2c3b990ed21e23332495c2731705000e01d80390005071606681c49253110c2ae471181ba1c42438c8711f5e0f747d1492184ca330c93a48eb8a1a23aa46ec5df11b9225e22d8c4a90db0acc31e48098a22485224bc497141a28fa399c03102bd1b562448d71072613ca23bc4ff09fa2912131d2f308ee3fa206bc0d71746098c06b8d2901ae2e1406b86d51a6a350c13147179012285427e8a188e1b428c5be46e7857a1afa36ac0d704c62e6c34d869116e5098e01380d70d2236340d041f9a5d22e4a0a4c0270341035e06b8b5105c2009c0a4866d248a040c33e882f04c6198436a81f90dce293449e8b608dcf34d43738fd3175e141c5da46e78d3641b461546d597c213f4285850717de28ac9858be68293052495c80d716a2009c90386e703de19b417092450daa260c38689ff020e2aa2386c0d716a20b84013866d248a040c131893d18c51b9e06b8b5105c2009c3368149248a040c36a8263140a041c571893d15ce2bb495c92b48dab035c0a48b510cda009c36a867d105a20ac41b87790f1a1e0c3d38a7104c6035c5a882e1004e19b40a486d5248a040c69a851506663f4c0c692b913061a4c4368c368dab098c06b866d004e2f845f58d3517ce248433e426384c6035c0a48b510cda009c33e882d0ef220dc3d3882b0f061e3453886d483f319b433e882d0ef249cc41b87a70f1a2efc0fc46d595aa4af4548426381ae05240748a9b01ae05245a8866d004e19f441687c50ef249cc07486e7106a1fec36a870d0c32098c0138e09221a291a386caf3140a25740dd8ae3074e369469946d581ae05245a8866d004e19f441687c50ef203a437388350ff6260c38692bd0daa1c5c06b814916a219b4013867d105a1de43e286e7130620d43fd870d257a27fa38bc85115511b5633680d7004e19f4416877916a2052441a87fb01d21f1437389830e1a4af43498ab101ae2d44013866d029219f4416877924e620d43fd80e90f8a1b9c4c1870d0d2620cc3dd87330a1e0e946b8813f0e2e322c88682610da91c5e44b8a468e1b2bcc502895d15c62b741d389288dcf2b545f98a2b12ba14145f38be11eb601dc1d3930317a50fbe038806d238507e6336867d106e1e9c4158783105a1e343bc920705c24914021833f1fc60d9c373870c829319b4013867d105a1de40a480d716a224ac0fc8a4d07de21443ce866d004e19f4416877916a2214445e8661121e260c38d8cef06621b2466743ef81ae052453441f9925619b438b80270cfa20b43bc80d716a222f408181492672)))) (q (q (ReplayFast.packedGroup 6 0x19f441687d704062a7c33d8dc113fe015c24c84790c8e0a544e68e930bce410470882ed0b610a561018a9f17b602340d042038cf6015c30e928f061637044ff8baa8317015c30e818b166a076e365935e8317015c24a861d19b62a7c3368bdb0cfa20b43eb90431679023656186191659021e08389d51fe219f202bc05717b62d240438b85161228740838e130cfa20b43bc87d717e5021e02b8b49010e2f6c0468c610f3a2b3a046c66d010e2f6c046867d105a1de44ed885119f102363368bdb011a2cb433e882d0fae4cfc59e408d80ae021c5a4808d17b6062a046c08d14d1062e336834282832bac33f408d97b62b3a043c08717b6015c50b8b09170a37040ed85e1173e19a450e8107011a300c5768b82811b1f0c2e092aa810f19b46e081db07d20fd42f083f307520f644ff861d00ae021c5ed867d105a20ac3bc878d0fae1e0c0468a4f04060b840a092cd03160cd45768a3918061c841148e05052a21443d742958cda317c5298c5b03fe05a41828c4d1e8212c492b4203949e2d3c5a58a7f14222cb459a81ff0dd23b7c7a68f4108ba3a8c8c18388811b2f6c336867d105a1e343bc8dc103b60fcc1d4861d2342015c043808d05c20504966818b066a2bb44ef8a39180608a43908ca10ed20cf42988533128647120edc1db00ae080c50e895d1709080e0ed8b0883fb0b3431886790f6e1d7c7b241db8cf637042f380570c3a021c0ed81fd15aa146481741fd80ae076c5278bdb0cda19f441687d70ef20f240a083db18a236ba0edc67b1b82179c02b90411c22021c36881db15da0bb454b41db811a2f6c336867d105a1de402b8141257a062e5728851140d0506555885114010236336861d010e023419a8be115da015c5058bdb0cda19f441687d702822cd2046c05717b619f441687d7165a2b0c6cd8b3480af0e9c02b8b7900ae2f6c341882d011a18840438335075628e44b88af303b6080c0c581fd0cc21c9c95d890f0d222ec45768c4683fb30145248bdb0d0620b43bc9273117a1a6c336882b0f0620d43fd878d0c420cd433d83ab147211b414a845908be0ec416881fd0bd201c431083ab074a40bc25284a11e26179c2c08679139e0e3a0fec9a10452094c623861b047e2ec40fe8ca106921ff214ac54902de087c10c8d5f24263c8a0c5c05715e6310202bcbdb0d0620b43c6808d0c42021c19a83ab1472076c1018af306c60a544fd8b9b05f228dc34188350ff620b43e2825304c6116c1a78421084e146c0ce83fb00ae17b40c58b970d2636aa17cc2291b1a2e8c50e8b6d047e098c5b182e3062e1fca14acbdb011a076c101808704a62bcc1b182f9052a140c5c585030d0620d43fd882d0f8a098c22d834f084e067402b896b03150a5633d8af303b62f6c341882d14c22dac14a42f997b61a0c4168779011a188404383350cf60eac51c897115e611b40ed820304a60d8c30a88bd24e60a541f1921305f221a460f42f980861a0c41a87fb04c6116c1a7819d04320be46af43e392e20ec63b984a5205d0a564348c8a83b72c245088b2d0cf60234579846d07622f6c336867d10661eec507808707c628dc3108bdb0cfa20d43fd882d0f8a0cd422d834f052a146c33d866103424b0c6728d0116a20ddc0ed4295852a01d421343e38ede2d4459185731b8227fc22d85e707c60ebc67a43b195e62d2a101ca83011a29fc101862115e6021c45f82d3076125ae336867d106a1fec4168779117a28dc0b792f287632f6c336867d106a1fec4168779117a2a842368a0115322884979816f1b0a362c1d88d72917f2f6c336867d14fe2bcc04682030c42021c19a8295051a01d411488bf15422f6c336867d105a1f144b58a371442109a45fc82d0ef2229c45e88bf15410c5e0b48316917f20d43fd882d0f1a280454c8ab925e622fc0b482e51515080e5798ab4811b2df45668bdb15e62a0451b866d0cfa20b43bc8b7d0406309c603808d08da2ffc3938adf140e4aec45e845b04c605bc6524b7d97b6309c1018c2b15e62e0c5be4c2b8cda469495e4c2795e60f221d8c4a507612df6341907b16f9301e579846d04062f6c341882d0ef20f245408b7d17fe1c9c56c8adf0342116c66e821f0b892ffe5798af496fb07bc95e89fb0b892a0633d92b910d3370434bcb7d0bcd0f263308bdb0d0620b41e48a0f0f8a28dc5a58a1115862cb422d886887931a5c5a58a1115860f24596420397b62bcc586846d12d6021c33d8683150220d43fd8ab515322a841a78a210342080c28d8d011516348c2f34af3874e144c04386d1133e021c57987111ad92bce5ed8e13097a021c3688513178e2a740818c0717fe19f4579882d1bd22b32603ce13150648d453f4c03a48a48d41718b6297ff29fc5798ac297e722f417992251709072e33d81ca87b72ebc5f983da97f3081c2f342618a660302043c0d704c22bb433d89cd010d2bb66ab804903f527361298dc107b20fd41f9830b13fe2fe2043c0d71b8215cc57689cd010e33d25fcceff1e660a3c7d64a37801a28dc0d045cf8bce127630e85730b9d098606b82611b8227fc10343b585d20ed20a0c49d0e3a1c8452e814116892fce30c8a4912ba2cb21edcac307b6281a5f7c3f509952fae62f8c4d07763022130c0d71b8219ec4858beb15da0f641f9830b13fe0b5c7d68eff1aea3ccc7bb8261051d) (ReplayFast.packedGroup 6 0x10e479a468d8bbe1a32379c23b0de51dbe56992748e672cbc7288b2f1a7a369a396c3a50225122e1d5848a8c8f40743234727874a335a390cc6509ae29aa38cc61d19b51c1e27285388dd30af476741a783aa069a331c6630cca2cd236ac69f0d4e0e0a34cc51705051a5e64785031895028602380a083931a840e44669991e225c6114647a2f228e20a0c141162918fe038806d0521173e038879687c7144465883e2884314d431c8d6082ab108445541458b9e055205ac51702b20a0c05a4037828a00dc3c4461ba40625c431445d58452480a2e7c247128911de23b8c7d0a0a29722e0c481177916e601881608b630b8c5b743039f3a0c0a118c2311b5910361c58a9a82831a540a043cf8a6a10341e7457d8a1e1b52028c69900a1102e2be840a88ef13e423b45ad8cb2358a267c515099d15ee0528cfc8a9313fc5b444d78a121c1a189c31f06250f8e1f1863e893b1b2448e44978e66498a22fc63d1b66112c2288655258911760ff8c8888b30cdc2148d11264d10963e49246881308fc37c8e38841b0ffc28a84090419108611f822f230228bc2258a3c87d34b3c77143e380de01cc27843db866e47da1e4c33910110ed63ce81a087531de44e9438f94422a621bbc6c90d7a328c4e243498d92275c2da4317822e305a182c9290ac508c6022823085f31a543488bb485cb198433e84970cfd07e628b8ca6806f32a401b41458a2a0cdc6104057a5ca263a01bc5150baa278200bc03700ae005c06b8349028a00dc02b837717b60be407485b905ca07e40d042e5828a00dc02b82f901d2005c5ed830501d216e41bb85170d06068436a882d027e1e341728b570a062d7a172c2e50a062ddc9028ac485cb2e649028ac8806f015c00b8517028a2f6c30e83a705f20b9418b902f006e127434188330f762de45cd8b6d173e3f7c5c7431797062de45cd8b630a061cb2172d1a106660b941da430596022bfc55e8b0716061a5444f42f9860a005e0a28057002e035c19b82f914360c5c1bb86cb10124bac5ed81a086ef36345d1431785f2051450d8057002e2f6c95c80e90b72068217cc057002e035c28a8acb028a0be438680171a6e2f6c95c81a085f3015c00b80d700471b4419b88090045005e5ed8145002e2e1441d8b96855b0ea41d18154840715cc1bb40178cf60ab417c8057028a080c00b8bdb170a2e6c5b18b830d2a15ea156c31700ad005e288857323420ccc0ac8a3f050614a400b420397b6015c0a2861d0406187402b829586664a32101cb8516f2384c5b185070d2a19fc9478b82828b0514156829504060e3a1d8c517126200d42538c0e871f19b45ed8c630761080e1018057052a0e3c06b43b1840e22dc33f4295852a015c10183c9074e19ec7498dc107b6173a01bc489067218848d089ed006e2f6442640378c4246a48d0823d0762129c01b43db852a080c02b83498c42145c81742958cf6015c1018e9307920a541a48dc0852b015c10183c90ae6188494d814517b629fc74982948793080c1e4867b05f10f2602b8203071f144490b420380ae080c156814517b619b495c80e9166619fc103cab50a062a82101cdc10cf6080c5ed866d071e0ab433e882f1b82051433d866106162c344ff8c1b040e203c2f383f519cd0e3e0a2866d00ae2f6c19b861d0d9647dc3308b0d0cfa20bc1c743b58a2e0eac1d28931006a129c98243b1875634321c7cab30713343c55042ad80ae2f7c02b838901ae2f6c336867d105a1de40a28a7f15724a5419b878d0a2a063409f8a73240a0ab4545438980ae19ec30e8dc103fa179c28a83f307ea23fa172c5730769062e0468b451a1e2cb20a2c14500ae0b941c480d70a2e062c5ed92170cda19f44178c2b01d2342495c866115ea474c56f438980ae34d40a243778b5a33d2172c67b028a3704101c3a70d2d051602b82e501ae080c310814519b62f6c336867d105a1fa43eb837718ee318462d8c55080249321bbca4d18710b9633d8057040605147498dc105ca0d264e685ce85cb2f6c0a28057040618842b9929b1d26062c14ac66d0cfa20b43eb878d04520a541728ca1027e0cf43f886cb02060d0e19c818904ea0dfa14acbc50e3a2eda0a2c2030c42015c2888145205e035a01bc5110672073c01b8caf02ae054c0428bbb118622020a2c057040637044ff8bdb0cda0ce4404867d052a20b43bc85110c42062c33d82f9028a4a540e741458a222fbc7c7877306ee051426b42f99b8227fc4e68bf8852b2f7c02b42038686080c14a82f90cda2ee2101c34300ae0a5406b818b17b630ac28a833717b619b4101867c8687062c5ed8c2b06860be414a92b90cda2f6c6848ae51ace2bd21a1c057052a035c011c337004614b438c42f980ae0a5406b82ad01d1080e41687d70fd22be456f8ae504062bba156ccdb055a0be214ac67b1b8227fc14a830b17550a5602b818b17b60a5418bc3370c3a1b2c8fb42958cda19f4615882d0fae2b9438e8aee83172cb4336818b052a0c145a8876f16a21a446568b4a860b34d402b429583162f6c14a42ad87fe14544218b1f13860ab44d2402381724ccc3888023026a4be499342f98a2a1b4419b835710863a7c6889327000a036444882d90cae270a14acb510ede1a443368b2d166a141c33f42039c5210948ec418b83160e9c33d88688317062c3368bdb166a)) (q (ReplayFast.packedGroup 6 0x5fc798842d04fe030c16780df0dfe1ca439f87c10f9e0b0430886ef029a118412b841d0683396c70d8f2e829b01940bf8f31085a030c663853b0a8240cc26683b7083a107c79784e91cb605ac0cb81bf029a1ff41a091be876f030c0548d9900f610141db43eb87323cb413f817f1e62036478e83eb02561b6c2c58f3687d705fc798800f07323a7406c8f1d0dde1bdc3de877507d63cdc46688451e561aec79c89fd08610fae13f83f50d190ef602f8f2b0d763ce21ccce1f001f05fc7988f35001e14fc74e400f9e6a003c21d8d58859f09fc8768610840313347b2400f84023cb479a800f1e6a3cbc0358e9d01b23c740bf8f3104fe0b3c78b8299853228c2167c0d902fe3cc405582cf025609ec701858b1a3104ae8f9812b1dad0b3e0bf8f31085e09fc06183bc801f036478e817f1e6210bc13f91931d3a05fc798827f0186003c06c8f1d015a0a7414f82991e563ce478b860508261adc77142019e6a0fac1678f2f0732168c6ac80d90401168e21d8f3484033c7414f82991e72080478b443b82fe3cc4217827f01860ef413f8610859f05fc798842f04fe10ec3e790ed059e3c7406c86111ab10b3e14f827f059e1b6c79b42cf859e3ce221dc27f02fe3cc40618461083a356406c91931e390fae0bf8f311e6a10bc1f58d5901b23c7421d8e9d02fe3cc413f80c3001f1f3c3e590ed001e000402d443b84fe05fc8c98f3087d73a74032817f1e623cd4007827f01861bbc65e427f84fe3cca1dbcdc5076e3cba13fc27f015a362213fc9f302ff037406d8f1d1ab205fc0db874b0d0e3b5a0bfc43b1e723a7406d8d5901ba3c7422a80c30dde1bc487686fd04fe25ac799817f1b8a0fac6a583d900ca3cb43cb83df094e034c4198f371e563c5c2c58ed7232a059c0b590412252396a1f5cf330a9e0fac79683df061e3cda1f5ce1f1e6509fe13f8f32876f059c0b58e5b01e20eda13fce9d08763ce44b580c308aa037478e80db1ab205fc6e2893107d61a320bfc6f50e821bc437e86ef198e33240b7827f19d636647df81c1037e05fc76b82530a060b0c78b85a32176043c797496b833a066c79a86bb1e5524c679686f50e8210ec79c8e9d01b6356406e8f1d018624c421987971e5e153c35d81c71e56396c1b28cc092631bbc03280d31e561aec79a80110262386221dcd4b1e5a10ec06e8f1d053e036c6ac803900ca030c498896b21721a1e2c5868692d7019401c91f3217124c674e81970332396c7c78e189253420c6cb8492923b4c842f28e10871b19dc34541d3a20e2d520e6d3410eee41648728dc91722381200ac2e10d2619940e9869d107a418c03c838d0f02416417884d9039a010c00a422f845e1be481b490f8c32199440748ff89f220943f68ec891b308a45c684dc917f033485348ad950629fc5598aab140212041ba48a39e9a086c7c84855943e041c5c346fb80d21bea3cdc019005a0eb23ccccf303ed1d668aa837e8e1338f436b468d8d1a17440068c23004e37040f48b6d243a2c8a346c00d18462db400b81e9240e2c8a0c8d135032118ee34e92890cfd140683290fe89af19dc34643f79d262bb21e0c2e103fe325c95e400d96461e6c5d3800d07ee2f520f5c1ff044d003654c800d15b221546048b6d0eb24af460c877f181a14043ee9042801b19d431088a31532003457889790c76421c678400d8cea228c99086c70dce307476d904510aa30245b682e10f362e9c0068c0d124204cc09a847b03d6088c93984d70eee28ec6a78e930e1107ae0ff82e1130a1e647a18e231b9a3aa417883c101c60424066805b03d63eda451c79b174e1b1c3108ebb09ee0cc442a8c0916da0b8433286750ba2177c60e8a990f32214451d91f71d2630146098c1f08fa34523ccc67103fe0cc43be877710061e0c180833d0d7e10243118799183d21565b682e10f362e9c33a86c709823b6c54c85d10bbe30740ff8671044e2b64310889f066228ec82385cd0f5e26dc19e8b1918311ebe1988409166d089e95e82c7044d1e6e5b687af18322c8c33a8c0d0f360cf419f8bd506121a3c4568c0911b228ea3cdc8550bbe2c8c3d78a99183a19d4606856d0f0a1e1c3bc878d0fae1e8c97f904915b207a4310879b17aa1a3c8178c0909ee410a3cdcc1906d2476c0dd879a90ab411442a830917a921565b687af1db62a6460c8b230cca0c3433a86c7130e0cfc96b8c0d09822b64604847b090a041c51d83c9180a304c28e9003183e37044bf9041112d1ebe33a87af1e962f523d7cb6d16460c3433a8a9911d21d642ef8ad9183a345c6d18a3b0f5e1e1442a8779268230223accb6d164619d495e81ef058e23a43be85d10bbe1d647ee8c1c913f1b1c68d44099d261022001c3dd0005225e0fa81f30069000e001805a91030334030486980d610cc3d848438bbe42c23e4c3070f9120ee28b8f0d1f7a123452b424d81d209320aac3310d960d5c0aa8408856b0ad48154289808e3d5c7bd82890aa51c7e055871e9067032442445dd87be1772190c3211f71004685e87ad096210e4008840290132d3480e47ab9e82085c78440ed81da1eaa158d0cd056244623f9cdb517d91fc631888a28f933b3c15792748f8b02fc8b147c39dc6498a3ddcee308211ede1588ece8f5f28ec60e8b6d174e2b74609479d8576257c767426584ca330c35e47979e5a) (q (ReplayFast.packedGroup 6 0x465c85e90ed00123cbc70f8f2d086601ac0018d590092011470c80e3033204943fe803d035e06d472d8f2b068e1dc2022cf35000635640248e1f1e5a00346e2803b019a016c37790ed036600f40cb8044807b01b40048f2f086601ac00787fd052e017c0608f1d08a23ce437d8021a25a3c5a001c00d1b8a05bc001400787b200247978e1f1e5a0e1c219806b001a371400783f107ea3cc479b80d50076016c01080070dde1ca43d690bd078a27f448b8f2b0336034c9438f17103a06bc0d98e5b1c3203940b487711c0e1bb40924009801a37140048d59007a000c0b78e9c807b01ec79940099e6600f41fa8049001e02248cf9321001203147b2851100c10316799803d07ea0f641f88f3102163cb40688007102610b479b8049001e0224224844b19623ce44fe92b70bd2189a030cf33007a0fd4007919f2642002402480891eca055c030403d8092003c044919f07263ccc1d68d1b007a3cc421f855708dd00f6007804901120e4c1d68495001a371401d81671e66042c79683dd01a2016c3789097007a0432030c00d039d0136072816910a61dc201fcbbb1209000e0068dc5000600f60718e1901ca0112001cf331e62032c0068dc5007e000c797841d21c600f437f83d913e60f8438a83911e6e043424a806107a6177c26540039e62032c0068dc5007e01d40858f2d13e6000c37786f1232e425c0868e9d1e6200346e2803f007a107c062804d1e6a14ec0e3928b0bee396a090c45b0d19042e1f3874c80f701ec74e40c5801a37140b7853f009901ee0068dc5019a01ec37a8741018a03ae0b3816f0bb63562062c43f001e11cc29d854f0382067479a407b819a00346e2803b087e003c12c805a80c33cc41c880610e9a3cbc03c80d10a76404c3e686fd018a01ec6ac40c5801a37146cc8e9c80f70e4402483ac80f310741d680491ab101861f38f32808b3e3c72d400d9e66003402284a70e9d0036262800c808b01846ac8e9d02f6396c0cb8185008a059c00680791a9614ec06681c10e7e1d04876807b1dae06dc78e8f3302160bf203dd2f9050209ec1448f1d1e2e1e5c36f407980c2356474e817b1cb6065c0b3800d0a763cc406a81c10e861f4c03c8f2d085a27cc233407980c2356474e817b1cb6065c006853b02ce3cc406a81c10e7e43b403c88811d463b5c115858b119901e61c883d900f1018600681670a763a740308f31009a0f6409d89f280f33ccc253933c809b0314308804d0dea3cd43a08d0a80c3018472d817d1d3a031400681670a76003c79983f10a9e0bf479a819d1a96070479685870c3a163439f84711e6e009c48a8805088a27f42ee40619d3a01d400685150a76003c09f8257031e1cfc35190ed218a18441ec80611cbe0034253854f267a3cd409883911c323cb4075840280c314542b189c51c3e27ca01ec611018a1caa006c03d001a0fc4799403d807a3cca026c0d50c221bc437a86fd0e82438c12b8340807b003401e83e71e5900f674e81311c32066479880d5001a0f640958981198e10b409484b1095e3cd402683f51e6e00840bf8e5b00ce001c37f87290f62017c78e803d1ab200e40b5807b083e052c871807880bf003c02f829d1e72245c795403d9d3a04c470c81991e620354006812909623cd402683f502fe396c033842d07b2001c3d8829701d63cdc25784b3099204ac6638cc9029a220437787ad217a419c1158ed7007a018479782d51c1e1394090406193020e1c69393590b260b9c2e386dd12762ab2003cf37075e4354876861100b601846ac8007119a245441389fd0566445a0bfcf37001a0f640e381af1e5e05fc876861100c23564466891502f643820bfc021085a003c3e78869052e03042288f3908c61bec14f841d1e2e3c748968d58829b445c48a400d9e6604ac265813b08da27cc006413b82560134875412b894e3cca07ecd4b1e59037e1f0868c801f03f46ac80d91e3a037c79a8e9d02fe3cc413f812b1e2e003c13d91f3032a2202095c0690531003e07e8d5901b23c7406f8f351d3a06740bf8f310a7e10bc007865b0cae197406180ab03c609245a9831f1cb63cac03383651b0503f606f8f351d3a06740bf8f310a7e10bc13f80c3025611843e88741038204ec6e28e9d01fa02a40b3816b029904ee0bf8f3101be3cd474e853f085e09fc061803f02de04ac381807a825703f40bf8f31015a10747b28f2e81fb133409580fd1cb604ec6ac816b1d3904ee06f800f099a03f43268e5b0256059c74e81691b8a03cc4d740fd8256059c0bf8f3101be3cd4217800f015203f4452815f1e560c940d48f170276356406c8f1d1d3a1b7c29f83650e82071209dc00f0256059c4528f2b01fa02a40af83251e2e037c79a81a902fe3cc421780c3059e4a1a095ce9d01be3cd40ce817f1e6214fc06181c101be3cd40ce817f1e6214fc217852681bf0e6409d8e9d073238640cc800f02fe3cc40618e1f1e5a10b406f80d91e3a04ac87688491e2e078c12a806b00ce3cbc72d80fd0011095674e8e1f1e5a037c06c8f1d073238640cc817f1e6210b409590ed04aa0ef2095c17f02563cc212ace9d1c3e3cb406f80d91e3a05fc798842d01a61bbc095c12b0b1609521ccc00f015203e4096425584fe18444408d5901b22332007c00f1e65053612a8e5a801f003c1cc8f2d07d63a7406fcd590072) (ReplayFast.packedGroup 6 0x1d5c21185aa818b031455d8e1302562aac340882d155e1f5c99f8aa08257031455d8e130cc2008c55986c90d0220b441787790256184c1c4412b957629fc04f812b15150316446817f061619d406285e511dd031628a817f061606540c58779150629fc45e8f6b0da6131c0818531192203120cac18b0f1a1de4541817f06161b245498339066629cc53f8a8b0b6a22f47c287231fc6040c55c813f045206e452d8188831705fc1858aaf0cea1b243f188e91ed6146c0c585b5155606e40ca418b82fe0c2c0dc817f0316197421b8aab06163dac28d867511d21f8c55781958d1a41dc2ef8ab683170ccc0bf830b1ed614c429984c7119619d436485151fca2c7c267811702320bba0bfc16502df0c2444641659576053600b8a7f03d21f820a5c3fb1c561dda0a0cb95150504ee16b8f788263198431d412ba09204760f4801681eb0cd41ab8408817318548e8403da57a485c57e403780f20fda015cddf0d1237d2011c03d005614b436480370546047416686790046143447581ad050e499c9b99258807b00dc29686c9054619e4011850d01ea00f42f684f1035a263c7558286807b00dc999852d0d92047433c803d0cba1f0a01ec0370a5a1b2408e82a3017219e40118963035a0a1c82a812a806f00ac99980b9098a2f7401b8023007a19545048962807b143401b80230a5a1b24360803d06c2499c0969258806f00dc05c84bd098a1d3a095d263097a1d8a01bc0b92666008c29686c90a1a00dc32a84b509da258c21f817d0d561874262812b093a11c2095d3330a1a14b432a84ed087e1b2435b917f08bd00de364803d0a5a1b0401183770bfe1c7c286852d0ebe4ccc22286c91edd00ae286852d098e2622011c12b0a5a096c364850d2666008c01b84250d860d6c0af802f00563e24426403780464ccc01b825b0a5a1b242868131015204ec08e802b11d504ee999813108d614b411980230a1a096c054887d015602e401b863d0bf2131c25e879e826314b401b86c90a1a3dba01bc12b0a5a096c364850d017e02b405e9333087e110c222803710f904ae364850d133d04a6151845f0d85049619a80b6823f113450a410f8d9647ea086c5df0719042e98e918e81fb25c4844828c81ef1b3433a8bdd050d00ae24b8754803300ac00c890303ed03ae36087050cbd0396027858e81c7041c6ea40d390aa2c2a068c6a9064e0cac1758f7e819b050c0e640cb86aa2222043c509010d03161a8818e806f254c01b8655041902d658481ff14fd02560de88bb263d02263f5878f172501ee3ec849880f315cc05181f303ea49b42078034808b2cf403c8b35165a141c022407980f20e9c346407980f62d2c5968089016a284453f826303762c6c3108079168a143c817407980f62d2c59680950d0620d43fd8079069d02d604a8089002e2844596807b1696140c0468ac3011e01dc1d38b2308da116c65281a08113022404ac3a70ed90226596807b1696140c044808d02822cb403d8b4b0a0602240468517066603a430e86ab1612260c3498b4509123bbc35980b4811329fc310808916362c2406b866d1d2619f458a882d189e1e345a785d51fc50226584866d165a01ec5a585030cc219f441683370a2e1b2c0ed92150c2618740748c2480f701ec3fc8b4480f72cb427e86930a261b247098b3d0902022450880170d024a7c4168613011a33e43f487251d7601ea044c5130d92384c26686610d0220bc4b2818a80f726a458a83fb14bd01e628e8b3c80df07fc00140619b12154201dd16f0075016e4bc8551009e43aa02cc61f07a10126332811e808b4d4c6e7403d8a5a1d7c15f8d7c80771b2c16c893f2391008610986791ec100463658e16801f1a9c34f87610da900360c4851880133d3c7ea859d1f89001e7a885991f8d0016191931280073a740078007033a0014798800301aa14fc6ac8d8502ce070439f8045000e0014798853f01aa000c6ac800f004236140b3804901160044036851b00123cbc0068dc5072201e424a85170bda073c01e8e1900763e7201ec16501ee14a41d888970de5008600380051e6214fc06a80091e5e10d40ce806b08ca004401e804518163ce414f80211e39011600289f321da001479880d5001a4c046e2403d800a001c798853f01aa002479787cf2025008600280031ab20124152802080230f6400280031ab2001c798853f033a00346e2800f007a0182002c007033a00346e28045000a3864037934b218a409c39f86f500220a5c04a81bf06c6016c02c406f896203f2002c07b1cb60014008c0091e5e00441ec8045000e10d40ce806b117e14ec236400581ee06ac037800d001e0a5c06084451e720a7c15582a51e3a3cac78b83b9064644a419b8005109501ee066800d1b8a01140048f2f000e10d40ce806b09a623142fb90b3232e1c2c39d8297037e0d8c02dc2c507723c72008c04500f6396c0378011035600247978007086a06740068dc5001e00ec066805b0dde1bd43d687a9021e1d0414b81c1018211142208f391e5a0e1c4398d270a3a18942034011800e00346e28e190076033402d86ef002203f203dc00700123cbc0068dc509a61c02030c03b00bf1ed48778fba808b00340758dc4807b059c6c240079e663cd470f803d13e63cd4003800f10b500f679a8007001e216c0068dc51e6a00ec066805b0dde))))) (q (q (q (ReplayFast.packedGroup 6 0x27ac033806500d234c456d8ec31b2234bc6a0859d0b2e34e41f68d3e860714544bd40c5818a244a120c72311d9031626380c5249209bc181837b2492187412089a109fa2762181c4c7018a492413786cd0a76059c048800100ce16d47b5851b070e3904171878f20a21e1c3f28389124e25b44d38673067e1e2c18188bc871304344f5868d20ee272a1c3c9510a0e2532062c6cd066616d41c480c5021a0e1a1c4c06700d6236c46a8e410f221fb46e4802311bd0e1e199894b12ae019c03289eb0ab20eec6c081811d0503160338069234e07bc0624341868205bc4fb437b9372141c4d04377a52237221a8cdc90fce1b5a1a0c9e306820d444fb43758fb60efa1b5cf071c810d468f8830909820d4448489c1135a4bdc4ad8e410f1e1f6499f899286a347c426084c906121b3c1a883090d9e47c426484c1069e1fbc3c98e4125ee0daa1a8c34f0fd61f9448388f906a224021b5c34f0fd61f944a8895712960d4628e907709ae27aa1a7c06700d637247f089a6868f141428188788683278c4fb8913068209bc28189a086831b2c1ed889b073614140338065068e05dc1a08734868f041c4dc43418fb2414445e82f30c9e126c493432d92e6008c4ba417582ea49ca191c6990a51081e1038b4a864332240ff8b9a863f25142dc832a863b3f346c9841d1fa108f6019861f0afe08f416743158d4a28e43528dad04a202ac6c242fd806a14a489542e785e208ca167c60b2566183a162c1a10c920bc40224297852e1a32155c5810cbd0a961aa8328854725c46f0828c853f1a4c356429d867a05fa05ac0b5169d0a6610a8f8705762a5214bd0851ab509b613688b085131a34236845b1e990a062368f4c84ff01bc15d8de106f5096e74283dd1d01096606b8a9d02060e9c00b81e901ae35446b687112572035c0138023021e1a0c3a4882d0ef20bdc1a28b2a8263009c0988b50840f43fc5e441fb85661eda0e8c87b002905fe17090dd117905e633b907e829b0ce405b41418a2a2592091c16523e201f2026c165073601f200ac04d00fa29fc00a8103150637ac55d839b04b501f603e88b700fa2c34091817f156a01345008a93037629fc282801502060cc401b832d05be2a0c17991e30efe0b0439b92771155048e0268a7f152605fc55a8a01037600540818a8b21fe1de43d08369067e2a0a03ec17f156a29fc0268a010a0a0054081807d236e2a2a03ec17f156a01345008015020629fc282807d15721a440a0407d94fe01345008015020605fc55a8a9303761414956817900ea40f409f807d14e60cc411f8f0303f60cac16f81e9261d01f60268a0100ee2a82026c07d009a2a2c58688a71d262ae203eca8314fe005408188bd0efe1f74828817f156a01345458333154219946878ab302b22abc7be904f155501360268abb02fe081c00a810314fe0b8c34a8ab520c62c3444f8aab090a2aba026ca7f002a040c0bf8ab503a204645554015802a01f413f814d1ba22aea00acaaf02fe2ad403e825904fe2a4c1408ab309f21a4c53f8a8305c2059c1868665119219cc240851d009a0054408878502450a0619985172401013603e827f04b2184c04f804d0d8e2aea026ca7f02fe2ad4541807d04b20c3424a855b11fa48746f58043009909fe0b2827f073601f213fca0102fe2ad4282807d152606ec2608f0d15662abc28e827f24aa0cf41b487a50ff6151213fc07d140229fc0bf8ab515062a4c2608f0d15662abc24086730d2606ec170866504ca389c29c833d0d76112443183690c261e843f4881f1fc215942f58609157109960d9813884b301f40a68abb04b24abc559425982fe2ad403e814d15762a2c1328a01155e14741038aa10d2a29fc33282590d1a116c85d889f16190996541817f156a050c5b0839b152509661d3807d94fe09640dc807c84b729fc5008aab020e2abc0bf8ab51efa1f7c3c08a7f117a2a0a03ec07d15261b3c5578aab02fe1a344c08309208a1744510859b0776135c55b407d95562abc23d817f156a1a344c08a7f04ca2acc03e8a011fa62a2c34a86c7154210641e48b0c80fb06ec083825b1efa1f7c3d387390f020dac1b4921900fa0bda132c17f156a1a345578aab0a3a16a45504263906222f212dc5051f0233120bfca7f02fe096655d8a83004a005a07ac6cb01e900de8d08036819721dc0654195817a06520c5c6d10315095e01189e8825f13ec097425581e635e2124c5711085091e594866e846701145aa4213835a0c82106c6cb1419080e4c88806839b15dc41c40c780ca031a0e2ca2b082d06f63298a64836f0cdc50c41ab87b228920d4c6d108b106761018628833314241ba4195817e32d2067c21b019d048e3398122831702a42bd417f955e29fc263802315662a0c0ca813f03322aac28989f508a6062c26385131312146c541867300462acc2408edb05c219940628a0109fe1a4c3bb90590dba4a9c1fd85df098e232c289867502fe2a2c36680c514022adc2b38ab9074e05c418e868d04ca091c1dd8727178e046c6a34199950629fc0628a0110a2041c418419580462acc53f80c5140213fc54188ad0902131c28989f51312114c28d84d90fd641440c5d07d117905fe26380c51402008c55984ff150605fc5498143067e1c8c3c7905114fe4d045558aaf0a26120418a851b131104ae083847d0286) (ReplayFast.packedGroup 6 0x242447a8b4b120e06ec24085488133024402f80010682019c03580650132242447a88611696240423e81bb0a91026604c809100be0d0406289ad18b625b41a787e71bc5031603380650dae031439a893320a22142062c06700d601941a840998122260402f800100ce01ac445887f1b9202643f5409d921213fc43040918122017c0008d48812327dc363805f0002019c035826f0122144c25d8ebb1312146c04e87ef09b624244ad809b06d50276137809113ee1b1c2898ebb00be00041a080670e721e4c062809d1c82090204ec06700ca21ac04d81768123019c03580910e6a1cc48289059013a017c000888b121226b408388bd126502460008091113502766e484dd0902269a048c9b900ce0194048409b82060012048c6d71225017e02f89f700020d04011886111ea02445a5405f80be27dc000834100ce019404d80ed0d8e03fc0a88947066202744b686d7020e1c4a0a8c09b01fe27dc048cde303761ce439b87ff0f4a0da419e809081ff27dc01180ed0136019c03280ff0efe1cdc36b8c5b25623ae40bb40ff804622f442892b118b503b6011893713ee1b1c04d805f0a0a09bc076850f1d76246a076c09b0682247c4938de3020e1cd43ec8f7d1259026e02f89f7000221ac01186c70662223c04e809b10cd0276823834704dd026e0008023111e27dc02f886b0cca01ac032887f130221e4442809b099221d499f845b06e9026e000887913ee1b1c086885700d601a44f582991e1607fc44a823f1e35017e02f804081332214031c7d92085017e4fb806300be008c5a592b106d5017e031806700ca008c5a5805f18b5018e031806700ca378c47b873121ca390447640918f7e4952031c4cd13ee00041a0806700ca0cb4437850511ea39043c887370dae05dc958896c80bf1c2472040418002226a01fc6cd13c50016289899b097a4ce42ed90070aba1d6c56d400193ee0d0402f803f13b20014363800100ce01ac349806309f209bc04f80990cca024446989230082249a04cc69300ce01ac46788fb120218641bb4091800a1b1c000806309f209bc04f86930122236c4c68619009222d2048c6650d8e018c27c869300ce01ac6e487eb0fda414441288e7257a1864457406380ce01ac47189371696265c27e826f013e316c6e487eb20a24af446040418c3248fa01fc00502b200040748a3f0666018c33a86c723ee17f4137898106463042005c67722cd0016000806700d219d43638005001600fc93a80411cda391c2f1806700d2181c735853f13c5010630289e4807f002c00280010cea00fc0488ecf013601a40338e650bc617e430080410132391a04dc3e9168d0266730836512ed02460058001000a00fc04886bb036a2cfc33a85390a220e842d6865f00d2019c73792cf055e39642dd89eb12de16747334091800a0004005803f0d7601a40338e6f0bc6024430586a704de260434c871f0115024603380690af215fc4f5896f1cce16749868e58807f2cfc363867513ca181476781b50e0e37ba005c005038e495480d81ad06c100163638001000a002c01f8181030606b4355826f13024c8c646403f8016000400286c70cea019c03580691cd227947fc8def056e007401f927503ca09bc4c0808b091240ca01fc06b00ce01a4734800100163fe40f18ec31cba26fc73b8e8713d61b1c33a806700d603b43448e810b323a22005c001000a1b1c33a806700d601a4767800b1cd239f476189e5136617ec76c8e5d03ae010472a8e4f1ce2085c1b288a88017495400080050d8e06040c184e70d5609bc6468980800b1b1c33a806b00ca01a46b28adb13ca001492a8ecf09ce17ec76c8cd8800b1b1c33a806500d601a46b289e515b63fe46f781e3040a361c85480ed193a35fc16b8d2b096235ac3f988b8800301ac03280690002002c002803f0122359456d925524ea406c98d8213005e03fc4b0825081232cfc01f800b000202442f1867524aa084c3dd4091800a002c9169275007f0014005800100ce0194034803f035e06d456d8d31245a3b3a01fc00b000a000440b867515b61e247dc84e7005e197c29c806500d601a46b280bf08a211341e5803f13d50016000806500d602440348d65047608fc56d800502a2002c713409180163a4c95b403f9996083c6ae400b80020ce4288800b02b2063a005c33900162604363826f23ed002e28880010672122433a86c717ae02dc5d485e31482071c14340018672026436380010a2247dc05b826f0afa2602000c0010132094c033806b113e188448e800b193215cc4cc803f04f637042f2846d1e8a291c12d8e851cba0a3c72a403f923a2aa4005c6c70cea019c03580691686170c73440018d8e026404180850672094c048800b0002026c031806700d601a401f809d168639a413d82751caa092473882151cba085c0f887471e3d02760418085067214440ad85a5013a09f429a832b06ba030201fcf03047e0bac195835f007d03164a38e4111e90266363818312c9017e68b83410da605f4062846b09861454366853b02ce15744d8818502f60f6402f84e90c3a105202fc001013201ac032805f1a990616261846b13621a9c669914d00361454366855d035e2b8a0bec0c5098614543669249060615740c2817d035e3e3409c41858a2a1b34261855d066640e41bd8185229a006c40c813886f7)) (q (ReplayFast.packedGroup 6 0xcbc1ab8d770b4e138471c86c3246e2dc2108c02301fe005c68286cb03d20246048867b04664874560415f804603fc4c086130c3a005c013858919d902464c080910263198432086670cd619b4575813116b6057c563420f8cbe0b7c17340ff802e143c90b804f03d2122407f92be800f001c2cb85951e7d081e45283251a39081633d82470cfa20ac3c1882d0ef2412410289c918e62a148308b5a840b2d745439061178105460f8851d02a107c66398b0f14f215b458141eb8c4215cc936823f02e21d744ce41e5a57a3dcc88e41e38d261b820a2c3330289012e02592be83b3184c16792b8838707d400b41ada082384417640018002070a0cfc0010db10666000908c830b2d2c67d8bc8830713fc87290590286236470241819bae0a8a0bec1ef263105ee245872d095505de19781d9064d05d626b869f12f1058633a85330ac21a244744151960a2d0453d856d162103860708954812b2acc5cb809517e20c2446e8151190102560bb8c55168a2e5c1708ab302ba05d42638c7d18d2456c0838a5d012a2bbc0b08c7f19020cfc64c80e9178905862eb81ea812b00045a28c55172e31f463481610d8e19d40ae83d90c4230e402d891d08da088499f8c8112421b9c3ef87d70fea0eec3d387810fee14942918f3f012a15ba0bacb45172e1b1c33a8edb021a1744640879d156619c40ff822715de05ec3548175178a05f452e85cd020e0a743d7417d82ba0f6468b8c7d051230e20bac6211b461e143c387790f1a1e8c0ba417b8c42259475d8a5d178a041c19f817e82ef2e5c363815d07b213040868ab319021e740ff8c6912420eec7a04161968a1b1c33a84f719a2315434784c1172e2fc45ce810d1566174464081ff044e2bbc4b28d4882bb057464381b90d19057e30b82e309a905561ab86cb028205520aec01703d22d1490e8b9680bf0d5c02f822e82b741249038b5c82ab0cbc38c8c010a2a24ac82e879882a31e740374129899247c2093c333249104961f48410816f0d6c30f82d3234224fc5dd83c30c1a194c51440678cf20aec033409da16224942f3407582c2067c03540678d9619e46f0837e807b199433c86751926199c32986570caa00545d28c7903fe0b8401e830b00de0aec4b88de11bae00844af8211152a0f0c6a980bb017e1b0c017803313ce2f4464a89c7025a46b41808e731eba159c7168f990f0a12bc188403d8cea29ac5d282e10cf2324c00a81ff0cce01d419e83570d720c040bf8bd10f0a019c8838779191e00f4287809c80eb0cd433a867919262e9463c806b190e120490b8125191e01d405b81e9192a49cc2b3829f0eed0496535851303323192076c6750d9629ac00a8ba515fa07bc95e837f18961df41608381144d02de33a822f14d62f4404ec6750a7602740f48074813b41243bb9059190e12b463c406b8d96008c04e811d01da02dc0358125045e143c33a82330cea31945358675020e049c638927f040d049e33a8c7901e3041c2428f7d16ca448c3ef406b8cea08cc33c867500d6008c04e811d016e04a428786cb024e195429a86c3089613d43a280f1099602f4076896902a205743ae4151a1be4cb4548815f005e006c18a81e9203e026a078c655024e14d436586c3089613d47c781290a1e027405b813901e2263a093c09d0cf201ac365812706fd04a690b809c824f1b2c16882d30c7a030429b86c2816f19e403586cb0caa017428889ed05a202dc4a185350251047604e801703d219d411986cb242e0f24287811d143a16fc5c2411d8cea4874119409d813a005c0f480ff8cea08cc011921d17062de464f85c481a720b43bc82c4818b06845c192070119027633a86cb013a0594062862301a61b0a076c6750d9613dc4c08a630d5616cc58e805c81a7187477684df0d55031633c867519261b2c1198ba518f22bf417081ef257a1df4401847f0d1a18741d391f70e41027633c86750cce324c5aa8afd02ca2e9463c8c9503fe4af41e086910ace1df43bb88031a9e11ec2578c650b420e9c2eb92ca813749cc06982f6813316c41734091804e19fa03ac6750cf2194c90b90b10bce0e9c28c406ba62a2382034cd5104664d3419b85150da23194034810319a631e4355807508aa184c62585071c6501a6632806917a21cbc0118c8680d33194317934d066e01a46438263174901a60ac8515031e13c42628db080cf1914883406581d2093412780ab25e1017e1ab83370d96055411f8e39145e020c19581af177501061fb81e905e200fe16f8005806e09aa000c001000a3f9c4a04005905a1de44898941000204749394001868225dc000805f11cd0006000834100f9000600081ef12250006163804113ee0004033806500d209a43b3876b20a21cdc6f1806b0dae024417b8937124e040c01f893d000901ae02082c700ca01a4134876b0e6e378c3b2905913ee0004033806b16961b340118909013a37240bb809b12010246170806500d20b1c0f7812680bf0004035805f01220264445888f10c22214332851d1fc212043f587ef20a21e4c720886b10ce21e4939900303d22bb444a409993ee0264048805f0682031407689d112e6378c0dd87350e6e41443d28933117a0da4081833d098249541328e2681db0d044bb809113ee278c27f806700d6378c0dd87310e6e41643d288d709b50316033806b00ca) (q (ReplayFast.packedGroup 6 0x11b40c283d902ba024c1768101154e06dc23c89c9040a040c59491b11661024e4328fb925b5016631a840b12220162033c6392481003600f86cb066a0dfc01c86cb0d82023400f9217006e14e403381c9035e04d4252801704560032033c01f00721b2c360808d00ea00dc29c80af036604e44bf80170b0a4b9444b4039803e005c04982d30aaa485c27b803700720f641d183a702ba340c34980270d0620b43eb871d076900e600f8679002e162c04982d1222e0b4c2aa833500ce485c129867b0ba6421407f8f711b263d5406382a101de00e435a82d5029e3f047ec8fd1063a3b440cd8d2c818f007c3658679002e024c2e982d1222e0b4c2aa833500ce0d8c7b88d931f923d547eb82a1087203bc3618fc107ae30cc768819b018d03be1b780ee81ff12942654093803e0cd4365809306fd034e073868281332d440f881510dca14bc5924093803e194c04986b70786009c341882d0ef2005c0f480750131024e00b858b003e188403a86530cf2005c01b85af21560cd407f860904f607cc90b900711e6024c4328519094a0e9c14b4093803e188403a86cb0ca619e400b80370b5e42ac19a80ff0c120e4c0e2833d03e623cc1fd822903d2199c09f80531a3641041ec815d030a23f4639868118da20ac5bd8aa515ce2eca03ac01f00ea195c448801704e6043a03ac01f06ae1b2c19a803725ba26ac81991f9035e0cac2aa8016808f25745ac401f803e00dc365801700ea011c30e8573156214f41f4901d0d8a340a023c017008e024c95c803700ea1d24013801703d21b2c06981310cfd034e1a2921d0e2d011e03a8047002e007c01b880901a60cdc28a879881a74ae4709811c808f00dc03a8017157e420c6818749008e11dc95c8148808f00dc00b8075157e420c6818d97238e0cdc00f86cb01a619642ba804b008e217c3ac8afa81a700dc03a8017003e1b2c069935f019f365c06740d3806e01d400b8d97066e007c3528a450f32046440440cf901224a412e40938b1a076a03ac6cb003e005c03a809301d213441ab92dd006e017481982d88127005c03a801f0d960d5c35f92dd262a0cbc01b82031df6169c81f82eb0c3a35dc4a7851880eb007c36583570d7e4b74197803702aa14cc1018efb0b4e40fc175861d103604b42a582a6803f1b2c32b8017019e007c19783571df6062c3ac801b00e9007e06780d30cce194c32a80370126065400e801f031e30a40bb4195802e194c01b81950c3a420c89982ce832b033c0698667006e4ae412c811d8e920472067c01701a619e401b83370e321454946815519e627bc067914d05ba4d3435c8c00831f005c01b86cb22222cec0eb89b306b21874043418ba26622420bbcd030e92340c0ec811d804e0b92073c82d0ef2026633d809881a7039c06940ff8d6e1b2c1bf40e781ce195c365832f06ae3bec00b8d970eb201d2073c0e701a7005c0698037157e420c68140e781ce005c0f486cb01a618749af89810cae00dc33d8efb14ea346406480c587b2057434980c481cf005c069861d0ca600dc2e880e522662aa2069c66701a62c9c01b8c6281a700dc3658981002e16349af8476819f063c731819281230d640ca90ab250224fa046c6c108a21afa043c1bd0d8501461668ba106ae348c98a818b04c100de011867b01fe021c2658017011a0d5c0488621242e00dc0cc80cf00a1024604880ff0046005c0f489810c26187401380d30d05024607f80230cf6021c265808d06ae005c6cb819902ee039c048408d823a005c0f480ff004619ec4c080cf0d0620b43bc808d0342192417340cf802e17442c680ce823b005c07f80230cf6021c2658621033204742e880ce83331b2c33c8421174217848438b74823b1b2c19a862111c206640d1811d06fe1b041e685371285068e04388e10c4219ec90b8199034604cc09a8683105a005c0f487790ae607d40f98491041e1adc304845709c62f920d1c6cb07920cd43a2835b034e1adc1e781a2834f0cd436583cd0347250c1c1408d811a412456841998122057e33d801703d21a0c4168779013302640224051802e07a435480910d960f6c07f8023023a1afc59b80ab05720acc441805081231b2c19783571aee047435f86c1166e138482d405181221a5434882f90e360142043c087002d03264ff85e70cf21fc2043c6cb02be0f6c06481e90ba2021c0228683105a1de49398a1c810f03242e880ff03d21a0c4168779008a021c51140c98192057c067c02717b607a436583db01fe186c3758cd5055233fa064c02301fe260468282071b8207a406282071b8215cc0af80ff0d96094c19a921726422b5401b81a7019e09cc13d837f0ae603948d084910d960f6c1ad80c91d16138c44e89611dd903267cb8d9301923d5414d857301ca46842488dc10d960f6c1b1821112ce258435c8fd91fae10f40d182cb033108466c98255035a37ec1ec816d107d033e1038ad51b82057c2b986cb034e3d5401b80e507b603fc10a80b7019d081e365815f07b6084419a92172642005c109821706ae2a541039180842f08443659321002e084c0fa815f07b603fc10a90b71eaa033c1b78fb0819f0cd412983631f2e0a444419153015a06ac067868d0b22121a10ac3350d9604747d886c1116214d429b894306fd084e19a86cb04e6043c2e1931300d508460af86cb0422) (ReplayFast.packedGroup 6 0x40ac2de84471dd9013600b858b0cf61a3425e800d009a0c2c7d8404d8bb20132041cb73140901f695e801480f3025403c8c8700fa2e5c00b8b4503d2481c2ec815c80f3003464340758616213a035c3310811019e2c8827e80bf049c0744047a5262d2a022c0d9035100e601c806a807f0cc47f287ae807319ec0068075007200fc1858017162e000c0f4804514ee48740238a12808b01d400b81e9008a48741718b7f244100fe033884d0c3a468401c803f001a005c02f81c300f20cc428c86ab0d620c7c05491211105019e11f806680eb00940358631179e3bb417d861d0bc2186a02cc2e919c100e6035803900b2468419980172106365c03a851102b240fc13b803480eb00fc01c80590cf6005c0f4806b004a01d44ff85d11302067406285e680eb18742b983331b8203946598d191b2e44cc4ca84eb0c6a3d9202cce9300d500e601c8025007e0164033c01700bf07a433d803f1302020c119405980d646842b9851106720f240e1801703e60f8c4b386af05da213477681c725ca064201cc03f00d626040338039002e08f485a81e9033a016407386830d021bac3218cf680b319ec5db8b811a8a08ca01cc06b00ce009401c8bdb222225fc68140398d0620dc3d3882d0f1a003433d803917d2017c02c40398d0620dc3d3882d0f1a1de400686e3008a00e40ad406780d6009431b8067109a090c3624067817e187c03a403f807e019c3648515029a01aa03ac239151d019e0358023004a019c2b980cf002d019e035803f0c3a0a52029c12f254e313201fc04500a600fc00b81e90105014e01181ca807f014c01f804480a7014c00b81e9240e0112029c06b004a15cc02b800d0cf61b24185840d002e468401185d119aa07ac5548a8904f62c4a01fc00d00d6103400b81e9007e1e0441b8b9f0cf61ecc0b2403fa0920bdc178803f0ea5009633a8025046500e65778bc5172e2efc5f8402580a6009436480230072050400b81e9243a1c3403a403980a600940338039004619e433386571486005c0f48083002e07a400285bf243a335444c8a128107487403acb830b89014e33a8025004630ec033861d18ae19e401c86c90ca6014c2f38dc101ca2aa40f491330282026c497877e80a7019c30e80250046014c6e083a307ea0fcc0de856080a7009401183d902ba19d4033861d0cae01d494680530d6e020c0028329078e03b45044083804a019c33a803917a218749468675019a29aa029c02500ce187494681e90d92008c4268eed0452020c361833d00a607a433a86791926199c04880870eee026a043c78321ca328404340918cea019c01c8657000a3bec1e38a6b06160b5c53e80e2810f2a348308b6481070fec01280670c3a4a3401c86750a3604bc3f59051013501d630e86c9004601d442682790696420c04340758d52468431b8b1e80df1dc474c406780ce01ae00680d680cf009401186750cf2324c6428c950ace19d40128023046619e46498c57174a353c3bb806715fa4af455d40678cea08cc3648141007900e633a803918c9017e5c28ae5177e2eda02cc233240e2e12013c515029900960138025007300e43338681105a1de400b81e9144500e633a8232804b009c022803908f6005c0128b8e8073260401386670d0220a441640378ca6195c01b40278cea009c11940379c161adc71a40278cea319433a86791926260486f86670cae323c00a8ba518f20b8423d8027061a00dc64a86910ace205440f88010ca2202c3c287dd0f02418424d92bd067a441c80c8327096a08a464380b9189500de33a8c79174a27e400a86791926195c58b806f06160d5c77d832f00be01ac09f8c8715fa40ec8dd92bc804f19d45d282e10cf2324c00a81ff18f2323c333865317a203c42428a6b0206009c30e8b1700de0c2c36583db190e147401b81e920921ddc82890590f0602247f09061027e0fec19e817106862ac201bc679162e187433a86530b1e179c1fa83a3037a3d4a013c69508f60b8464a932d10b9007e34989f0801308cc5e8882114d5001e649866908da179c0038008801b007c00b81f30d960cd401b80271272067400b800d0105009e013800d002e07a42e980d2801b007c006801703ea1b2c0a08335006e0d5c98a805f00b1009e00f800d002e07d43658141066a00dc01c802706ae016602891f913de0b4c2aa831e804f00e4013815e807300e400f800d234200dc00b86cb066a18ac3b48469127e0dfc2aa8aa8807346842b9801f001a005c19a86210d9614c42998553128628cc1bf827b0d760f0a006c00d0072007c16980170aaa02dc0484039802e007c90b803700ce146404885730d96007c19a81f30c4218fc006803900ea00dc24580590cbe0494967870502e2044c13d8139146612fc236409180ea020e01381e901a5019e365801f066a0e0c0fa81f303d2003431080fd0c7e0d6c1ac833d007201d490b803706c6346c041931301220a4494081870182047c03380990266162c1fc81ab0d1902660b38139004e1a0c4158783105a1fa433d8b2909960f640ae80c7113202645a540c790561e0c41687e91792170459480270132081444c8bbd0ab623f428e80d5032e099c0df873d21a5020e365801f1a360cd40fa81f303d2003431080fd0c7e0d6c19e803900ea485c27b80370ae6067402c893f01064a04519822908aa)))) (q (q (ReplayFast.packedGroup 6 0x188402a800f00be454c04b846b066a1b442a980690162195c96e40b1866a3ba4065815f04e638fa034c00f0c420cd42a980b1012d017e04b800f08d6188406883350da217244cf854d041a0fcc6e0400f812e188419a9217136e00943b4853300be013428d823300aa003c03440d1812e11a42988768812f04b42f381a1012d027644b809c81631b444db802511c21af436082bf06b624343b440978c420cd402a800f0da201344db80250162034436092dd0d7a0d6c0b1809708960802068c621066a26dc0128233242e013402a800f0a66034402fc0f500be231a068c51b00d102c63108335136e009490b932100aa015c32d857301a202c477d8585046103463108055066a26dc01280570ae6159402686930466437c990800f25ba035411881e905ea1ddc07e82470db9025e6f98dfd09a636a2045c0250d7d01fe0c1877680d3038c06b8bfd01ed017e19786d106a63b9c068400f837e003c0b78130801f040c03f80550da2145419b93270abe036c317800f01163dec00e806900be1a24388893903a101a6034807f82064c9c04b80d900fe070c2a78515037e3494012810f1a75025e0818515066e06340df81c7039204fc66d80550c260ffc38c851b0396063c04b80c4839703841aa82330136035c0be80148393070c2a786d2838f06fc0e2c0550da20cdc1bf82d919b600944e141c3a64e10a428a8337031a06bc02a914d00362b8a007c3830d560364142800e837f040c54e40bb8d8e495461a8b3701760e720ded059036f03747f080f683670e9c23641ab812a059425541a1834200520d3c1a51f5d03ae27c84fd01d506961ee868c83470f7c34641a18bae1a320cec3bb0d19066e2668518833313342494163899a058a03cc4ef00f1065e2788078832b13cc03c415382a601e20c8c40f00f1063e2958078831714dc03c41878a6a01e20c2c4df00f105660ac807882f3123c03c41778a2201e20b2c50f00f10586286807882bf0cbc152415783e6055a0aac67120c10146028815482bb2164136415b8d2623fa0abc1cd1b81055669081518c6219e400840758bc211b4091811300e9053e076850b01c505260dd81e4828f3acc3448ec081ab0b8c17080d4827746840f5401782ae01e2006c00d002d00260068008800f0034003403d801a00f2034c00d00d104ce0068696826300340e9412d801a324a093c00d14050496006910682470034334411d801a29c2089c00d14f9042e00689e68203003438740ff801a210207ec00d1fe503ee00689f881ef003463c40f3801a2fea078c00d185d03be0068ae081db003462540eb801a310a073c00d1495038e0068a6a81c3003464a40dd801a323a06bc00d17a103560068b6481a7003455140cf801a287a063c00d14a903160068c64816f01fc16e40ab801a4cb2052c00d1749026e0068afc813332c403c4095891201e2049caf7058e2fda048c2c716cd00e632f897d01464c4419880a3047e13aa006c00d074e00e2043c61f051a042c14940818c9a01e202fc4c323e1015628a8aca806312fc662868c805b3f4c03c4023898e19d436691f120223b6c0118031072a0e5c02a802d0a2a144c2a6898f01d600a2016cedb00aa0fcc0118033005a025436689f5060a038423880ab216a024202ac023006240448f88161025a1b4c76d86cd1336263c0144023a022017c01186d302c2026a011cedb0cea021c2998023025a3a3c07c82aa804701540438edb0102017c8f886750272008c99e83490676161c2a940238046128c222933d08e2029496c8112810f017c76d901123e219d43668d7d01ee0f941af9041267a04b4014405580aa017e04080b680ab49d42998ecf012a3b6c2e8901123e2020401186750d9a1a3404c879d018a1b4c22a92f906da01542c0858700be024c0d289e50312040c6aa80870ee629b47ed8a6e818b020476792750a66031476d91f10cea1b3406792750a9a031a067c5810b0e015c355813906760c64747865e818f49d4299809a818b02643ce8ecf012a3b6c8f880810cea1b3428983490b02161c1d582d70d562f1c19d8319063622845e940b99586041c57240b78d9a05e404a81230f3a47c416b87728103020426380958b163b6a040c4c70102025406e80a91db6262c2f2809b92f6144c820874f15c5025604081fb098e47c416d4081898e02041458971012102062638edb202247c404a86a50d520a342e7809b02c2020405b85310ac1020626391f12022173c04a8edb0136058435285130d520a3428a80230cea02ac04080b9018a3b3c0639229025a00bc07c80fb0c06092a063c0950a2a144c2638081017204e2062c0c5027102e676d8675135e03cc05c40c59db619d438280b98bca0bba05bc0c11232317204dc5150cea036c11a854d1afa49d40a3802881331b340864095898e1b340a085cf004619d44c485330a62026436680950662173204cc0c101b625ea04acedb23e21f24048c7730029021e1d487b880ab49d42988ecf036a008c33a861d1dda213448c871f06261eea026c02300f1005e1858a7d0275003601c800d009a11b400b858b074a19ec34680d70122015404c80870129026606b867b08da005c2c585850b1a1a34523809480ab19ec2c583a5196e015404ac30b10e1024606b804d08da005c2c583a50b0a16343468d5b148e021c31991b2810f) (ReplayFast.packedGroup 6 0xec2db8044801f0b040878112800b001406b80e1046601a4013810f05a200c4007803d118d003e081800f046600dc03492f7021e0b4c1ab815d0d96053c34880090cf201d4008808d1e8e188c51a914b101a06bc0c59181045209d42fa873301320e9c091403180620382007c06900a2003a01bc06901c5009e0708027006301a4119814f0d2200240584027804e038408180690466053c3328691001220943f687fb01da00dc07180dd01e600c40d58401036d00de1988621136d009e070800900d208cc34880a4800b001406b861f001a08cc332814f006e1a4c004869d0f0200e2002c0d7234215cc002400981f602ac08e8573004e002406b8005800a028c1c5926d05d2064404e4009804e04741198613001240bc0bb816501c60324062400980e608cc0368009004e013406e80ab023a03ec02080c702320312039c06d004e013406e823301c6031c053406d8012009c026811d015608cc07d81030082038c08380a680830ce40e78caf0326005c0a98bcd010a3bb446181910069009e013877f0fba0104062823300e6047419c80ab00d2035c1719051011204fc03d810300d901ee8ec80c480e7009c3bf87dd0082031423e869b0262126a013c041018a009408e80ab046601cc364802701c600e406680d680e7047403d833900e501ee02080c5004a0474055823301c6066c90b8101007205cc06b40738466030c06b82e30082031423e80ab0d360bcc081806d027e01ec044406d80da0632020c0ed01560474119861300e604fc02080d705c6050c07180ff0a2e4a3406e807f16720bca03fc0f70a3a1a6c3bb877f20b21fec0db841b0a8501062b980a3066201041fd89b7037a1dda039c0f7090202ac2b9811d04661a6c03f80730146052c020407f823a184c28b83390e4a0e9c068407381ae03dc24080ab0466038c03f823301ae0b8c07b811d0156184c17382f303d2040c6e083a7010603440fe8073033a04b2068c0dd0197048c2f940b78ae6001405b80a2814f02ac08e80fb02ce053c06281650756485c08083a5014e14a400240a781e603741d381230216029a064c6cb092a041c012812b009a0374063c48501ed030e035806901d1004e1f7801303ba082c4da40c18346069a052c14f014a04c45ca40b7832214a2058cb9501490266078810701cd021e0d18de680fb06946c0407780ee0b5c089807c80c704740768665013604cc031801505ae044c30e81ef11ca035c00680e3121601dc03ecc9b04e1018e00a809b03de03b430e806301ae003405280e3257a1df41c08a270582043a031c09b03de04cc08e88e480a70ce4310928d0266035c11982e30cca03b405580e101f6485c0ed928102ee0314012847d08020294443812d00ea146c02980f700c61faa03ac6cb0d7a18e44ac40738c4201cc19889b680e703ec07680e301ae01340a19339009a144c31086550cb2122c246849f04ae26243168e81080226f407040718a0e347a035c61d001900e62b9803917120fda004c06d023a02ac0798233001208a411f80d700d601c40b080e3019a0312038c02504661a840718071067a1b0428d80c526821dfc3fd933101b901c6098850080d704740558009047e035c11482330d4a05940358dc1074e0322035c06d03d2469c0a180e2801302ac08e86a9109a05c431a806b001208040b2406b8ae6021a004c6a5015615cc0368025109a18dc31a8bcf02e203ec08e86a103ea002406b803900d604ec294831306be179c0c880c10c56066a004c11d03d20094055817107f608cc03684f70d521a84352830d00120614360871f0562220a004d0490eee4164186802500e2146c360833d001101c609784db0286031a036c17700be02ac036884d02e218d4100406d80be0474055823904521a9400680d70466145c0bb8071067a031403681e904f6469c09f818902061cba036c517004a1a8435f86310d4a00340bb86a91b821cbc081806d109604dc4b4813880db145c01286a1011a145403681b117de04e2038c51702ee32843c787d90e3a031202fc51700b30314945817680ab066432f40438da20dfc6a881a9016e0712006c06906664a34074800d02b205dc02c86ab008601540398283013101560bb81590666017c0ca86b30699010e0bc819103290036034811d00fa0ccc9468055001a01d403480e907f6196c3078071004a197446882e919660ab42f3400d8162043c0348333251a03a48188ee900aa0fec03e86931302437c34e878101960ca419e8eed0d762eec06180a501ba0034290809b01e6031411980ed117a49cc0f08043020a07b416183fc81970ccc94680dd066601f486f928d13021a4c41287ed027e40ec07b40b180d20b5c818833300fa009494686cb06ae01e496e405586664a3403e89810d26437c02a4099828a00d4359809880eb01a4199928d01d2480c122815100ea224c314409780d2026a03ec069013601a408e80a506664a3403480e9012e08cc33280dd03c6414403e4097866624d428b8159012a065402c86990322045203cc08d073901b60368d7a80d301a474980e101da0ccc310928d01d608cc0558333251a025a034ce93066605640bb921500d21acc194865d182a0652034c17702b20ccc02f809900f201cc1cf8068812f100434889dd036d01a614182fc80bf05640bb819680ab3ffc0db400f81a2)) (q (ReplayFast.packedGroup 6 0x6602a80131e46014c0288f928027014c02a802b0032001400d8de1209619dc01781df25be1a7c351801305ad00667c9801504463bc41d3801880ab01541d38057002a0014112821f0bca3c4202bc02b002a0b0411283b3003300140ea90f90b0a375c33b805725ca0ce400c892480a71794002402b800a00ac00288f100a50166478800480a70014029802b1bf1015610d801480a7021c0298ddb00361f148d94053844a0052028c21d0029013608680048093009c52940458432088c7a740438a3a17c2020c0050bde001402180411f3e11342279274808301040f484830181010e021804100620f547cf858b0181010e002804103aa42d485b86e8808300549158003000a05d40208de11ee9010600a821f1df900f68088004803b001400d84c100220cc431083ef02f600740f9833117cd00ee26080048073001401c84c10d8e043201ccb4f000a1e742608b3d016a0e9c4908037833a3d02013c01b000a002462d86c70cea2fa40dd8b35170a00540f28ae5004e0cf419f92550d7e30d45db851b0df20cc499880350fee07a47264035800a18844bc886d1b6608dc1464027803600145f481e515ca188417083690ef61e8c0f4878712f2055462f402388f6296200dc0050612001446e8005006e00ec021803d006a4bdc00d8039002a24840118103020e02e45f581ef1f3e3be405080271ade05b473a4023800a00dc01d80430046006c01a8045078e012423a8040809300541bc82bb23e501160028037208a00ec01191f1061e377a01dc03b024200e401e8035185a041c97b8bb10076121461840438076010c01b81210089010e4d1800500860cd433a86cf0e8a0d6c0248b79096e00544a18067167e047c0c38ea718890126026803925ee16c402491cd23b1013601a8c2c809300e401e8035020e30b2022c045000a19d419a8035007200f408389bb0e8a0d6c5c2804325ee006c36784b7002a250c0338b3f023e3adc62f8ea702d2061c0b18e78808b00140218335007a4bdc822801b0d9e12dc1be835b00563adc7b38e7902d6341c6b94043800a4114011830f23e1010600290450cea006c01a8ddf0b02015a01ec005208a006c01c803d006e23744908a67002a06740208a0703de162c77c4041800a006c00a88dd14ce1b3c19a8067143900f600d8a588077001400d803b0046298201dc0050072008c01a92f71792316c4c0810726821dfc3ee849b08f631ba00dc037006a006c1d692f7000a19d44bf401b800a006c367833706fa045c9b98136807300140948b3d000a0c2446e816f08da2d2c94990851f3e06745a740378252001201ac39b000900ce0908af48063001433b85df19e1009e3ca8136802300140088eda804332ec002401f850e01e48b5839c80230e9c00f851709420044254813c803f17443508513003e00845a58025800a005457a8b9b021a11741134021803e145c0108005024247c416b851308da1a8400a810d0f3a228a010c01514922cb45bc814915bd007e002851308da47c43508bf517c600148f88121021a00545b3879d20de2fda00bc00523e23c3c0908be28023001435286a9075647c41f784a9074a004432b85290c8e0bb407c81388023001476d80050d0a0aaa007c0050d1619dc14b400980460012003c58b052d0016003802500221b2c002830d002e0084004896500a605dc2e18ba9005e00cc0cc40098042003c00380050466031407b84850206005c0708009013608b400a817d003e04fc2a3402181ee001c06280050466003c0928484802f03dc00380c508f608cc00286950012005c1b980e2802f002400380110d9608cc00b80590299007e97f81ef0ea1005e007853b00c5001e07b80110d96003c29d801f066e145c0ed811903f23c540c68027012a005c459831705ba01741ac80211a36467c05691b30b1a0e9430e85830b0e00d403281e70b9618f40034027803e145c00886cb001e001418689650a2e046419b818d027e14ec41d84bf0195007e00f8481001e147400282330cca002421580e2803f059400f92170021007e04d80050d2a053c00482330cca007c407905125fe049a00fc2330cca00140a7800f0d2a00244079051003e03bc97f80d2803f053c71d87c70a7646dc08181ab097e048c2134011801e14ec0028695001208cc0998665101e1f6400880c5208603da008c011001e14ec11980050266002434a82e320c6040c33281ab003e146c25f81232175007e008800f0a7608cc002813300121a541868665107a4394040813f021612e2008c00f0a7608cc002813300121a5417190630206199441e905901da03dc0db84ad0802038c070805f00c603fc0ad400f81ee03b406e804d09fa08cc33280050d2a002480f800f013608cc00292ff0029003e06e86c902820374026848101da13f400282330cca00240718143236e04c425e85131312146c00f400d804a25fc82081ad00a9001600280d701da0054013800d001e002411980110d261a44026806301c1004604d866503de09c4018400da5ee0d5c0ae810f065e1b2c006806b0186354402180111972022a018c14f0092033a013c00f0012009c04b806b01860ccc070804d002a08cc27e86910cca243c0f7882520a20bc47fb87ed0c9e0b7c7504027801e0b5c04d8233002a038c33281ef04e201dc0478cbe80230d5c33c8ba100a2) (q (ReplayFast.packedGroup 6 0xb84007801500aa31fc57b800d000a000c45e88510206299c0098c4502ee048494585f119d2146c0148e9300210066000800700a6006a007c017000a001c029800300160054000833d001e146c02a833f1796006400dc77f0ff6150c0908c448033001c029807f00e6000c93992bd03d22bdc1fb833100d200d2002c0051301004e0348964802301a4040400f80d21b02006c00518bd0006006800f0672000400a8591000e01ec310802f030201440ff8bdf00260a02007c011002a001c2e880010016003c02f401180a200060088001143a164400a8011000202140ff8007005e01ec2c89085006e2962000c00500d2003419c8017242a05dc5ef801918b611f4000800b13020b84332801b1d263454645401b80d2001400a800d0672005c0ff8bdf0032316c90a817708fa002c00886930ce20b843328bc9013a0cfc28f88231b4604240828371059241cc3c281c1103e1cfc2b4856b033d0066000800d002a18842c883390302005c03d81ff17be11b4003802f02423d32000c069000a002c00680150672005c5ef921502ee26041708c41185a098c08481050001005e00a8007005e01ec5bc8009173611b40908090800307fc338847d0d2612642e387d50fae15a42b590590f061fdc0cf80011b461ca44a4851d00dd00460058015001a001400385d1001e00240b38027020e14242c88017067a006400882f2803300140b380270a12193c5cd81bb1cf60da200bc00500d2001c0018167004e041c00b82f321fe0b7c01f8b62802f00140b38027020e1424008d22308f62e3a007c00502ce009c08385090ce207fc428817f0efa1dfc19e88030fba01cc311859f0c96126a006c0150b22002c003802f010a00340f7800f03fe162c76f400f801607bc00380450036162c010400d959a16440428009000e00bc00a81ff00f600cc140400b8016001c0298b4e8017002c0048b4a801701ec2c88007005e14ec05a8085008e0a02003c059000a002c0038009130200340238b3500862cf2006c0050016198c0038693001226040078c2d189a0484059851d175a318485d83fb0ae62ebc051800c801f00140058015000e00244c0871d001e1f5c5c78b790fee1474020400f800a1c7494587df0c261e0402d9273010a07a46e0802510f5002e0028015000e1a4c0048c5b169631bc5cd867305c23104038871d0aca1f7c3c09273257a07a48588af4800f001403a803b00d201940058e11001e001c0bb802d12ca012c4bf8d3b008a338c18b86a700c21b9c0e84007800a01d4004846d007626040088007002e0064327802b020e33e48d54019800a00240088981002e211c67c825f1679005e00889db000a00244c080232355004600286490d222d4401e884714d1003e0028e110f3601946e0804f03ee02dc69d400b80ea421400c8d88800f0124002c097005e00440028069002e259400e400580ca002402583a7056a007c04b802f00a600140468103023606cc01c800b000e0e3c007805d0ee5007e04b804d00ca012c1d382b5001200bc0d980050206002c01c80a1037600c2002c02f002e0044029800900ca01a40d584ab003e00141d5865d015e055c590404d80d2346c00b40138062004a025c0bf017a015c03f400580ca01a404d8009003e06d400240418242150a01ec02714a1000e0338002807704d4001402f805e000a015c02b01be06946f6403980fa3b32012c009008a022c043808f073a022200cc639089a01e200bc017001200ec17f80950caa046403480970052007c074861d013d005e01c803b00d2002404b85d1004a006400a803903de025c01d858b0012011401082c700f606cc00b4019802a00ec0228019140e002457a81bb007a2b7c020807b036604847c8404180122bd4574851d0902025c0348ac30cca005401d900315f2013403d858b13fe4214049819d0f5500f604b8065007606ac04a804b0412442418380728053000c03481b1005100c60908062800702940018031007a00ec041857100a6010434f80e5057a43ac03b40418132421c0184003807a01b4035846d0082029c0428002814f029c00a8c4503fe2de2053c12106420052052c06d007901ae035803c8127024c00a403380662b7a04dc081017a022202ec09b00b902865308121149100960128012813b2f245a5872f18b5003e0048065015234ec0088bc30232298400780d90ee60e3a03ec1a50139003e03e816b034a3a0a005c02b008204d40058069001e0054048c58b1e1e087c10c8f911e9a014c6f0401b8036024200fc01b003d001605d8004813b051c002409b83f60012049c01b012502660ba8004812f2e740024029803600a2030c0610009016e02d8004811f0924002408d800a006c3e4408b80361f12044c76f0009021e00d9120810b1e74002408389ae0012040c01b050d01fe61a800480f706e40024079a4ea001203bd1eb000901d676d800480e73b3c002406d89920012035c4c7000901a6363800480cf1a1400240658cea0012031c01b17c5017e00d8a2c80bb006c16d405780360d8202ac01b17ed014e2ef800480a3006c5b3404580360b5a017c6890009006600d8ad68027006c5fa400b8036001401580530026006400a802f008a01441d387c51af213241fc84870b0a0e140054051803647040f98111124901160228edd043a3c42017c01b05ae) (ReplayFast.packedGroup 1 0x3d8009000e014c0008c89001e001c0298085000a00bc00a800100aa000c3bc80190f420d9c1b482c10a7e11b445140038002001c029800b002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35711 : (runProg 6 (evenMask 217) (s35711,get4 s35711 0) p35711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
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
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h44 h56 h64 h68 h76 h80 h84 h90 h91 h98 h102 h107 h114 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35711 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z935,(R (R (R Z4918 u56 56) u84 84) u120 120),Z935,Z935⟩,⟨Z1879,(R Z5656 u102 102),Z1879,Z1879⟩,⟨Z2757,Z7179,Z2757,Z2757⟩⟩,⟨⟨Z285,Z4084,Z285,Z285⟩,⟨Z1114,(R (R (R Z5093 u84 84) u91 91) u107 107),Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R (R Z5829 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7377,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z436,(R Z4275 u90 90),Z436,Z436⟩,⟨(R Z1363 u28 28),(R (R (R Z5316 u90 90) u91 91) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2360 62),Z6683,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3378,(R Z7529 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z686,Z4486,Z686,Z686⟩,⟨(R Z1657 u80 80),(R Z5468 u91 91),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u114 (R u98 Z2589 98) 114),(R Z7018 u44 44),(R u114 (R u98 Z2589 98) 114),(R u114 (R u98 Z2589 98) 114)⟩,⟨Z3570,Z7712,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3837,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z983,Z4975,Z983,Z983⟩,⟨(R Z1945 u34 34),Z5703,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z7223 u44 44),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4124 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u98 Z2167 98),Z6077,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u126 Z3202 126),(R Z7417 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z506,(R Z4322 u91 91),Z506,Z506⟩,⟨Z1485,(R (R Z5354 u90 90) u107 107),Z1485,Z1485⟩,⟨Z2405,Z6898,Z2405,Z2405⟩,⟨Z3427,Z7582,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4543 u56 56) u102 102) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z5501 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2637,Z7059,Z2637,Z2637⟩,⟨Z3615,(R (R Z7750 u28 28) u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1060,(R (R Z5003 u102 102) u107 107),Z1060,Z1060⟩,⟨(R u71 Z2010 71),(R (R (R Z5735 u56 56) u102 102) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),Z7285,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4163 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,(R Z5204 u90 90),Z1182,Z1182⟩,⟨(R u76 Z2284 76),Z6377,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7470 u44 44) u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z602,(R (R (R Z4359 u56 56) u91 91) u120 120),Z602,Z602⟩,⟨Z1555,(R Z5392 u90 90),Z1555,Z1555⟩,⟨Z2469,Z6931,Z2469,Z2469⟩,⟨Z3472,(R Z7614 u44 44),Z3472,Z3472⟩⟩,⟨⟨(R Z780 u12 12),(R Z4591 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1779,Z5561,Z1779,Z1779⟩,⟨Z2658,Z7090,Z2658,Z2658⟩,⟨Z3665,(R Z7792 u44 44),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u12 12),(R Z4059 u90 90),(R (R u4 (R Z166 u3 3) 4) u12 12),(R (R u4 (R Z166 u3 3) 4) u12 12)⟩,⟨Z1088,(R (R Z5039 u56 56) u120 120),Z1088,Z1088⟩,⟨Z2052,(R (R Z5783 u56 56) u120 120),Z2052,Z2052⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7332,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,Z4224,Z387,Z387⟩,⟨(R u57 Z1239 57),(R Z5266 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2325,(R Z6545 u28 28),Z2325,Z2325⟩,⟨Z3325,Z7499,Z3325,Z3325⟩⟩,⟨⟨Z647,Z4408,Z647,Z647⟩,⟨(R Z1600 u91 91),(R Z5427 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2505 u80 80),(R Z6972 u28 28),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3522,(R Z7649 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4662 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u4 Z1837 4),(R Z5604 u102 102),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u114 Z2695 114),Z7138,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z943 u3 3),(R Z4939 u90 90),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1908,(R (R Z5669 u56 56) u120 120),Z1908,Z1908⟩,⟨(R Z2766 u125 125),(R Z7195 u80 80),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z295 u102 102),Z4090,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1121,(R Z5111 u84 84),Z1121,Z1121⟩,⟨(R u121 Z2115 121),(R (R Z5844 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3117,Z7386,Z3117,Z3117⟩⟩,⟨⟨Z460,(R Z4283 u90 90),Z460,Z460⟩,⟨(R u76 Z1439 76),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2367 62),Z6885,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3385,(R Z7548 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R Z699 u80 80),Z4506,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u1 Z1674 1),(R (R Z5473 u91 91) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u114 Z2599 114),Z7026,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3579,Z7718,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z4984,Z1023,Z1023⟩,⟨Z1977,(R Z5712 u102 102),Z1977,Z1977⟩,⟨(R Z2848 u56 56),Z7242,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4139 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5153 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u98 Z2180 98),(R Z6155 u44 44),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u126 Z3209 126),(R Z7421 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R Z4332 u91 91),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R Z1496 u125 125),(R (R Z5366 u90 90) u102 102),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2426 u63 63),Z6910,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3445,Z7586,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z725 7),(R Z4556 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u114 (R u98 Z1754 98) 114),(R (R Z5533 u102 102) u107 107),(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨Z2643,Z7066,Z2643,Z2643⟩,⟨Z3620,(R (R Z7755 u28 28) u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3879,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1070,(R (R (R Z5009 u56 56) u102 102) u120 120),Z1070,Z1070⟩,⟨(R u71 Z2018 71),(R Z5748 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2944 57),(R (R Z7297 u28 28) u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1199,(R Z5215 u91 91),Z1199,Z1199⟩,⟨(R u76 Z2288 76),(R Z6411 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7476 u80 80),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z620,Z4374,Z620,Z620⟩,⟨Z1565,(R Z5399 u90 90),Z1565,Z1565⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6937 u80 80),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3493,Z7621,Z3493,Z3493⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1791 u3 3),(R (R Z5569 u56 56) u120 120),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2662,Z7101,Z2662,Z2662⟩,⟨Z3677,(R Z7828 u44 44),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4064 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1097 u30 30),(R (R Z5051 u56 56) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2061,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2061,Z2061⟩,⟨(R u57 Z3020 57),Z7337,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4244 u56 56) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,(R Z6559 u28 28),Z2336,Z2336⟩,⟨Z3337,(R Z7508 u44 44),Z3337,Z3337⟩⟩,⟨⟨Z653,Z4422,Z653,Z653⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5445 u91 91) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z6985,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3531,(R Z7674 u44 44),Z3531,Z3531⟩⟩,⟨⟨Z864,(R (R Z4698 u56 56) u120 120),Z864,Z864⟩,⟨(R u98 Z1847 98),(R (R Z5614 u56 56) u120 120),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2719,(R Z7154 u44 44),Z2719,Z2719⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3818,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z4949 u56 56) u90 90) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1919 u102 102),Z5683,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2771 u125 125),(R Z7201 u80 80),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z4096,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1126,(R Z5123 u84 84),Z1126,Z1126⟩,⟨(R u121 Z2128 121),(R (R Z5863 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7400 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1464,(R Z5332 u90 90),Z1464,Z1464⟩,⟨(R u126 Z2384 126),Z6889,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3412,Z7559,Z3412,Z3412⟩⟩,⟨⟨Z703,(R Z4522 u102 102),Z703,Z703⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5479 u91 91) u107 107),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2613,Z7030,Z2613,Z2613⟩,⟨Z3595,(R Z7723 u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,Z4992,Z1046,Z1046⟩,⟨(R u7 Z1987 7),(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2862 127),(R (R Z7253 u28 28) u44 44),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4148 u84 84) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R Z5168 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,Z6269,Z2207,Z2207⟩,⟨(R u127 Z3246 127),(R Z7438 u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4338 u91 91),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1535 126),(R (R Z5373 u90 90) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 Z2435 127),Z6920,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3451,(R Z7592 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z748 71),Z4564,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1766,(R (R (R Z5539 u56 56) u102 102) u120 120),Z1766,Z1766⟩,⟨Z2647,(R Z7073 u80 80),Z2647,Z2647⟩,⟨Z3645,(R (R Z7764 u28 28) u44 44),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3919,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1075,Z5017,Z1075,Z1075⟩,⟨(R u71 Z2023 71),Z5761,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2948 57),(R Z7302 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4192 u90 90),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1210,(R (R Z5232 u56 56) u120 120),Z1210,Z1210⟩,⟨Z2308,(R Z6455 u28 28),Z2308,Z2308⟩,⟨(R u126 Z3306 126),(R (R Z7484 u44 44) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z628,Z4383,Z628,Z628⟩,⟨(R Z1579 u63 63),(R (R (R Z5412 u56 56) u90 90) u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2486,Z6947,Z2486,Z2486⟩,⟨Z3501,Z7626,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z825 1),Z4623,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1814,(R (R Z5584 u56 56) u120 120),Z1814,Z1814⟩,⟨Z2666,Z7112,Z2666,Z2666⟩,⟨Z3692,(R Z7844 u44 44),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4072,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5069 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z5800 u107 107),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u57 Z3033 57),Z7347,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4260 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5290,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2345 u125 125),(R Z6587 u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3352,Z7517,Z3352,Z3352⟩⟩,⟨⟨Z665,Z4438,Z665,Z665⟩,⟨Z1639,(R (R (R Z5455 u91 91) u102 102) u107 107),Z1639,Z1639⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6995 u28 28),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3546,(R Z7683 u44 44),Z3546,Z3546⟩⟩,⟨⟨(R Z887 u50 50),(R (R Z4711 u56 56) u120 120),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u98 Z1855 98),(R (R Z5629 u56 56) u120 120),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2740,(R Z7159 u44 44),Z2740,Z2740⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3825,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R Z4958 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1923,(R (R Z5690 u56 56) u120 120),Z1923,Z1923⟩,⟨(R u62 Z2792 62),(R Z7217 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4110 u56 56) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2157 u34 34) u44 44),Z6031,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u62 Z3182 62),(R Z7411 u80 80),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4314 u91 91),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1474,(R Z5342 u90 90),Z1474,Z1474⟩,⟨(R Z2396 u102 102),Z6894,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3418,Z7572,Z3418,Z3418⟩⟩,⟨⟨(R u7 Z710 7),(R Z4528 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R Z5490 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z7048,Z2623,Z2623⟩,⟨Z3610,(R Z7734 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3866,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1053,Z4998,Z1053,Z1053⟩,⟨(R u7 Z1995 7),(R (R (R Z5729 u56 56) u102 102) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2868 127),(R Z7274 u44 44),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4155 u84 84) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2213 u44 44),(R Z6325 u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 Z3256 127),(R Z7454 u80 80),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R Z4350 u91 91),(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨(R u126 Z1546 126),(R (R Z5382 u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2449 u107 107),Z6925,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3458,(R Z7596 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z768,(R (R Z4579 u56 56) u120 120),Z768,Z768⟩,⟨Z1771,(R Z5552 u107 107),Z1771,Z1771⟩,⟨Z2652,Z7082,Z2652,Z2652⟩,⟨Z3653,Z7785,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),(R Z4052 u84 84),(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨Z1080,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1080,Z1080⟩,⟨Z2035,Z5769,Z2035,Z2035⟩,⟨(R u121 Z2961 121),Z7320,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4214,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5255 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2318,Z6509,Z2318,Z2318⟩,⟨Z3321,Z7494,Z3321,Z3321⟩⟩,⟨⟨Z635,Z4390,Z635,Z635⟩,⟨(R u127 Z1588 127),(R Z5421 u91 91),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2501,(R Z6961 u28 28),Z2501,Z2501⟩,⟨Z3512,Z7637,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4639 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z5598 u102 102),Z1818,Z1818⟩,⟨Z2686,Z7122,Z2686,Z2686⟩,⟨Z3710,(R Z7851 u44 44),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z268,(R Z4079 u102 102),Z268,Z268⟩,⟨Z1107,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1107,Z1107⟩,⟨Z2083,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2083,Z2083⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7357 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4267 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1355,(R (R Z5307 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u62 Z2351 62),(R Z6659 u44 44),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3359,(R Z7524 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z678 u30 30),Z4462,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1653 u80 80),(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2544 121),Z7002,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3564,(R Z7694 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z917,(R (R Z4724 u56 56) u120 120),Z917,Z917⟩,⟨(R Z1869 u68 68),(R (R Z5647 u56 56) u120 120),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2748,Z7165,Z2748,Z2748⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z938 u3 3),(R Z4919 u84 84),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1883,(R Z5659 u102 102),Z1883,Z1883⟩,⟨Z2758,Z7182,Z2758,Z2758⟩⟩,⟨⟨Z287,(R Z4086 u107 107),Z287,Z287⟩,⟨Z1115,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z1115,Z1115⟩,⟨(R u57 Z2097 57),(R (R Z5832 u56 56) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7379 u44 44),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z440,(R Z4276 u90 90),Z440,Z440⟩,⟨(R Z1364 u28 28),(R (R (R Z5318 u90 90) u91 91) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2362 62),(R Z6691 u44 44),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3380,Z7533,Z3380,Z3380⟩⟩,⟨⟨Z687,(R (R Z4502 u56 56) u120 120),Z687,Z687⟩,⟨(R Z1658 u80 80),(R Z5469 u91 91),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u114 (R u98 Z2592 98) 114),Z7022,(R u114 (R u98 Z2592 98) 114),(R u114 (R u98 Z2592 98) 114)⟩,⟨Z3572,Z7713,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R (R Z4976 u56 56) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1946 u34 34),(R (R Z5705 u56 56) u120 120),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2825,Z7225,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4126 u84 84) u90 90),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5146 u84 84) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u98 Z2171 98),Z6079,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u126 Z3203 126),(R Z7418 u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z512,(R (R Z4327 u91 91) u102 102),Z512,Z512⟩,⟨Z1487,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1487,Z1487⟩,⟨Z2406,Z6899,Z2406,Z2406⟩,⟨Z3428,Z7583,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4544 u56 56) u102 102) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u114 (R u98 Z1741 98) 114),(R (R (R Z5503 u56 56) u91 91) u120 120),(R u114 (R u98 Z1741 98) 114),(R u114 (R u98 Z1741 98) 114)⟩,⟨Z2638,Z7061,Z2638,Z2638⟩,⟨Z3616,(R Z7752 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1062,(R Z5004 u102 102),Z1062,Z1062⟩,⟨(R u71 Z2012 71),(R Z5736 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2940 57),(R Z7287 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,(R Z4172 u84 84),Z334,Z334⟩,⟨Z1184,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1184,Z1184⟩,⟨Z2285,Z6379,Z2285,Z2285⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7472 u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z609,(R (R (R Z4360 u56 56) u91 91) u120 120),Z609,Z609⟩,⟨Z1558,(R Z5393 u90 90),Z1558,Z1558⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6933 u80 80),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3475,Z7616,Z3475,Z3475⟩⟩,⟨⟨Z782,(R Z4592 u107 107),Z782,Z782⟩,⟨(R Z1787 u3 3),Z5562,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2659,Z7096,Z2659,Z2659⟩,⟨Z3670,(R Z7823 u44 44),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z194,(R Z4060 u90 90),Z194,Z194⟩,⟨Z1089,Z5040,Z1089,Z1089⟩,⟨(R Z2053 u56 56),Z5784,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7333 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4227,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5273,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2330,(R Z6547 u28 28),Z2330,Z2330⟩,⟨Z3326,Z7501,Z3326,Z3326⟩⟩,⟨⟨Z649,(R (R Z4410 u56 56) u120 120),Z649,Z649⟩,⟨Z1606,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1606,Z1606⟩,⟨(R Z2506 u80 80),Z6975,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3524,Z7654,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4663 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1839 u34 34) u44 44),(R (R (R Z5605 u56 56) u102 102) u120 120),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨Z2700,Z7139,Z2700,Z2700⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3805,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z956,(R (R Z4941 u90 90) u102 102),Z956,Z956⟩,⟨Z1909,(R Z5676 u107 107),Z1909,Z1909⟩,⟨(R Z2767 u125 125),(R Z7196 u80 80),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z296 u102 102),Z4091,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1123,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1123,Z1123⟩,⟨(R u121 Z2117 121),(R (R Z5847 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3118 u122 122),(R Z7393 u44 44),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4284 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5325 u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2368 62),(R Z6886 u80 80),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3386,Z7552,Z3386,Z3386⟩⟩,⟨⟨(R Z700 u80 80),(R Z4514 u102 102),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u1 Z1675 1),(R (R Z5474 u91 91) u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u114 (R u98 Z2602 98) 114),(R Z7027 u44 44),(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩,⟨Z3589,(R Z7719 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,Z4987,Z1025,Z1025⟩,⟨(R u7 Z1981 7),(R Z5713 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2849 u56 56) u63 63),Z7243,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4144 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2185 u122 122),(R Z6195 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 (R (R Z3210 u122 122) u125 125) 126),(R Z7427 u80 80),(R u126 (R (R Z3210 u122 122) u125 125) 126),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4334 u91 91) u107 107),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1497 u125 125),(R (R Z5369 u90 90) u102 102),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2429,Z6911,Z2429,Z2429⟩,⟨Z3446,(R Z7588 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z742 71),Z4558,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u114 (R u98 Z1758 98) 114),(R Z5534 u102 102),(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨Z2644,(R Z7069 u80 80),Z2644,Z2644⟩,⟨Z3627,(R Z7757 u28 28),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1072,(R Z5010 u102 102),Z1072,Z1072⟩,⟨(R u71 Z2019 71),(R (R (R Z5750 u56 56) u102 102) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),(R Z7298 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1203,(R Z5218 u91 91),Z1203,Z1203⟩,⟨(R Z2289 u107 107),Z6425,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7478 u80 80),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z621,Z4375,Z621,Z621⟩,⟨Z1574,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1574,Z1574⟩,⟨Z2481,(R Z6939 u80 80),Z2481,Z2481⟩,⟨Z3495,Z7622,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,(R (R Z5578 u56 56) u120 120),Z1797,Z1797⟩,⟨Z2663,Z7102,Z2663,Z2663⟩,⟨Z3689,(R Z7833 u44 44),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4067,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5054 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2074,(R Z5794 u107 107),Z2074,Z2074⟩,⟨(R u57 Z3021 57),Z7338,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4254 u90 90) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5283 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2339,Z6577,Z2339,Z2339⟩,⟨Z3339,(R Z7512 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z654,Z4430,Z654,Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5447 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),Z6986,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3533,Z7675,Z3533,Z3533⟩⟩,⟨⟨Z866,(R (R Z4699 u56 56) u120 120),Z866,Z866⟩,⟨Z1849,(R Z5621 u107 107),Z1849,Z1849⟩,⟨Z2725,Z7155,Z2725,Z2725⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3821,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4952 u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1920 u102 102),(R (R Z5684 u56 56) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2772,Z7203,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z304 7),Z4104,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1127,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1127,Z1127⟩,⟨(R Z2131 u107 107),(R (R Z5866 u56 56) u120 120),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7404 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1469 u30 30),(R Z5335 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2386 126),Z6890,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3413,(R Z7562 u44 44),Z3413,Z3413⟩⟩,⟨⟨(R Z704 u80 80),(R Z4523 u102 102),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5481 u91 91),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2616,(R Z7032 u44 44),Z2616,Z2616⟩,⟨Z3596,Z7725,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1047,(R Z4993 u107 107),Z1047,Z1047⟩,⟨(R u7 Z1990 7),(R (R Z5723 u102 102) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2863,Z7259,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z326 71),(R Z4150 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2209,Z6271,Z2209,Z2209⟩,⟨(R u127 Z3247 127),(R (R Z7446 u28 28) u80 80),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4339 u91 91),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 Z1536 126),(R Z5375 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2437 127),Z6921,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3452,(R (R Z7593 u28 28) u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z749 71),Z4570,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1767,(R Z5542 u107 107),Z1767,Z1767⟩,⟨Z2648,(R Z7075 u80 80),Z2648,Z2648⟩,⟨Z3647,Z7776,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3947,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R Z5018 u56 56) u120 120),Z1076,Z1076⟩,⟨Z2024,Z5764,Z2024,Z2024⟩,⟨(R u121 Z2955 121),Z7308,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4195 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,Z5237,Z1222,Z1222⟩,⟨Z2310,Z6469,Z2310,Z2310⟩,⟨Z3317,Z7489,Z3317,Z3317⟩⟩,⟨⟨Z629,Z4384,Z629,Z629⟩,⟨Z1581,(R Z5413 u90 90),Z1581,Z1581⟩,⟨Z2488,Z6954,Z2488,Z2488⟩,⟨Z3503,(R Z7627 u44 44),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z827 1),Z4630,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1815 u107 107),Z5594,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2674,Z7113,Z2674,Z2674⟩,⟨Z3696,(R Z7845 u44 44),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4074,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1103,Z1103⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R (R Z5808 u56 56) u107 107) u120 120),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u57 Z3034 57),(R Z7353 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4262 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5294,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2346 u125 125),(R Z6639 u44 44),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3353,(R Z7518 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R Z675 u30 30),Z4439,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1641,(R (R Z5456 u91 91) u102 102),Z1641,Z1641⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z6996 u28 28),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3547,(R Z7691 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u114 Z897 114),(R (R Z4712 u56 56) u120 120),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u98 Z1856 98),Z5634,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2741,Z7161,Z2741,Z2741⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R Z4959 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1927,Z5691,Z1927,Z1927⟩,⟨(R (R Z2795 u50 50) u56 56),Z7220,(R (R Z2795 u50 50) u56 56),(R (R Z2795 u50 50) u56 56)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4111 u56 56) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),(R (R Z5138 u84 84) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u44 44),Z6059,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 Z3191 62),(R Z7412 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4315 u91 91),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1475,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1475,Z1475⟩,⟨Z2401,Z6895,Z2401,Z2401⟩,⟨Z3422,(R Z7574 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z713 7),(R Z4538 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2629,Z7055,Z2629,Z2629⟩,⟨Z3611,(R Z7735 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3868,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1054,(R (R Z4999 u56 56) u120 120),Z1054,Z1054⟩,⟨(R u7 Z1996 7),(R Z5730 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2869 127),Z7276,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4158 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2280,(R Z6327 u80 80),Z2280,Z2280⟩,⟨(R u127 Z3257 127),(R Z7455 u80 80),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),(R Z4354 u91 91),(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,⟨(R Z1547 u90 90),(R (R Z5383 u90 90) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2454,Z6926,Z2454,Z2454⟩,⟨Z3469,Z7599,Z3469,Z3469⟩⟩,⟨⟨Z774,(R (R Z4580 u56 56) u120 120),Z774,Z774⟩,⟨Z1773,(R Z5555 u107 107),Z1773,Z1773⟩,⟨Z2655,Z7084,Z2655,Z2655⟩,⟨Z3656,(R Z7787 u44 44),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z4054,(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨Z1082,Z5032,Z1082,Z1082⟩,⟨Z2041,(R (R Z5771 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u121 Z2962 121),(R Z7322 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4215,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5259 u102 102) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2319,Z6511,Z2319,Z2319⟩,⟨Z3322,Z7495,Z3322,Z3322⟩⟩,⟨⟨Z641,Z4391,Z641,Z641⟩,⟨(R u127 Z1589 127),(R (R Z5422 u91 91) u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2502 u80 80),Z6964,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3517,(R Z7639 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4640 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,(R Z5600 u102 102),Z1824,Z1824⟩,⟨(R (R Z2689 u50 50) u56 56),Z7123,(R (R Z2689 u50 50) u56 56),(R (R Z2689 u50 50) u56 56)⟩,Z3712⟩⟩,⟨⟨⟨Z269,(R Z4080 u102 102),Z269,Z269⟩,⟨Z1108,(R (R Z5080 u84 84) u90 90),Z1108,Z1108⟩,⟨(R u57 Z2086 57),Z5819,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,(R Z7359 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4271 u90 90) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,Z5308,Z1358,Z1358⟩,⟨(R u62 Z2354 62),Z6665,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3372,(R Z7525 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z683,Z4474,Z683,Z683⟩,⟨Z1654,(R (R Z5464 u91 91) u107 107),Z1654,Z1654⟩,⟨(R u121 Z2548 121),Z7003,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3566,(R Z7695 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z919,(R (R Z4910 u84 84) u102 102),Z919,Z919⟩,⟨Z1871,(R (R Z5650 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2749,(R Z7168 u44 44),Z2749,Z2749⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3795,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z940 u3 3),Z4933,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1893,(R (R (R Z5660 u56 56) u102 102) u120 120),Z1893,Z1893⟩,⟨Z2761,Z7185,Z2761,Z2761⟩⟩,⟨⟨Z290,(R Z4087 u107 107),Z290,Z290⟩,⟨Z1118,(R (R Z5106 u84 84) u107 107),Z1118,Z1118⟩,⟨(R u57 Z2099 57),Z5833,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3106,Z7383,Z3106,Z3106⟩⟩,⟨⟨Z450,(R (R Z4278 u90 90) u107 107),Z450,Z450⟩,⟨(R Z1365 u28 28),(R (R Z5319 u90 90) u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2364 62),(R Z6695 u44 44),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3382,(R Z7535 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z695,(R (R Z4503 u56 56) u120 120),Z695,Z695⟩,⟨Z1659,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1659,Z1659⟩,⟨(R u114 (R u98 Z2596 98) 114),(R Z7023 u44 44),(R u114 (R u98 Z2596 98) 114),(R u114 (R u98 Z2596 98) 114)⟩,⟨Z3574,(R Z7714 u44 44),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R Z4980 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1949 u34 34),(R Z5709 u102 102),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2838,Z7232,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4131 u84 84) u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R (R Z5148 u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u98 Z2173 98),Z6083,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u126 Z3207 126),(R (R Z7419 u44 44) u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z4330 u91 91),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1490,(R (R Z5363 u90 90) u102 102),Z1490,Z1490⟩,⟨Z2408,Z6900,Z2408,Z2408⟩,⟨Z3441,(R Z7584 u44 44),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),(R Z4554 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 (R u98 Z1746 98) 114),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,⟨Z2640,Z7062,Z2640,Z2640⟩,⟨Z3618,(R Z7753 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1064,(R Z5005 u102 102),Z1064,Z1064⟩,⟨(R u71 Z2013 71),(R (R (R Z5744 u56 56) u102 102) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2941 57),(R Z7294 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4176 u84 84),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1187,(R (R Z5211 u91 91) u102 102),Z1187,Z1187⟩,⟨(R u76 Z2286 76),(R Z6387 u44 44),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7474 u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z611,(R Z4362 u91 91),Z611,Z611⟩,⟨Z1559,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1559,Z1559⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6934 u80 80),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3489,Z7618,Z3489,Z3489⟩⟩,⟨⟨(R Z783 u12 12),(R Z4596 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1788 u3 3),(R (R Z5563 u56 56) u120 120),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2660,(R Z7097 u28 28),Z2660,Z2660⟩,⟨Z3672,Z7825,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4062 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1092,Z5047,Z1092,Z1092⟩,⟨(R Z2054 u56 56),(R (R Z5786 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7334,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4228,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R Z5274 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2332,(R Z6551 u28 28),Z2332,Z2332⟩,⟨Z3328,Z7503,Z3328,Z3328⟩⟩,⟨⟨Z651,(R (R Z4412 u56 56) u120 120),Z651,Z651⟩,⟨Z1614,(R Z5429 u91 91),Z1614,Z1614⟩,⟨Z2507,Z6976,Z2507,Z2507⟩,⟨Z3527,Z7667,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4664 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1845 98),Z5609,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u114 Z2706 114),Z7152,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4942 u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1911,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1911,Z1911⟩,⟨(R Z2769 u125 125),(R Z7197 u80 80),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z297 u102 102),Z4092,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1124,(R Z5113 u84 84),Z1124,Z1124⟩,⟨(R u121 Z2119 121),Z5848,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3119 u122 122),(R Z7398 u80 80),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4294 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1447,(R Z5327 u90 90),Z1447,Z1447⟩,⟨(R u126 Z2377 126),Z6887,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,(R Z7553 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R Z701 u80 80),(R Z4515 u102 102),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u1 Z1678 1),(R (R Z5476 u91 91) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u114 (R u98 Z2605 98) 114),Z7028,(R u114 (R u98 Z2605 98) 114),(R u114 (R u98 Z2605 98) 114)⟩,⟨Z3591,Z7721,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,(R (R Z4988 u56 56) u120 120),Z1032,Z1032⟩,⟨(R u7 Z1984 7),(R (R (R Z5714 u56 56) u102 102) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7248 u28 28),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4146 u84 84) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R Z5155 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2200,(R Z6219 u44 44),Z2200,Z2200⟩,⟨(R u127 Z3244 127),(R Z7428 u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4335 u91 91) u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1498 u125 125),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2430 127),Z6912,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3447,(R Z7590 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z745 71),Z4559,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u98 Z1760 98) u102 102),(R Z5535 u102 102),(R (R u98 Z1760 98) u102 102),(R (R u98 Z1760 98) u102 102)⟩,⟨Z2645,(R Z7070 u80 80),Z2645,Z2645⟩,⟨Z3642,(R (R Z7759 u28 28) u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3899,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1073,Z5013,Z1073,Z1073⟩,⟨(R u71 Z2021 71),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),(R Z7300 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4182 u84 84),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R Z1205 u56 56),(R (R (R Z5219 u56 56) u91 91) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2295,Z6427,Z2295,Z2295⟩,⟨(R u126 Z3302 126),(R (R Z7479 u44 44) u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z623,(R Z4379 u102 102),Z623,Z623⟩,⟨(R Z1577 u63 63),(R Z5401 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2482,(R Z6940 u80 80),Z2482,Z2482⟩,⟨Z3498,(R Z7623 u44 44),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1803,(R (R Z5581 u56 56) u120 120),Z1803,Z1803⟩,⟨Z2664,Z7105,Z2664,Z2664⟩,⟨Z3690,(R Z7838 u44 44),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4068,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z5064 u84 84) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5798 u107 107),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u57 Z3022 57),Z7340,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4255 u90 90) u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5288,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2342 u125 125),Z6579,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3341,Z7515,Z3341,Z3341⟩⟩,⟨⟨Z657,Z4431,Z657,Z657⟩,⟨Z1634,(R (R (R Z5451 u56 56) u91 91) u120 120),Z1634,Z1634⟩,⟨(R u57 Z2524 57),(R Z6988 u44 44),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3534,Z7676,Z3534,Z3534⟩⟩,⟨⟨Z869,(R (R Z4700 u56 56) u120 120),Z869,Z869⟩,⟨Z1850,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1850,Z1850⟩,⟨Z2735,Z7156,Z2735,Z2735⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3823,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z969 u91 91),(R (R Z4955 u91 91) u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1921 u102 102),Z5688,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u62 Z2780 62),Z7209,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4107,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1128,(R Z5131 u84 84),Z1128,Z1128⟩,⟨Z2136,(R (R Z5869 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7405 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z473,(R (R (R Z4304 u56 56) u90 90) u120 120),Z473,Z473⟩,⟨(R Z1470 u30 30),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2390 126),(R Z6891 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3415,Z7567,Z3415,Z3415⟩⟩,⟨⟨Z705,(R Z4524 u102 102),Z705,Z705⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5484 u91 91),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2619,Z7046,Z2619,Z2619⟩,⟨Z3608,(R Z7727 u44 44),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1049,Z4994,Z1049,Z1049⟩,⟨(R u7 Z1992 7),(R Z5725 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2865 127),Z7262,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4151 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2210 u44 44),(R Z6279 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3254 127),(R (R Z7447 u28 28) u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4340 u91 91),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1541 126),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 Z2441 127),(R Z6922 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3454,(R Z7594 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z751 71),Z4574,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1768,Z5547,Z1768,Z1768⟩,⟨Z2649,(R Z7076 u80 80),Z2649,Z2649⟩,⟨Z3649,Z7782,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4050 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,Z5019,Z1077,Z1077⟩,⟨Z2030,(R (R Z5765 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u121 Z2956 121),Z7314,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4199,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1229 u84 84),Z5243,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2313,Z6471,Z2313,Z2313⟩,⟨Z3318,Z7490,Z3318,Z3318⟩⟩,⟨⟨Z631,(R Z4386 u107 107),Z631,Z631⟩,⟨Z1582,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1582,Z1582⟩,⟨Z2491,(R Z6955 u44 44),Z2491,Z2491⟩,⟨Z3505,(R Z7628 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),Z4636,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u107 107),(R (R Z5595 u56 56) u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2675,(R Z7118 u28 28),Z2675,Z2675⟩,⟨Z3707,Z7848,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z247,Z4075,Z247,Z247⟩,⟨Z1105,(R Z5071 u84 84),Z1105,Z1105⟩,⟨(R Z2081 u120 120),(R Z5809 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7355 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4263 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1312 u28 28),(R (R Z5295 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2347 u125 125),Z6653,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3355,Z7519,Z3355,Z3355⟩⟩,⟨⟨(R Z676 u30 30),Z4443,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1643,(R (R Z5457 u91 91) u102 102),Z1643,Z1643⟩,⟨(R u121 (R u114 Z2541 114) 121),(R (R Z6997 u28 28) u44 44),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3550,(R Z7692 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u114 Z909 114),(R (R Z4722 u56 56) u120 120),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u98 Z1858 98),(R (R Z5635 u56 56) u120 120),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2743,(R Z7163 u44 44),Z2743,Z2743⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1928,(R (R Z5699 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7221,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4112 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2162 u34 34) u44 44),Z6073,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z7413 u28 28) u80 80),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4318 u91 91),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1481,(R (R Z5352 u90 90) u102 102),Z1481,Z1481⟩,⟨Z2402,Z6896,Z2402,Z2402⟩,⟨Z3424,(R Z7578 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z714 7),(R Z4540 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),(R Z5492 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,Z7056,Z2632,Z2632⟩,⟨Z3613,(R (R Z7737 u28 28) u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3873,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1056,Z5000,Z1056,Z1056⟩,⟨(R u7 Z1997 7),(R Z5733 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2874 u120 120),Z7278,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4160 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R (R Z5193 u90 90) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2281 76),(R (R Z6335 u44 44) u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7468 u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),(R Z4356 u91 91),(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,⟨Z1553,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1553,Z1553⟩,⟨Z2458,Z6927,Z2458,Z2458⟩,⟨Z3470,Z7612,Z3470,Z3470⟩⟩,⟨⟨Z778,Z4582,Z778,Z778⟩,⟨Z1776,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1776,Z1776⟩,⟨Z2656,Z7088,Z2656,Z2656⟩,⟨Z3661,Z7788,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4056,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1083,(R (R Z5033 u56 56) u120 120),Z1083,Z1083⟩,⟨Z2045,Z5772,Z2045,Z2045⟩,⟨(R u121 Z2963 121),Z7326,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4220 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5264 u102 102),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2320,Z6515,Z2320,Z2320⟩,⟨Z3323,Z7496,Z3323,Z3323⟩⟩,⟨⟨Z644,Z4402,Z644,Z644⟩,⟨(R u127 Z1594 127),(R Z5423 u91 91),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2503 u80 80),Z6965,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3519,(R Z7643 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z849 65),Z4642,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),(R Z5601 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2690 u50 50),(R Z7131 u28 28),(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3713⟩⟩,⟨⟨⟨Z270,Z4082,Z270,Z270⟩,⟨Z1112,(R (R Z5084 u84 84) u90 90),Z1112,Z1112⟩,⟨(R u57 Z2089 57),(R (R Z5820 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7364,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4272 u90 90) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1361,(R (R Z5310 u56 56) u120 120),Z1361,Z1361⟩,⟨(R u62 Z2356 62),Z6667,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3373,(R Z7526 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z684,(R Z4478 u107 107),Z684,Z684⟩,⟨(R Z1655 u80 80),(R Z5465 u91 91),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2550 121),Z7004,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3568,Z7698,Z3568,Z3568⟩⟩,⟨⟨Z922,(R Z4914 u84 84),Z922,Z922⟩,⟨Z1873,(R Z5653 u102 102),Z1873,Z1873⟩,⟨Z2751,Z7170,Z2751,Z2751⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3799,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z942 u3 3),(R (R Z4934 u56 56) u120 120),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1897,(R Z5663 u107 107),Z1897,Z1897⟩,⟨Z2764,(R Z7189 u80 80),Z2764,Z2764⟩⟩,⟨⟨Z294,(R Z4088 u107 107),Z294,Z294⟩,⟨Z1119,(R Z5107 u84 84),Z1119,Z1119⟩,⟨(R u57 Z2100 57),(R (R Z5835 u56 56) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3115,(R Z7384 u44 44),Z3115,Z3115⟩⟩,⟨⟨Z459,(R (R Z4279 u90 90) u107 107),Z459,Z459⟩,⟨(R Z1366 u28 28),(R (R Z5320 u90 90) u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2365 62),Z6884,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3384,Z7546,Z3384,Z3384⟩⟩,⟨⟨Z696,(R (R Z4504 u56 56) u120 120),Z696,Z696⟩,⟨(R u1 Z1672 1),(R Z5471 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 (R u98 Z2598 98) 114),Z7024,(R u114 (R u98 Z2598 98) 114),(R u114 (R u98 Z2598 98) 114)⟩,⟨Z3575,Z7716,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z992 u28 28),Z4983,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1950 u34 34),(R Z5710 u102 102),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2846 u56 56) u63 63),Z7241,(R (R Z2846 u56 56) u63 63),(R (R Z2846 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4134 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R Z5150 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u98 Z2177 98),(R Z6087 u44 44),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u126 Z3208 126),(R Z7420 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z4331 u91 91),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R Z1495 u125 125),(R (R Z5365 u90 90) u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2425 u63 63),Z6901,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3443,Z7585,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),(R Z4555 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u114 (R u98 Z1752 98) 114),(R (R Z5529 u56 56) u120 120),(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨Z2642,Z7063,Z2642,Z2642⟩,⟨Z3619,(R Z7754 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1067,(R Z5008 u102 102),Z1067,Z1067⟩,⟨(R u71 Z2016 71),(R (R (R Z5747 u56 56) u102 102) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2943 57),(R Z7295 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1193,(R (R Z5213 u91 91) u107 107),Z1193,Z1193⟩,⟨(R u76 Z2287 76),(R Z6409 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7475 u44 44) u80 80),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z615,Z4371,Z615,Z615⟩,⟨Z1564,(R Z5395 u90 90),Z1564,Z1564⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z6936 u28 28) u80 80),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3491,(R Z7619 u44 44),Z3491,Z3491⟩⟩,⟨⟨Z811,(R Z4602 u107 107),Z811,Z811⟩,⟨(R Z1790 u3 3),Z5568,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2661,Z7100,Z2661,Z2661⟩,⟨Z3675,Z7826,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4063 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1095,(R (R Z5048 u56 56) u120 120),Z1095,Z1095⟩,⟨(R Z2055 u56 56),(R Z5792 u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3018,Z7336,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4243 u56 56) u120 120),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1250 57),(R Z5281 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2334,(R (R Z6555 u28 28) u44 44),Z2334,Z2334⟩,⟨Z3333,Z7506,Z3333,Z3333⟩⟩,⟨⟨Z652,Z4414,Z652,Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5440 u56 56) u91 91) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R Z6978 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3530,Z7673,Z3530,Z3530⟩⟩,⟨⟨Z859,Z4666,Z859,Z859⟩,⟨(R u98 Z1846 98),Z5613,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7153,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3810,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R Z4945 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1914,Z5680,Z1914,Z1914⟩,⟨(R Z2770 u125 125),(R (R Z7198 u44 44) u80 80),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z298 u102 102),Z4095,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1125,(R Z5117 u84 84),Z1125,Z1125⟩,⟨(R u121 Z2126 121),(R (R Z5850 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3120 u122 122),(R Z7399 u80 80),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4300 u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1461,(R (R Z5331 u90 90) u107 107),Z1461,Z1461⟩,⟨(R u126 Z2380 126),Z6888,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,(R Z7557 u44 44),Z3390,Z3390⟩⟩,⟨⟨(R Z702 u80 80),(R Z4516 u102 102),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1680 u34 34),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨(R (R u114 Z2608 114) u122 122),Z7029,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3593,Z7722,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,(R Z4991 u102 102),Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R Z5715 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2851 u63 63),(R Z7250 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4147 u84 84) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2204,Z6245,Z2204,Z2204⟩,⟨(R u127 Z3245 127),(R Z7437 u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4336 u91 91) u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1530 126),(R (R Z5371 u90 90) u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2431,Z6919,Z2431,Z2431⟩,⟨Z3449,(R Z7591 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z746 71),Z4560,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R Z5538 u102 102),Z1765,Z1765⟩,⟨Z2646,(R (R Z7072 u28 28) u80 80),Z2646,Z2646⟩,⟨Z3644,(R Z7761 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z3903 u84 84),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1074,Z5014,Z1074,Z1074⟩,⟨(R u71 Z2022 71),(R Z5759 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),(R Z7301 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4191 u90 90),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z1207 u56 56),Z5231,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2297,(R Z6435 u44 44),Z2297,Z2297⟩,⟨(R u126 Z3303 126),(R Z7481 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z625,Z4382,Z625,Z625⟩,⟨(R Z1578 u63 63),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2485,(R Z6941 u80 80),Z2485,Z2485⟩,⟨Z3500,Z7625,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z823 1),(R Z4614 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u107 107),Z5582,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2665,Z7111,Z2665,Z2665⟩,⟨Z3691,(R Z7843 u44 44),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4071,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5068 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2078 u102 102),(R (R (R Z5799 u56 56) u107 107) u120 120),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3032 57),Z7342,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4258 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1296,(R (R Z5289 u56 56) u120 120),Z1296,Z1296⟩,⟨(R Z2344 u125 125),Z6583,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3351,Z7516,Z3351,Z3351⟩⟩,⟨⟨Z663,(R Z4434 u107 107),Z663,Z663⟩,⟨Z1637,(R (R Z5454 u91 91) u102 102),Z1637,Z1637⟩,⟨(R Z2530 u50 50),(R Z6994 u28 28),(R Z2530 u50 50),(R Z2530 u50 50)⟩,⟨Z3545,Z7677,Z3545,Z3545⟩⟩,⟨⟨Z875,Z4702,Z875,Z875⟩,⟨Z1852,Z5628,Z1852,Z1852⟩,⟨Z2738,Z7158,Z2738,Z2738⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,(R Z4956 u91 91),Z971,Z971⟩,⟨(R Z1922 u102 102),Z5689,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u62 Z2781 62),Z7210,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4108,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,(R Z5134 u84 84),Z1129,Z1129⟩,⟨Z2143,Z6029,Z2143,Z2143⟩,⟨(R u62 Z3181 62),(R Z7406 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4306 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1472 u30 30),(R (R Z5341 u90 90) u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2393 126),Z6892,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3417,(R Z7568 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z707 7),(R Z4527 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R (R Z5485 u56 56) u91 91) u120 120),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2620,Z7047,Z2620,Z2620⟩,⟨Z3609,(R Z7728 u44 44),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z35,Z3864,Z35,Z35⟩,⟨Z1051,Z4995,Z1051,Z1051⟩,⟨(R u7 Z1993 7),(R Z5728 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2866 127),Z7273,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4154 u84 84) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2212 u44 44),(R (R Z6311 u28 28) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3255 127),(R (R Z7448 u28 28) u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),(R Z4343 u91 91),(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨(R u126 Z1542 126),(R Z5380 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 Z2443 127),Z6923,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3456,(R Z7595 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4578 u56 56) u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1770,(R (R Z5548 u56 56) u120 120),Z1770,Z1770⟩,⟨Z2651,(R Z7077 u80 80),Z2651,Z2651⟩,⟨Z3651,(R Z7783 u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4051 u84 84),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1079,(R Z5025 u107 107),Z1079,Z1079⟩,⟨Z2032,Z5766,Z2032,Z2032⟩,⟨(R u121 Z2957 121),Z7315,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4210 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5244 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2316,(R Z6479 u44 44),Z2316,Z2316⟩,⟨Z3319,(R Z7491 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z632,(R Z4387 u107 107),Z632,Z632⟩,⟨(R u127 Z1583 127),(R (R Z5420 u91 91) u102 102),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2497,Z6959,Z2497,Z2497⟩,⟨Z3506,Z7636,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4638 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),Z5596,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2676,Z7121,Z2676,Z2676⟩,⟨Z3708,(R Z7849 u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z267,Z4076,Z267,Z267⟩,⟨Z1106,(R (R Z5074 u84 84) u90 90),Z1106,Z1106⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R (R Z5811 u56 56) u107 107) u120 120),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u121 Z3046 121),(R Z7356 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4266 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5304 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2348,Z6655,Z2348,Z2348⟩,⟨Z3357,Z7520,Z3357,Z3357⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4459 u56 56) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1650,(R (R Z5460 u91 91) u102 102),Z1650,Z1650⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6998 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3563,(R (R Z7693 u28 28) u44 44),Z3563,Z3563⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4723 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1861,(R (R Z5644 u56 56) u120 120),Z1861,Z1861⟩,⟨Z2744,Z7164,Z2744,Z2744⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),(R Z4964 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1940,(R (R Z5702 u56 56) u120 120),Z1940,Z1940⟩,⟨(R u126 Z2807 126),Z7222,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4114,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R (R Z5141 u84 84) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u98 Z2164 98),Z6075,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u126 Z3201 126),(R Z7416 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z493,(R Z4319 u91 91),Z493,Z493⟩,⟨Z1484,(R Z5353 u90 90),Z1484,Z1484⟩,⟨Z2403,(R Z6897 u44 44),Z2403,Z2403⟩,⟨Z3425,Z7581,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4542 u56 56) u102 102) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,(R Z7058 u28 28),Z2635,Z2635⟩,⟨Z3614,(R Z7749 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1058,(R Z5002 u102 102),Z1058,Z1058⟩,⟨(R u71 Z2007 71),(R Z5734 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2938 57),(R Z7283 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4162 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R (R Z5197 u90 90) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2283 76),Z6359,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7469 u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z599,(R (R (R Z4358 u56 56) u91 91) u120 120),Z599,Z599⟩,⟨Z1554,(R (R Z5388 u90 90) u107 107),Z1554,Z1554⟩,⟨Z2463,Z6930,Z2463,Z2463⟩,⟨Z3471,Z7613,Z3471,Z3471⟩⟩,⟨⟨(R Z779 u12 12),(R Z4590 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1777,Z5559,Z1777,Z1777⟩,⟨Z2657,Z7089,Z2657,Z2657⟩,⟨Z3663,(R Z7791 u44 44),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u12 12),(R Z4058 u90 90),(R (R u4 (R Z165 u3 3) 4) u12 12),(R (R u4 (R Z165 u3 3) 4) u12 12)⟩,⟨Z1086,Z5038,Z1086,Z1086⟩,⟨Z2048,(R (R Z5780 u56 56) u120 120),Z2048,Z2048⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7329,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z4223,(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1235,(R (R (R Z5265 u56 56) u102 102) u120 120),Z1235,Z1235⟩,⟨Z2323,(R Z6543 u28 28),Z2323,Z2323⟩,⟨Z3324,(R Z7497 u44 44),Z3324,Z3324⟩⟩,⟨⟨Z646,Z4406,Z646,Z646⟩,⟨(R u127 Z1595 127),(R Z5424 u91 91),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2504 u80 80),Z6966,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3521,(R Z7646 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z851 65),Z4660,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1828 4),(R Z5603 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u114 Z2694 114),(R Z7132 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3715⟩⟩,⟨⟨⟨Z284,Z4083,Z284,Z284⟩,⟨Z1113,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1113,Z1113⟩,⟨(R u57 Z2091 57),Z5821,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7367,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4274 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1362 u28 28),(R (R Z5313 u90 90) u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 Z2358 62),(R Z6675 u44 44),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3375,(R (R Z7527 u28 28) u44 44),Z3375,Z3375⟩⟩,⟨⟨Z685,Z4482,Z685,Z685⟩,⟨(R Z1656 u80 80),(R Z5466 u91 91),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2551 121),Z7016,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3569,Z7699,Z3569,Z3569⟩⟩,⟨⟨Z926,(R Z4917 u84 84),Z926,Z926⟩,⟨Z1876,(R Z5655 u102 102),Z1876,Z1876⟩,⟨Z2755,(R Z7178 u28 28),Z2755,Z2755⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35711 ok35711)
