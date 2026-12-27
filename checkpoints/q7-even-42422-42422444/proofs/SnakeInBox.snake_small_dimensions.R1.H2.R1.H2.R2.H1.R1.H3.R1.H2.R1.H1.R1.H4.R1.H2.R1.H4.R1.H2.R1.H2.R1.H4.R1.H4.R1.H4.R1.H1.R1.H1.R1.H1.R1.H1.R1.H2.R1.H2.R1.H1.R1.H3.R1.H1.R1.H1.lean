import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s36939 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 972878683709308936) (lf 57349)) (node (lf 125355869642884) (lf 1008900880973791256) (lf 1071984267011932264) (lf 125355869642884)) (node (lf 57730333745161) (lf 1144008871808516140) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234498250) (lf 134699301781512) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 9740205143287027277830) (lf 9328558104) (lf 101164465569804) (lf 9740205143287027277830)) (node (lf 3154468903) (lf 1144037459110920216) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 918834385582129206) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 1130534358420930582) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 94563637493771) (lf 8560036930209727168534) (lf 1204243)) (node (lf 16644571321) (lf 126455380754476) (lf 16644571321) (lf 16644571321)) (node (lf 745557) (lf 1026926274868363328) (lf 745557) (lf 745557)) (node (lf 9445881521099197104318) (lf 1130514568956166192) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 85232590957989897410068490) (lf 1144026463994478603) (lf 101166210482214) (lf 85232590957989897410068490)) (node (lf 141300197695665) (lf 128656551526476) (lf 141300197695665) (lf 141300197695665)) (node (lf 125909316706469) (lf 1035953265466703956) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260711) (lf 6272523563778688778248) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597573) (lf 3457383) (lf 1044909887320539144) (lf 1597573)) (node (lf 58827026571307) (lf 100061195714584) (lf 1044953867785797702) (lf 58827026571307)) (node (lf 99740291179273090748661770) (lf 102260219002932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927727) (lf 1130488178260787212) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 139647037456408) (lf 828747003763834900) (lf 1155085)) (node (lf 12886352016) (lf 136349911810076) (lf 12886352016) (lf 12886352016)) (node (lf 12544182333624451366932) (lf 1035927976699183158) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1693419988264484952) (lf 1103478676735262756) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 7748434236364146507923) (lf 125351036878859) (lf 882787995705966614) (lf 7748434236364146507923)) (node (lf 9224218816401005428890) (lf 16643981364) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909938767) (lf 1117002666804412488) (lf 52232909938767) (lf 52232909938767)) (node (lf 3318163) (lf 134705074077790) (lf 3318163) (lf 3318163))) (node (node (lf 12684861581) (lf 139647037456470) (lf 7969876238833885413418) (lf 12684861581)) (node (lf 1613893) (lf 15301640282) (lf 1613893) (lf 1613893)) (node (lf 65427854647335) (lf 1035951066443415638) (lf 65427854647335) (lf 65427854647335)) (node (lf 3309873) (lf 7231790284410349322248) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 3424627) (lf 7231790286609372577804) (lf 4630585349)) (node (lf 1053944578863022218) (lf 1116998268757737496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 42336231399437) (lf 126450682986548) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944145) (lf 1130485979774369812) (lf 7449944145) (lf 7449944145))) (node (node (lf 7526974222789667537028) (lf 11543830572) (lf 101165002440724) (lf 7526974222789667537028)) (node (lf 30239992635415) (lf 1144000075715215388) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603545) (lf 918836584202731578) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445854496202495295672) (lf 1130500274633703462) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10000416900) (lf 102260219002891) (lf 765696604417376282) (lf 10000416900)) (node (lf 69823216705591) (lf 112162668904506) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338129) (lf 9371999941716876279880) (lf 6510338129) (lf 6510338129)) (node (lf 3260685) (lf 1130522266879852612) (lf 3260685) (lf 3260685))) (node (node (lf 15033958544) (lf 1144039658134208523) (lf 972874282441506864) (lf 15033958544)) (node (lf 918844288368394372) (lf 136355146301546) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 1053968763756265562) (lf 1908841) (lf 1908841)) (node (lf 3309887) (lf 828747002958528520) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 828753600296828940) (lf 13221798021)) (node (lf 103915460059277) (lf 126450682986520) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214727) (lf 1117021358502264884) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 1130531059751780372) (lf 2007219) (lf 2007219))) (node (node (lf 1695883) (lf 1106006) (lf 972858889278717972) (lf 1695883)) (node (lf 105015642742935) (lf 1144000075715477532) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426767385) (lf 9371981919621785370682) (lf 66526426767385) (lf 66526426767385)) (node (lf 1720444884563640414) (lf 138001058709546) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 100065692762246) (lf 1008916276754251848) (lf 8560081973902582349860) (lf 100065692762246)) (node (lf 139650796044470) (lf 136352327729216) (lf 139650796044470) (lf 139650796044470)) (node (lf 15369789603) (lf 123151745466452) (lf 15369789603) (lf 15369789603)) (node (lf 3293463) (lf 138003608223824) (lf 3293463) (lf 3293463))) (node (node (lf 1351717) (lf 426008) (lf 118759604551750) (lf 1351717)) (node (lf 40136939708425) (lf 900814489111822380) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080093896) (lf 1103463281693196296) (lf 136355080093896) (lf 136355080093896)) (node (lf 3293511) (lf 828755799051681800) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548869) (lf 3391835) (lf 855758700689211400) (lf 548869)) (node (lf 10846928735012479320070) (lf 102258474123288) (lf 8781695118660283990078) (lf 10846928735012479320070)) (node (lf 128106595131529) (lf 1053936877918961708) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726117) (lf 134699301863432) (lf 15906726117) (lf 15906726117))) (node (node (lf 109960357789828) (lf 109960223064088) (lf 1044936278015803404) (lf 109960357789828)) (node (lf 7449468967) (lf 94568469331996) (lf 7449468967) (lf 7449468967)) (node (lf 5839151123) (lf 1008906378532257846) (lf 5839151123) (lf 5839151123)) (node (lf 8523800663) (lf 1130500273828397082) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812127763) (lf 1144008871808172043) (lf 792716002487304214) (lf 1812127763)) (node (lf 1414164371814629418) (lf 12214255668) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 794701) (lf 9371954901322555981888) (lf 794701) (lf 794701)) (node (lf 17249067201) (lf 1130525564072607792) (lf 17249067201) (lf 17249067201))) (node (node (lf 837755303000948874) (lf 9328869460) (lf 1071957877524906022) (lf 837755303000948874)) (node (lf 1597507) (lf 15033172052) (lf 1597507) (lf 1597507)) (node (lf 130307497435301) (lf 1117019159478976596) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195179) (lf 7231754255613330292744) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597575) (lf 3457387) (lf 1071931485487497224) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 1026920777309929496) (lf 1044953867785797712) (lf 90067113590792198824411146)) (node (lf 129206509478091) (lf 1008911876090232884) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826438291535) (lf 1103478675124649996) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81000834017446539126980612) (lf 85771235524636) (lf 738671708118220820) (lf 81000834017446539126980612)) (node (lf 3557187603) (lf 7527046286976412385308) (lf 3557187603) (lf 3557187603)) (node (lf 52232641470535) (lf 9371954895824997842998) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303956299993) (lf 1103489671851704356) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 29139004497941) (lf 837769590141796363) (lf 999881586957139990) (lf 29139004497941)) (node (lf 12685107357) (lf 109963377180726) (lf 12685107357) (lf 12685107357)) (node (lf 105784551419033653416149022) (lf 1053952271081717832) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3482023) (lf 138004682702958) (lf 3482023) (lf 3482023))) (node (node (lf 6375596059) (lf 125351037190155) (lf 882806693846089776) (lf 6375596059)) (node (lf 55531042054213) (lf 17046683738) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643239) (lf 1117018059967332438) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473717) (lf 7969660047360073564168) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 7969660049559096819724) (lf 2483200005)) (node (lf 24741897609229) (lf 1008916274136809496) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 6040502324) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317522337872) (lf 1103478675661520916) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 253969) (lf 12214919222) (lf 999900282278887444) (lf 253969)) (node (lf 11437512780695877238806) (lf 837755298638151708) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882121) (lf 102260621869114) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105595) (lf 1103489671985922086) (lf 2105595) (lf 2105595))) (node (node (lf 30238247673875) (lf 1026922976333217803) (lf 999900282681540634) (lf 30238247673875)) (node (lf 96114251527134608856891438) (lf 126456320278586) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 15101321433) (lf 1035940071327039564) (lf 15101321433) (lf 15101321433)) (node (lf 3211535) (lf 16442327110) (lf 3211535) (lf 3211535))) (node (node (lf 2886000675) (lf 774704900767711256) (lf 882809992917844030) (lf 2886000675)) (node (lf 1026932878649892996) (lf 94564040212524) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047274569) (lf 1144050653250650202) (lf 7047274569) (lf 7047274569)) (node (lf 3440961) (lf 6493992579054663139336) (lf 3440961) (lf 3440961)))) (node (node (node (lf 319495) (lf 9059893259) (lf 765688907164893196) (lf 319495)) (node (lf 103915460010125) (lf 6040502296) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 837769592020877366) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 1130494776001740822) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 15301959780) (lf 8560262109091584475156) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 8634112140179386712092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034163400) (lf 918839882737614912) (lf 15034163400) (lf 15034163400)) (node (lf 141304358953199) (lf 1130514568553513002) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 48929945329673) (lf 1053952273028038728) (lf 1044936279626416164) (lf 48929945329673)) (node (lf 21475369008) (lf 13422477384) (lf 21475369008) (lf 21475369008)) (node (lf 15772442787) (lf 136347495612500) (lf 15772442787) (lf 15772442787)) (node (lf 3162395) (lf 138004682096720) (lf 3162395) (lf 3162395))) (node (node (lf 55528894341157) (lf 688152) (lf 111063023091786) (lf 55528894341157)) (node (lf 57730333745223) (lf 918828888023990316) (lf 57730333745223) (lf 57730333745223)) (node (lf 58830516477995) (lf 1103472077786349576) (lf 58830516477995) (lf 58830516477995)) (node (lf 3195211) (lf 8560054936911655288840) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286739) (lf 3342687) (lf 7453367386077380771848) (lf 286739)) (node (lf 88859811120685952352403462) (lf 6040223768) (lf 972885277557784644) (lf 88859811120685952352403462)) (node (lf 127556839309448) (lf 9371954890327439704108) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906676909) (lf 1130525561388253192) (lf 15906676909) (lf 15906676909))) (node (node (lf 106507) (lf 5637341195) (lf 8781559983183671934988) (lf 106507)) (node (lf 4362477613) (lf 105563585773596) (lf 4362477613) (lf 4362477613)) (node (lf 14161559698) (lf 1116992771199762486) (lf 14161559698) (lf 14161559698)) (node (lf 7986667575) (lf 137999044624410) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 109960223064116) (lf 101165136658454) (lf 10403094675)) (node (lf 105016045559979) (lf 13690830900) (lf 105016045559979) (lf 105016045559979)) (node (lf 630813) (lf 918844280784126024) (lf 630813) (lf 630813)) (node (lf 1157564758855778496) (lf 138001461477438) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1946378253) (lf 136348502523988) (lf 972868784883367974) (lf 1946378253)) (node (lf 6644342851) (lf 16643981396) (lf 6644342851) (lf 6644342851)) (node (lf 9003074083391570215076) (lf 1144050653250650196) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375405) (lf 7969624018563054534664) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3375473) (lf 5534689831825006821388) (lf 1335443)) (node (lf 102815948431523) (lf 102260219002904) (lf 102815948431523) (lf 102815948431523)) (node (lf 1053955576194228362) (lf 109957203165236) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 140203773485263) (lf 134699570216972) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 95118293082253) (lf 85767544340491) (lf 6494019607249497178132) (lf 95118293082253)) (node (lf 12282388627) (lf 819740897712701468) (lf 12282388627) (lf 12282388627)) (node (lf 65427317907479) (lf 9150639002936354357302) (lf 65427317907479) (lf 65427317907479)) (node (lf 141303956185305) (lf 137999715794980) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 46732801155093) (lf 100064886947894) (lf 1044917583902015510) (lf 46732801155093)) (node (lf 864795044787617948) (lf 12214550582) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 140202833862863) (lf 1053952271081750600) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211529) (lf 134702925742142) (lf 3211529) (lf 3211529))) (node (node (lf 12953297041) (lf 136347495645195) (lf 1044936280431722544) (lf 12953297041)) (node (lf 112713432342723) (lf 139653010145376) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143526567) (lf 1026943867054456922) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424567) (lf 828744803935240200) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3473785) (lf 6051207673089068548108) (lf 10000343173)) (node (lf 1351104630041640972) (lf 112156226453528) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129756131049612) (lf 125351037190196) (lf 129756131049612) (lf 129756131049612)) (node (lf 974899) (lf 1130507970007253012) (lf 974899) (lf 974899))) (node (node (lf 385031) (lf 12886007872) (lf 882786895523250196) (lf 385031)) (node (lf 105015777091751) (lf 918820091930968092) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 1008908577555529786) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105581) (lf 1130514568285077542) (lf 2105581) (lf 2105581))) (node (node (lf 84022336846697872777953286) (lf 918839882200645643) (lf 828755800930730020) (lf 84022336846697872777953286)) (node (lf 106115691405495) (lf 112163071557696) (lf 106115691405495) (lf 106115691405495)) (node (lf 1859683) (lf 112156226535500) (lf 1859683) (lf 1859683)) (node (lf 3326223) (lf 134706147213382) (lf 3326223) (lf 3326223))) (node (node (lf 11476967587) (lf 85767544340504) (lf 1071961177267748926) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 8264961094718503436332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032777) (lf 9372063005305799114848) (lf 8121032777) (lf 8121032777)) (node (lf 3178821) (lf 738665111048454152) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 112159246352395) (lf 8560054939110678544396) (lf 1368199)) (node (lf 8707655931444491223180) (lf 128649974693912) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845519) (lf 7527136373262611120182) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 138001058545686) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 15704612970) (lf 693636810684973078) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 105564659515436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087627) (lf 1035933474257272896) (lf 6376087627) (lf 6376087627)) (node (lf 141304358756543) (lf 1130534359763107882) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1269787) (lf 112155823800331) (lf 972867685371740196) (lf 1269787)) (node (lf 12953575609) (lf 128656283091016) (lf 12953575609) (lf 12953575609)) (node (lf 1603338648727339076) (lf 126450683035732) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3293467) (lf 1103509466953613406) (lf 3293467) (lf 3293467))) (node (node (lf 10773348923200854310916) (lf 15301640216) (lf 122058139484240) (lf 10773348923200854310916)) (node (lf 57729796874309) (lf 1026915279752036396) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630361895557480490) (lf 1130496974085505032) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3178833) (lf 792708306576998408) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1106053) (lf 3424613) (lf 909801896486158344) (lf 1106053)) (node (lf 1035927981061849222) (lf 136347495333912) (lf 1071967769371164742) (lf 1035927981061849222)) (node (lf 1663051) (lf 100061329932340) (lf 1663051) (lf 1663051)) (node (lf 7449960551) (lf 1130534357481406472) (lf 7449960551) (lf 7449960551))) (node (node (lf 1155211) (lf 125351036649483) (lf 6272568606372032331796) (lf 1155211)) (node (lf 105564995944592) (lf 10469720092) (lf 105564995944592) (lf 105564995944592)) (node (lf 5973385285) (lf 1116992771199778870) (lf 5973385285) (lf 5973385285)) (node (lf 17114783975) (lf 1130534358689366042) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013723795) (lf 9328820276) (lf 1044936278686892054) (lf 12013723795)) (node (lf 102816351084699) (lf 15033172020) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034767) (lf 109957203263560) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227907) (lf 138002266783818) (lf 3227907) (lf 3227907))) (node (node (lf 12684861595) (lf 125353386082390) (lf 792726997603581994) (lf 12684861595)) (node (lf 14161584323) (lf 15435874390) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 128649974726742) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522861) (lf 6124985639985762959368) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1089541) (lf 3482023) (lf 6272559594774731063308) (lf 1089541)) (node (lf 837764100167843978) (lf 105558753935384) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388921925) (lf 5772050484) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407344877774) (lf 137998105182220) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 112710479093893) (lf 85771235835932) (lf 7969786154746709934100) (lf 112710479093893)) (node (lf 169328347856916) (lf 85767947190300) (lf 169328347856916) (lf 169328347856916)) (node (lf 1777753) (lf 864793389076840506) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 1130534359360454692) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 83418980732527781374738436) (lf 1008906381149601846) (lf 828753601236353050) (lf 83418980732527781374738436)) (node (lf 35738356211743) (lf 128655075131446) (lf 35738356211743) (lf 35738356211743)) (node (lf 139653010940110) (lf 9150611991234194735176) (lf 139653010940110) (lf 139653010940110)) (node (lf 3326217) (lf 1130534361105285182) (lf 3326217) (lf 3326217))) (node (node (lf 12886179984) (lf 1026943867054456843) (lf 7969876242132420296752) (lf 12886179984)) (node (lf 112713432342661) (lf 139653278580836) (lf 112713432342661) (lf 112713432342661)) (node (lf 1071984270166999206) (lf 1144037459110920282) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3473723) (lf 675614716265152520) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 675616915288408076) (lf 11074117765)) (node (lf 130304007577771) (lf 5772050456) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465227) (lf 139646433181748) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 134700107169812) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81605370723245044590002182) (lf 13422911560) (lf 999880487445512212) (lf 81605370723245044590002182)) (node (lf 135802102669479) (lf 1026906483659014172) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865689) (lf 1035930175722438714) (lf 66526426865689) (lf 66526426865689)) (node (lf 1941693) (lf 1103509463195516966) (lf 1941693) (lf 1941693))) (node (node (lf 100065692762246) (lf 109960223162440) (lf 828759099465662500) (lf 100065692762246)) (node (lf 105565935583414) (lf 123158187999296) (lf 105565935583414) (lf 105565935583414)) (node (lf 7181459523) (lf 1117004865827717196) (lf 7181459523) (lf 7181459523)) (node (lf 3162391) (lf 1130525565817438282) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 1035913683047514136) (lf 972885284000301124) (lf 12013854883)) (node (lf 1646665) (lf 8633913990591875072044) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 9372063008604333998182) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162439) (lf 747672310303211528) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9739988966106397196292) (lf 85771235328024) (lf 7969786150348663422988) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 125351037190168) (lf 3288719403) (lf 3288719403)) (node (lf 6510223437) (lf 8633941017687197483062) (lf 6510223437) (lf 6510223437)) (node (lf 2040053) (lf 1130514567211335702) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 17046757502) (lf 738672807629848598) (lf 11879456909)) (node (lf 136352328261814) (lf 11543429164) (lf 136352328261814) (lf 136352328261814)) (node (lf 6107521051) (lf 105559156768832) (lf 6107521051) (lf 6107521051)) (node (lf 140203773386943) (lf 1103489672657010736) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 50031738707987) (lf 112156226453515) (lf 855785095410728998) (lf 50031738707987)) (node (lf 106115557171377) (lf 13690945612) (lf 106115557171377) (lf 106115557171377)) (node (lf 1603338648727093284) (lf 1026943867054456916) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3309861) (lf 5460866824533992112136) (lf 3309861) (lf 3309861))) (node (node (lf 125355869642914) (lf 94561490010136) (lf 1044953873154637912) (lf 125355869642914)) (node (lf 57729259970569) (lf 1144008871808499756) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411962059) (lf 138001058430984) (lf 131407411962059) (lf 131407411962059)) (node (lf 3277139) (lf 882806691161735176) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 999900281473581064) (lf 90117)) (node (lf 1368103) (lf 1053936877918584856) (lf 104458973921342) (lf 1368103)) (node (lf 99135754527523827993837576) (lf 1008900880974168108) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9224444023324234498218) (lf 137997836664840) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 79174032212100) (lf 100064618266648) (lf 909828289194442764) (lf 79174032212100)) (node (lf 4228243499) (lf 1035953265466703896) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 9371864823832450269238) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 1130493676758532122) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 94564040146955) (lf 6494019608349008805910) (lf 1543675923)) (node (lf 1531963) (lf 128654404042796) (lf 1531963) (lf 1531963)) (node (lf 745549) (lf 1053947873035239488) (lf 745549) (lf 745549)) (node (lf 9408965512754617893054) (lf 134701986218032) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 102814874558611) (lf 9060401236) (lf 972878685722574886) (lf 102814874558611)) (node (lf 17248559289) (lf 136353133035596) (lf 17248559289) (lf 17248559289)) (node (lf 130307766132933) (lf 1117018059967332436) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309863) (lf 6493884492663606050824) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138823) (lf 3359083) (lf 1071931485487415304) (lf 1138823)) (node (lf 58826892337187) (lf 100061329932312) (lf 1071975465952673862) (lf 58826892337187)) (node (lf 99740291233317385855918090) (lf 1008908577555300404) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523735087) (lf 1130493675819008012) (lf 8523735087) (lf 8523735087))) (node (node (lf 42334217805837) (lf 10470088732) (lf 6272631656766815633428) (lf 42334217805837)) (node (lf 1466419) (lf 139648446742556) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 1053942375477100598) (lf 52232775721031) (lf 52232775721031)) (node (lf 206716307161192) (lf 1130500274499485732) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1220629) (lf 126452897726516) (lf 909809593067552790) (lf 1220629)) (node (lf 9224227823600260169882) (lf 17046683700) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 1144024264971288648) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326211) (lf 138003608961118) (lf 3326211) (lf 3326211))) (node (node (lf 846763051944411276) (lf 139646433148939) (lf 972870983906541610) (lf 846763051944411276)) (node (lf 55530236715075) (lf 15435874394) (lf 55530236715075) (lf 55530236715075)) (node (lf 108203214782563847118798918) (lf 1117015860944044118) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375413) (lf 666607516339306504) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409392645) (lf 3473779) (lf 666609715362562060) (lf 1409392645)) (node (lf 1417261) (lf 1144019866924613656) (lf 1417261) (lf 1417261)) (node (lf 5436448837) (lf 128649974677556) (lf 5436448837) (lf 5436448837)) (node (lf 7449944113) (lf 1103473178103300116) (lf 7449944113) (lf 7449944113))) (node (node (lf 7527046280383705464964) (lf 11543863340) (lf 909828289731313684) (lf 7527046280383705464964)) (node (lf 34638307581975) (lf 7527091322972686172188) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 918836584605384762) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089211) (lf 134702523793446) (lf 2089211) (lf 2089211))) (node (node (lf 85771907383428) (lf 102263910203450) (lf 7969759136447480545306) (lf 85771907383428)) (node (lf 69823216705583) (lf 12482936890) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018385) (lf 112156226519116) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293453) (lf 1103512763743715396) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 1144040757645852683) (lf 1044931877553176624) (lf 1335331)) (node (lf 8412634141899923931268) (lf 139653681234026) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274597) (lf 1144040757645852762) (lf 7047274597) (lf 7047274597)) (node (lf 3350935) (lf 693629114103578632) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3441023) (lf 7969741114352389636108) (lf 1105927)) (node (lf 130303739125901) (lf 128649974677528) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 7379535399074901999670) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 1130534358286712852) (lf 2056439) (lf 2056439))) (node (node (lf 1695879) (lf 704523) (lf 999880487445594132) (lf 1695879)) (node (lf 135802505322663) (lf 85767947468828) (lf 135802505322663) (lf 135802505322663)) (node (lf 103971162662587912732344344) (lf 9371999934020294885434) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1720444884563640382) (lf 1130507971483648042) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 13745439023113) (lf 1026930675263766600) (lf 101166076182564) (lf 13745439023113)) (node (lf 1581121) (lf 139650862661696) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 125351037157460) (lf 15772475619) (lf 15772475619)) (node (lf 3326231) (lf 134705744511056) (lf 3326231) (lf 3326231))) (node (node (lf 29140078338083) (lf 12482723864) (lf 122058139484230) (lf 29140078338083)) (node (lf 48933703852103) (lf 900814489246040108) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355080077512) (lf 1130484879457419272) (lf 136355080077512) (lf 136355080077512)) (node (lf 3342663) (lf 7231889363602151653384) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3178845) (lf 7969849198544423469064) (lf 155659)) (node (lf 10847144907794593103878) (lf 109955995041816) (lf 107757508804676) (lf 10847144907794593103878)) (node (lf 128107668906121) (lf 1116987273641672748) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726093) (lf 137997836746760) (lf 15906726093) (lf 15906726093))) (node (node (lf 109960827576454) (lf 109955994812427) (lf 76971183226892) (lf 109960827576454)) (node (lf 7449600047) (lf 10469408796) (lf 7449600047) (lf 7449600047)) (node (lf 6107586627) (lf 1026920777310175286) (lf 6107586627) (lf 6107586627)) (node (lf 8523800631) (lf 138001058578458) (lf 8523800631) (lf 8523800631))) (node (node (lf 3422740499) (lf 100064618266676) (lf 792716003158392854) (lf 3422740499)) (node (lf 1414164371814629402) (lf 12482723892) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794653) (lf 9371981922920320254016) (lf 794653) (lf 794653)) (node (lf 17249018081) (lf 1103509463866605616) (lf 17249018081) (lf 17249018081))) (node (node (lf 102264984453258) (lf 125351037141003) (lf 91264834388006) (lf 102264984453258)) (node (lf 4765294659) (lf 15301640276) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 1144040757645852756) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244331) (lf 630578719320277000) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204363) (lf 3539307) (lf 8191327221019652587528) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 1116992771199516696) (lf 1071975465952673872) (lf 90068884478223274941366282)) (node (lf 129206375243971) (lf 1026926274868150324) (lf 129206375243971) (lf 129206375243971)) (node (lf 110621361574202983892762670) (lf 1130500272888872972) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 81000834017453136398098442) (lf 819740903416971292) (lf 7969732111551181389844) (lf 81000834017453136398098442)) (node (lf 3959873587) (lf 774704903452196892) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470487) (lf 8486529194683838267446) (lf 52232641470487) (lf 52232641470487)) (node (lf 141303956299961) (lf 134701180829732) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 46731190542357) (lf 900819990092513334) (lf 1044917583901933590) (lf 46731190542357)) (node (lf 12953559213) (lf 112162400469046) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424664121374) (lf 1117002666804428872) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3514795) (lf 1130511271360757822) (lf 3514795) (lf 3514795))) (node (node (lf 4228112407) (lf 125353654517850) (lf 101166881488944) (lf 4228112407)) (node (lf 55531042086981) (lf 125359358771296) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726957799) (lf 1144039658134208598) (lf 135805726957799) (lf 135805726957799)) (node (lf 3522869) (lf 8191020976244990836744) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 8191020978444014092300) (lf 4630683653)) (node (lf 26941055082509) (lf 1053952271081603096) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 123151745466420) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317522337840) (lf 1130500273425743892) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 253963) (lf 12214255627) (lf 1044936278552674324) (lf 253963)) (node (lf 105015777091763) (lf 864776895999770652) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106505241) (lf 1008908577555513402) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056429) (lf 134701315047462) (lf 2056429) (lf 2056429))) (node (node (lf 30238650343447) (lf 1035930177937129530) (lf 1044936278955327514) (lf 30238650343447)) (node (lf 96114251527134608856825886) (lf 128655343566906) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 17248821471) (lf 1053954470104957004) (lf 17248821471) (lf 17248821471)) (node (lf 3244303) (lf 16844980294) (lf 3244303) (lf 3244303))) (node (node (lf 3422871587) (lf 819740897712504856) (lf 104465953243198) (lf 3422871587)) (node (lf 56630151028807) (lf 1008900880973856812) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121032805) (lf 9150612004428334268512) (lf 8121032805) (lf 8121032805)) (node (lf 3473729) (lf 828752500516749320) (lf 3473729) (lf 3473729)))) (node (node (node (lf 581639) (lf 1105931) (lf 7453250294686092181516) (lf 581639)) (node (lf 130303739076749) (lf 123151745466392) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 837769592289312822) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 1130496975025029142) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 15436144742) (lf 8781623037976501747732) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 11543150636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16644833497) (lf 918839883140268096) (lf 16644833497) (lf 16644833497)) (node (lf 141304358953183) (lf 138000118448170) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1261056275853262868) (lf 1117002667811340360) (lf 855774093852000292) (lf 1261056275853262868)) (node (lf 106115691421881) (lf 13422510152) (lf 106115691421881) (lf 106115691421881)) (node (lf 8634112179769926238370) (lf 139646433149012) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195163) (lf 1130525566756962392) (lf 3195163) (lf 3195163))) (node (node (lf 55528357404677) (lf 704536) (lf 972888582535184458) (lf 55528357404677)) (node (lf 48933166964745) (lf 94563772039212) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545429098570) (lf 1130493675550572552) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3244363) (lf 828759097586614280) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 882780299124572168) (lf 548883)) (node (lf 127005875298467) (lf 123151745187864) (lf 999906875724660804) (lf 127005875298467)) (node (lf 1044953874296242312) (lf 9150620983040286703660) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906480301) (lf 1103509461182251016) (lf 15906480301) (lf 15906480301))) (node (node (lf 221195) (lf 9328820248) (lf 972854491232206860) (lf 221195)) (node (lf 4362477585) (lf 112160655638556) (lf 4362477585) (lf 4362477585)) (node (lf 48933972369429) (lf 1144014369366638646) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114800375) (lf 1130514567479771162) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013707411) (lf 5637570567) (lf 101165136740374) (lf 12013707411)) (node (lf 105016045559963) (lf 688180) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839366270349736509468) (lf 918844281186779208) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3162371) (lf 134703329247300) (lf 3162371) (lf 3162371))) (node (node (lf 1946329101) (lf 136347495596043) (lf 8560262118987189125158) (lf 1946329101)) (node (lf 5033746499) (lf 17046683732) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041038983332) (lf 123151745499222) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391789) (lf 8559919828922833928200) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3408241) (lf 5682263784414951669772) (lf 1597587)) (node (lf 129204227498147) (lf 102260353220632) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053954476615417994) (lf 112155823800372) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203773452495) (lf 137998105100300) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112710479126669) (lf 85771235786780) (lf 828755799856988180) (lf 112710479126669)) (node (lf 12550824099) (lf 864776894657495068) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 9371999931821271629878) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956185273) (lf 1130525563267301412) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46732801187861) (lf 100064618528822) (lf 8560262110191096102934) (lf 46732801187861)) (node (lf 1564735) (lf 123157516910646) (lf 1564735) (lf 1564735)) (node (lf 15034212558) (lf 1144024264971337800) (lf 15034212558) (lf 15034212558)) (node (lf 3227913) (lf 138001460625470) (lf 3227913) (lf 3227913))) (node (node (lf 15100780689) (lf 139647037456474) (lf 1071957878195994672) (lf 15100780689)) (node (lf 125907571876035) (lf 126459138850916) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726941351) (lf 1035951066443415642) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359035) (lf 7010438362724686807048) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3506553) (lf 6272568601973985820684) (lf 11074084997)) (node (lf 1351106279510409228) (lf 1008918473160097816) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1062962225558880396) (lf 126450683035700) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811091) (lf 134700107087892) (lf 811091) (lf 811091))) (node (node (lf 385055) (lf 12885426187) (lf 882786896194338836) (lf 385055)) (node (lf 105015777091735) (lf 85767679016988) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332377) (lf 1144016568389910586) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105533) (lf 134701315129382) (lf 2105533) (lf 2105533))) (node (node (lf 84023517438318590189256710) (lf 105562176667712) (lf 765702101304426532) (lf 84023517438318590189256710)) (node (lf 140200686117051) (lf 12885590080) (lf 140200686117051) (lf 140200686117051)) (node (lf 6913040483) (lf 1008918473160212556) (lf 6913040483) (lf 6913040483)) (node (lf 3195157) (lf 138004682096710) (lf 3195157) (lf 3195157))) (node (node (lf 12013838499) (lf 85767678558232) (lf 107764488126532) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 7527109346167288709164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835916005) (lf 9150621013826612281444) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195205) (lf 7969732104954111623176) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 9060384779) (lf 828759097855049740) (lf 1122313)) (node (lf 8707709976289488486540) (lf 136347495612440) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130856783569098) (lf 864791189650931766) (lf 130856783569098) (lf 130856783569098)) (node (lf 1859763) (lf 1130507970141470742) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 16644104312) (lf 6272631657866327261206) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 109962706092076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087579) (lf 1053947873035190336) (lf 6376087579) (lf 6376087579)) (node (lf 140204310388959) (lf 134702523875376) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 50031738724379) (lf 112159514853452) (lf 8560289139485441769508) (lf 50031738724379)) (node (lf 12953575601) (lf 136352864600136) (lf 12953575601) (lf 12953575601)) (node (lf 1603338648727339044) (lf 128649974726740) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3326235) (lf 1130534363252768862) (lf 3326235) (lf 3326235))) (node (node (lf 125905692565667) (lf 15435874328) (lf 127555697705040) (lf 125905692565667)) (node (lf 44535120437257) (lf 1035922479140995116) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407546245323) (lf 1103478674856214536) (lf 131407546245323) (lf 131407546245323)) (node (lf 3211601) (lf 7969786148149640167432) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 74772159971336) (lf 1138821)) (node (lf 126456052375686) (lf 139646432870424) (lf 118753162035270) (lf 126456052375686)) (node (lf 58829979623499) (lf 100061598367796) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523735147) (lf 1103463281961631756) (lf 8523735147) (lf 8523735147))) (node (node (lf 1269899) (lf 126452897726488) (lf 828744804740546580) (lf 1269899)) (node (lf 12886352044) (lf 125354795368476) (lf 12886352044) (lf 12886352044)) (node (lf 5973385237) (lf 1144014369366655030) (lf 5973385237) (lf 5973385237)) (node (lf 17114783927) (lf 1103473179177041956) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161207443) (lf 9060401204) (lf 1071957876451164182) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 15301640244) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701915) (lf 1008916274136907848) (lf 69825498701915) (lf 69825498701915)) (node (lf 3252619) (lf 16443179088) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 126450683002891) (lf 7969786166841337839658) (lf 86322065875085)) (node (lf 15235326147) (lf 16643981398) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 136347495645270) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178801) (lf 6493920521460625080328) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3539313) (lf 6493920523659648335884) (lf 872488965)) (node (lf 1053936882281627786) (lf 105558888153112) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436448843) (lf 6040485940) (lf 5436448843) (lf 5436448843)) (node (lf 139654017663182) (lf 1130525561656688652) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 112711552835717) (lf 1026906483658555403) (lf 8560081965106489327636) (lf 112711552835717)) (node (lf 1387137825643986964) (lf 1026906483658752028) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348821) (lf 8633941019886220738618) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854497302812360888) (lf 1103475378334548006) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85771907383428) (lf 1026920777309929483) (lf 7231889373497756303386) (lf 85771907383428)) (node (lf 69823350956087) (lf 139650191573046) (lf 69823350956087) (lf 69823350956087)) (node (lf 17047478478) (lf 8634112164368642523208) (lf 17047478478) (lf 17047478478)) (node (lf 3178765) (lf 134703328313412) (lf 3178765) (lf 3178765))) (node (node (lf 15033663632) (lf 1053965465221333003) (lf 96762392526896) (lf 15033663632)) (node (lf 125907571875973) (lf 128658296356966) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108013067185963174) (lf 1035953265466703962) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3522875) (lf 7969669054559328321544) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 738667309400621068) (lf 13221601413)) (node (lf 103915460059301) (lf 6040485912) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465223) (lf 1144037459110920244) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 137998642053140) (lf 2023669) (lf 2023669))) (node (node (lf 1187979) (lf 1106004) (lf 1044916484390305812) (lf 1187979)) (node (lf 135802102669463) (lf 1035913683047972892) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769417) (lf 1053944574500356154) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058959936815292) (lf 1130534359494672422) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10134634630) (lf 109956800512011) (lf 792723699068698660) (lf 10134634630)) (node (lf 1144019871287689398) (lf 125357211287616) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15504023779) (lf 1144026463994593356) (lf 15504023779) (lf 15504023779)) (node (lf 3211543) (lf 1103509465611436106) (lf 3211543) (lf 3211543))) (node (node (lf 15235080355) (lf 1116978477548142616) (lf 1071964475802632260) (lf 15235080355)) (node (lf 44535120453701) (lf 9371783753541599313964) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020816129425608) (lf 9372063010803357253738) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211591) (lf 7969741112153366380552) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760533807327459983364) (lf 1105944) (lf 8560081960708442816524) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 136347495645208) (lf 3288719399) (lf 3288719399)) (node (lf 6510223433) (lf 900819986669961270) (lf 6510223433) (lf 6510223433)) (node (lf 2007269) (lf 134700241387542) (lf 2007269) (lf 2007269))) (node (node (lf 1187977) (lf 17046683659) (lf 828753600967917590) (lf 1187977)) (node (lf 136352328261814) (lf 11543461932) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 1008911876090413120) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445881521099734106334) (lf 134701986136112) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 85231410240267290920763402) (lf 112159514902604) (lf 882806693175001126) (lf 85231410240267290920763402)) (node (lf 12953559225) (lf 123158993305676) (lf 12953559225) (lf 12953559225)) (node (lf 128108474425541) (lf 1053965465221333076) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162407) (lf 5682227753418909384712) (lf 3162407) (lf 3162407))) (node (node (lf 1026915284114751620) (lf 900814488306286616) (lf 1071975470918910040) (lf 1026915284114751620)) (node (lf 57730333810761) (lf 94564040491052) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411962027) (lf 1130507969201946632) (lf 131407411962027) (lf 131407411962027)) (node (lf 3473749) (lf 101164197134344) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 1044936277747367944) (lf 155653)) (node (lf 56628540137507) (lf 1116987273641295896) (lf 1044939574134489150) (lf 56628540137507)) (node (lf 128107668906181) (lf 1026915279752085548) (lf 128107668906181) (lf 128107668906181)) (node (lf 9224444023324234301610) (lf 1103492968507588616) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 900799099506311300) (lf 102258473893899) (lf 101164465651724) (lf 900799099506311300)) (node (lf 7449468971) (lf 1117018059967332376) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 100061330178102) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 1130494776270176282) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 1026915279751708683) (lf 765694404723032086) (lf 1812111379)) (node (lf 34638576115755) (lf 136350985551916) (lf 34638576115755) (lf 34638576115755)) (node (lf 745501) (lf 1116998268757950528) (lf 745501) (lf 745501)) (node (lf 17249067257) (lf 138000521101360) (lf 17249067257) (lf 17249067257))) (node (node (lf 85772310036618) (lf 9328836692) (lf 999900283486847014) (lf 85772310036618)) (node (lf 17248559281) (lf 704596) (lf 17248559281) (lf 17248559281)) (node (lf 130307766132901) (lf 1144039658134208596) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326247) (lf 828739306377019400) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204359) (lf 3391851) (lf 972852292208951304) (lf 1204359)) (node (lf 58827831877675) (lf 100061598367768) (lf 1044957166320730182) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 105558753935412) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324327) (lf 1130494775330652172) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 80999653353768227677749252) (lf 10470121500) (lf 6493992585651732906004) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 774704901304713244) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 1116992771199811638) (lf 52232775720983) (lf 52232775720983)) (node (lf 206716307161176) (lf 134702523777060) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 29138736029715) (lf 136348502523956) (lf 82468741365782) (lf 29138736029715)) (node (lf 12953559227) (lf 102266795671606) (lf 12953559227) (lf 12953559227)) (node (lf 69825364451407) (lf 109957203279944) (lf 69825364451407) (lf 69825364451407)) (node (lf 3350935) (lf 134705745166440) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 123154362794074) (lf 972870983906623530) (lf 2080595991)) (node (lf 46734412161093) (lf 15704342618) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798886) (lf 1144037459110920278) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391797) (lf 7453151213295266594824) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3506547) (lf 7453151215494289850380) (lf 2483134469)) (node (lf 26941055131685) (lf 109956800512024) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 136347495596084) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449747505) (lf 1130494775867523092) (lf 7449747505) (lf 7449747505))) (node (node (lf 7527046286980976582794) (lf 425995) (lf 101165002522644) (lf 7527046286980976582794)) (node (lf 11437512784544503578662) (lf 819740899725983772) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769431) (lf 9371864826031473524794) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056427) (lf 138001058676774) (lf 2056427) (lf 2056427))) (node (node (lf 10470203524) (lf 102260621656075) (lf 101165405093914) (lf 10470203524)) (node (lf 69823216672799) (lf 12482986042) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510288977) (lf 1008918473160163404) (lf 6510288977) (lf 6510288977)) (node (lf 3326221) (lf 1130534361507938372) (lf 3326221) (lf 3326221))) (node (node (lf 2617548835) (lf 1144042956669141003) (lf 8781623053369664536624) (lf 2617548835)) (node (lf 1026930679425286276) (lf 837764092583641132) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755045) (lf 1117021358502264922) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375425) (lf 7969687068957837836296) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73735) (lf 3473791) (lf 828755799320117260) (lf 73735)) (node (lf 97318390243469) (lf 136347495596056) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 7527109351664846848054) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 1130488178931875862) (lf 2023651) (lf 2023651))) (node (node (lf 113259362467974) (lf 15033491552) (lf 1044916484390387732) (lf 113259362467974)) (node (lf 135802505322647) (lf 1008892084881145884) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930377) (lf 900825484228100160) (lf 136904298930377) (lf 136904298930377)) (node (lf 1720444884563509310) (lf 1130511270018580522) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 48929945346069) (lf 1026930672914726923) (lf 101166076264484) (lf 48929945346069)) (node (lf 175926223028272) (lf 112163608428616) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 126450683002964) (lf 15504007331) (lf 15504007331)) (node (lf 3424537) (lf 138004279394384) (lf 3424537) (lf 3424537))) (node (node (lf 55528357404707) (lf 12885426200) (lf 127555697705030) (lf 55528357404707)) (node (lf 57729796874311) (lf 900814489514475564) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 1130485978969063432) (lf 1925227) (lf 1925227)) (node (lf 3490121) (lf 765686708141637640) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 286731) (lf 3277151) (lf 8560145008904202862600) (lf 286731)) (node (lf 10847144912192639614982) (lf 5637570584) (lf 972885277557702724) (lf 10847144912192639614982)) (node (lf 127557845983428) (lf 1144008871808548908) (lf 127557845983428) (lf 127557845983428)) (node (lf 15906726061) (lf 1103500665089097736) (lf 15906726061) (lf 15906726061))) (node (node (lf 109960827576452) (lf 112155286503435) (lf 972854491232124940) (lf 109960827576452)) (node (lf 1450033) (lf 100066027552796) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 1035927976699134006) (lf 6107586579) (lf 6107586579)) (node (lf 7986798679) (lf 1130507970409906202) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570224147) (lf 100059182432267) (lf 8560081966206000955414) (lf 5570224147)) (node (lf 1414162721943142426) (lf 12885426228) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 696397) (lf 9150639008433912496192) (lf 696397) (lf 696397)) (node (lf 17249018049) (lf 1103512762401538096) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 126452897726548) (lf 972868784883286054) (lf 1286173)) (node (lf 5033730115) (lf 15435874388) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229092) (lf 1117021358502264916) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260715) (lf 7453115184498247565320) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335435) (lf 3285391) (lf 8560262102494514708488) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 1144014369366392856) (lf 8781695132953935151192) (lf 90068884532267570048622602)) (node (lf 927853687049044106) (lf 109956800512052) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 140203773485287) (lf 134702523580428) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 81000834017453136196747268) (lf 837755296490422283) (lf 828753600833699860) (lf 81000834017453136196747268)) (node (lf 12550856883) (lf 8633850931400998748188) (lf 12550856883) (lf 12550856883)) (node (lf 65427317907527) (lf 9371972910223507357750) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905775456473) (lf 1130514568150859812) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 29138736029701) (lf 100064618512438) (lf 1071939182068809750) (lf 29138736029701)) (node (lf 12953559197) (lf 12214501430) (lf 12953559197) (lf 12953559197)) (node (lf 105785658228184424395685918) (lf 1144024264971305032) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3383707) (lf 138001460543550) (lf 3383707) (lf 3383707))) (node (node (lf 6375596055) (lf 126450683035659) (lf 101166881570864) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 126458870415456) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 1144040757645852758) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359031) (lf 8559955857719852957704) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 8559955859918876213260) (lf 4630814725)) (node (lf 1351106279510458404) (lf 1117002666804314136) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129756131049668) (lf 139646433148980) (lf 129756131049668) (lf 129756131049668)) (node (lf 202317119488048) (lf 134702523645972) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 385035) (lf 12482723847) (lf 1071957876316946452) (lf 385035)) (node (lf 101717107957927) (lf 864776896402423836) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882073) (lf 1144016568389894202) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056381) (lf 137999849930790) (lf 2056381) (lf 2056381))) (node (node (lf 47830836387863) (lf 1053944574500093963) (lf 8781623041275036631066) (lf 47830836387863)) (node (lf 96114251527134608588390430) (lf 139650460008506) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 17248821465) (lf 1117004865827668044) (lf 17248821465) (lf 17248821465)) (node (lf 3260687) (lf 138003608223814) (lf 3260687) (lf 3260687))) (node (node (lf 6644097059) (lf 837755296490422296) (lf 972881985465417790) (lf 6644097059)) (node (lf 56630687899719) (lf 819749695819005996) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258185) (lf 9371972933313251541088) (lf 7047258185) (lf 7047258185)) (node (lf 3522881) (lf 7231862342004387381256) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122439) (lf 94567060045835) (lf 765688907835981836) (lf 1122439)) (node (lf 6936768500368374268044) (lf 125351037157400) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972619) (lf 8486340043499488362550) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 1130500273559961622) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 15435874315) (lf 6272586621870053474326) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 100067101294636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16644776136) (lf 105558888316992) (lf 16644776136) (lf 16644776136)) (node (lf 141304358953151) (lf 1130525563669954602) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1261056275853262856) (lf 1144024265575612488) (lf 90165322760228) (lf 1261056275853262856)) (node (lf 12953575613) (lf 125357748158536) (lf 12953575613) (lf 12953575613)) (node (lf 1876069) (lf 123151745499220) (lf 1876069) (lf 1876069)) (node (lf 3244315) (lf 1103512765085892696) (lf 3244315) (lf 3244315))) (node (node (lf 55528894275589) (lf 737304) (lf 1044946176573243466) (lf 55528894275589)) (node (lf 57729259986953) (lf 94564040474668) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630363545429098538) (lf 1103473177297993736) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3293515) (lf 7231916385199915925512) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548899) (lf 3375461) (lf 7969876220142187741192) (lf 548899)) (node (lf 100066766635142) (lf 125351036878872) (lf 1044942872669454404) (lf 100066766635142)) (node (lf 127557845983368) (lf 9150638997438796218412) (lf 127557845983368) (lf 127557845983368)) (node (lf 1067481769849749676) (lf 1130531058946473992) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 352267) (lf 9060401176) (lf 8781623033578455236620) (lf 352267)) (node (lf 11215908654132681342992) (lf 10469670940) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5704933445) (lf 100061598629942) (lf 5704933445) (lf 5704933445)) (node (lf 16712130791) (lf 137999044706330) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 9060384820) (lf 972878684648833046) (lf 14161191059)) (node (lf 105015911276699) (lf 704564) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 8265060189303468556360) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 16443179078) (lf 3187075) (lf 3187075))) (node (node (lf 10537361557) (lf 139646433132555) (lf 8560289140584953397286) (lf 10537361557)) (node (lf 6644359235) (lf 737366) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 125351037190230) (lf 1892455) (lf 1892455)) (node (lf 3440941) (lf 5534689829625983565832) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597603) (lf 3441009) (lf 6051198665889813790732) (lf 1597603)) (node (lf 129205167038635) (lf 102260621656088) (lf 129205167038635) (lf 129205167038635)) (node (lf 1053955576127045770) (lf 112156226453556) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1144045712696983758) (lf 1130514566540247052) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 112711552868493) (lf 85770967367708) (lf 828759098391920660) (lf 112711552868493)) (node (lf 12550824083) (lf 900805692213329948) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 7527136375461634375738) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956054201) (lf 1103509463061299236) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 46732801122309) (lf 100061329932299) (lf 8781695096670051434518) (lf 46732801122309)) (node (lf 35738356244535) (lf 125356540198966) (lf 35738356244535) (lf 35738356244535)) (node (lf 17047486687) (lf 9150593976835685220424) (lf 17047486687) (lf 17047486687)) (node (lf 3260681) (lf 1130525565012131902) (lf 3260681) (lf 3260681))) (node (node (lf 15101075613) (lf 139646433181707) (lf 855780690921766960) (lf 15101075613)) (node (lf 125907840311491) (lf 128658162139236) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365787996386) (lf 1053965465221333082) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3391803) (lf 7231799291609604079624) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 6493929530858903093260) (lf 13221568645)) (node (lf 97318390292645) (lf 1117004865827602456) (lf 97318390292645) (lf 97318390292645)) (node (lf 129756131000460) (lf 128649974726708) (lf 129756131000460) (lf 129756131000460)) (node (lf 811059) (lf 137998641971220) (lf 811059) (lf 811059))) (node (node (lf 647199) (lf 12886040640) (lf 81369229738004) (lf 647199)) (node (lf 135802505339063) (lf 85767947452444) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426865737) (lf 1008908577555562554) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007277) (lf 137999850012710) (lf 2007277) (lf 2007277))) (node (node (lf 84023517546404981246148614) (lf 1026926274868150283) (lf 7969759141945038684196) (lf 84023517546404981246148614)) (node (lf 140200686117047) (lf 12885606464) (lf 140200686117047) (lf 140200686117047)) (node (lf 7181475939) (lf 1026932871938129996) (lf 7181475939) (lf 7181475939)) (node (lf 3227925) (lf 134703731048522) (lf 3227925) (lf 3227925))) (node (node (lf 15235063971) (lf 85767946993688) (lf 909834889216999492) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 837764094328520748) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608659657) (lf 9372063007504822370404) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227973) (lf 828753600028393480) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40133852209157) (lf 9060401163) (lf 792710504929165324) (lf 40133852209157)) (node (lf 8707709974640019669132) (lf 139646433148952) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465225) (lf 864791190053584950) (lf 5436465225) (lf 5436465225)) (node (lf 1728691) (lf 1103489670912180246) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 16643981323) (lf 6493992586751244533782) (lf 9731940489)) (node (lf 136902151184567) (lf 112161729380396) (lf 136902151184567) (lf 136902151184567)) (node (lf 6107586635) (lf 1116998268757901376) (lf 6107586635) (lf 6107586635)) (node (lf 140204310388927) (lf 138001058758704) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 50029859659795) (lf 112159246434380) (lf 828755801064947750) (lf 50029859659795)) (node (lf 141300197744817) (lf 13690896460) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134550210374361710628) (lf 136347495645268) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3195173) (lf 1103512766159634536) (lf 3195173) (lf 3195173))) (node (node (lf 125905692565637) (lf 15704342552) (lf 130854232637520) (lf 125905692565637)) (node (lf 57730333745221) (lf 1053936877918912556) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407546245291) (lf 1130500272620437512) (lf 131407546245291) (lf 131407546245291)) (node (lf 3244369) (lf 8560081958509419560968) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 972852292208869384) (lf 1204357)) (node (lf 1035927981061849222) (lf 837769590141796376) (lf 122052099571782) (lf 1035927981061849222)) (node (lf 58829979607107) (lf 1008906378532012084) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449960495) (lf 1130484879725854732) (lf 7449960495) (lf 7449960495))) (node (node (lf 1400971) (lf 128649974185995) (lf 7010438369321756573716) (lf 1400971)) (node (lf 11879678096) (lf 126454307012636) (lf 11879678096) (lf 11879678096)) (node (lf 48933972254741) (lf 1008906378532306998) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 1130494776941264932) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 9328836660) (lf 855766397270605846) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 15435874356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 1035937872303784008) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260675) (lf 16845832272) (lf 3260675) (lf 3260675))) (node (node (lf 10537312397) (lf 128649974693899) (lf 8560081977201117233194) (lf 10537312397)) (node (lf 14161633475) (lf 17046683734) (lf 14161633475) (lf 14161633475)) (node (lf 56631493189671) (lf 139646433181782) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211569) (lf 828743704423596040) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3359091) (lf 828743704692031500) (lf 1409359877)) (node (lf 1053944578930204810) (lf 1008911876090232856) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 44535388921869) (lf 123151745450036) (lf 44535388921869) (lf 44535388921869)) (node (lf 139654017630414) (lf 1103509461450686476) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 112711552966797) (lf 1053928081825431563) (lf 855785094202769428) (lf 112711552966797)) (node (lf 169328347742228) (lf 1035913683047710748) (lf 169328347742228) (lf 169328347742228)) (node (lf 48934106603593) (lf 900822186095870010) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445854497302812229816) (lf 1130496976098770982) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85771907383428) (lf 918836583665713163) (lf 765696603746287642) (lf 85771907383428)) (node (lf 69823350956063) (lf 105565599039546) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 9150620998433449492552) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 138001863196740) (lf 3195149) (lf 3195149))) (node (node (lf 15033958556) (lf 1144037459110920203) (lf 972874282441424944) (lf 15033958556)) (node (lf 125907840311429) (lf 136354877866086) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365787996326) (lf 1053967664244621402) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3244351) (lf 8559964864919107715080) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 7969732107153134878732) (lf 11074183301)) (node (lf 95119232770189) (lf 123151745450008) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 1144039658134208564) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 1130525562193559572) (lf 2056437) (lf 2056437))) (node (node (lf 1187975) (lf 688139) (lf 909808493958610964) (lf 1187975)) (node (lf 105015642841255) (lf 1053928081825890332) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287234073) (lf 1144016568389943354) (lf 53332287234073) (lf 53332287234073)) (node (lf 2089087) (lf 1103478677137915946) (lf 2089087) (lf 2089087))) (node (node (lf 100065692762246) (lf 109960223178824) (lf 792723699739787300) (lf 100065692762246)) (node (lf 139650863194298) (lf 126456722931776) (lf 139650863194298) (lf 139650863194298)) (node (lf 15772459235) (lf 9150611993433217990732) (lf 15772459235) (lf 15772459235)) (node (lf 3227927) (lf 1103512764146368586) (lf 3227927) (lf 3227927))) (node (node (lf 12013887651) (lf 1144000075715018776) (lf 111063023042630) (lf 12013887651)) (node (lf 48933166964805) (lf 864785692092792876) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080093924) (lf 1103458883646619656) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227975) (lf 8560036922513145774088) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205138888510980100) (lf 94560952975371) (lf 855785093665898508) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 139646433181720) (lf 4228259887) (lf 4228259887)) (node (lf 5436416017) (lf 900819987072614454) (lf 5436416017) (lf 5436416017)) (node (lf 2023543) (lf 137998776270870) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 837764092583575563) (lf 747680006213517334) (lf 11879456905)) (node (lf 16644513974) (lf 123156845821996) (lf 16644513974) (lf 16644513974)) (node (lf 12765570287405265141786) (lf 1116998268757917760) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 9445881521099734106302) (lf 138000521019440) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 85232590831888008332066826) (lf 1026932871938015243) (lf 101166210400294) (lf 85232590831888008332066826)) (node (lf 12953559217) (lf 125358016593996) (lf 12953559217) (lf 12953559217)) (node (lf 128108474425509) (lf 1117015860944044116) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211559) (lf 6051162634893771505672) (lf 3211559) (lf 3211559))) (node (node (lf 125355399856260) (lf 94563637493784) (lf 1044957171689521246) (lf 125355399856260)) (node (lf 48933703852041) (lf 1008900880974135340) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411765419) (lf 1103489669972656136) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539285) (lf 909828288926007304) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 1071957875511640072) (lf 286725)) (node (lf 56628540203047) (lf 100059182432280) (lf 8191327250706466537534) (lf 56628540203047)) (node (lf 119310502109321) (lf 1035922479141044268) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224435015574619766954) (lf 1130514566271811592) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 900799099506311300) (lf 105557411430411) (lf 972878683977744396) (lf 900799099506311300)) (node (lf 4228243495) (lf 1144039658134208536) (lf 4228243495) (lf 4228243495)) (node (lf 5839151171) (lf 100061598613558) (lf 5839151171) (lf 5839151171)) (node (lf 8523800679) (lf 1130496975293464602) (lf 8523800679) (lf 8523800679))) (node (node (lf 5570207763) (lf 1053936877918584843) (lf 828759098526138390) (lf 5570207763)) (node (lf 34638576050203) (lf 139649520484396) (lf 34638576050203) (lf 34638576050203)) (node (lf 794709) (lf 1144019866924826688) (lf 794709) (lf 794709)) (node (lf 17249067233) (lf 1103500667773452336) (lf 17249067233) (lf 17249067233))) (node (node (lf 102265051635850) (lf 6040485899) (lf 1044936279760633894) (lf 102265051635850)) (node (lf 9445602264933595545776) (lf 737364) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108474179749) (lf 1053968763756265556) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162411) (lf 7010393326728413020168) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335431) (lf 3441003) (lf 1044909887320621064) (lf 1335431)) (node (lf 58827831894059) (lf 1008906378532012056) (lf 8781623067663315697738) (lf 58827831894059)) (node (lf 113813212455107) (lf 105559156588596) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076833839) (lf 1130496974353940492) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81000833945388945089052676) (lf 774704900767711243) (lf 828752501322055700) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 6862963500321660567580) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1144014369366687798) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716307046488) (lf 1130507971080994852) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 29139004465171) (lf 139646432870411) (lf 972859988790263830) (lf 29139004465171)) (node (lf 12685107373) (lf 105565330604086) (lf 12685107373) (lf 12685107373)) (node (lf 69825364418639) (lf 1008916274136924232) (lf 69825364418639) (lf 69825364418639)) (node (lf 3449251) (lf 138004280049768) (lf 3449251) (lf 3449251))) (node (node (lf 4228112411) (lf 123154631229530) (lf 855785096081817648) (lf 4228112411)) (node (lf 55530505183301) (lf 16643981402) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777123) (lf 1035953265466703958) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424565) (lf 666607517010395144) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 666609716033650700) (lf 4630618117)) (node (lf 26941055131661) (lf 109956934729752) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 139646433132596) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047094321) (lf 1130496974890811412) (lf 7047094321) (lf 7047094321))) (node (node (lf 7527046286980775231620) (lf 1138740) (lf 972878684514615316) (lf 7527046286980775231620)) (node (lf 11437512784544503578646) (lf 837755298235498524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348761) (lf 102260353433658) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056379) (lf 1130507971215212582) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 102263910252602) (lf 101165405175834) (lf 1237015)) (node (lf 96111964126363120197550110) (lf 125356808634426) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345490649) (lf 1026932871938080844) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162383) (lf 138002265882694) (lf 3162383) (lf 3162383))) (node (node (lf 2885984291) (lf 10469212184) (lf 8781695110963702595632) (lf 2885984291)) (node (lf 1026932878448541828) (lf 94563637559340) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121032807) (lf 1144042956669141082) (lf 8121032807) (lf 8121032807)) (node (lf 3408193) (lf 6272631650169745866760) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 3539327) (lf 7231889365801174908940) (lf 188423)) (node (lf 130304007577741) (lf 139646433132568) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 837769591886659638) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 1130493676490096662) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 15301927012) (lf 1071938082557263892) (lf 1187857)) (node (lf 135801968320663) (lf 1026906483659063324) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354476007624) (lf 900825484630753344) (lf 136354476007624) (lf 136354476007624)) (node (lf 1720444884026638398) (lf 138000118366250) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 48929945346057) (lf 1035937874518523976) (lf 972878685588357156) (lf 48929945346057)) (node (lf 21475369022) (lf 13422461000) (lf 21475369022) (lf 21475369022)) (node (lf 15772442819) (lf 128649974693972) (lf 15772442819) (lf 15772442819)) (node (lf 3490073) (lf 134706147213392) (lf 3490073) (lf 3490073))) (node (node (lf 55528894275619) (lf 13690830872) (lf 130854232637510) (lf 55528894275619)) (node (lf 44535120453641) (lf 918828887621337132) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 1130488177992351752) (lf 61030076604459) (lf 61030076604459)) (node (lf 3162443) (lf 7969759126551875895304) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 882780298453483528) (lf 548875)) (node (lf 10847144912193109417990) (lf 5771788312) (lf 1044942872669372484) (lf 10847144912193109417990)) (node (lf 118760746287240) (lf 9150593961442522431532) (lf 118760746287240) (lf 118760746287240)) (node (lf 15906676941) (lf 1130522262853320712) (lf 15906676941) (lf 15906676941))) (node (node (lf 1138699) (lf 9060384792) (lf 909804095912099852) (lf 1138699)) (node (lf 4362477615) (lf 102265050841116) (lf 4362477615) (lf 4362477615)) (node (lf 102157552558725185994768402) (lf 1053942375477051446) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986798647) (lf 1130511268944838682) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 102258474123275) (lf 855785094336987158) (lf 10134659219)) (node (lf 11584834533905444192282) (lf 13422362676) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 696349) (lf 9371999937318829768768) (lf 696349) (lf 696349)) (node (lf 17248821441) (lf 1130534360165761072) (lf 17248821441) (lf 17248821441))) (node (node (lf 15944730714125) (lf 128649974677515) (lf 1044926379994955814) (lf 15944730714125)) (node (lf 5570601027) (lf 15704342612) (lf 5570601027) (lf 5570601027)) (node (lf 9003056068993060733092) (lf 1144042956669141076) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309867) (lf 630578719991365640) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3309935) (lf 8560289124092278980616) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 864793387331960856) (lf 8781695136252470034526) (lf 90068884532267569981440010)) (node (lf 8634004080183119200394) (lf 109956934729780) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411994831) (lf 1130507969470382092) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 112709673787525) (lf 918820090991050763) (lf 747678907372978196) (lf 112709673787525)) (node (lf 12282388643) (lf 9371720694350722990108) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 9371981917422762115126) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775325369) (lf 134701180911652) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46730922074117) (lf 100061195714571) (lf 972859988790345750) (lf 46730922074117)) (node (lf 12684992669) (lf 12214517814) (lf 12684992669) (lf 12684992669)) (node (lf 105785658223678075989245982) (lf 1008916274136957000) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178761) (lf 1130514569895690302) (lf 3178761) (lf 3178761))) (node (node (lf 6375858207) (lf 128649974726667) (lf 972878686393663536) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 128657893703776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 1144050653250650198) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408183) (lf 8781316786604770230280) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 8781316788803793485836) (lf 9463472261)) (node (lf 1351106279510458380) (lf 112155823800344) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 112713499443340) (lf 123151745499188) (lf 112713499443340) (lf 112713499443340)) (node (lf 974947) (lf 138001058529300) (lf 974947) (lf 974947))) (node (node (lf 253959) (lf 12482723851) (lf 7969849205141493235732) (lf 253959)) (node (lf 101717107957911) (lf 900805693018800156) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332425) (lf 102260621885498) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105589) (lf 1103492970520854566) (lf 2105589) (lf 2105589))) (node (node (lf 47832447000599) (lf 1053944576715079738) (lf 828753601907441700) (lf 47832447000599)) (node (lf 96114251522628260181950494) (lf 109964048269376) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140752589668568) (lf 1144026463994544204) (lf 140752589668568) (lf 140752589668568)) (node (lf 3293455) (lf 134705744511046) (lf 3293455) (lf 3293455))) (node (node (lf 11208532131) (lf 900805692213133336) (lf 1044939579503476798) (lf 11208532131)) (node (lf 56630687883331) (lf 819749696221659180) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500738633) (lf 9371981940512506298464) (lf 66527500738633) (lf 66527500738633)) (node (lf 3547567) (lf 738665110377365512) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 100064618266635) (lf 7969759128750899150860) (lf 1237127)) (node (lf 8707709976289488486564) (lf 126450683002904) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714443) (lf 8633913996089433210934) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 134702523662358) (lf 2056371) (lf 2056371))) (node (node (lf 3288473609) (lf 15704342539) (lf 828747003898052630) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 102266124582956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354476007624) (lf 105559156752448) (lf 136354476007624) (lf 136354476007624)) (node (lf 141304358887615) (lf 1103509463463952426) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1261056275853246472) (lf 112155823800327) (lf 972867685371658276) (lf 1261056275853246472)) (node (lf 106115691389105) (lf 126457259802696) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731139018789) (lf 125351037190228) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277083) (lf 1130534362850115672) (lf 3277083) (lf 3277083))) (node (node (lf 10773132750418740527108) (lf 15033171992) (lf 118759604551760) (lf 10773132750418740527108)) (node (lf 48933703852101) (lf 1008900880974118956) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545428901930) (lf 1130494775062216712) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3342667) (lf 792708305905909768) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 8560172030501967134728) (lf 77978150488493595035746308)) (node (lf 126455045701766) (lf 126450682724376) (lf 8560262135479863541828) (lf 126455045701766)) (node (lf 1044953874296242312) (lf 100061195714612) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1957999) (lf 1103512759717183496) (lf 1957999) (lf 1957999))) (node (node (lf 614411) (lf 9060433944) (lf 5682272796012252938260) (lf 614411)) (node (lf 106114751766673) (lf 10469687324) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933397) (lf 1008906378532274230) (lf 5704933397) (lf 5704933397)) (node (lf 16712130743) (lf 1130525562596212762) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 5637570571) (lf 999900282413105174) (lf 10403111059)) (node (lf 105015911211163) (lf 737332) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 109956934828104) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195139) (lf 16845832262) (lf 3195139) (lf 3195139))) (node (node (lf 10537361549) (lf 9060434006) (lf 828759099868315690) (lf 10537361549)) (node (lf 13624713411) (lf 15033172054) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 126450683035734) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457325) (lf 6051198663690790535176) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 6124985642184786214924) (lf 7158066364012550996100)) (node (lf 129205167022243) (lf 1144016568389681176) (lf 129205167022243) (lf 129205167022243)) (node (lf 1679437) (lf 1144026463994478644) (lf 1679437) (lf 1679437)) (node (lf 139654017663206) (lf 134699570298892) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 95118293049477) (lf 85767946993675) (lf 792714903646765076) (lf 95118293049477)) (node (lf 169328347856932) (lf 85767678754844) (lf 169328347856932) (lf 169328347856932)) (node (lf 103367511405016791359471638) (lf 864793388674187322) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136904835801273) (lf 1103512761596231716) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 83417800140907063963435012) (lf 100061598367755) (lf 738675005982015514) (lf 83417800140907063963435012)) (node (lf 69823350956091) (lf 126456051843126) (lf 69823350956091) (lf 69823350956091)) (node (lf 139653010940110) (lf 8486529204579442917448) (lf 139653010940110) (lf 139653010940110)) (node (lf 3293449) (lf 1103509464806129726) (lf 3293449) (lf 3293449))) (node (node (lf 15101075601) (lf 139647305891930) (lf 882802288686039088) (lf 15101075601)) (node (lf 125907840344261) (lf 136354743648356) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 1117015860944044122) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 675614715594063880) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 675616914617319436) (lf 10000375941)) (node (lf 97318390292621) (lf 1144026463994478616) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 136347495645236) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 1130514567077117972) (lf 679987) (lf 679987))) (node (node (lf 647215) (lf 13422878792) (lf 972858889278636052) (lf 647215)) (node (lf 101717107859607) (lf 1008892084881096732) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972287513) (lf 1026922976333479994) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007229) (lf 1130525563401519142) (lf 2007229) (lf 2007229))) (node (node (lf 84023517546408279781031942) (lf 918844280247222283) (lf 8560054952304818077732) (lf 84023517546408279781031942)) (node (lf 140200551866551) (lf 12885639232) (lf 140200551866551) (lf 140200551866551)) (node (lf 7181492323) (lf 1053954470105006156) (lf 7181492323) (lf 7181492323)) (node (lf 3277077) (lf 138002265931850) (lf 3277077) (lf 3277077))) (node (node (lf 11476983971) (lf 1026906483658555416) (lf 107764488208452) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 837764094731173932) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915977) (lf 9150639029324633423974) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342661) (lf 747672309632122888) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133852274697) (lf 85763786211339) (lf 7453277316283856453644) (lf 40133852274697)) (node (lf 8707709976289488437388) (lf 123151745499160) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448841) (lf 8265006136212335362102) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056518695862450) (lf 137998776188950) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187981) (lf 16644137080) (lf 738672806958759958) (lf 1187981)) (node (lf 12886417590) (lf 11543412780) (lf 12886417590) (lf 12886417590)) (node (lf 6107586587) (lf 1144019866924777536) (lf 6107586587) (lf 6107586587)) (node (lf 140204310257855) (lf 1130507971886301232) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 50031738740763) (lf 112156226453511) (lf 828759099599880230) (lf 50031738740763)) (node (lf 17248559295) (lf 13690912844) (lf 17248559295) (lf 17248559295)) (node (lf 1603336999258325028) (lf 139646433181780) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227941) (lf 1130534363923857512) (lf 3227941) (lf 3227941))) (node (node (lf 94569074278532) (lf 17046683672) (lf 999917876880851032) (lf 94569074278532)) (node (lf 48933166948361) (lf 1116987273641623596) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307900137643) (lf 134702523547656) (lf 130307900137643) (lf 130307900137643)) (node (lf 3342673) (lf 855785093397463048) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 999873890375745544) (lf 1335429)) (node (lf 1400875) (lf 864791188308672536) (lf 127550328799302) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 1026920777309929524) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523735143) (lf 1130485979237498892) (lf 8523735143) (lf 8523735143))) (node (node (lf 1663115) (lf 136348502523928) (lf 675621313334919188) (lf 1663115)) (node (lf 105564995944592) (lf 128653330300956) (lf 105564995944592) (lf 105564995944592)) (node (lf 5704818709) (lf 1026920777310224438) (lf 5704818709) (lf 5704818709)) (node (lf 2039929) (lf 1130496975964553252) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 6040223755) (lf 7969849206241004863510) (lf 14161240211)) (node (lf 9224227824150619963546) (lf 15704342580) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690001951) (lf 1053952271081701448) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293443) (lf 134704671424600) (lf 3293443) (lf 3293443))) (node (node (lf 12684861589) (lf 136348502523990) (lf 1044936280029069354) (lf 12684861589)) (node (lf 15235375299) (lf 15033172058) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 1026943867054456918) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244337) (lf 7010429355525432049672) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3391859) (lf 7010429357724455305228) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 1026926274868150296) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5167996997) (lf 125351037141044) (lf 5167996997) (lf 5167996997)) (node (lf 1144045712696983758) (lf 1130534357749841932) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 6346382602072256233604) (lf 1144000075715018763) (lf 882806691967041556) (lf 6346382602072256233604)) (node (lf 1499191) (lf 1116978477548339228) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 8486403096093294919738) (lf 66526426882133) (lf 66526426882133)) (node (lf 9187586568371679461560) (lf 1103478676869480486) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10470203538) (lf 918836587893719098) (lf 7453250302382673575962) (lf 10470203538)) (node (lf 34638576148527) (lf 109963645616186) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338137) (lf 9371981927318366765128) (lf 6510338137) (lf 6510338137)) (node (lf 3244301) (lf 134703328395332) (lf 3244301) (lf 3244301))) (node (node (lf 123158188490896) (lf 1053967664244621323) (lf 1044931877553094704) (lf 123158188490896)) (node (lf 1026932878649893058) (lf 139653412798566) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1108016365720846502) (lf 1144039658134208602) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277119) (lf 6272586614173472079880) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 8560027917512914272268) (lf 13221666949)) (node (lf 130303739125925) (lf 125351037141016) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449747535) (lf 1117019159478976564) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 1103509461987557396) (lf 2007267) (lf 2007267))) (node (node (lf 1695889) (lf 1138772) (lf 7969903248337021779988) (lf 1695889)) (node (lf 105015642841239) (lf 1116978477548601372) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769369) (lf 8634112156672061128762) (lf 66526963769369) (lf 66526963769369)) (node (lf 69826438225983) (lf 1130500274902138922) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12215050374) (lf 109960223211592) (lf 7969786163542802956324) (lf 12215050374)) (node (lf 139650863194294) (lf 128655746220096) (lf 139650863194294) (lf 139650863194294)) (node (lf 15369789635) (lf 6040502356) (lf 15369789635) (lf 15369789635)) (node (lf 3277079) (lf 1130534361910591562) (lf 3277079) (lf 3277079))) (node (node (lf 15235113123) (lf 11543085080) (lf 12348686406) (lf 15235113123)) (node (lf 57729259987013) (lf 864785692495446060) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542600) (lf 1130480481410842632) (lf 128108541542600) (lf 128108541542600)) (node (lf 3260743) (lf 6494019600652427411464) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205143286557491204) (lf 9060122648) (lf 882806691430170636) (lf 9740205143286557491204)) (node (lf 7449485359) (lf 1117015860944044056) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 918834385179476022) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 1130525562327777302) (lf 8523817079) (lf 8523817079))) (node (node (lf 1450129) (lf 918828887084204043) (lf 747680006884605974) (lf 1450129)) (node (lf 136352328261814) (lf 125355869110316) (lf 136352328261814) (lf 136352328261814)) (node (lf 794715) (lf 1008911876090445888) (lf 794715) (lf 794715)) (node (lf 9445881521099733975230) (lf 1103492971191943216) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 85232590957989897477251082) (lf 1053954470104891403) (lf 909828290939273254) (lf 85232590957989897477251082)) (node (lf 12953526449) (lf 126457528238156) (lf 12953526449) (lf 12953526449)) (node (lf 130307497681093) (lf 1144037459110920276) (lf 130307497681093) (lf 130307497681093)) (node (lf 3227943) (lf 6124949611188743929864) (lf 3227943) (lf 3227943))) (node (node (lf 1026915284114751620) (lf 94563771711512) (lf 1071978769453793374) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 1116987273641639980) (lf 57729796874249) (lf 57729796874249)) (node (lf 129207851638955) (lf 1130511267736879112) (lf 129207851638955) (lf 129207851638955)) (node (lf 3359063) (lf 101164197216264) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p36939 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c36293c9275e3ca29e7ce870bce3a4a929d2531bcd4f2698693c9279b1b0c36293cb88e218ea9e4cafb0d862c1c57c85231e454f1e13c827b1d794d762388536a67b019c7768ee726ba06b499e53c58726005a9e1c0f526f94f0636186c50c754d3e08892d28f03073c0fb4629a69e01a43a6878101b218a410853bf81b24c5c3c4478790ae1e1a74fc8550d45388e74f8e231c4d4ef63228f568113014c0445333813a1b1c362823d0482090c0e19332a77703649dcd35325d94ede423877ea76b39ac7238df12767058c0a853b181de03ac6ef53af960e186c5814e9f8496091c74f42d385a64eb2399c8470e654eb6037815ea73701a49cd53ab8c8a3b529d4c5e71da14e9e03380d926aa055a9d2c6c3095e14ec76b53a381e603629d0c85f0f654e7e96686a29c470914711539d80a202129cdc03d00f14e663d282b6a72f1b1c361866f0cc64c341778360a72b3b442cf8f46a727216439e5391857e4bb29c7ce850b3e3a429c6d24110294c0632c930110294e2e30c8dc6a713016405f5387812a01a40e4936b04564e163be938390b21e229a9d3530efd4e06034936aa6ff1d1c42b873aa6fb026402780be99c31b1c36286c319c2186c66f537b8d9a013c02881a28e2b00ec390807d04161cbc00a87150fb20f4a9a2c46508d23d1a392c7e301b21c943a847218ef61e0c38a87210e5e1f849a253798e96036238dc0d90e8e1d2c38a871b0e5e1f749a2d34500f94dde06c83d30e964dd642387dca6e7097411e537180d201ac766536f838609029b6d2f31e454dae0e4820aa6d30e4c25783d6a6cf1b0c29d5365806209029b1c0690d8e1b1410492ed0386090476f4201813608029b0c75d02a14d76080810925a63a1a9acd3591e524c349ae535f80f200140a8535d8c8a3c729adc0a5052a1cf43cec8590f394d669868ef4a6a34d4406c5357908e1d729aac75d26a7211c3a553518e9a4d3e9418150a69b191470547a18e421e829a5c6451d294d269a38e97035a39929a3c1a5035239fa9a2c00907a54d0e04980951d0d4d0607980ef1c154b8604c819d25c11d6642b8758a67f01e406c92e5a5ca1cba99ec4af02ad4cee03882d104291dbe416876ea6731b1c36281d704814cde36386c306de0b441ad5335857e0d8c949533384f601a436386c301b24b9c3a583630e360d6c3bf82bf04114cc61b881b8a6074c0c3bd532f834a0542996c19726214a4e14a929304114cae42b877aa65321643b553278d9a1b2c992c6c70d8a09cc13b9321813a4c82991c27726430744120531f88da14ea98ec8570fb14c6e0be80d926331dac98bc8590e914c5636386c326270dcc1ae4f29a61a3ca2988c6c7261f026c0c3530d8d8e1b0c1b8835ca61703d404153098ebe20b43c0530782a201e4982c7592607215c397475390b21d4a980c85f10794bfe36386c525fb027411e527b813e49ea97dc7210f054be60278082a5ef218497ac85b10494ba63c180d90e421d3a100c6c725d107e60fc801f04014bce36386c305a64bc61b8835aa5df026c97440cf81a6033c976c1c904114bae29d8f72a5d3045c0c552e7852a03643cd92e590ae1d1a971c0f3052a1e6c38a874701b2116c7a952e180ae02fa96fc4671ea54b7636386c306c120de0e782148e531ca441b465d8d9619ac32e805300aa164296dc67f0dc64b6692186a0a5af008401a81f6a5ab03ec04152d38d8e4ae604d818aa48b19fc92241dba5721eca0ecc1d903b619da396c72d10b94b4605984548dcb19fc37252b5a56a1eca967c2b9259b212c965c85b0f491c9e426872725931f241b2472d8e5a212435252c7851a0d92962c6970cf21c3417a86bca58749fc01b52c18e5a1f1295fc68b0dc94af63e287ad90be1eb23d3c7a706ce1c9c3e452bb90ba4ae642f87a2a56f053c1634841908219623b3c6c30d261bf2395c72b0ecd4ad642f88488fff217c3ff52b38d8e0c7418f82b304754ac642787a6a55f00c4019856aa55b077c11d52ab8cd6197c92752a9890612341d680170fa2215c38952a78dc2192442e885f10614a9638286baa547007401983c0a543074c0e89290a53f4a4494ec09d03a208ea94dc1d104b608e294cc35306394a5e03680fd01050226036840b01114a5694a902507ca4072360c70b0d814a56943902707d2406a949c77b10ae1e6a190c6c7064e0c82948c6c706414a3e06f8532a51b1b0c384928b86561b6a944c0df03754a1e1fd83e32041021603680fb0109000600480050002116c1f184a707a2054c942c7df250720b43af528181c2038c01b527f83a6075433b527d813e1b14708927b88da10d292cc3e324b149e635b84eea4ef03ec0dc527588e20392939c1150921050e0198142a4e303ec0dd526f81f649b60368082a4d703ec0368407010949a627286c0a4cf19e436052658cf21a4c35e52638d861b143638ce2a4c301b492fc409010d497607f925b86fe0a8292cc45b00120004251854307a2495e23f87d910ae1fc292ac6930d32176a929ce0709f63842928c32f0db5493e19686daa49b075c11c524b8d4615cc924c84b102f216c40b52478cfe16ec2df85c10c2e491635186e324872124920c85f10b948fe34184cd0d4948f608f8184a4771a1435252398d4a48de32882b6a46b0a44326523385560cd4184421d83ae0872918c2910499) (ReplayFast.packedGroup 6 0x3d1c1f38cc5018a08a20bcc4fb0352024c36281791e32027c237802908694f1603781770d861b1478c828329361b0c362863b012613ec7ab80f10352019422e80d90e96211c3ee874910b21e243b5874710ae1fc403780e101be3d1c1f38cc5045203140bd935f8202056a662c065038600540e483d326be3b42062c18d0d96090c66280bf018a016c2264cc59eae117436186cb0d8e114471a80a3198a146c23f4f1989f606a404981792932525477341799eae1174a488f4682ef05dc0bc8f19278a3cd49868f22a88f00a40724f198d8a511ca3084fb1e5e4c3478c546189f61b143638307292e009c011802901c60904a3053bb9ec2024c22c949f1dda0a049dd549f9ec211640499333293b4c5478453c581261b1436383071dda027499c949904823b5c7ac81c303a20a1c759803f1ec20194078845901b21d2442c8717278a3d32a4dc46f0c75511e2379446a5e73cbc9798f18a92f13ec18394971dce3d1ca4cc6c7013a1b14120803508de10d2a4bc30702ee525623384fb01261b2c3629491013e11bc2188435072e1154a49c0f701c9524603286c50d8e3ba47ab809d267203c412083e71da207441438ead291f036401f948d8e961ccc03e548b9ee612bc74054898d863b8c7358eed1de212bc36f8d9c99a71b0c3638cd2a90b3a04a428f38a90f39dc7738f2d290b042418381808ea31d4406c54839cfe13ec73c5481908e1c62a3fd4311dc60a1479c5465886a51941cb8f2aa7c74d0c36186c728fe33740c0810927c551fea1383071cd63bb436f84af0a5d51f636f834ea8f74974176547987ce058c03d5477886e11faa3ac16302a551ce1f0807ca8e3086c14c82bf06c60d1aa16c06501b21d3441687bf0e96211c3ee874910b21e241f0838b07a6165410b821b03860afc114942d068d51be00f8216a8db39fc72e8e3b0212063c0bd546b895e39e2a34c187279e3a62a33c5e7084950c61419430a8cb1d2c42387dd071200d403283e126be0f4aa31c2bf0429518621a8ee8a66f4cdc791545f8e661fd2a2ec283060e004c00a8181083a08ba669c4af0dbe334aa2dc3ed0e37019438d4bdb848a2f6aa2cc4f919b5515e25793a6a6c3211c9b05345a68a3d4c2308f5ea8ab1d1c06c5453a86609f47715451a6863a1c0e492e8a89f119c748544da89a0a241458ec6a89b3b6c1438f38a89709040e1820aa8931b0c7718ee90dbe13ec6e154478d8618ea974d2e90415511635b82fa907f216c41f86588e871d0c3c15443866e2c92a20c1c9060e090c1144ca78d861b1c653833506763372a1fc6c30d8e31d46838341197150f602e813aa86f0194a1b543b860e0d1aa1cc7330f3d02060328080a86f00fc03c54359de2501c75c5433850609e477b419b807600f4712819b1c8950c61458ef0a6bf165410b434d869a4c1e1b182a0a5bf019496f880f0f0608240088007260d4b7e03287370ec24d7a235c46b25bd4d4e9a9820e994f1b0c3638ca7066e31aaa17c82d0f7d50b61b18243053150ae77b82c31cd950a69ab876ca62f005c06c93170e2d1e3e407878e9d471b143638ea326423b7aa13d4271d31501e0e8940682bb01bc0ae5427860e3bc2a12c12b02523082a11c06f021e056a3eac8470fa95086037815aa83f1f0c3f1541d86de0a82a0dc0990d8a1b1c12b823ca833043c0a0541790ba505696693d6a6ff4dfc06c541380b20974a08c1d103ed503e3a480d8a6330c1c06c931902f5503676f83071ded502e04e9338a8134f9c1b454078d8a1b1c04e8255047d4cee0e7933aa80b019407494049c9f058c7275405814a01eca01c7330e7d50061838228a7ff145c6e653fd8d861b1c1ae483780e220da9fdc09504514e6642d9398a7f30cdc1b253f78d9a1b2c36286c7048209d29fac7cd0d4e1f3c42a47b590b61ed29f9c06d00a24b529f8c85d054e4b3a9f7c7c30e894fb602e81408e87203c3a153eb81fe0a829c4c09901f209949c453e9a62a3a229f3c84d0f914f9629e8534a7c739fc36f8e80a7c30f9c972c0d925ca01ea5d7c06f021e057242ec67f0d45202698a92d3265a00c400e932703ed1e9642d8808830f1b1c3628b4b030e2d7c3618bc3066e0d9c42e87c6830f1e940c38e8d06e23a2a0c3c6c5174a23c436381868f67059c0b28de28f4b1ecc0a386c50d8e2d2c5d286c3178623c4337866306660d0459c82ed05ea0dfc5e08b1f0f4a061e0c381b509fe2eba426c84f10991e9636286c716960a9c3618bc30cfe1b343658e8927c21a94425885b0f4a1ed415b830d03c2091410f826f16054f8636293dfa7be27d29eec74f01b11ece36287b3163d4f2674682011ce51ece36286c716960a9c3d993dd05711ece9ed86c50d862f0c3638b4b054e1e8c42f87b306160cdc5af93c916721eac3e7885505ea2f044fa867f0d4a4f7e26c8b8ea7bb27d40988b8ea7b739c49ecc2011d15217642d87b510b9498e15382b890bb1b14363885d169531e61b186c50d8e31e49ec92629a1f0dbc7454c798d861b1463c83350682343a63cc6c30d8a32cc19b8c78a5830d9496087b2a7b30cec6374635a6d6165431a53d7854e0ada9eac09b0d8a1b1c11e53d38b8a492a0cdc09b0d8e066a9e8c09b0d8e00ec01e8e2f1ca2066e088819b03114f26155834106154b8607b92e090bb0c2c1538b1e8dcb217c42e86e4a75f)) (q (ReplayFast.packedGroup 6 0x1f74a6383d0a99311bc22d86c30d8a1d243a58859108e1dac3ee94c725e61c4aa63c1a7018a024c009839303020c1ca4854c5a7823ce2116c0d926aa054a062c0c50d8608b429d54c385c20d82a60c0f9297152fe98a8f32a97b1b14a5bc09f0869338e36186c50d8e338a116c22d018a11c4a5e8f33296e4d62a5ec22d018a11c479c94b726b252ee3228ef699c7338430f8ce2a95f1d2c42387dd295e05d2a5bc0c508da08b427c93151e5d52be2cf86451d815186a5194b728c1528e13f82891d8132fe01d843d014e1cf442c87f327c908b611680f1197e3d2a7a0c2c30bce31ba65fc0c5045a03a40788e39013203bc78294b5060e039c039866b0cc61b0c36286c7295e14dca5c93c129463da42df84311daa11242a4859f1e82103c65f54b980e20392a57c0c508da52baa51d3c11eae3da42f394a2a96b38e4a0d8eeaa95f08b407884f91ead528e33586630d8a1b1ca578ed49e830fac1f08f40845b0314361931f045951be1f9847ea897027c3628435072e00a421886cb29460392116c0c50d8608b422b853a845b08b4a5c5307834e024c9834cc588e23d4a116c0c50d8608b429d494f87ce3d5a116d44b0506024c0d3806501b21d2442c8789045a13e44a780710e96211c3ee83071eae0f9c66282290486518406f829c929f08b430b944b060e19ac33185bf09f220969ca8ce0845b031436186c5104a08b49e58f5e904b512c1418093034e019406c874b108e1dfc3a488590f120c1c06285150d861b1ca5d8ed1039208bc9b585570bd61684412885b10c21b845a6422d80e2512c1418093034e019406c874b108e1f743a488590f121d1c42b87f1060e031436186c50d8e52d40ba93e50b2a10dc20d843d28de253c116853b0486037c23880c31c7d52eea2582830126069c03280d90e9221643c4874710ae1fc418380c5296a1b0c9f2841b045e14ec0e484711db552d6361853b296711c47b453e58d860f9c9f2847ea8970314a2586c3263d512e06293cd268a52cc14581a7018a024c03280d90e961d34423882d0fba1efca25940b1dd23b9c1a6d40b26ce0d34a50d4a11dd50d36a0580710516037c77581750b2a086c15f861f0699512ea5994b5289652e627c8f46a89702741458093034e019406c874b108e1dfc36286c7296e3b449ca944aa96f024c03280d9072652dc04e874910b21c5c04980650d8a1b1c120801f0062070c0e88e9d007e005c08281411c8952de04e80650d8a1b1c2cf824103864ba2a4fc065293d52d61458093034e019406c874b108e1f747748ebd1dce167c0ba8eeaa96703149e693451de2027499c8333289a069c049806501b21d1c42b872f1ea64dce9b983e71ed14dce04e80650d8a1b1c03e803b007e38fc9b98eb8a86b1d2c423877f1de2027499c8edb0666513403286c50d8e50d40e282410412009c01882bf0586056474054ab85864b7aa4ed49d1e8e11647a5549d88c2116c7ab536d84fa0a1c760533780ca1b143638ecd1dce0274a255307821213ce16193a6818b031427994ab1e9a5274983894b1e6a4db47b99337050a11a404980650392527e2cf92e892974c1c04981a7060e252a983c0f11ec1252e7b9894b1e1219147b0494b9ee63d34234828500ca03643a588470fba1dfc4a580710e9a20b43df874910b21e247b093070e26165410b821b03860afc1178625069d4c1e142809f0d8a0e2400a8435045e037c30d930692973dcc1428f4d00ca19ac33186c71dae16fc0e4859f0422252c15f82c302be39faa4ec0c509e63dcca558f4d08d2027c0498eed26723b5c144859f293e527479a81a729661c6c7a654b39e9a0f9c7b054b19dae3dcc33586630d8a1b1c7a694af8b7e52b62cf8cdea95713cc27c8f58a66f3b5c99b9358a93b019436186c50d8e027499c92ff1dae09041b0835d04860a240e182bf06c608243bd88570f360a54a4e54a98c32529e1f3809f00ca1b1438983d50712145ca3bd477086552961cb94a381f21152a23d44708693ce67948f38a8e701947a98f45008251ca983d40b28624c1c1a554a18c8a3b7aa4fc0ef01d203c47758f05283638e2a4bc03b0151525615f815ea91b037c15054618c8a3c02a2dc06525d9031606293c588de4f029ddc0ef08c2516a062c6c30d8a031431d417588b201941c981748e2701940bac3e707a503160628f591ec203847a6839307ce518479a81751dda1c4c9b6d36d268d3ace97692f30e411c4e36183e7018a3d641c9845900ca1b149e28f5908b203c404980650fba211c3a580d904f252720bac6c30d8e0d8415f8f6101e2024c03286c52672090476b81c303a23acc01f807d0e5e215c389801702ea4eeaa30c0c51e9a0f9c1c980e108b203c404980650d861b140d38f191dda0a0c06c874b108e1f749e2c3d325e7165431b4f1980ca1b14363933904823b5c0e88287291e3aca0bcc0ef01d238aa0bbd48d01b1031636186c50c7603140bc84fb0352024c36186c708ae11bc7a38f2f25e63d5c1b0948301e20afc08484af274e09e40bb417989f606a436186c50c76024c070845708de3cbc7ab8ee901e24ce4768933302ef4c5478040c58d861b14a4d817905064f1427d81a902ee024c03286c30d8a520c7ab810901e2117406c87470e921d2c42b8859108e1fc43b587890fba05ec31d8f5708ba03c407080e301be) (q (ReplayFast.packedGroup 6 0x5863618161136e4c549f7c53b26dd26de98a8161285a26dc361853b1e9926dea1693ef136e3cb2a16c1610322502c062809300ca50b49e0947f01b21d2442c87e9286a3b8c79c938b28963cbaa1ac74910b21fa40c8940b0d8614ec4a5c0c501263dcc776894b27163d62a16c1610322502c03880c50126019436293ef28fe03643a488590fd226dc7718f3927163cbc04f9464936f05840c8940b00e203140b886c30d8e03fc0728947136e1b7ca1353efa782058698a8160a7170e4ca334f4587a2004c1c981571cf1335636186c719ba335428e8cce9dc31b149f1416182c23cb40c8940b1dc2058406286c30d8a1b1c7a98ee7060e3c4666d861b19b905860c88f11034e06940b08e729e230644a058ee128fe0314049806501b23c443a488590fd23d1479a8f3908da3cbc1c994469e8b0644a058ee128fe024c03280d90e9a20b43df874b108e1f743a488590f121dac78880df00e203141a683070302004c0088713045216541219470869b502c776846d0e9a20b43df874b108e1f74a059435069a3ba2788c3e71dc20644062809300ca03643a588470fba3d1479c938b02c30584788538b8d861b1473984af1b320f543128d9c9e8b024c03280d90e9221643b580df032201c406286c30d8e4e2c1838cdd285a05fc0c086df1e8a063408081051cc64f9602f813ca7171d34416880d018a50d436f85418a8214aa0b0c07105ae085401881609dc30644a0580c501260194238846f26de3b847968ee71e8e0c1c14180d90e9221643b587890fd24f929b7c1a703523cd2770c09300ca4dbc06c938b1dc20a0c7884ee18322502c9c58ee0a6df11bc9b7538b81be496a9b7c6c30d8a4d4e979874b108e1f743a488590ed605d438994c71e5d064698a81909e7b4d4c06c442385024bb20c8c4231e660314361819108ae14ec66c846b1ee611a49c54cd988ae4f020c8c19108464d9c062866b0cc61b0c362847129663d2ca3b8ed48323108c76a81a70126019466c93c1289a0364a2680c50cd6198c36186c50b7e4e2c9f7874910b21e243b581a7018a024ca1a8307039205fc0c08229020a090c731819125c238fa66cc4231e7a5134a20866b0cc616fc76a81a70126019406c874b108e1dfc07080c50d861b143638f690b3e33646e1830706821b7c776936f04214f96a2e8f6f82fe144420f4f3d81c6069c211809300ca19bc331846f1eae3d8476a8f4b050e03643a588470fba1f8c9b48e7d24ba0bac0af47e38d861b1497944238fc6108c22b93668847108c76387e30d8614ec062809308e211b47968f391e5e167c1c98175288e1f6c78cc8590fd1108e2118e3388ae116c22f93c11ea5108e3f186c3084614ea712c09d01c932f604f84308e3701941f38f188847069c3f180c501260194238846d289a03643a3874910ae21643f887e908463b347688edb072638949f244238126069c03280d90e9221643f487890e8e215c39d846d01c2031436286c70e360f9c6628f471e7a108c20f85e7001238ca38dc093034e019406c874910b21fa43c4874710ae1cbc33184710cd616fc23680e3018a1c6c7a38f3d197a107a38dc093034e019406c874910b21dac06286c70e360c1c0c08cd9020204242cf815b1d011c6e04981a700ca0364a1a859f0e351f8e3f18f2d1ede1f8c06293c1271719ac33186c30d8a3d347a985bf0dbe4e2c6e154cb80ca03643a388570e5e01f400392e89edf1f8c7b78f2ca88f519c20f8ee3087a506c7174f6f8fc603140328f6f288303143618f4d1ea61b7c5d44f6f834e115c07080930d8a1b1c2378f471d9a0a1c06c87470e92215c42c873b0ed61e243f48f3d083e0024a2e8e339dce506c11e8e33048602a279ec28701be03840498437087210f479e8e332836016c7739441018532f6032800900f91f8e062866b0cc61b0c36287e3278216fc65e8ec727de3ce265ec7e3278251341f3845b0126019436281a701b21d2c42387dd1e3203fc65e809f288d32f63a588470fba1d2442c87e90cc619ac2df845b018a024ca658713197a4e542cf841f1c4b519c21e8ebd2836389265ec74b108e1f7422d80c50cc619ac2df94cb0e261d2442c87e907ce024c3638f731ebe3b6ca1a84a3083e166c1838f6f08723ddc65e84051e89532e3618393079e3d647af94c98dbe370a78cc3d107aa0e241c994bd272a3d7a3f1c0c50cd6198c36186c50fc63cd476381a91e323ce4a3bc5bf27df167c6e1861b1b813c6622d80c50126019436186c508de3cbc1c98f1927c74bcc0ba4f198fb61f7442c88470fd21d2c20f80d9087a0a04717941b1dc51f8e1f3845b012601940d387e3289a11cc06c874710ae1fc4a648f1901c60384362815b27de00cc29e94769e33024c0d3806501b21d34416880d0e9221643b580e1018a05c436286c727c6522c78c8241095e070ca4f8e68a9931d2c42387dd0e9221643b5874710ae1fc40d380df01c20f9c22d80c50126019436283d10712004c219817d086e063423f94918a7a06ea3f1c1a701c6038422d809300ca1b1436387e32992036414182871dae3af425782411cd200c40ad53ef81be038c337866302be07041bf82ea8fc711bc0d380e107ce116c04980650d8a1b1ca6580d905060a1ca488ebd0726506c11e83d11c4a090c3f1843d27de525aa65c0650e921d2c42c88470ed6) (ReplayFast.packedGroup 6 0x370606286c50d8e3a4466d8ee69b33031436286c71d0a336c75e4cdd818a1b143638e931dd2336e9b2818a936f06ac0d78e7f04023a5a4a5c6c30d8a1c96979815b80ca025c3928174818b056c07780f11e0a4c5406249479d8e3ce433586630d8a16fc796859f1b811fa641d87cf0f9a0da2062c15b01e203a407780c50d8e3c14799943529691d3e0c681b882c3329ca1f415b8e9e05840ad8f6908d23d2a3a7ccd902c303140b0874f1e521b0c3628ba90c362e923ecc065136d1d3e361816102b61b1c1b087d90fd209e43a782bf01263b5417093c11cfa3d2ca208109034a515a3a7c7d90fd209e436181610d8e0d8415f815b0126019436292ed0f06203c3a780d90352510431d47e98fb2056c0b082278d861b1c1b082bf06ba0d8c03286c51dd6027499c92ff04823b5412181c304f64a4a0bfc5e71e8d05860ad8f3302fe05840ad80c5060e1b0c3638cdd0d8a336c30d8f6882ff089ca05815b1dd505860ad87e9012601943ec8161044e502ca2980d90e9221643c4876b1ede3ccc0ad80c501261b1c1838947030205fc0088105031a08a41218247048a396c71c8eb12782017406f80be904b4ea476d479b813a03643a388570f361b143638f3d25d20afc0e18ca7047e090c14a47e9834e3cca113c22702b6031436394351e65089e3ec815b0d8a1b1c76a8eeb1e660a1c04e8241047a069c0e18243044d1f660b08f0502b738cc0ad471b860e0b0c635415b82b61c6a113c09300ca03643a588470efe03149738209057e329a0adc22702b619147a9471b82c2056c77e422782b61b0c363822706c21c6c1688f168e37058477e93c10d861b1c1b082bf012601942388ecd1e9a09ec0d4933301b24ee4773422782b60584062809300ca089c38d940b2782514c238846f26de3d1c7968ee701b21d2442c876b0f121fa4a2e843b083d1c6e0ad93c10126019436186c508e24dbc7668f2d050e03643a588470efe4bcc766806526d64cda113c1611df9056e0b0822726b2056c36193ef044e1c6ca0580c502c21f6238dc161044e056c062809300ca513438d80d9034e52ec79c471ba89a0f9c36187470e96215c423872f0fba1dfc38d853b104a1914a45806f00ca3b6ca45807d000e525410448258cc619ac2df86c31dee3b047878f090dbe167c6e14227a782056e0b080c502b6502c1139359104a252c0d38d98929703140b0815b2816089c9ac87d9904a51fc1f3809300ca03643a3874910ae2164397876b0fb2252c1838d998c8a3ce24a5c0c5012601940c0800500f9209636186c50d8e50347888f0e8fb33b7c3228ef0844f056c36186c708e2089c9b794c3268d089e237847102b6502c1f38161018a019436186c50d8e20941b082bf05a20b844a587d904f23a746cc8227199d1f661f3809300ca03643a588470fba1d747a28f230fb251aa74ecf09095e39b24a5ceed1dd239ac1c9933d095e1d8ca0f83d0904b11bc0b0809300ca1b0c362942d08de056ca0581610126019436186c51dc63b7c13e935282b70f9c0b0815b1d4620940d38f390c8a3bdc0328ec126c6167c390482582c2056c9ac816102b63a8c74e821f0126019406c86630cd616fc1f3894b1d663b5c7638edb08da0c1ca5788249297087c0b08ea3018a3acc763894b1db53ace049806501b21d2442c876b0e8e215c39780c502e2532c03e859f000a3ce4a1381809d475134a518f289d3b1b2c36681610d8a0384363815b1d4608f412081d104ee00d4049806501b21d1c42b872f1d3a3acca3093729d671b1421984490c8a51ca751d4a11de13a767608ea31e1e0714a4f415b87ce058403286c30d8a1b1c238815b01a606a49b78ed71e120d741b08363057e26dc7598eec936f038436286c7048208f40e182432525056e23881610126019436186c727160d8415f815b1dae3c2413d80d92772511a0adc16102b6087c4db93c705023b024dbc15b0d861b1c9c58361057e11bc049806501b21d2c423877f0fb2516c76847d98126019406c874b108e1f743618ee082b71b1c361938b08de03841f381610126019436289b7048200c40e8944702b609ec7688e9d007e01f439788570fb24f8a0adc0e302c201947808ea3072600fc03e872f10ae1f641e884af02b639b2a23c6c501c21b1c1f386c306ba0d8c4db823d0486019406c874b108e1dfc97393638d861b1c1b082bf01c24d8c76049b78d861b1476f8ebd04f626daa1ac30716894e2e23780e107ce058404980650d8a1b1ca1a938b04820744a238ec71dee3a9c13d948ea88f058404980650d861b149b69352a86b11bc0b0809300ca1b0c362942da8664d4e9a980d8a717058404986c30d8a3b7c7718ebd04fa26de97994ca82c305840c88f4b0322115c230944b1ead064622b845b08b2512c7a3416182c206440d394be832306440b08f4a92971b0c36383070dbe33720c8d31503210d3606c8f190e9106460b081912816024c032834d278251fc06c8f33286a05841a693c128590d360b081912816024c03289b7288251fc06c8f330e9221643f4816128820644a0580c501260d344a5846d29664e2c7ab544188e23d824dbc1610322502c0628065136e3ccc0b0942d818a1b0c363942d060e337436f8f68a85b05840c88f6fa8163baa4dbc09308de3d5c7998eeb07260a0c18380d90e9221643b587e91edd)))) (q (q (ReplayFast.packedGroup 6 0x20b43a680d901d23dbe9968e269e4703144db86c70136062c0888101040201947788f731cfe0254235875f105a1d3494980d8938705fc361853b0cc6064433585bf289a05fc06280650d861b144db8f23013e10d40198389072e4b4c7478e991d2e4e3c1f084690dbe0f4c4e187dd108e1d2c20e80d89e4705fc79187151edd4cde363809b0316040410080c5136e3a04a458edb05864e9c949c0e91b313c8e0c880c5136e51340bf871501e24d140628e991d0a3a4c2cf815a8e2b1b1c7914473818a51a20bfc17f0e2a038c7b782010d8e03840c580310cde198c2394f6f818a3a5238ac17f198a1c547a54cc581c203140c386c50d8e52cc2368e951eae062c2f3803104823baa38ac663032219ac2df817f018a1b0c7b48e951daa3d842cf82010dbe39f42578dac8a83198c33585bf1dda203438a417f88ae038c0708191018a019436380f10a8205fc4db8cc5281650c47198201031600c408081111dce39dc72a809502c603646e0c2150e960afc9b04cc5818a15040bf89b7032251347b7417f81c203140c38cc508da05fc6e04f6f81e2115c07080650d8a1b1c7198201031600c4080811104823b9c7668e771caa0254161816326a13ace22b80c5030e019472e809501b21d2c423875d1cfe179c7688e7909e6395a73fc0651d02398c2798eda9cbb115c070806500e6337475e8e6b012e0b0c06c9355276938ce0628e9099ab0f9c078845701c201940ad8cdd1cf2395c04a803d02c64b922a0c66f0cc606442a082010686038c36380e1195f062c0188473a8f608521a1c6c70d8a03840c58031048204440808201018a061c337866305e60d0c2368473104b06ac7408e790c53179c7354473a86203c422b80c5030e0194239880d012a03643a588470eba2094032859f1d02398c279c2c3276511ce331866b0b7e03c422b80e100ca1b0c0ad8f5f1da2337473c8e57039202542794343840219bc33182f30cd616fc36386c501c2062c0188241286204440808033262206341f380f108ae03140c38065136e11cc21984370c520d0ca44809501b21d1c42b873b0fe211fc29e8cd5044a02ac65786191b334cb471f4caf8d86370c28e8d968c5303144db86630cd616fca1880650d863dcc7768ed71cfe397404a859f039213ce16181630c5232ba1a1d43107ce03c4062818700ca0d0c406809501b21d1c3a58857108e1fc43ee847f2952145c74084f31db52036778859f1d790d0e331866b0b7e50c407880650e2a02541a147158d863bc475e8e6b0dbe0b0c657454181e2115c062818700ca3a64145871528164d0c9e7846d136e3a5c06c86df0e8e1d2c3a68857108e20b43f887dd101a52a42a04715818a3a6414583e701e2115c0c3866b0cc61b0c2df8e850b3e1c549e7846d1d2e1c94a644715818a0194a0d87151c411c960628e991d0a167c331866b0b7e0a2c078845700ca1b0c4db84731d2e1b7c4e1834381b21d1c3a58857108e1fc43ee94a683230314363841d03223a34799809b031600943f180c527923a34363809b03160444728816327a2019422b846f08e23cbc79a8f2d07263aca0c8c6c50d8618ec0c8841d018a1b0c36380e108ae11bc23889b71c661c9474a94411eae08040c580971cfa04042578d9d199e0d0c6cc4e33818a11c44db845701c6038420e80650d8e37047488095050608040c580d91cee0404088874b1caa211c0b1875d02a238cc1618ecc8e4b031423889b708de115c0708191083a1b0c363872519ba3a4c7ac8095050608040c58e79020212bc6ce8ccf1b330d049d347258e4a502c0628471136e115c07180e1083a01943638d990402062c01881010222085c2ca817502b61f7c141882d1dda39ac723875f1e8b12bca3a4d998e4a502c0628471136e115c20e8e870506252a392c0c508e226dc237845701c2107436387251da233747498f59050e02546cc4725818a11c44db845701c21b143638725031600c41208ee105060a1c75e4ee1883a252a392c0c508e226dc22b841d0d861b1474282870e49064620e80c50d8e06447468f330136062c01287e3018a4f2474686c70136062c0888e5102c64f440c3806508ae11bc2388f2f1e6a3b847964f238136062c01287e381fe03920c8c6c50d8610740c8863a883b031407480f11c724cb474a4191818a11c44db846f08ae038c07081910506025403286c701b21d2c423875d083a38cc3f18e95288208040c58e7d0202044478bc4af28ea396a719c0c500ca1b1c7488201031639dc0188101022239540b1946302a11f8e06280650d8e252c7498f590402062c73c8101022212bca3a8e56883b064404a8283018a11c44db845700ca03643a488590e2e11bc070841d1c661f8c7ab441d812a03140c380650d8e3a447668f470316072420e81010222005c01e8e549c67031423889b708de115c07086c712963a4c7ac8ed11b3308040c58e7902020b0ca2b4191818a38cc6cc940b1dd63a1c0c8809b1e2203fca5c4f11818a3a1c1008e6b0d8e026c0c581111c8e058c01e818700ca11bc2388cdd1dda3704770c41d1d670f9c257807b07a23a8e98e872e99b7031436286c71d1a3b8c04d8cda9b334f0471980c501c211bc2388d991b8233744db82870fc538ce07480f129691f8e04b8457018a019406c874b108e1f744a58e9528821f8c10093691cf9) (q (ReplayFast.packedGroup 6 0xccc0628e891d263a140c8845708ca53120c8c0c51d26025c07080650d861b1c06c93330e963a1c423877f27220d820bfc0e1018a19bc33186c30d8e0d741b0836f27b20bba070c0c500ca1b14363817f01c23a3477b93c9013608040c58179006200cc080811103223cbc21a8f2d08ae11bc2368cdb048251fc79c8f35012a06b427980d88323031407093c91d1a1b1c04d818b022239440b18101004a00c40bf8179030e025c0c88ec728163b8c66a85e71e7209740cd81ad279a3cd20cdc0650336036212ec4611e59066e0328dc08323025c06280e127923a34363809b031604447288163262206340bf817927a24e6c39888590e7a3ccc9968e2f087a029a070c17f018a1b0c0708191281633549e2819b04ba3d4c77e86451e950976362809f00ca1b1c12e8e5b2622062c0bc80330202044421a843308ae11b41a1843109e6036404a80911edd13ce032874b108e1d743228e7d1e2e3d82218c0651de23a047318f69012a00f40b193e08687063406281870d863c247368e9d1c963b7c7878f050dbe334c01e8163012a0f9c1129405180202f4715425d8402396a0c8c0e1018a1b0c0c8819ba63e26da0c8c17f26da038404f80c50d8e064477e8e911d9a03bc100818b02221c520c8c17f01c24db40c886c5013e19bc33186c30d8e066c100818b05e600cc21a834308da39f476a8f691ec20b0c36f84af1935066e9b68191018a019474c8e891d0a4e3c23480ef28a2066ca5e83971d1e0f84a658721001a082a0cdc0c51d3211a49c78e850cc619ac2df846d1caa3a5439289ac83231b1406280650d8611bca4c94bd00660e5c9698e8f1d123a447428e8700820f84077807d0e5e215c3bd863481c303140c380e10336502c2398201104a06447a380e10336502c23986c70136062c088817f02f20804a18819100ca1b0c04b825d01b2115c231846525d5097606281872816150412e85e71dcd09763a388570e5e0194731803d04b9066e0c88e330402066c0d58e76833705fc0708191289a38cc363809b031604440bc820113860384a26817f032238cc04d820102f21b1c0c580310202044472e866f0cc60bcc218819b041f119422c8f6883374f5404b86c70136062c088810102f2080403280d90e8e1d2c42b88470e5e1d7473f84f3041e066c7348e4504bb058c03c420f812e019406c874b108e1dfc3a388570e76090c062818725ce186465392e9041e106c00381c5058602a4733825d1c3d13ce0328e6d1c9613cc76044318ebe4d9c791419181c205fc06281870322502c239820102f2209423986c70136062c088820128624d1403284310c523ba473c8e57012a00f40b180d90e8e215c397894f00f518a6361853b2862019404b80d90e8e215c39780c5030e0804363809b03160444988818d198a252c65f85e71b3110c623986c70136062c088810104024d14062818700ca10c404b80d90e96211c3ae85410c52179ca4594751cc518a60328e471e8a3bb22a0c6291d0110c60328ee91cf2395c7ac809502c612bc116441d9e023b7c2f38f0e832303840bf80c51cb606444db841d068633120c8c17f01c2513472d86c70136062c0888101006208040bc86c31cba14ec070944d02fe396c04d820102f21b1c0c580310202044472e934500ca266c06c874b108e1d7421880e102fe513472d820113361b1c04d818b020219bc33182f302f24d140c8854127aa090c670499b8cc619ac2df80971ebe39e47ac9395095e266a670c6630cd616fc032933725ce167c67083351e791506780942b1cda3a7404b93a68323396c04d820102f21b1c0c580310202044472e934500ca06442a08f23012a07249ca92e89cbb1b1436382411d65396e0628e9926963a2272ac09d018a019436286c70482070c974820b136e1c841f38cc49c832bc45778337160d038607093c08e2b39dc38a8e5493873b4473c8e570e2b0b0c0b192de883b0314361853b136d05e6996817883230e4c230809726da1b1c04d818b02220404100806501b21d1c3a4874b10ae2164423872f0e2e1d743bf8191083a10c67348e45274a51d220ec6c70136062c0888101040201940e48017007a390416192ec83231b1c04d818b022208047238e6b0e2a3af2070c17f018a019436286c701c2038c22b8471083a26dc0c88201031600c40808111048233542188f471cee395404b816301b21d1c3a58857108e1cbc3ae939b02a2518c766443182fe1b1c36280e10322062c018824119aa044410080c508e226dc0718431042e16542d689c299ab50cca298ede938733547b28eeb1eae3c1404a93ba929710740328e471cd63bac01e947888631b1c36280e102fe06440c58031048204440808201018a11c44db841d08ae01949b68e5d012a03643a388570e5e252c2188ed11cf21c5472b494b883a3b5473e8e5b0e2b058c9cd443188ae05fc9b680c508e226dc7704191818a11c44db841d08ae3a247498e951d2209f44a5417f818a061c03286c50d8e06440bf8e8d27923ce404d818b27a200cc0888e5102c610c404a82850bce3cbc21a8f2d08ae11b420e8f331e6a0f9c0d692e48863336c0bfc1910d961b140bf89c328161c54239809f086210d4a5294b89387270c0bf87151c651d7e363809b031604440808201018a061c032809708ca179c75e8e471cd6058c16181510ebe) (ReplayFast.packedGroup 6 0x3b447808f5900da10c4034846b1d5a1d5c0678e348ebf3ab478086cd0d861b2c3638ee904de0c1c5ed474d81c20d0c3a680d48ebb01b406787468e9b1d343a38541018a494c70886df0d862ea23abc24b01d64b9a3a6c17f06c64db40d38093018a38647b9806d086211ac11f80cf1c7d10d665085c3193d08fe75c80eb04961d2a0bfc09d018a1b143638df501f610c40bf801f009e4fdc11f417f818a49b46fa40d58686038406a843502fd1d2e76d806925cd08f6034809d0d8a1b1ca59823d04864b8a3a3c09d0d9a1b2c36286c7264608f2392c6c50d8e1074a06945886871b2c36680e10d8a0d0c04e86c7047a09040e8827701ee009c00f936d034e024c66c80e508e24dc4392930b0d8a03143618def24a64d04979879a8e4b03149858df4868703849b681a7012603141a18e071da23ba403481c9060e150438dcee91e0238d412380eb04521e2442c874901b23d5c22d8f468e2b1d3406c434381c20d0c9e684348c6b11649d144358a8210d2314c10502f51506027806d261510d636686cb0d8e09cc2288541060e10d43148f051ec2091c27d8bd6886b1b3436582730d8e38ac71d84fb086a2f5a314c6c7087a2f4c661824709f63c222a0c6cd0d9609cc76f8e271dda3bac27d843d17d210d6711843180a649ba1a1d36d034e024c0628def1c1637c46fa806901e6116418381c901b21d2442c876b0f1208a41218247048a377c6f5809900b24b8407b8de3017e04140c6817a844f1b143638c6f18d6106c63240e1844e03140708de6844f089c0628dfb01c3038404e86c70d8a10d412042278d8e0384362809d0482009ca03941b047a090c1138093034e0d0c07e843086874d149b88342886b03f421a42278d8e0384362809d048203149e080df044e10d46f3422781c24f0406f86c70d8a027412080c5044e10d46fd42278126089c36280e1013a1b1c11e82432836501c9b8949d06864f0406f84f38d8e1b1404e8435048111ce00b94810e7d0d0e06283431c0d10d60138431803e020a1a1c0c51bde382c6f58ddf050e011421e80ed04bb4dfc0544227844e3a349e689b6844f4f349b74191844e06e2070c431068651a433180c50cd61b1436385bf01c237ec7978ec71e5a3ce403680fd0b3e179c12e894681c3198c1a1866b0b7e10c4a34866f01c20bcc363830703223b4473c8f5f272a0b0c636419188620d0ca34866f0cc60384179819126ce0c1c21a86c709e611cc63544f38cc619ac2df86c50d8e13cc76d85e718f23b141bf8cba89e71b1436382c31cee3a042a094ac88e7037c07186630cd616fc36586c50d8e31bc63685e708363b6c7a98c650b3611442268f77009e497a21ac0c50d8a1b1c6f78de51e8238620c8c3070cde198c179847309f606447b94431868651a4337866301c20bcc7718ee91d7a39ac161866b0cc63b9c2df880d09f232821a1c66f0cc6038417983431d1a3a4c7428e6505864f347488e97095e13c464a434381c20d0c337866305e64f3421884351e5e3cb479a8e73095e13ec5ca4435a79a1b1c1838473290610d47688f471eb20b0c2578c6888e71b1c0b08c6b199e0dfc51a814f1ce110d636586c50d8e520c27d8ed71e9a0b0c6378c690836129c6328f6b08a21134027926a886319bc33182f3018a1b1c6f78de51bf6494c38d43438cde198c1798ee31dd23af473582c31cd64f347738eed095e13ec64a417982f249da12eccdf02e62ba4113d37b010506462f394b082ff031433586630d8a1b1c6f78dfb1c0e386418385e70b7e52b4701415f82be05620bcd37b25a9057e00e92d481c303fc037866f0cc6057c92d82ea81ab3bb4778866b0cc63b9c2df880d2891023602a808c819f013c98540c581c24c54062819101c1031607080c52816033c314932d264e03549d788091c45035606280e10c524d64067809b00e24c4436386c306ba0d840d880e508e20b840bc8e6d035a3c22067c0e1018a1b0c363836105c2502c0bc9349279a11ca062c0e10862033c04f817f02f2032406980e1018a1b0c36286c71d0a3a2406a8e8706ba0d841208363057e00d43ec843481ab031474280cf1d2205e406a80c901a6038403293c51e524e3c9b5872107ce3a52067c25d019d08864168756819f05fc0bc80c901a6038406280650d861b143638e851d12033c04e92ff0482090c1ae836103864cd2067c0c51d2605e407086c30d8a1b1c2398e8706c20afc06787830c6e203c2ca87e11d2a05d4748417981c205e43148191a78a4d620bcc0e103220d0c98a8178832303840c886c30d8e0d84170835d281601c427980d70c6a026c988934f031a18a49ac932d0362039438a822104f2391c1138f1102c627b2110c0cd018a061c7258edf1c563bf4782803d02c608841f394048e2b39b413c8e6a8c6b03840628e8704f24fa2279c0e103221b0c363835d00e20194279809b2622062c9a781010362039422b863501b2025404b8cdc8c6b038436186c706c20b4415f80650e96211c3ae86351c9e054231ac0e10d861b1c1b082d1018a4f6a314d31501c113ce07081910d861b1c1b082d1018a3a2a0c8c0e10cde198c0c88343040205e49fe92dd06de0bba1a1c0ef01c203149f4419181c206441a1843184024e5a1a1c6c701c21b0c1ae80c51d0a09ec6878e888323064412ec201272e03820c8c17f01c2))) (q (ReplayFast.packedGroup 6 0x204642f8822901f217c40f47c38f8620423fbc7c30fed1f5e3e187d69017203c4174779901e1de2247c82d091d201e41688068e2f216438b47d390b21f4a3bac8590ee9196642286588ff3210c32c4723907a1962289c80b0a25123e3fc848e802f1c8c00b471f8e3e005a38ec71d002d1c6638c80168e2f1c5c00b48cd860e069c1418346884701a421148258212019c997480d813a4ab2404c67925491b0633c86c08fdf027494d442d813e10b2063c099018d030e04c80c28b1b19ec2c6421580e20852217c09f085d10ce04f84328c071b14301421980e2086210bc071042d086e038821a848302741204239813a08e211dc09d04751fb604e924c8e071b0c38147018d861c0237ec6c30df90c76363831c8df71b0c37d46ff8d861bfa35cc6790d71181e3628606811701b404540c18132030205fc099017d162e33d858a8b2719ec2c9458f8cf6163a2c8c67b0b21181636286048c031b14300408780da021a35dc6790d751afe33c86be8d7b19e435e43238d8e0c8a18fc6c7063d0c6e363831a8fbb026c91e4185813606120c4c09b03111f6620c822882b302740ac47c180aa49aa10ec07104391efe0628e188f3b0314708479b818a383a3cbc0c51c151e360628e068f1303147014783818a37fa3bfc0c51be91dee0628df08ee303146f7476b818a37aa3b4c0c51bc91d7e0628de28ebb03146ef4757818a379a3a6c0c51bf51d2e0628e148e931c1c36d473d8c1e1b6a067c06f019d1c962b380368e3720e43cb46df81de4e6a364c61304dd057e037815e8c6b1e743c44057833a015c0a246298a9206ea295c549037911962a485388837203c3e0434383564b7a114d315010508063e187ee8317215c3b440d5812203ac12580450149020e04180d501360314363818b004a007496a8e071bf6025c9888195031a4cb410080c51bea37949d88ddf1bc609f403381ab008608a4052873d10b21d2431a8e0a84530314121824727aa37c2041c08300e20354100809b0cde198c3638cae841f09d40c8c0f9054105fe01983c682b31b14363824081071b1c06a809b0316007401280ff040219bc33182f3018a05640418dfa82b31b1c04d818b003a009407f932d02e2061c1008159010605e60628df882b303fc1bf808302c203143658def1c0e3794161841b08a2064463840d581aa05e47498e9100d611841a18e891d1a3a2c0628de701f6502c7438283268601c421880831d06007401c804f00aa09140ac8e211d1e39940758441035609720bcc17901aa05fc77b80c51bf603eca058ee31e5e01c436686cb0862020c753826f00a2013c9bd8055048a394471784651e5505fe0628dfb01f6502c03886cd0d9605fa0bcc0d500e218a40bc862901f614ac18380d528160d0c66a81a7268601c436686c90d961b1c1b183870862022c041826f003e0074028804f26f608a40ac86df057e50ec3e087bf101e20b43b887ed0f1a083c7808e571c6a388c0c78aa6841f069ca2e820f09f2519ca4246df80e219ac33182fd0432175c2da415980e20b5c0ac42298c52035403880fb0d920d0c36683870106013c028801f01160f64a05843106c614ac1838cd5034e4d0c10b82150452165415f82d7279a50ec3de87c10f7e211c407882d0fba1dc43c6946d0dbe3ab40e3871a8dbf069ca2e846309f60f4ca4346298a560c1c1a186c70c522d1406293cd24a518a60628df5083a3862295c0d528160d0c03880c51be203ec7748edf0d9a1b2c218808304de0144027937b00aa391c7138e231dca1196229818f08822aa21a1c0d5281601c436686cb01fe0d0c0bfc46502fe13ce07f829c868703fc1a182a088d700d41e3446580e2014c96a4343818a0dfc6fc423f839e07f211ec0df0a7508a636388cc844f4efc117417fa5f209d2070c053252d035606a80e1279a51a406284f31bcd038606a8e93012e03847468e8526da05fc74480c51bce1b3436186cb0d8e10c42798e831d0e09bc1228e4082ff3a344db8e8900d23a5ca2780c51bce01b41b184311d061d5c0678e2081ab038406a8f2f1dee05fc79c86451e6505fe9e68f3509f603146fd843109e63bdc75386cd0d963b8c137824515f503660368053010d0356070834301aa3c049de8f5e81ab03841a180d902fe03520c8c6c3044e0cdc64140d581c20d0c06a823d0e4a036420e80fb00da064206cd36d034e024c7878edb1ed201a422c80f301b21d2442c876b0f1208a406284f31c3108a60628e1901f6069c0498ef1284e07241148243048e38fc9be92e1031a18a4731423da6da069c049823d047e05fe0bf875d083908fe04981a726da08f411f93ab083a10c4036846506c6069c04980cf00d2191471c87571d611076062934c847f19ac331841d281a16fc671423d86c61b0c0628e191e1e3b6c7b480fb086211640798eb9047e1d2c71f8243048a4df477881b5047a14da06ac34301c2031406a8e071ebe3d6436f84f3018a381c218875e81ab11ac1a180e1018a1d3406a852b1c2213ce07d84f28a5711940d386c309f61b7c4d98179012603143a380f7037207040c6819d0a7a378c2958105102205f43e187728e9b4db40d38093018a19bc3318e191db63dcc036806909f6058421882bf05e63ae493b81c5031a08243c1880f0ee24d7c0be446b868603849b681a7012603141b1874d1c0e) (q (ReplayFast.packedGroup 6 0xae43d187ad130a1a440a782c721320c1c84b52b78d224ada9a0c7ab0ff94cf600d802d03ed4ce6015815ca66f1c2437f53358b4e19da999c32b0132006c04e802d251a39e413a482190421ee2740c4611d014cbe01d807b28062102991c81910c54c660eb8216a62b016c061530b97162dd41d38b66a60f193c32984b283bb07740ef8676a5f3025413c93dca5e7073c10b52ed86fe0a62975c09708c61f9a974c287035e4de2972c1c503dd4b8e34386e2a5bb111c36d52d584aa4ab60e88238a55346ac8e5837306b146d61bf837123690f3e08481a500ce503c9bc93a70e2e4edc1e78210a54b422402190caa4730d9c3e387c92596213491c46e58dca2122916d22d2326167c910529b8b9615e494cd2490d454a5e2aa8576a52b01846fa52939c4a039404d9290a50f3acc2f652778c9649ae3948850a4d341240b39030a4cb0bdc35e526181ee411a896d12b225a166487e525f88b60f9c73e83d4a4a700ec21e80a6a49b13ec20f523d834a04240bd4f77a8060292669c04b19a53dce30586029ed7047495c4f698e2e1cc2116c06704593d960d2817b2852054a7b0c58703f93d7e03080369eb31a7433b4f57852e0cac30980b504e518d613c82950c6a4fea7a9c5910c1e18440634f4d84f2071c122822a9e970c5c1ac4f47862e08e27a2c5ed1e830ccc10f831a9e7b099c07c80c29e734ac43e44f3586a20ab418d4f339642172c58d4f2f8aa615ca796c80f10293cae38686da827f051400e813e9e53186c3714f238ae23c5e409882687930aec32a8576877f0efc01083c8905720ac3cc92309e23016c224839707813c3e29184fc9e131c3c2a74f05854a0cec1634f018ce216342c5806107320f023c8c8110f211ede3db92b124c53bf611a83208bdf186c2f74ef7816a1142778c55d0c013bb62b080369dd719fc3524ee9876e1152773c7d30fe53b9642586a49dc719ec39e4ee18ac2157c01b4edf812e02542f74edb864e1b6a76bd3e706cd3b560d980e4849f0a441274ed1890a13f2766c2350c053b1e11a831a9d830a9c1864ebd812e02547584eb3909a209a758c5550be13ab61558341061d3a9e18b83609d3b01a43f0937525f64de4006820a9d2f0264a494e95803a07da747c5a50ff3207c3fc4e8d80b60302745c307069d3a2665e94b7072e1152741d3930fb53a061c983ed1cff0f4c73ecea300f9211e03384af108e4a140ab4e798cf607f273bc04101de0fe403e4e738ac61802738c04f018139b608b815c9cd7184c2294e698ac618ea733c0fd1ccb01549304e6383560b0c0a84e5d822206540c44e5b81da011c22280a89bf718246fd4e5780a6102c0434e558a9a1b6a728c3730381393e01f807c8e4b15a43924e4b8dba14ea723c09505064c62113c09505060c1c1134e4587360f0271fc38506fa1b6a71dd26f1c730074a104e3581fe0dcc14c4e33838a50dc717d303041138ae397845d0fcd0de61bc86da9c4700ec1f9844500f63886a0180a69c3f182c3034e19a57a0d9270ac55d0b15380e1ae835f0652380a708c06f01c9383e1b993ea9c170c1c0d3817a9c0f0d7c701c2ad2521253e0e3822b129e07c26ffc38b07a137d61cd83c485cb11c46fa42df85ca0b7c33b4dfb8aba181a6fcc5630b7537d637c863c9be300c40a04def854e0c226f5c445014d379e15f83589bcb0f1430784509bc712046574ddf806a07f26e0c2b7259636663e383649a1f054c941871c99c703dc0dc426b84d609a436d4ce1857e0be266ec7e70ea21cbca0f8cdc99bf1adc2764cdd80fa336e00483d099b31f4c21b83ae99ab12bc0ab4cd3893a04e2378c6f10db50886110871c999f1be429d4cc5a4fe07fa65fc07d2606108a65dc73300f932be39187a2994f1be41ae4c7987160f4a138c37105ed09b613886d904d931be02c80f704d231b60d080be8a731be429c4c698c161b6a632c6f906bd30062cd83d497a71adc5e94bdb8b0e0f125e9c53d09dd2ba6181836306b12aa63998078954f18341394a358f9a0d9a1cdc39b073219da4e1c05904d6112c06149b783521f9a4d9c6b305f126b6377835e93371c14932494f8eee1e2a4a5c27b05e303ac022824b12950ba6174866905e1066e038819a929702449ad425d812209724a3c06925d1217e0348f3c90b7122c954415b88c2056a390c06b0e41216604a940090af03c4a37484f850e4c1a423c46326d1211604894049087170494a471388b61c4a420c091292d20f6140938690730314929482f80ba07da416c3fd250d20a63639298904719e4934407d80ca01f203cc06500f101fe032807e80f7019403d417b812605ea104c069041102a604880a8815b0244056422b812a08aa0bec09302f90606049818087a701ac1e940a581220292210c09708410f4603583d087af01ac1eb43d580d60f52106c069041908460348210841701a4105415780ce055a0a9c06702a50556033815482a3019c0a8441f812e107a053c091014d02ae04880aa845f02541174425812e109240cc84f1081200e42788028f63213c3d84765909e1d92409c84f10311e4e42d87928e33211c38c4777908e1dda3aac8470ea91f9e42b94548f9f215c3f347cd8f9e1f323ddc7cf0f751eae3e787aa8f331f3c3cc4805902620123f2c8130fc9208641c8828903f20e4410481b9072206a391c85f0e45) (ReplayFast.packedGroup 6 0x4360868381a80a0de61c08378879703a401d8071215e018c00c802704f60f2c12e90a90486161c0fd4bd380da3e9a0e6cfab2966119ca5090d707b201bc03683e707ca3e547d684af28ee2f4c0368fa50b0e3e5c23e81cc9f4b024404b8f7908923e920e6c06d00e23e640e281cd00de3e540d680630ea21f0c29689470dba038c03685950c3e18f47d75477a9660f9ca5083e500da3eb486b86b728ed52cea5090d7286a43540368fa307fe436ca58c6b7295f0f6427654ad838a0822a55c225246552a630f85a2a94f009495c94a586520612a51cf9d21820f9c86254a1a94250d486254a1a9420064036802507ce05047ce54a1a86a4302a3ac6830d494b3e96786a2800b03bc13d87e7045a1cbc0028078a61b038c01494bd261a020a86bd43528ea528486b83fd21a952861f583e721c151d603694751f45527e25788e0a92f525c1f5949d87ce47baa4bd1e1292b0ff48ef549380da523c421949307c6409aa47c3eb291d524e03688432059523e1f383ed2451522e0e48946a91307a415e89190af14e061409380a90f06aca55413b804a00640cf813aa90b1a7417c43cb84f60714125825d01520f2c39f93b70415520e34986b8a90301b40138243047252047be82451f015206123824b1f8d51fe31686fca02300a400c867b07893f8e22d806d00c651fc7f1809505021f9c39d94810bc6038c06e806d0052006430786110b0a030c2178fcd1f124044124843d015151fe013947f0476520630485e2a8ff18442f147d98fb21e32983d3070b453eaea1a8faaa6874d0c931547d805200641e2860f078151de1ec85e2a87f212c96588b2a7df01c48c6943f231543668b783fd22d9100620083fd07fe4882200d21b0802487a7d5d3ef11ca3eac0368fa321aa0ff486b854921b150761ec90e3805200641e04faba7de23947d583eb07ce438c2a490e09f5701b47d593f700da51da0e6c06d00e23e6406e828704f63e7ca0e8f9a839707340e58722a8f71c8c4245479894e2252a3bc54928eb3ea41f18fa68fcb0f7c80945a18ab616322cec7e510a505262f185e10ab61642086c0dd0bc6184414e410b84f6018ca0793dd27b21c5c97d85a10b3a042c08682090e46052442486a1113d51ce2a98570a8e30a1ca5545bda5960af22dcc5bd0cca16e2a37c3e123ad2f6e014801917b54f8e2c393e295532aa439f46578cae1944259546d90d61f9aa35c67f0dc151a6038806d1fae0a2414390230df24022a33c613017a1152a32c393083d518e9cc884aa8c307a42bc545d81ba0702438c06d0122025c4388f8508923ff2a2dd4511ff524e623d8938a8b31e9c931545780da3fec1f290049cff00540038e7e9f7b01bc0368fbd07ca3eda404c69310115156020807b075e1f4c39850d1a8aa0f9c1f990d0a8ab01b47d183db1f41514e28388e48293052c0a49316a8a30f9c1f991d2a89f1cbc98e83d0a89b3a0c053544b8d2e0bd49ad502f87ce0f94817544987ce478aa23d4370e5e081c3f354418bae10526e0c2a51b8150fe038806d07c60ff47eb543b9e5e4c2648c82b682af08449848156a86b009400c8140a867058c889543181ba070419681baa85b400c88b8163219139a607180710d2a16ec73485bc9db71b1c76d542b8c3e1b82a14c33b257e509e1b2941b8f9a219aa06d2cb0571501e9fe83c4a80b03741505401913622241e68894a7fb01c49f453f791ca4fbe28388daa7d3156c2dd53e38032009c0fe53e18816022a9edc5fd0bfe16d29ecc27b128d1c86390820aa57b4af41b353d1848208ec9e7c2ad279b0c9c18e53c987160f741e853c7838a0a2410553c187a6035c1054cbb88fe32ec3fa5391809e4e429dfc62f0ac616d29dec0df27771be431f53b988924ed61cb842ca7671a6c37e53b183b208529d5c0bf27530ca436d53a589f606029d1c1af051651f29cdc067035a4f729cbc39f0ced4e560d58156a72303d4043538f9dae1a9a9c5c46f0bf20e7c2174f3590221e8a56cd42105e52aee1928f34942b285455d89d702622b6255dc1290266297a50aca15157604ac61f538780e2085c01680e4a6fb212c40b8570a6f71b1c19286daa5171a6437d47fb8d021a822bbc70f25150f261d483c90942194c32b857712320ae21e4c7fb0ffa206c3d583c8a6e70ea49b8c5550ae14cde34d8355266d4dbe1d385cf0ae14b362e5936f103615cc32786550d464b3415d536f8f52214415d86510d454db633f86a0a6b3156c9ac536b8da210a422853698c363c8e2aa8f230bd54d9e30c85570bd54d961978613017a09ca9b1c3b3077600da0bfc01d02fd4d8619d83668bcf45d48bf85e723114d7e4098834a6b71c3435d4de5813e0264017801b1bca113a9acc5d50b154d5619986fca6a7092c832534f85021f9a9a6d2410dc54d2e04f80990c161142380c5330e014d2630b86e2a68f4b2c931534585724d0e3d588550d494ce604c801b013a00b40fe8274a13319ec30886daa12f172c342924a930b15cc48cc81b0f5122e61528129057122ce15282b89157026404d81a291530d0492248938aaa15ca43cc879065a220604c802b0036026c0a081a290f321e445c88ab0a1e24c243cc879115222040998892915304ac094891890f321e44548131116522e64c2850f0a0222e24c2c02b003604ec99c809d0136224c4a189190556))))) (q (q (q (ReplayFast.packedGroup 6 0x38cc15f90e308960f142b681f1048602fc0d086db070626ca054c401112e058c077803d07b24fbc36f872f0e621d649c9877527c64364054908b07fa4232054c1c500520064054824b086e07c42b683c28153009c05380a9031e3e5c1218247113644dc7a39152912f01bc89383fd224914861ec85292022042c09d84b1007a01b43c4806f0a421adc9f1887b02c601dc892910921ee225c88e897520ae37844cb8197020a43c24bac06f00e2058c87e803d01ba018c048824b05e20634094862925ca44a43bb845d25d10bc60e2827b05e225d41b1873f276e3384104499780de01c487e827b07b201b43c49011224a018c6f08197132e43c43b78093034e11d438a4de181ba00640dc81bb017e03042258576932f01bc03890fd04f601b43c480e300c6009c0c6819721e2024c0d38e0b02f6441418193b90472448c121826308b24b9c1b184aa912f01bc03890fd00da1e249f190f7038a09ec35b901101ba00a400c8371112e06e415f818d04121df49c9897520ae12ac2c1844b078525d612580a4913701bc87b916b0206398a44bc37105f51486258807100c6226c0b1810310d225d41b8945d0a92265c1ff918b2376487413d80ef0dbe06b439787590fce054c2908896932f058c0388063231e487c8df922504f603c436f81ad1c5525d644d807112ea463c90f91bf240a09ec078948692eb01c41ff918b2376480c13d80ef290d226e037912507fe44aa294c13b0b3a04eca58852890b30a441b4459d8b3a0fcc1fc921e8b3b482c1ff920e8b0b03740148019053e184c30883c28a5314a41fe83f7241514a690683f3243512c61bf940489570374a2e81b90a9a0e460d086da862706aca38426188f6239209dc06d02163fec09d806d04c240740378fb702060e4480d945d00da01bc7db8371201206ac0388fd706fe3fbc13d82c3062603cc23a93a7109e02447e181971f150e460368261203a01bc7db8549203e06b41c88103062606d4180431380e201b47eb806f1f6e037431481b9203e0dfc1b881ad1fde402480d827b01e60b0c22e8875274d0986036806f1f6e059444a413b821601b40378fb71ff60f6480d813b203a059441684a5099212f41f7901f201e12ac258831320120984a538fc284c301b40378fb7020601c47eb8e630eb61d4c2949383050e037400c85851f1631bc05f82611f9e090c7f281c510b11616021818f027114a6036806f1f6e040c0c681a10272010c7c5431386260dec036806f1f6e040c03181891f86024c294835906ba0afca3486f92046161422f81a126a203b47c5458581ba06e2294c6d900da01bc7db81031c021e2406e801906060c9c9d58f8b0086063c91e81390eaa1db20c4c02503110c4e036806f1f6e00940d581a520123f0c0c4c19906260622258c06d1c021e2420144ab8d66227a09dc06d20364fdc085806f1f6e040c7fd8e010f120f6401480190276053c0a6854d0a92407c1c881cb0db612ac30986110786178c2c244ab88ba01c40368fd701ba12ac258827b050e3fbc8da829e896312c4038806d1fae018c013871526f21dbca1793b708463f9411c823b060617dc2fa901920464e949d18fc3062e4022258c06d004e025404b8fe5203217dc11d44ab81ba01b407992ed1fdd0e46036901b0a92407c22e854d00e23f5c700878907b2037403180290032009c35b858528fa0f0436d843706f606e40c681a106520cbc7c582390122010c07680a71fca0b069a7873a827712e4036901b27ee01bc7db8ffb07b200a400c8549203e06b425884ab08ba04ec35b86af204216141e293fd0b92226a09dc13b113d072e1bd8300827721a409d806d2036042c0378fb7020601c47eb8ffb00c6012c1f886a124ba21247f781cb04f603cc9bc93510e320b041c88722880751f436d413b8ba21a842ce8402821714a4085806d1f4a042c294813b0b0b01b4296900f20360fc4810452d8fca405c1ed90268277435c09d83d924f104ee294810b21ae3eac037806d00c6009c7ca94a11bc204ec3c4900f1f6e3e8c72a81ad2036015c22e8f8b008e03b4222925d1fde09ec12e86450486091c8118fe50bea08ea09dcde107b201bc03688390a5a3e847da81ad095e395409d87e52026015c4ba90171f1203b47f180451f9a16142f1452d87160f6c233853d01c601b403189971f3206b425780571f1e49747f8909f283e1f0c1eb852d0b2a167c36e863d2051427e048827b01d61d427d7c06d1f4b3fec7fc83db1ffd3e66037806d1f6a0f6c7dc47e587ca1f924cbc06d21a23e9a41cc51501c601bc0368029004a1da4a5e92d3095e20e44cb4de180da009400c81411bc12666935864892eb01b433c86b70e16405c3a5898307520e944cc873d12e93e56294807100da50d47cc45299f2a0fcc294943521a9395609d8e549f2f092c0544f958a52042c86b83d924160ffc8e98cdf241d2f4e2ad858a8ebf2144353452987ce0f847d5810b00de527c89043cb895e22520e6c5290f861d8a085c3d9005200641e08025003205040e694b31f5601bc08584af213d042e0e6806d0ebe3eaca59846729420f6480890d7097201c40378bd307da439435b909f215e06b41e590470892112c86e8393070242dc04b827b01de0fb4031800526f201d49ba810b07ae004410293a6879701b43af83d920221adc21b83cb216e) (ReplayFast.packedGroup 6 0x187c30d8d3a931b1a742ad85b492eb2dcc421c5c716dd10062008842929703f41504939a522095494f482d8802409c416902c8803523c200492396da23862e88bb6916b0eac1d48b649137170c2e685cb1a79225e69c85c71a6d01e601d807890f7047c95c4875838a0a1c104487181ea39c20fdc1d103f50976076845f04b921be33b839b0aca00da436c67f25b21b823f7c38d0872107a3bbc36106be0c94948474383ae08ea03cc0e91eee01e2396c0fb27c11abe02683f10ade0eba2c2c60b0ace10ac300452d95122a6c0f48a8a896308d413744ab83b2085a1e7d0b51f3a038485343cb80b602fa1e1c3ef088a011c076845b07160f0c9e487db26ea1f4c3fa83ad09a611fa1e1c3ef088a011c07684c1098e0eb4773847e84c3024c08481a5262d062626084c7099a35f2086c1bb0aee06e2085c6810aa64df435140a9a8f61a8a031c06f0152018c085810d07d60f9c897410d80de01b47dd83e31f71042e037806d00c6062405483d902160f2c0868fb924f23ef2086c3d9005200641e783d907c204341e1806f00da1da4130844b0b0a1b6a086c3d907c20f0c1f683e700de01b43b480dd00e2098487f913120b24f8ca2e81bb0d6e043487c8363031a252c88543cf878209821e5c10b28610f0e03790111ce90bc639f877703e1042e037806300da042c7dc818901523ef435b83e5097221ec47988e10d061a84429872b02d9042e1ec80a900c609840378189021600f41f383ed22621adc037807121fe4044014801927c6153487c81c50962442c077827b05e2160c1e185db086e112c2ca905904161d0c7cb42f181de01bc03890ff00da1da406e86db06f606e4255818d05e24162130c06f1f320f841f3912080c702a41308063079e0f841f393f70a92484c08583cf02c60f2c05443cf80c609840c480a9079e52ba223c19701810f3e03686b70a59018e13081892962018c1ec8261031202a408583cf02c600a400c83c5088e4ff435784ec888f01c403684470e5a166c7ec472d931a04c4491444780da409a1e7c261031202a41ec802900320f3c357940728010f3e1ec84ed04c10de639686e0833307149ec406381520f9422d83e707b209840c48063033200a400c945d286216141e0837106fe4c34808807100da1b6c22584470c1e3dfc7c98f831f0e3e3435b85db01e609ec0d582c3012e165442f419980c602a41f283e707b240441308189021601b4986854d283a06647c98de1089606d42554199a0221adc9f181990b06178a0ccc6b7261a116c06e807100da1b6c1bc837b037212ac197832903323dfc7be8f8305f652047bd8049038a03cc13d82bf10da0f3a36fc77d0411018e05482610216018c0c44585870651721bcc3790601018e02183d919be0f6480883e728fa00a407180a10b0a52f400c83c10dbe10dc076809107ca116c06e807100da018c0138fdd0a9a152496e902f06f606b40dc818d065e0ca405382390e764d3c7f446df87b213bc35a94310db516161ec802900320f04a3e84508a530c443f7452183ee1642239d3fb0f1e4be2201c2bf1e950e06248867684c30984085816310f50986085826101520594a3c426180da02a4130901507b64092130c06d1c1a1e6c0c480dd04c20704a1883830db60f64a3e42c18cce19d4179426187b206240368e0d0f3609841c1837b080509861ec80a900da042c81280dd03720984a3e80a900da409422d8843292638340388fdb0f36042c08181890db60e0435987070a963fcc815827b01e606b42578875133e268432293a705864912130c18d08b601c40368fdb0206018c01381a103320cbc1948f911f8a08e4048804301da06947f382810392391c1e78de720150626085806d10f60624130816302ca4002130c189015201bc0368fb107d644520c4c10b10f601b4054806f03123ec41f394328313042c43d80a900da058c7d78261095e0622130c52100da21ec08581631bee05e405483d901ba3ffc22d826128ba06e42a68549200606b4871843710e2100c0c6807100da3f54031802703420cbc1948f85047203b405382c11fc10986038806d10f6042c0b18fd507b23ffc2948fcb038a1484014801908e609841e0447390f6042c0da88b50252246a130c87b0216058c21b8871020602a406e806d00c606ec0c682610896111c7c28ffd01da029c1c984728a5321ec085816307b22f6ca2b426180e201b443d810b02c63f546fb817900de50c413086da8a4301c4036887b0216058c7ea8df702f203740378043009601247c28ff91f9631bc4e186db1ffe15340e0826186ee0ba47fb82c312710626801854927ed04ee0d684af02a502a609d80a9031251448ef4189827602a40c491e507fe477a0c4c10b00de02a4888813b02c6006401391df01e2062439794371ec2458a0c4c0a90276042c037911102c6040c1ec852123be03c4130854923c606b422e85290666153478a806d0f12037400c87590316054415f86df23564aa41b983030b0a1b6c0c48329064e451405f923d031e420236fc07122fa018c13d946c8a5301bc888807122fa018c17491cb050e0b0c437935084c302a413091de8a4304eca4b80a9827612c429080a9237a0ff48dd40a98a420f642949011021604ec01e806d0f120374014801901de225c0b180a908024fbc13d86df0e621dd49f190d9038a)) (q (ReplayFast.packedGroup 6 0x13fc6bb447ba9522e2420c84ff1aea186c29f855b08f634642ea8999086600d4010839703ee163a4ccc60f21b111ee23d85d113322172a63c67b0c1e4ea2a62d10b0676509a6a2cd6d0a063512a5fd49b20b152be34b82ad065252baa5dc61b0d121b8aa5cc7c906d140be8178794a96b186c2f5864f0dc552ce156835706394b36156835706354a6e0f4929b093e4b32a58c6170c9552be18e831b03061d0c56c54a9a942529e28384ff1ae552866da8d7a90df1a64437549f8d8e00dc159886ea5d32aec1a892e8a90f19fca435499872e10ca96cc70525b132ce33f86851965525e6818c091b7a328ca49c291291f07a46e0548790ba520e925884b0caa4e6294dc1e90b964a6ca3094818ca24c228b5c51b22d551f60f48afca8f304a43d3547798164afc652546d8d3a159433b546983d22c12a31c5230a36368aa2bc743063550fe11d929087f707a457d43f587f60fd41f4920aa87719cc18d5435a4921a82a19d351252d50c64c282bca85f35dc2818d4ea85719e436382ad0d2e19da7f3cfe70475507664384ff1911502e5f684ff17dd4a7e2428bea9bc307a45c54ad79bc213fc2828ad69bc335b42858ad48e4f1c9c351453f8cfe35b46b893d9253e14fc6f05409855a0c8aa03c1e90676370294cd29926e150162428d68a7b34a7c97b93d8a80312046cd53f583d22bc2572c50f15c94fbe280850d1aa94f8e280850d18694f8609890229fcf15847f34db58a02141c6da4ae58a02141c57253a98d8e4ea26adc5010a1a356a9ecc6250d0e1b829e9c2a5107e3b926cfc5231b3d4ece2808507189d354e280850d0a0e354a9d5c5010a0e36e205fc0f7017d4e9625c8414943704ac50d4e07830a381c18f4f359e6a0ada9d1c2ad15760d4434b82f50e860baa6f1c2a51bc54e5e4078848a6fb154c34093d29ddb164c2c683bd1dd94b1e19992c6a6e74aec647535192320af29a7d42722154d0627486b8a62f12fc26a8d26a61b1554152868b25761ea43d1881b0e46125494b49cf8262273a97cc1e9236b46d491d52ed8d4a212c40b92cb252e127c15e52e98e863952972cf410dc54b76199831aa5b31a4c37d45c58d02171295fc1e925770a9415b52a9873a4e5a94fc5570c4a17aa93ec325055a0d4418e5279a02216fa92fc91905751e9e19d87a6a44b0ccc1b245c58b8a1a8a90ec3570d361bfa206c40d00aa1052909ca3510cd381e0c28e06a40b321c19d8d76a40719fc3438dd2a3c70614190496180c625828dac2a528c520b62e6882ca31f037ca5b5023a0461a928b5c51d1b293cae1958f2aa26f209c40993709f2f1c147cb4fbd86763ef24b4c06312d144c601882409d8305c4760512b806600840a05129876e519a893c131057144160149104a24b19e438586daa2470a341b45121a8121a9288ec8111061442e345833b0dc5442609181710345441607194b6a1ff0e7ca5b470386ae1c0a054c5570d0202a2381c69b0e05076e0ed8deea1fb0cdc42e92b51bdd43c623790f0a1f31a642df50f7873e0e5c2c541df83be07442c650f1848200d4a5b50e38b8e422c7dccfb910c51fee2e387faa1bb4aec37150d9876e4d6286bc11703094346a3186a68f4f1e9c45950af8b96192a82cc5d30ab641625e9c5d317a5427e97a88330c91422e343942aa0b31a542da50578c3e361a817d2b1057940ae28d851d1abd2776099813113b93e562698f94a0534fd41b450238b7a212a78bc523285120b62aa8f1726e51006200882ca03f148c6d05019804207f2808c65b0db540262e5924a9e5719e47954f179e2e17c26c5c6191b153fa630d85cb10d93f9e0e885909fcb13942a74fe3a4823ed27f0c3b70b213f7630d92da9f9b0ee422a4fc58f560ae27e1d43f24753ef676b923a9f770ef40fa85909f73213442e4fb58c3e4b8a7d7c3bd08a9244603189109f573acc2f74fa5a6820af24acc06312b13e862e693729f33075c1204f978d261bfa267c4cf09a212ec6954f95899e12ec5234f93898a29627c7c5c3287532ee0788cba9c8f069c7234227834e089a085c5c502153e3634394a89f1703ec0454f8980d24ba27c3c0f124bd211e0d688469d170a0c745415b81e2056a258c60d09613dfe07f8e509ecb01147cb47e587da1f92797c1a927493c3e01f92e49bd703b46f54e9982123d92749c4851e1d388e0768e22908b00ec42247ef88b21fba748c11728413a1e2e18f2e9d0b0cec95f484181d22102414c32510510316062927c90471c2c4114e758126025c7498e91012a3a1ca058e8529323a6433586631ce920e6036878901c61b0c41c853b0f3938363848e0c9de318247784f7b8e0a520a406c5fb10191d9e38287669ec3167c3904ee7812602547604e758b3e16fc4764e718cd20c6a731c1e904a125964b289050c12241a4b2c6110c1a26fa1d5c4e512ca0eac4ad4e55855a0baa719c6890dc138ae1a986fc9c1b0d549d94de7806200740fe4c6d81ee31b26f0ceb30d49350633985ba9a7f1574304858c9a7b193493586a69a7703bc3904d398cea0bba69bc46f0bfa18e2390ce7f0e4114e6238853899c31c1c37f4ad18a02143c2868ad099bf27444e784d513b52f6e34686830d1237625b7cb6f14a314042868a5096df296c28289d091c317344704b658b9a17242e88dd293670f9c2ce4997932e34fc30c8d40932f) (q (ReplayFast.packedGroup 6 0x772524c58b00c207da263c6c729a9130e2618d17098e291226ec4dd1a4e130452455078bb23deaa82c7290f95540e1e692208e031c2438055018d321bf2a7ec61706661d9aa71c29116a54d061488b56a54311b465e52058c3643626f8c41907421132697c7530fb511ee23d85218a4226b628384ff1875137625e84d714d5130e26184dd14b1148661e8501189d136e00f8df088f711ec697852108f6136c38294c70a12141c5ba49a785222fb2444d2a100b6068a26dc9a7135a136c4448d42a38f2fb4677861b240926b64d68d429f5f4d8c2c54bd38c36442a4d6ce710c1e26b44d3852117a60edc7d74bd397a633c627f85071aed2f4e31b84ff0a0e502c30d8d191ae233bc2e482910536471a4d6d4a70a41222623d869527fa156c194860f298e39c42c6858b1caa0ed4a718cf1039e26b42db44db88f61a542ad83292856136c444818326822f4c36886bb295e0b442dd53418ab650ac34a8f010da24d02a4fc743262f0b4418d44db86520ab4a7c855b0c1e39c42c583b509b5269e4d38d429b0f0d7c18e49a788f6531c35989a70ba6148431b85071b0d463e148864a9b0f0a6c27f940b19de35dc148861b2365269e29089a70a12141c6a549a78a4211ec2e994c70d66141c4d34b7b806200d424849a78c6e0a6c6798bf51b1e361c148861f23650eee1dd858e8a43148423d8705134d1c361ab94ae8a4311ec290870d134f531c5c4850d16f514862908d4291130ab434b943f0d6300d498b452188f61ac4a5088890a41269657e829116b1222628094c7134e39c49d589a51112186ca7e46b188f61ac4697c70d298e350a358c6b11a852f4e5e983b309211ac623d83290c1e39c4a63809b171214046da93ab1806269467f861b0522463ca7e858b0b1a0ed40f0949f0d62537418d8c9d06663702358c09b1ce226948c7860f298e53f42c583b71a5e1ac426b8a76a9fb300c67f82910ba61acc14d863723651ac604d8e71134a463c6018cff0522531c358860f030650ac2c583b509211ac62e986b1053618dc8e24f45906620c497a92410dc21b9c3278f44a9f720cc41892f5248217bc7a094b4a9cb141c2848c32a953186c34586e0a8f711b4217447b88f6350a959c851103e16926a9c55b0b1d350e6a98d42a543068c07b80c2a50f186c3244d45803e00d41e04d439a8a142427f8d429eb319ec2ad8f58a3d734442848d1aa31f15842af94e291130ca4444860f0b1616341da92a129c5257e031895ea20b4a1c3514fe78d02155ca3d87fa9f5f162c2c9856103ed39c630780b91f5d33c6a0881f705660c6a4b0c2a50d0a0b12444c6730ac250fa437c50722091ba6678862519ed14865c384ff171111eea63860f0cf61b1c29083b5076e0ef423d86e924e639544b094dd29c6222401881df10de178272ac099013e1142374c521076e1ba44b0c9590a0e2582374c6e9065222aca63847b0e1214841de83b529c64c5c34d82f891130ca4a6e94e306361bb498b46e988f61484a63870928ba1ba2375c06311111ba619483b5077a22ac72a94c70e120edc26784e729ba538c98b86eb0dda1ba49598fe70382463c863911523d647348fb91e123f6460c08194e50b3e211a72ac3570d364acc72a447b8a4239c423d40238136008ca7551058a0236da738c3bd065239c4882943f03060502882c2b5028139c61de8df088f753ec29083bd076a531c307832908f6527c1bb8e712209527e0ef823aa20b0ca4455860f298e4c5ca71823b220a11440cb8377063d11eea7d94c7070614842bd8329115653ec1db83bd076a531c26783772566178426d8669063a060c0cb847a89b74c5ca7180250922136a98bc03109225342959c0710e8634d6a6e831a89b719eca68949f250201c431d85be899f34d426784db14ca06246b44d35a9fa4c5c69a447b8a420ef41db84e7295202140ae860f256611ec22854ff89fe35d223dc50708f552a630794fb0a420edc93e8abb03061d0ca54869d047617840ef54fd9ac235f42648d1aa9f71c44a6354f9813600b4a1f4521a98e183c290870908aa02cc0e04343a22a460c80091af218e473414382c302c603bc1a14d359a6a12f46d152b3a22a460c80090c7239a0b0c0b18a269fcf39b495945218c1e14847f354f7a8420ba27f3d4c70c1e0ca422a809901723f9ca7c94f729c553e6882844ca9ef1c4415983770635148601a80210abe1482a7ac69306a6534ca738766a9e732f4a78c46d08de4b62a77c5570c3217b2626d4ef18b2145c62654ef8a3a146c62454eda9da284c2668c4aa9db137c2628a0e961f174458754eb863a0c7c04e94dca9d3026c04e831ea9cf11c429944db89be131426d8a46a9cb0ccc161831b0e86460aa71c32929ba00dca70c183287d515e19494b303060ca4a109456a9bf0a44a5c54dd85660ad401b54db834603dc0e054d98e0a4992a2bc2ad06ae1a6ca2b82f2a9af1b4437e54d58636203433b54d38e120d4c37f54d18cf61b1c15985610ced533e30d946aa5c7155c3128f4525c553362e986be99f30a4467c54cb8c3e4a9aa64d4af066652fea1386e2a9530d441568ad89c67148c71953d98c36212c42492f5248217bc278946aa1b349dc42e453f8c3e171c324447ba9522e2423d853f09fe4362902cc87052248149a750d9883252fc6b8902b27b111ee5c4847b0a7f) (ReplayFast.packedGroup 6 0x30e46128c17188e306430d84852646442a14fcaf70aaa1c2c4c2829f0d72170467282c79872309460b8291090a1a4439187c510621b9a14fc4e5058e0a7c32c81e9052217345ac88928cb3155468b952b18f50b1e2aa8c39184a305c6168a0d0522121434885cd029e196441f8b59058e2014a969370930b15546438c3b03d22614a8a84e50b9a3462672c1e913090a7e6768ce518e612142e6829e993b311ca898c92987b1734148861b0966192a605c50117bd2ff614894290a2a153a4afd1c71aed21861d48bfc815702ac6ac429f8d224922055c95f01560a7c415c1b505750a7e14f88039b1a195e2808dc4853f0a7c5c8850107470ca46828c0b1b360a44344861b18ae07a468486e306660c6c10f882b2a310a7e6c885011b9102ae15d81b5074614045c7850105762e4c2aa85010652186c05585cd0966192c324829f253e2fac34485230dc221844318817107e200c9b883db0cad0a7e14f829119d912ce30d8f4509e253ea14fc5cd0c361a2429184850dc23d1443084b30c964bd464e40ab8c36140419480ab19ca345c5f0852305223d14a86864a8157140438584370a7a06342728fe5053e14ec236847108ae489c91584f901e6453423f81970fe64254a71939301550e8e5d2934f05760e8c15d83290a26186c67383a91f42173461e8815102e087c92088330636192c19986e30d1233e45fd4ce799ce34945f2868905225314a648c7ca38b506c37145278676484c88545138c361c2c7f2853b08e211b422b84e507b210dc29e829f244e48ac91180f3072611fc20f8f190fe50e8e19484370a7a06342898d5f19de1f3c4d3861b053e34642e6864b10663d14a7d88170a4e4dc41d1841e853f1c2c2728fe5036614ec238829f23894d3e15d8dc7181a35dc6838291269a34cc7d0881329714d366068d0705221c2c2728fe5036614ec238829f238a18646e18f358d2a3cd2924c55503d20a94a924f358e1613942eb86b892bf257c6acd2f71a9b356428085031a9935666ba850d1ab1257e4af92490a02492c79a8c44a49335d46cd84811b8a1554a2b8e3318ad257e15d8c9706521b1c33c86931a4e3c5c33b84c7004e00a4036856b24921c364af850112b1131e19482bb0e0e19e434984c706a61b1c3868676a4bf15543d74f359ad22fdc6c694570aaa1ebc6484e33994a549ca3b470d8cf21c3419494f905761b1c719925f261215ac00f83c51e694c2627294d4a5ef0ca415d86c70c2a449294fc483253d497e15d925f25db14c476a525f8e0e1bec3198ed4a497120ca024e3387360e7c719524989ca5102263c4c70df93cd671994f1296d3c5e363866709220e6c1ce8e33832e113a6f1cf4106c936e665192f9181136d60f4925f252d3696a4085728967218443188171006224c25992969b27186c1488d090dc135f65c48501173d32be10f92f52a311d7e3af857297fb4c2494b47af83d20a9465744b387be12ca23dc61b29524bdc2f642bb857611ec3d78bfd1af11ebe23d82bb0f5d33ee07986348ebf206c3af4c9d848a546261ed1372a3126b667d86a688e709e4239486f8a02327227fc68527a50aee27f82bb135a21bc61e947d1b6a14046be86831b2535f69768d7b8932126ca194c3d89fe0aec9d989ac90df0aec43749ad9af635f45f78c3d1b4a358227fc507057653fc27f89ad294e502c6af8da583d215542e58d7f8d06492a67fc6a119f749244494ca989b212fc5354c778362039260ec1e9180526164c28f7a98070a942aa8481195d0aee15d952108f635e415d952108f62ff62808db097974d344184bb18676186c9a742bbaa420aeca504b59903a205c3e688330dcf0d94a7e864a857754845cb95210dce4e8c2aa94f516b20aec34484850a46148430d86e110c6206459942bb989e300c6c98c9d03d21a241528d6d0aaa120439188150f464a5c24f82ba96b336e46548c1095fb4eac6bf46e79a8654846f18bfd295e0ccc5ac8c1d17622f2c57e81e90522186c68486e70dc613c43288f3529692f2e5e58c770522509a64bc3290062538263bcc5b2976312a60ecc4f180636e4a9881e90522186c6844bfd8aaa31dc60e8bcb1822300c5fe8bd10c361214885881910c530761488cfb19fe186c60e81e91a12442c7198c969a13155443088170f264bd494b82532a3a17aa60ecc1d1e2e312a67fc555195332a46d2952b18b533ee6278c9d2a5e523a63bcd0919fe33ec6148c772a3f1a2424285232a3d54c66c994bb1b7154be64e833b1b7154b61ed84b6aa5707a41528485195f1a4465792baaa4b1c8c40a88929bc754842aa870d2a4a378ca94c5011805378ea9085550e1a54949d9850103d2364c64e92bb0d22378aa92cd6d187a35846449525090a549e34882a5195d54965f792bf1911449e1529126aa4707a4583552189fe141c5c34819854a1a4440c551f854a4c8ca54551d81420e8420c844e98331a243458c18aa37146c28e8a68aa3315542f6502f8c3617b2128c1e9205e0942a8bc50715ed1ebe28384ff1add0b1e3d78833058e53f43245515a57624644495513854a54460f4930911251fa63f4864caa1f0a4491a950506c952c6a588766aa1b17345b3550b9e720ae2a84c46f255252da4c2c2b70b8226129b9c1e926e5536695f8be69f1f0a947c754d58d265362693c6c7287e4a4401880350922)))) (q (q (ReplayFast.packedGroup 6 0x349c38586b90b82325c7f281970a7611b422783a10762124433b85510ae2204c40894df102b14045ab4811a9be2d4a402cbfd149a135c2608d2a891733f42608a4083cb0ca415694f905760794966442788a23a24213927a858f0b1c24580aa8f5f32745fa46e98b960cec92246e78cfe172c24c92988cb313542708a588917122c246c48d097e13644ff448d97d613344fe448b891a122c2aa8d67099a298a245c48b187232140f49096891b12fc26c8a71141e288c2e5951289171a0c2668a0d03d24022242c48509aa12fc5f1448597d613245f0447b88f6135425f8d2488f7357c2648d18858f0b1c23d8c0b091911ee24280ab058e11ec4028bf488f7155423d89fb178e2fe45f58bcd2a3e2fb223dc55505761c2c19488191fca19a428a835f0636087c24585550a02303423d8bce89172fe423d8bcc890b0b1c0558485100a121424585130a02289425e84d714d1144e2808c31097a3122245c2bb0e160ca440c8fe50cd21a5428a848b032e14ec236835f089e0c6c1d0821f0a2607a494b8815103a20443cc9519049a0a4430d86191a15144e2aa8501183611ec62c448585761c2c25c8be5090a0a8c33486b90b82544443044858a262f94194895f090a149e6238c2d187a3092242c5550cb22ffc24284cb0f5e2882289cbe505761c2c19488191fca19a434a848b032e14ec236835f089e0c6c1d0821f0a2607a494b8815103a20443cc951924621ba2289cc47184a305c30d8526858f02ac1638a7b058e0aec055930913f62bda163c0ab058e144c280885a8a27300c62242c7857602ac98482c70dce131e60a8a71097a292a163c0ab09720aec7bd85c126120b1c48884c70546544428949119222018c4958c1d12b90b1e2aa80ab09720aec7bd85c12612256426382a32a220b1c61d44c78d2619e41948913098e349a4fdcc4313fe12f44fd4c4389ae13045f14c1589ae13046944c139ace298c2658d1e97ff33b461e8d6a97fb35a453284cb1a41293652684bd14e529ee5fb8bff09822812489cc970652199c78b8d2690b735d46cd84c114f5103620a840d24d91d7e2aa936e8c3b087c30e4079849601e232bd1af23de19148fd448d996234346ed833b0919187620c85f089e3304c0f48c5e891b30546308cb129263432245c3291b0d07960f2847d8e0e4bb42a743a38aaa17aa14fc3a31b910796013823a815720ac055829f055a07943af847d0a02195a23ec501188511d6280850d190107960f2829f055a0a8c055847d0a0211d223ec47d0a0215545e785cb0d0a13fc24a929888fb172ca8844758aaa306c2e5868524764a644258495107d0796055829f03ca0ab45fe866105760ca436386150db61c1c27841e585460ab421b8bfd0aaa07945f68bc7179a4a7c27f41e598aa07940f481eba36a2cb20f2c555122e244c60b85cb05221a1491d8cff253234f4425885110aa07ac0f2883f0e521f34245848d10b6192c1b2871708ea11f430e8339281d31f6280850d1aad315661d92f9190d2ff66128bdd25f231ca3afcdb918a9195e5fa92f9191d0a7e3af80ab06520a7c5fe865718f932762808c088caf172c19486570d4e14044258c0d25ea186c7ee8f412a31195e2aa85cb193a172c148865718f7140462c4bfd8b9613c46218bf51b1e26b60f4948689e326b42788bf8935b15542e584f1193a311a14fcbfd0a0233cc14f8bdc8ebf02ac4d6875f18f631f62808c552536302263dc5cb0aaa140463d8bc90d4e212c40b9371092a13fca2b8bce98f715542e58291193a14042e582bb0e0e312434186a110a2215439487cd0c96185c30c8c7b18a51d7e2e58c7d18862fd40f490d10caa1d7a63ec55518fa2fb45e3929f09fe515c5e64c7d8aaa172c1488c7d193b07a43af4c7d85761c1c61c86830d42214442a87290f9a192c30b8619188231ee34c92250df926b605585cb18f614046138d03135a2f7a63dc5cb184a33cc5ee89ad83d226b260cc69d0b6d13c62e5936d10a21ca442592f50aaa3fa430d864b0bd613c44d34bfd9a0e340c30d85cb25b64db4199884b195e0c6a32bc61b24ee4db214fccef19ee12cc2e5867f0c364db467f864b048a4f62055c0ab053e0ab45fe8c030cae302e5fe8c030aaa14046cd84811c65300e6b48bf71b1a32446ba848524bd2ff662b850118890a7e14f92f697f707a457b4861984a305c6238bfd178d0a7e15d81b5053e21841568be5100b20142808d031b8e328c19d949697cb33cc6c78bf51886323c4c2c291280d218615d82ad0cd206d440c86e7100a14046818c091a6207a414883a90b9a2d642bc48058a023152373ccf31a3e2fd46218c8f052217340f493731b821ea4199872929610a7e15d81b5053d144e2808804853f0aec15682a3053e1b9c280851290331c2c27292648a2715544c2851310c22fec5e78c0b181a120440c486183d22184512c1e91a664c3463e45138a264d324c2cc590a262012373c2bb055a0a8c98485010aaa26145fd8bcf0dce2f924c2c80503d2261463e8a25075204c46da4985980654542e68d24900b15546248c1b18621b9e240869126023e8214fc55505760ab433482a3053e257c3738805253e2f745f58bf9179a206640c861b10c6442a402c55512be1b9c38588050b821ae427285cd0cb120160f48555193a54544498c85102a1a2424287228dcf) (q (ReplayFast.packedGroup 6 0x8e2915d4390529489e9888756a44b166c3905223850e1f9a8f5c39308c20f4a8e3c03b00f50c2e155830aa33716046075197812a09e412292e6a2ab0cbc3069124a2a3156c2e9858ca29b075c10a405180a2050288fc0fb0381445600e8086a1e33a741e990dd801e433e00a8946a15f523431e509f872e51ea7a2c6091e89425e033806905913696098940c88d711ac3278da488d7520c35141ff80c211ac0ff4c0f80c207fa5fbc21303ed2fbe236842c94032fbc50084d113f928165fb8c0f09a628125f7c4df09b22fba843c61f0b8e22a282ec477074e1fe6324935f0ae1168e3fc85a290cb207c432502b81e61174973500ba13e17aa804c06118c13fa638584e50d7134ee13d8d3a9fc7184c14d417780ca05da7ddc09d013209b44614d0b82fa342c03d4fb988ce4f227d0c45b094e4f227cac46107260f427b4c37706da1b6a66ac1ad19a93d961c583dd093a0eb27a2c55d0c053a5674a87c69e2f03bc03e4f058faa0eba4a9c5631b21081e10385a49267254c19d89329dcb47442cf91ca9d9b0ca418e4ec78bfa10ba74ac7b51c653a2e09988b29c670a9c1854e0387c248526f5d26b0d45371e038917d095e46126e0c07100de19cc33282ee9b730a9c3914db79ed201f26dac2ab066a0b126cec3271d8d27ee2ad807113f5364e6c88235287536463068ecc9b1b07749e84d87834e3a2a572c0bd1cd52b5e5728ad69aff184c7dd4d7b8bfa43c2258c327096135de0758f6499fb184467e4c598d8e31626b6c069288d359e1f9804100f50a5e14b80e4827b017c951813c9ab74a8c52c4d5980a2021a6abc6831dc934f66518501191d34ce76b86a29a630a9c09493449a57542c60e4d29a18e40040b191148dcb1b949b64d27848209d2692c0550109348619b94be9a3f026404f84529a2b118c27d94649a1b199c334812080470ca404d809d1c06008a07ac0f5018533ce6798ceb0a1a33ba4bdc5010a1a25ea685d3290e6116ce2d98676943b0cdc50e4d09a3d6141c2868d149a0f1a742dd4d058866020a67ec56103e6163208ac1150345077e0ef824099f30ac495c4bdb806e060ca75481197b6204267ac33721ba4f5a16dc2db0ced33ce280850319d1325e3bf8c970eb933c6122836499db026c04e929099cf465c9a9915098c3027c6304ce599ca466c83c824922bd33966728245049641ba672d05d048e45525a0cb410a1a2d0a14cc0db053132c61128308995f459c843824b235d2f962ae858d17ca3276030858a992f4bfc9d782470ef529260238dea83a719cc0e98a4898e700c474a4c61872e00da62fc10302a5316601892b898ab52f40414c49873a10b2621d42105dd30f6a318d9b0a3a36da618c68b1e09307619b83669837492ca008d7494d729ac8674c158d3a2f8c33b4c13807a01ea605cb3b169a0cd45b14be197c2510c5934afd99e22bf2601c2ef17ff046c33b4bfd972614045d44be58aba181ca08858c97c70abc5f1482b80e220aa31fc0df0c7d2f8e158803697c30cec1a08b3c86f319fc1bc400580d20012538d02b14e1122e289848a94fb2cc428d8b3294f702f42284a6b94d6447a53bc337061128de19a8a3694e335842918d6c94d7058c8054a69aa3629dc2918a6a89873e542614a6394fa145c53a4a5980be0502526cb13097e2c52525ccb7068231ca520c7b110c528ee34b89a69473044c08a8676944b0bdc35d4a0f8a9a1c424ffc0df038127ee2e986950b75269e15882ea92bf181c4acc46f0c79244e19b8fe30f45244635b91d6844f07241134861872e216e237842c905701bc1ae82e890331a0c5ce48118d0236b23d7cb110a1a2c4a1bac475165900a601483751a8500a61ba80290c1a0cbc36291251a990dd61ba823527d64d92370cfb928d500a611a855d0c1a180c303846f085a1b84014809f1da91b86306855d046a181c301846f085a0e5c1ba869f0b1617040148617065e1ebc0588273051a252c370862d0bc2103c25c92770d4d200e37a86768dc31a7c33d86e08f5f157430682350c06181c237809f01c91b863888eda86eb1ebc33d82350aba1834303860308de1b841ba8669013e0cbc05e8fbb085609d494694dd0c7a4ff42c384548f5f19ec6a186e78c1a1b142bb4375813e0cbc18d80e5005210b4a63837526c91b8619780b1052e09ca293cd5b285d122e2458cf48a272044263c4bf1022136451d44b38a4e12fc26c8a68858f0064014806d078e103a0f2c82b03c90a7e0f4943083cb02ac0f287af098e4f7c40141e581560b1c25c81e5055a0a7c24684b30a0212fc3738d9c89670ca428986e10aaa172c2598c471ad607a46bf46e18aaa309467b8ced03d219fc2e5861b0a4615cc9c686e08a2733bc6bb89a70b96481214fc0ab058e12e40f282ad0a26206414f850117ed206625c81e5055a0aec19486790e161a5ca5786b91a4e0ccc2e08af713f63f940cb853b08da113c1d09371103a1f34280836717bd144e16380ab098e12e40f282ad0a26140414f44b38522186c25990ae902333b42668a388a4f296c2668d5e8a270a7c6c88c4519ea35a40f486890a46364a263c0ab09720b1c0f282ad05761c2c34b94af0d720ccc2e088110a26131c60945138a4e144c0f48d7a8a4f15541948b870a4e07a42b9881d146a2d4a408c329015612e416381e5055a0aec36386790d2e) (ReplayFast.packedGroup 6 0x1cb482481ef0423116c82341ef81f6399482094b1206e492ca4593c903de1f8481892fb02be0afc21894ad206900460d580670586055c9bc93a7276e00441084157801600340ab5515a062544e170903eaa1b16b482680ff2076191c8234bff82322ffa981d30300f94d3e172904e95d309e4122934f15d24feaa85c4af04c1087698e9335043a410c2ca85ad07aa0fb4826533ba07a4cec81a54ff8bca0902a7dc5950c7953e603680fd01c953d604a828326f153c622d90429ebf0e6c7af54e18c8e4132a6fd03129933a4481954c588123492925c27904f609fc81c90372496413aa47c3db208201541ec8084a02b071413d80f308e211bc8259045012e116c0359481291e1f849ba92fb26f208240d681a9057e4052a47c393291e52ee1e9859b20992a06a40806b207603cc01f807d0e5e4cac540903704f607148288209209e0afc238846f209641149759419835a06a480ad01520612a06a40903b01e600fc03e872f263a115ca5d8595297a413c238846f2096411404b8f95095e40c45408e9105c240cc81f81a7283152f6322903aa97705d4822846f292d52e607d92611ef2520401f94829f430dbc81e426182ba40c20f7d4b1206e09ec07d806b0e5a39948249041071640f4218926f206a00e40e2904708b603cc7d082610fb61f8481993830eea4bec10482bf058640fc0f783711e9640e2a58d4b1209e16b410b801f24dd52c6a5394afa92640eaa54d03b294f4faca50c37f2079525e322904ea9271914823548f9f2a522ea458e3b2061522e25384af2092412c205854909d1496e92d94878c8e40eaa41c0f100f9496e81e80fb24b552061f383e307b63de482487c12081512e16b903ca75f11b49d7533585a240f287ac0690ea2251c10080150849415604a948aa0a303cc14483e71ec14056736903283df071c12281ef27f61edc7194d7986220cbc11c45ab8b564cd2552caa5202a0f9c9084aa587b60f848124a4389b2137c6bc4a3797260cdc5a14a2d943628dc5214a1b943628b2502d23b195928065008249048a4152500d051048e43d24feca01140927e64ee8a66939327244fc8aab02622a924fcc12902562f1a4e4c9fd139204cc4fc541984fa05da702cdfd27ea381211fc67b047d50162758f1ea65f03a499753f580b619ec1cb94049c9b19e41808e4ca6b727844f48133138d2b6e33c8abd85f23c9250fc3970789004e00983d0943b276456d81311579286e50e8a1e93bb277450d8ac099ef074c0fc4ccd9926333419a8cf6a56b2c349fa8b5aa4a30f9c1ed90169a3f03f40464c0f87e2486a4c4c3c5006a303a4bdc01f006a0f124b9c05f2831250e4a1850d127d23c691d92b52465236647891c511d11d3e4b9874f0b96174447488d90c1e347a4b9c97b1312140c4b94e8586020bb26fccdf91d09429604c809d154d3e0e017802b092134ae1248247214923de1928cec91bf184c92848ab8cd219cc2da48a582c642f243cc2a71a5516762e083ed0b391d3e47b88790056006c0a0809f01321d3c45288ab11be1b64228897a8e9f036c3a748798b82512c43c85c12896027404d8fc706a61ddc334837126b53e0633d86110aed347e1db8d1e8643027404d82ad06413df67c094811efa09147c15481848e09247e4547b90f20d626a0c6691a8151de06d801b24d93f1e04e809b1f8d3f7e04e809b064e0c7a7e3c325063d3e067c08fc704963f7a8b6c6990ac645b2a34c2a104d93bb63078eeca8c7183c2c54fc5a6e24a6440e86511f8950d6a1a9370a8af33242828501158d3326564850f19911d263618748a6d3115422883a108324da2a26c55d006608d46c8885b1bf5471604e809f1bf541762e6905c85530cdc8e28c1c824f0aa409382b8940f384c9cc8f629397281c51081331395511e2148600a7330f9c7a74575902e4e6432a8574a88703c40778f0282ab040c0aa420d838a08329cfc685273e4aea6efc0611bbe0f12a20c49b170950e632a82b69bc32bdc33d8de0a86719ec33c85e2a8633a8c7ca5429846a2aea980d3010ae1509e0e2941b84f6082aa06d31d0fa1501e22d9257a4ae3e52a02c449078d50060768f95087a51327b2c1ab18bd359e0788d669b1307448044d838cf20bec7894abf95be04c455f4d819b06170c6c44a8182ba00c410c4a6d8b8e172c6c04a6989b229b2025c04b1ec9298e5348a6315014f6634e82f2a7a7089418653d18c1a158c30150f7a1ee10ba9dad18722320b0c8e751058aae18642e39104a75f0e74a5b53ab85de300ca1053a386a60e1a9aac3650c2e4d529c6c1e908d524464889210a2db18b42da4fd19fa20fac8b653738c5a38329b7c6110b194db623887e2a6bf1a6431685b6a6a719ec1c8844b0c224c527dbc06500ce01ac7db4027806a00b4013801f065234d29a7d22b286d03d602780f498ab31541cb8082a69b0d041558308a64708d418f831b023a0612986c5111aed4c263078592a5f3472c2cd91789ec311a47b052f781d201f2976c6370c7211c437f52c1a4660cd496052db874e15c26fcd41b26c118ee31d8df90c794a6e94d8bb70b862ef294fcbb728d22c826f5cdeb0c994a6e2e585c717650bc6022824b05e235da0ecc21b042e0b640ec5297807602920a9c10902a549ae084817ca4cb43941f390daa4bf11b49da524b83ae16b410b524983ba))) (q (ReplayFast.packedGroup 6 0x40c40d280cd0126019c3bb87510f86503c9c18121206e0d3c81e82c3207e0afc315904f02e200cc00e80250056333c82585b120721db409090370392410c0c09031095e18ac82781a5019a00cc70e8e1b0dba1bbc29784fb208a52dc2f285f3045e0c0c1ac836b0db516c68218181206218ac827903b069e0afc0909037058640fc667904b095e00ac01280e52a5a0694066809300ce1ddc3a887c3281e4ca408080330b621b7429784fb2a5e41122d8c63f06c217f418185b08eef06048188121206e0d3c161903f057e18ac8278171208600cc00e80250056115c233846101ca412c82286f9277a17f43b6c36129ba1dda1a7d043004a00ac1a7903b044e40fca96862b209e060481881a50126410c0668101274e12bc295c2e52095089ea96862b209e048481b818120620694049904300ce03343b6940f109e14ac9948f19095e129c81c904b2092089c2a485328c573634a5781812062048481b88ab207a0b0c81f904308d20694066809300ce1d44a0f93dd1016211c2cf803306de0d7c36e862b0bca252c7bc82a101be411ca5b8175208922ae8218469030240c40d280cd0126048481b859f10bd211e8218469024240dc2cf81812062069404980cd057e363442f412182421fba3b6c2112085048601881210e2b4cd410a41219b1a048482685ad084a410c8278469030205c46869031034a024c066810100624e9c25784a72096412438a903b042a0ac417686b709da1014a504715824241342d69493209d14ae82181812062024c0d28101019a4e9c2539049095e412c03393dd0836503c9948e0b119a06341b1852a824340fc8218025005604841a7c45708b64c4a090c18102e217040908d8d0b2a40c40d280932086019c0668101004a00ac9ee87510e2a106ca0f9283084a3354825847101ca49841f283d3072641147258d87069e40e418185fd1f31048668688ab0b6a19c409045fb862e40e22d9c5b300f917e678b85b3800e0822212c03129510b9e2fc94b68303060481f82d32079089e22b8101006211c423790432096411427d8f2f07260b9a0c0c5b3206e01a408b903301260464066810100620ccc0d388471b1a512c3b7818108ae11c423787512086412c822820109f63cbc1c98307127210920c0c8471b1a045c81981a7066616cc81b80930236046406680311c3a386c0c08595208617ec81c876d044e17942fe904b208a119c27d90f48bf7069c066803303920c1c82a938108c21df48229383296e179411742278eda17eca6186768303211c6c68117206616cc81b811b023200cc94294bb03024114a47927a8303211ca5d8d8d022e40cc0d385b3206e046408d928528961dbc19981010062089c3b69039060e13e40c0422780d2387470d85e5298619dc2fd8226a9871bcc29d54bb908e363408b9033012603340d385b3206e01a4019811902364a143a8820128961dbc19981010062412ca5d904509f63cbc18390390eda17942128393208552ee81994b7291f01a42f285fd044f089c81c5285aa62387470d9043250a1184822544b9b1a045c81981a70b6640dc0348093019a1c54a7881172066069c04980cd0b6640dc0348d8d0e2a00ac01284572627498407252858c7218f42fc86f30ced211e4238d8daa6e411a49cc5e50eda40e2423d04f2a4a410c9d685b3206e167c08b9033012603340d382bf10bd1db612093cd047516cea2585b285cf109418194fe819b00c406682150eda413c82182e7019a035c0808e1d1c360afc15888470b2a16b4316862f01a2413408d90310a76412c66a8763283e547c1f29046908f03343f7c031042d1db60668031042a0a2c81f9335019916ce018821485cf033401882e7042916c6797904485cf0334173904f0516549a173c0cd020200c42d8847108de411c821904b208a16cc10c82bf29020b9c81884af19aa4a147ca42e7806203342d982191c3a386c08b811b05ce0b8481f8d8d2a7516ce2d8904308de41141c984712096411c06680d7020200cc00e80250056387470d85950b5a41341f283d30fb64ca42d9830329ba3cbc068811f206516ce2d886330b2a11bc82284712096410c06681010062090481c8283207e0d84a6182bf108e40c22d8c0cd004a00ac01880e52a1a085a068c5b10b650336012802b206e09ec81d87e3206e09ec81d8287207e55049898289209e11bc8229043072611c48258025208e0a0481c827b20760a1c81f80d701a203340808033003a00ac18194dd062e0c4481984fb1e5e1db43b99375040210943f785e5208224e481a81c50e3200fc7bc8e67291e52eaaa0c289209e11bc8229043072611c48258281207209ec81d8287207e03440668101006218c411d824104aa0c0c18b903520660714797876d0e3200fca9554df835a06a4a6f553fa84240c2a9ec041197554ee1419038aa73117c1459378a99306ac81881a7299152860f780ff081e1524a5081c085b70ac408d82da9f4340fc7d093eaaa6f03c4a95553587b637faa99c1dd048154c68258467208554be2fe94b6aa5b03bca95c1ef1ef1549e99a903eaa4b11a4821551f895e0f52a8ec00f20720f5c2ca9318aa37453404a9038a963095414e54a9857e0852a45c0f102ed4f2607f903aa4b70f9ca41524b81fe38421c6c459071a10820f7c1ef209a496c82347e1a9420a820f7d0432952) (q (ReplayFast.packedGroup 6 0x7bc7bc8065002240c481f81ab00164de49db87e70e5e000c81b82c328e217e41a7807505b3496c821400380060044818903f035607bc7bc80650242039c00587e70e5e20dc0ebc3052069002e0018011206240fc00590370586232a005d51b000740fc001903705b20dac820800f012a40e40eb8097208a048406e9009206a002c15f8011206206ac07381ef1ef20dbc93483050e5e1d648218cd520960f462a48226860b0c14090436f82a24c14a1b436b82424f2416c809520720484930836b263a0dbc98c436b83de3de43978e77209a0dac98c42d9802240c40d5812101ce07bc7bc80650fce1cbc1a782d902ae41021b7d0430b2a056a1a7d26102410b660089031035607bc7bc80650242039c3f3872f01ba036c0078e1d1c3640f416682d904c240d4182d4b9208509860e78f5e80070afc0089031207e06ac09080e703de3de493080ff2076410c1f383d1000600347178f1682af01041f9948282430484821414b857e003c0a58260829b003c0a6953e8243411c1a78121206e09ec0f78f792a5a41440ab83e708b6413c3908595060a40e404e80e500de40c41b7886b07a301943f3937902ee337439793b7000e02040a7820886df06ac1e8903e860b048481b81ef1ef20d3c13d845b2a5a0f9c390859520a2413c0078305207e0dbca9f83d1835a14aa1b7c121206e072404a845b03de3de41f3834f04f654b4032800f0fce4de466e872f276e0204104814f2a7d0c1609090370392025422d81ef1ef20d3c13d952d00ca003ca649379276e0c141044121a08e0d3c1468121290e4132090c34f02420dae2d694968243410c1a7828d297a085c0909386869f1f8481d4305857e0b0c13042e5a29a20dc13a41f1838a00fca4181f10ef21cda11ec61917850836106822f807e4c0a116d41f0e72520a108c05524d9066e0108084830311bca7c415b88b60f6c63c4157a08640dc0ad903502ae525a0adc27b00d654dc22b80df001e1914827846f08e24114825809707265204a6f90f127ba1f9c9bc859b25f61cbc9ba904d07a2542c25182bf209216cc72b8f7882af0a3480a8a811ef10486827846f208a11c482594810726025c0e1806b2a6e115c0078203039e075c81a903904f2091409093dd26f211cc323878f26ea3d341e883d30bd2542c25684a9095e3a3c81883052a250486a0c81ad035e5452066c00f094e40c4170815c811315742c84011a842003e8218211004a00ac007904b0022413c23880e524c2410c0ab9037290200ac0128011209e003c825936d207607bc7bc8d3b0b2a060481880cd00ce02246c6822d19ba06ac172903e8023048481d8089030240c40ab90371b1a0334821859f002104868218157206e07bc7bc9051208d02266c69043030240c4253904902ae40dc007904b004a00ac04481ab207e07bc2a482e31ef2413c823905120761f8c1b989fe81130224116815b209d02260ab903703360afc044903f2086003c825822f02ae40dc0909033030240c403380cd006241544a39039038a0c5c7a38f4b206a4b54121836325ce40ea117c5950b3e4d3a0cdc089207e003c825819b209e08b423886f929f608ba044d043030240c4253904902ae40dc03380cd0586066c827822d26f21ccc9db822f0b360f3482688750b66022481a422f819a055c42f9036811302247bc419b82ae40dc82180cd0b3e217c0add04302ae40dc2cf8617001e412c01980250056025404b88ed2072411423694b701ca08f42ff90f882af055c8239043030240c4080803103de3de41f387ef0b2a0f543ef9283042a0afc9ca952682af411c007904b2086060481880cd0062129c8248157029a07bc7bc8549044e4114117815a82af54ac0c09031208e363406681010062055c0cd81ab207e00c438a42e388e21be4232422788da14ca0abd04307ce003c8258033012e000c822807b08da10b439c8533086e1fdc29e847e801f00c40ab90372952055c81b8227030240c40d69043095e0484819811f023a033408080311c3a386c66a8763283e36349d38095012e003c81c904507ae0c5c2ca8f99043217fc1718676845f165410b4227a07e410c08081812062089c66a8763283e4d5c0ab9037035a12bc03380cd1b1a4e9ca7a951c844f055c212903682af060481881570586089c81f4157a08608bc827859f030240c40d684af019a04046c68157274d089e113903b045e145415f903d06de0d7c96c82fe802300447d0422f844e40ec0c09031035a410c2578121206603340808d8d045a4e9c15f82c3207e0dcc07f8359030606e2116c033045d089ea95952d030240c40d69043095e033401982270b3e166c827904d045a08be04a809720724114237952e845b060481880cd035a40f482184af020208b49d39269057e0b0c81f83712889089e74e90dd07ad048682181812062019c0668093034a048481b836b207608bca968595044e412c25784670ea2507c86783d6844f18ac8278227207e1be4015836b20760094a96834f047a0392113c36b2076048481b818120620b0c113436b804a00ac6c687e3069f18ac827818120620694049904300ce033422b846f08e21d44822904b208e507c1a7422f8c56413c0c09031034a024c8218067019a40eca9687770ea2507c117846f08e241148259047069f0e4c257948107a108be81d952d0302) (ReplayFast.packedGroup 6 0x2448344d27846a3d1268dd2131f6933563098454880718b420180e482e305c466a4d179a7e0edc2f04403816a1b642014d0d8d0a4b3a67cc3b714a933762ea85a099b70cdc50c4cd59d2a0d9a622c3b701112b862a785151bf12afe7cf81672139299604c826c94330d9c9f3885c93f30c9c195835c93bb27744fc8ae10252311a508d3470f8d282667e8fae85c70b8c52d813314212736a1289cd1411276e4ed8abf025604a462249db94ca276c0998a1886170cd41854ccf8b9611aa654c50f1539326e33982b11f5d273664d8ac70262273264dc133025228c264bc287050645d263cc6690cc219bc33a953298cb1a1433f8c9a980730f46e448b58f8622d2410c5c310412f6e1f2925097970c9c9914bc38c1e3ba20f2c56d03c902ae2b680aa96db1184a324b6588720e32574c45b2a69060604f818095ab4c9c64b4ab981325302552c56326bd2a06362915483ab07548cd4a7f81d2471a53dc03b25ed29d62518fb8804700bc01148118d3e2042539c70b1fc91db6383876c822306540884a558c123852529c6c50d86198c33585bb0c6d293e1948bda948f0ac46014a2f8656349a011c01b0045204633f8810900b13744024a2d855e51b2057c0af1f9907360e68c5e943b03dc746444781ee111a50dc05d2585054e0d28152942f091c94b4a018bfa4a724afc6671a7107be0f78aa507d60f8c1ee901283df07bc4af83f707de406a4afd20b07fa403a0f7c1ef2419251ea2d91de9273183c1db844c919b0cd444b48b5916a0aea162c7b1058922d630993a882d7053c0b548ab8ada177241bc69527d220dc2d0489b8ab64f2c2da489785564ada43dd2770d4521d63098eda83df07bc90d486d80c22622435c61b0c3e375a432cdd90c32376a42fc77d27264c3406a484f8d36310a423cd6b09b229d2410c553211621947c6480f8c7a180232ccbcb0c91053630f814c89bb1374264865889bb137426684d91a2d137652284bf148d130e26184dd1a3629742658d609017017c1e247218e42280482947f981fe07023f7ca590b1d1f869a88e868f87182c9d440898c1202223c3c709064a4e8a2b9c1e9102e4b2ca1c85728ef3154432793490c051ddea0a8eea8ee704a40988aca8edf16b410d476d8d3214c431986fa8ea30edc98446f18d1a1ffc4079306874b1bc41d28b7c8e83017c89583c48e43028450090f30496440a38ac0a1048e339a1d2d30b0de20e945b646f1916a4c2a377ca1d0dde04ac0998a168ddf29840948c408c7f1c3c9bd462b8c3654622fdc3590dfd17e6143948a88c7118c92645e9a4b6116ca2745b380ba01640d145b1846a513401491e28a5f17b44108308822304440c2452b8b7e16ec30b85c110d914a6303827508de4ee226fcc3d1ba1003e5b2800e89a70c5c43d44ad80a60212254c60d046a0c9c13a4457974a15545d043bb8ab617541dd416b8d4e05ac3958852884b184c1368277064e35ec228440388aa11441cb94b686df529418d436b8d061a046cb434f8d062e52171c2e315aa04a461d42e3825604c455c418983120b8c26c84df1ac10c1604f846d01c90046008907b20be091483842e38312368c0c484d31ad10b6688990c502c63ffa138cd970a3a36ca10ec21d14fe299425d8a7284c30ab467c425f9a52097c84d81691f61097e0b381651f39087610e8ca914b908762688f928413293c52984d114a90806333867505d907be55283f32039075e34b8e9105d905362e185530ff1052e0388260824318442c840d78c2e3d12066c60d046a181a065c61314f502e622494988103286c516833b068228ba004c45d01da10f427d817d0ee61dbc1008741083e002405340118022467412491608023092c1239156801f226c44b400d92be18da005c00b0005001e04c8329000d002e07c82570539001e05c8bda800b10a43058e728007000c09080ff207609f481f8279207209fc827827b206e035c008903103de3de482180050e5e087406684af20920b8c8254005824203fc81d9043000609f481f827b206e52e499d40038242000ca7892608007001481b8003207a0b441384005800640f41b881ef1ef2001481a81c50242039c00180070e5e4cac10482bf001a1e1ca53903b15d240e410580112062002c7a58d6d034a40ca006c005206a0714003872f2656082481e80030242039c0f78f7900ca052c3f383710019001e0eb8005824203740f78f79001e001493080810e5e055c82080070f0a4edca0f80cb012a025c81c8d892089032e0f78f7902424984073806526f2053482183e719b6496a003c121002207bc7bc800524c20204397800701fe40ec001903d06e249a410482bf288a5382003c1ef1ef2001c16c4081800607bc7bc80112062001481e83710242039c0328e1d1c364cac00687e7029606940d68209084640cc82581c320723d1c294831704be1bc41ae400d812a024c00690392066100c1044005800600141b8903c800b529c81d8003002240c409081ef1ef2002c00281a5035a40cc825926101021cbc995904320a2413c63286f9057e0d7421185fa8103048493080e703de3de4040948120850016a53903b002240c409080e703de3de403287e726f24cfc002872f276e001c040820b079a410a005c0112062048407381ef1ef2025404980cb207240cc20192de800704849e4812101ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x84c60c46eb97fe50820b5c4cd02d5002e9fb88a3036a002a25ac5cb27190b1e098934281c704a496740dd9efa33940b3872080e304b40dc406f8c32463a036d32b0e5e3c5a031c5c70969002e03188d727ee1ffc00584e511e5002e005806301ba23ac3ff88f30bae235a005c0dd00c601c4037806d058e16e430b800b1c5e1a649fe80e3082a1bac4ae896912c6133434185cb19fe44cc8c9902d10f6053c077820c8c77205c9b840e3858e002c7bd806d00c610544b5400b801639a403885b901c6521431d42c791d6037643988e7058e20e47bd80dd10fe21a206ec0dd0d2e1c347f481c090ff0b1c41c8f7b0b2a038c31e85c31ef601c40378e7310fe220c880859f2269220e1af806d02ce129c8068933134121fe038806f00da40840b3912c90d30d7c2ca80e30c7a234445088830b86187c19d920890731ffc47942c78ffe23cc38685c110e6002c41c80dd0cf21acc473855310d2230416388df037121a603688690f8e205c20783a10ae10b1e3868873058d10ee21d8f2290e71ffc031887311ae176447948738e1a01b420a486990b22342415c33519e248ca3ffc00b0bf31a7c18044b58d02186443d4339854a3432097c32f017a184c13b412d865e18448924025819201ea00cc7072a01002e096888f001604b443f400b825a1c3441588d10016514c09a812307b201c403780190972227c44a868328ea120442a87cd025e145419c85f9004a371c87d402590d201bc25a8467222200941b345f981de448225ac07b0e663e241b3433980de01b47d884af1ff504be25c947510aa1f3442487ff0d0612d41b380250a92371a00cc89f00322252012c07100de0ccc16182e91105006634184bf28ea21543e6807100de01b48908367051a0ccc1a1400b825a1c340128019001604bc44a8141097e431a097c82b025a227a005c071004a0064283850d11ca05048568549001504b6386882b11a201bc0368025003204b40a0825f28ba15240978925133e04c484d90c1095e4322097c06f00da0064012814104be1524038812f067204c4856850d00150ce60378071121504be037806d003200940a082d904be14f425c83d90d0a48ec425884925961ffc893891b0902053c25a91111f62426c233812f0a1a32ea096c70d07b22344038806f00da009400c88f9122a050443982d9130648fc425885525961f341b3833305d224b4459814f067204b48888fb121f6116c2fc490b9216246c174923f06663b5a47cc82b1321236e27691d8919313b412f48a39146143c46d482b80c6235c464806f00e2257c6e0942b1056266c272945c91931c34464899b09ca4fda464c8f91192234449585d706be038c31e80dd05420f6419d807100da469c8e891cb1fee45e414782931ec124ae741880906be23440318e8d101201c4495896d12c60cec4fd8e5125f2259a746c8091cd2018c49589670b863942741c82327ed39de2e5868510f539ce038922c9caf154c9594e5180e201bc9da4e4b8c321922717c0710ac6380e31690f8863319dc18c9248936726cc8138e03243d2f6e33986690cde19d49d885ba936726cc5ed90209c3b53f41b24e1ba2b21adc8af4e15876e518a6edc6190bd717ac3244c4f8ac2073c2c64c4d887a2102625cc4d1896313a5b9cb73210a03cc8394b7381d603b48d6492396e6172c4914b7391c22dca6ecc3c50782183c2d04c0f87be303a6ebd21724420f6c9144dd1888a011c1ed838b02b650341d74c4988da3122130c26106de4ae21eac46907a93736193831a98cb1a0c6324dc9812a024404b906a843b0e2c6e441898312087228fc4a70a3d08f630f823c9b9301ac23493769b67444c88386452235368e8fd8645235d367e25f84d1172d365e22d845f08b248626c6cb0505222d826c4c05303f933e62ec8cf89b0f1c1c2a74d15a87a4f942c845ed8d46212c97a887b048a17b2600c68122092a9e066846f1b2126de02c81fc931b0724140822a914b18342b482330c050c4e0b383128feb22947fb47f380fa29ec01e80028fa70c9c11a8aa686df0dbc19146af8baa26322f4c46f1d8d147e5748e831cb5101e04e92748017002c86443cf812626da005d0c508ba01a41ec90c1079e3e740788407001642d413d90511a76489486685952196101485f838b0082055c2f48cbb0e5e1ccc28f92eb10d6430c69b90b2801703c422e83d901fe1f4c23f853d0fe61abc9ba800b1f12394485e400b812a024400590b28fe714f407f8069095e147c28b909b28423dfc0808117037642f4850818d050e024c98d47d380d21fd43f987f126ea3c6435784af2136508401581172142024c0d487e70512492c866846f1a2a430a357c3d91bfe0f5485f859b080a432a203cf9d01e21174863854324b232ea1e7d0c1218a11741ec8c010fb64dd43e987f5079e431c2a1847f01da150400143cf80e6101c20590bf21960e2c3578647079d300622e8c01217e056c53a859b218e102c8654c0187b2101c20490c72196128c6004d6d807e32ea69dc3e71a75312e62d8523189535a66cf8dcc8bd710e42f54d6186a63266192831a992348ec921910a8ff71fec75994ee9457548c5914a2380aa0f1a510ca21192228ac25f8a229923130426c8c989443288464284cd192134ae69580029a731bf49b686fe90d7025413c937890cb21ac4324d29812a) (ReplayFast.packedGroup 6 0xeec0f085c100c2014c10088431d0639ac20984b924710806273874f077638bc2e080610ab6518c6a1876d082d074e1dd84e70d361b0c717867b0d3e1d3c2e081d310860804201861119fa305410b82eb251a0c02201cc7325ae07dc248927e84c31a6c56c42019086170403080530821074e1dd84e70d361b0c717867b0e9e156c0e987070eda1bf4100881104c2100c20bc95d1d65098663992d709222d9a100c4e70d36074c38386fd0c5a38bc2ad83bb0b82007c00e81f500c208ec2c5946304c21b642d98eb283a738bc2ad83bb09ce1a6c361867b0d3e1d3c2e08b8909d6105c10088110b16222418081d319fa226c7ac8bff15e7046c176489b9c5e1d3c2e08c151a11074e0fb81d304260baa444ce730a664cda408c69b0c2231cc96b81f71322084c56c42018ab61a6c361867b0e9e1704a3193e9076a084c5b381f7006e046c10089250601105e717855b0b2a139c2e0805903ea01840298a550b161b6494e92cd082e38bc2e08a550ada20448d0906f234a37448d145a1a9ca2c62201c76d08050eee1dd8e2f1086170444d43bb9c5e19ec2ad874f1d3a0eec27386c30b82354c1d98b670b42183c36c936f092249cc08f88891d65294634d8d1293d71c3c92748118ba22bcc5b88225167d139e71785c109ce210c7418d9f13e6136409888112046078444d47efa7da1fba44dc7510b8e149e5c6850d16fd139e3868e2f1136139c3088c7325ae1b2c29384911eb11dde4f4850f138d149e71782ad113623444cc81e10f5e2d043bb85268e1b1c345c284cd13d11c3625f84d913d5139e34e889b1c5e23449ac867b07661704273869f0e1a0c0452889990aee1b14219808305a24fa2528d35900c21a740fb8c4f27d11c3644d8e2f11a24d64030874f0e1a25a40fb843102f238bc9ac874f076626444cc855b0d3a139c33d8b671472046c1768b6f04be29444f44b6f8a9a15dc76d835c94a727a428089ec8e1b1d3c9ac83b300c226442ad869d0cf61704627870d05de294c3754ad18a1e2a5a468c5d111e5226e717855b0d3a139c33d869f0e9e170469f85a11aa64dbc365860f11360c0474e83bb076626440da926f06e21bac9ec874315764e94568489b9c5e17046a985a10c1e1b64365855b26de34fc34e84e70cf61d3c46883bb07662d9c4c88d9912d249cc08f811b111250fc1008ad109720d7444d8f0895a33a5433f8b6f15a22d0454a8d310f5d23464688e2e9d672b445ba851115293a7671785c10b42234630785d111a13a3e2e88b4e89cf139c5d64a098c222822741c5c7163927ce2e389f29cd7171c5ae4d9f8b8e2e325d6c5c7175a141c5c648438ba2210a5c4cd9f1711139e71784e70b2726646a1458f9d06163a273ce2f0b82156c74786110b16139c1da8d0889cf1a7c27384cf0b8238bc74786110b261e6c2ad936f03ea33f434e867b0e9e00dc5b38a39023639ac180832b1d2f0e0c36d4e8f9d1e38bc3078d098ba23422747ce2f0b8216842ad858b00c21a7474781f69d2b2e4c2878aa29d1f313c2dd4e8d87da0f947d34ad595aa020a735c53504be298c8fb4ccb998e13146654593895a34942c94db19ac614046ca4a699cd629a46b14a619b6235942668a609b63136425f8a6e9ad335a46d84a43948627c2742c5010a1a2de21fdc3fb162d2b563ec8ad49d0710c42084b89970a13145c44a6784de26dc1394847908e12fc2668a669c5f172c7174e73a66e11c4706440388061d22735c4cd097e297a734d3d71e724fe2728c76d12b938be5c58501174138961638dc78a02335a6e0ce9105e536661098d069b2711c45b546338c6603921bcc51d098a0de269ccb8b1a6b143c54d4d2d864e364a50fc0cb28ce018450f4a1986762862163c4d9058d348e10f87788c5f18bc0724d19a1ae0bca689d2ed0df9344606f81b89a1b063c4224c198e120dcc60c44418882343421e843920fd34368ea84452105110684291e90882475a678d2b90345339637f94e70df9326e95d81e118c131de156835729663a447424c6d844a1864a77911d231d225e19a92bd112d3186891812e985f0a3409748e7865e239a107c20f04dd273e73694da880f04cc4e7400b8016101a50dc00b143530660058d388807002c2014a098016282260ac00b19350c160058304800f002c0034bff80163d7a5f1c00b20112dae0058c7696cf002c60a4a4f80163b82505c00b1a690a5e005829693f7002c9b649a18016293a4cfc00b18c126460058be29307002ca6e496d801653aa4b5c00b1dd925a6005936292cf002c712496380164a4a3f1c00b0fc5257e0058e9692bb002c76a4933801649d2072c00b01c900de0058036826704cc0958a0a88fb002c23e41e590ea1f0c0f2492d82525162495c57310652496309928c92370d9410f828d26c9245619a83669217184c79548f9a5960a446cc48f396ce14045b548eb80b631b2473c613017a09d2472c5df1011235e31892d891a3234468985011a212346281850d1a31230611a943b0199228e69684bf1a452286419918e913f17842c6472580161c9244ac64306c9223e61784bf1859220e316895290ff2164a82918e873b152496c40d7843e035a1ccc60d0db5045611880bd022a0e641ce8e6a822b002c1948a4f006e0c5c08a48738c1e1152434c195037120e618b930e8fff00c411892b88e1b)) (q (ReplayFast.packedGroup 6 0x41e1a08fdc80df25a40904017802e4f7c037401780de1a7c510868503d61a8c42592cb00de005c24d88b31499005e4f4801700de07ac08384d9099a2fac342816d8d4621543e68858824f100c5f3410780de13645a940e393a212fc4e9401782da01bc0f580e3149a1a14351884b25960a949cf88b303c2005c50a861111721a7c66f89d119ba124c05489d8802f1a14351884b259622cc9cf804910921eb4152909725ea155475e929903ce041c287883f024e1444282838f0e3a005c24787d709920eb2071c16d00de07ac26684d90d0a30e456982a501c505b60378a4d03d601bc0b681ed0d0a1a8c42592cb1166063415292bb10921eb484b8107041219ec103832f0c220812104c49b14bd041e02486a310964bd42aa8ebd2532079c41f8107071e08846694207840e28342688a12840f1a1435188550f9a212c965869f1166326c104849b0a122972102c7492482122a0f6c06f09b213345c2416d8a2601be0378b3900de27d40378b1f03d61a14350884b2596449c5c7806f80de2cb42808b3080df05b403781eb0d0a1a8442588cd13c105b603781eb0d0a1a8442592cb10a60492037c06f03d605b40f6820503d61a1435088550f9a21644ef42058c220cbc28d867b0d0a1a8442a87cd10964b2c4fb874913de14244f38c9b13c107b64f2816d840a07b40b6806f03d61a1435088550f9a212c3da92cb040e146c5898b230f161c1ca638b10840f449c5ed420583da146c0b6806f0cf607ac34286a110964b2c19786110e922e4c8938b2283db07ac34286a110964b2c3b9416d8a4207ac34286a110aa1f3442587b5259607b40b68c9b1a8507b60f586850d42212c965840716a502ae9f5812e80df01bc0f680ab0b2507b60f5806f0d0a1a8442592cb0e3e0496545850f162501be03789f100de02ae0f586850d42212c9658b8b224e2c6a037c1ed03d61a14350884b0f6a4b2c27b806f024a02ac2d0406f8d0a1a8442592f51d7a205c9b8889310921eb43da92cb0f5e0e94103820507b201ba27bc9f113c2081c4f4416d85761682092c6850d4221543e6884b25ea4b2c64d816d163501be037812483db07ac0f6420b8bba47e20f6c6850d42212c40b84f710a21ca497a884913ca234c5ad8b0d0aaa224c9b8816d03da2d446ed820a919b4b2c42989c711733a2c4f448539172449c54a45a18b421e2c8938af729562d0a3c5caeb29562c2a2d0c9e30b42277a3b9cb5313ca449c586472ba8ce267c065471f840e27a445c8a9489ff1dcc4f244f796b64ad4449420b8aaa1eb434282a509fe425c1058b54880f141c61491271479081e91d88490d0a0a944684205a57e013475e85550d0a0a9445981e709fe425c1c781070e3e1c743c7848f09ea13dc1d18eb106160a149fd41338266101c55a416d99fe1554a1a816b83c20e8430e406f829e48ec42487ad119a214c39588510e52207c3428557040e01bc60086191c96169410293fb0f1605ac0b68733007a520a103c5570c4e081a092c84b2596212495d8125116525ae0748a16918308044b54529864e2302100c55f0401056636686cb02b209d217ac5290c05075e17a81d697cb01946db4a258e16289238ac5d3106d0e7e1468714801306a400442e7873e0b9a5d6c3ff273128ce07b935294634bfc9244a0b8c122f924f9d4e91415049602487ad054a425c092461d91ce187457249d78e0e1c32423c60f0b19204640884bf09b228ca408ca31099a331a245cc650d3e211c51093df1022122a468c5552532125439148a382c644ca437c8a3099213546b5477d990e141456244898e1a1a8a105c48904151c3642a87cd10a21ca41489355231d156614893f8890f0cdc7ee42c9a83a141c43741eb83a6171c0f58b3703a607ac4688e2f13320dd2092c125041507ae0f585cb0e19082e3d6814f256e0b240e2828704161df438b8559090e1c8a386c69f17163ccc27389f08b27297c28789d68a37186c64841eb91a207ac2c98bad03d723444f989990ab6146c34281d30b821c340da86a510aa1f340f581e126de2f6c588c50d13ce139c58841eba36a4f8c0f549f39b3e3a0c27389f299131b44369826e97ff538c57b451b8a36367c2e38ca88a37234428d89991d652f6e57b8b8990b22d4a28dc5cb1a71131628d84d1098a32125b8cea323d52dbe88781671fed2d062e58a68963345ac6b44b0f830600da56cc66117b52b0e9f78a279a8e140c6b74417882e322a28dca2709b23222138c2710a36407a3f2c7e518fe144456247e58a1e1434561459d8b3a1f9480783f12035226e33f86e2911319ec307874888f7140423d481186763ca22d9cc870a0631fa0f5c1eb1625168611288f089cf1a14152813109b24d12270c4e109aa297a20bc501193d104e93d86fa880714342818bec87770cbc84c42ebaa2e54a4a054201876a518a0e9ce2f09ce0eec17581d3108619ec361869b0402100c134870721320cbc75942698c2219ec1db874904d233520e9c2eb0402139c0e9835507761a6c3618e2f0cf61a7c3a7855b0eda168420985b31332105a2d9c5c10ab618442c5874f01ca19ec9f482dd07363914a5b8ef68b431a6c361874f25ae07dc4c881cf06024eaa175cbad1c5e0bac58789990b41104e2e0916c85d738bc2c98b8909ce074c1aa83330776078491c8e8e8403139c0e983550666) (q (ReplayFast.packedGroup 6 0xbf445c82c7070a0b94955810708aa0ee493681790176237c164c5dd1e490b1e440856d26ca04bc6f3860503a200dc1dc9466852f0cb444082fd11720b1c14b842901950b1e30980bd26ca04bc1198fcd03f90ad629487d28557296422a4107a936032a003c0071822122c15d8363058e0aac15a85ed178a041c1c742ab8d3e2ad44fe84c529da0aaca8842c789160aec58f8cb3271a280c5fa82c717b10ad615a85071b3e2fe20f6c663202102ee93c86630b7d001e608848b1a860cb434f856d0d8a182c0f682fd110222e405d865f0ace15a47b489a10772001a05dc69f05fa06c430586c5059214dc10d85dd1e4a47f46c78f6914fa02ec9da45858b0a3dcc11b80368a6f18bc29b41ed982207b42b18c20800f15a42b386730c16326400385ff08a522a634f89fd271a53b229bc60b18d21802164c60b0a6e4d74a2341ed9822350c62381ed15fa22a41644c219842311e9c682ea98432bf49d98c21059130460da848a92c731ec6234605806a406215acc1118b502ee736815d056a3b3204cc60b064e08d425480bb016a278c04c898312c618c421486049c970c9c11a84a913c602ec1af89f299f702ec1e24a9f971e143c54f4bc590ba212c40b88930aaa214439492f5178a186c902902f03ce33ec32445ed90ba212c40b89ad163e1554449867f0c3617b2620c235154e3d5c07248a990ba212c3da88a9269a185c10f8f72984331048438c20947b08d451e4e4583c211aa717c70d1809380e1568dfa8df71c1c34d86310df614c40724dfb9b3a4b1c2584df186660a343934ddb8ac62d9a691d0fd066e348a5f3c88317cd29de10f8a769baf18c46c84dcf8e1a2f22560c1d3158130469c68c10814707a4051905e891b1234534938d14990b9e23782e693c7159c4f14319a7aa0c626e1c35504c1045604e81149a77116c69d49cd831a273260ac2af182927464e8810a9b8318b400c4dbf8a1e2e4a611c50d184536de3428c928a5314a4696846f052d17ae30d85ea9b5f178c79242f585ea311a6d6c5cb15fd367e9c68c469b1f2c1c5dc938d16450e1e19682fd070d362e19492cc9aeb0ab46e0831c93ab0c048fc42e385c627526b5c21305e535a658f8fdd1645345651c8d149a873acc0da8d429a8f19ec2c6866b0db5269e4d394f69a6338340db86309a3315747014b0b961a2bac58585591645100e2018af485eb143461b4289864e08d417a425d85120972140c281129d345e68c93cc9a134c6498b4cff946e2d4a0e6c1ad039933be11c8f4497b7183c5ed4cdf8b3a335620888f2998f02743a78099198d33462a0844e931b1f044c64ccd81b60a848524ccb813a026406d9468998f00447dd402f805a00bc2b54cbd8c5a3d12655d1c50c61263636c854108a9108e21193851319326e7428c289923158c2df4c6988520392632cfe10bc131561da81208c6318c40724c4f85564f4a61ecb430a022d12614cb751847140c5c34ae38d8654ca241c48309022b8a607cd1701111dbe30482190ede313a245c48b0a0a143c5c34c0385222bba5f3c62d06b20062565cacb15492f6e56f859097a311bc37d42ed8d3650841764b6fa12a41e47c89093211a41448314b39807e496a588cd2b21452b7e1cd8380919b233418e4ad38aa61692407c471101d2b3630f918e9597158c31686990fda180c1ac94d69583171c6554ab5999612fc2688cd094bf182c3a44a5da4ca3eb2525c5631ee61fb42db4a3d86be0c6a390c72102c63df24ecc99f08a102061ad80808d17276430d9056858b1a2c37182c510c527666c58d8e84e309c44ec43f594960fd451e921507c6483a525cdd7181e48441f2920c947b0fbc1ee921e880f35d42828ade829305242034a21999a292c19b833b18cd285e5b791cc9427182c22a4a0d8e161af24fbc6c518d10206040853514c6481a4fac5ad0c0527be9ff8dbe93cf06b48a449e38856387a138c2711b86145c6d649d984e2373a4e9d22f09bf30f426f8c030a2e36ba491c26d04ee1834a9948b98bc6248c45c47f58fea443a4e8c3a707522f9a38fc6cb0d8a020c62a871e938f10ac6fd48b989de22e24bac97523f126ce7f883e31fdd228e87488a32059262601983c4928f3fcc8e083e72379233674882e88b27164c46648b9899e47e23b7d14d0ede3d122cdc8b91fa916668c1816721f5165e2cb85990b36479a2cbd17d0b2e4622466d1e1293a400245cd17d07ce4602447c00d0c051c96392863d001a159c94047258c06181404f872490a73f4c8b883e722dd20fe544850f15ed202e8b183e722c91f5e2c389888f171e2c7ec83e31fad1e2e1f583fd23151e0e7ed918d07ce46423b9d1ab23520f847f5471f88aa32f238ec03d0076000a2cec59d136519663cb878307b61e222d0c61b0cb113de4a384f728de3ffa2c9c5931ffe0f8c7fd459387d6525228dc4af23cd144e309810c89ef51441ed8ff889b351248f8414380be050c40544c9a72e1a8a249cbd70a022f52247cac10a1e311a245ca990a022a52203cacb0a0a33ba1d1c81725ea4dc46f883a2875b04bc9b294670196074404e8061072e2f8c4d09130871f2f342838bd086834f5c6354221804252da0a4c50f029105ae2aa929902d6224a104c88f09aa132461c42078e1a2f1a102d3911cce09da0f6cc210a0e308a0a4c5011599048630781492611) (ReplayFast.packedGroup 6 0x2304083801d145e351c1bb89a083af027c06541078a4219ec49286110862077c9b28e3f070a0dfc08386630cd61d2c3df86bb0b6a075a0efc0bd040207d467e85210c22095433d874703be3da44d045218cf602f419789f7238a06c49b580e48a3b161ca33451b80522562278c1e10f9a31820b8c1710246498c3d192cb27421f1c48d8dee82e302f419781710345137e19b80bd183a1f1c96587b524c644247194387a9620e1a1e4c67b0b450e3e8ff851b22350e0e33d85910d9619da1b0c13107910d2650a820b13b50d1e4cc90f685871c2c2a7428789ca361a138c4e5082908de3408e570b89000e3908003162108563c5878283af07ac43240a3949e518a002c0a30c12157400281d71a8608546328d3e842b350c3628abb046e028c19286090cf61b6ca14941303ee018460540a38146074c192800528520d440eb85dd03f2350c30582151d6a45a44fb863f0e1233340e9867d0d4614d44259173102e09c474389ee842b350c0eb80050bba0c9455d8237042e0d4410a89f7050e0e0c17442879d2249f210ac0a31a86074c55d8237055a001410b8351057e196c79b8ed905e60a1c10a87bd276e52b210ac1d306a23cdc32f860b24fa0c0c1b182bf068e0d240d786dd1ee2435c1c781b10609028e002942903ae028c33d929b0bba031e0fc929f1d69028e1928abb046e001410b86c5042a3a5c1a88005157608dc10b82151a561a6c93e942903ae18242fa860b0586177494d8185003a031c0fc8aa1176e2c1459080a317050b0e0eb81b503f2177494d851d0a6a137c290919522e613c4515859f104108561a88325055a2332002c2ad11ee085407280051a8508560d881b715ad020e0108c4102f2008462082150d861b1c0418021006600d44cf8658842b00846208035042a1b0c36286c7006600d43b8836104821d343bd92d30eae0c1c0ae8c6305861da2041d2f10105310636186c72722021c06f83610e3d28f634f8c5519350cb6196867b0d861c2439e49c78d2a53324c1c6171475076e0ed926292b315746bf867b064e08d46c880cd138e260c4ac8efd188228f43ee823094071a5450142898c22157414480889a570c946664d2780522f2a684c67b1db5200e29b8802999b0ab46848d74914315cc4504cb38c2219ec9464bf78d3a156c1009463077a16ec5fb8dd8993307ac9024c7b87ce07624fec9fd16b5214e4298fd107fa0f8c7e746678cea199c6b54c698eda039262dc327046a381a56cc1f503e600da38ec2f70d2e0c020ecc71d00f503460ec80d10b5a0b3456c4c4780d6025c2309378984309eca564c11888a22ae1ed873f0faa4dd41c5815b075e16544554c0b8da211525f0c6d30da20a6c4b3827497b3174c9b74bd185764bf258cc007002d27be4f78b191b5529de1a982b48ef3195453b877893c7183c7f04803864e1b1c33d855d1a4e08d46bf89e313e6260c77e8a3d0fba200a5e2c70f1dc52e5e0f586a2969f03ac435446788b210e442b4315862a3daa009c759263a12bc233801302752d065bd927e93df2c644f74b3f97c2302a599caf905222d5255fc62d192129ae5358abf02d205947d94989803a2622594d2a908592bf6599814f172d2bce593814f16a9225e5948b4f167e225c5b44a0d8d2e2832572cfc1228e0f9c8a24ab5a1023e141f3908489b313648014a7d8d360d544d34a65a366480432391f48b7f11c42df4a3b83a64912501c5d30d7527f61488afe93cb06d40c449df93be0a444f2451d8a3a3752460ccfd006e07d446049f58c3e1a1c28a92a68a3b14746e549d38cf2274a4f3caf30ced14769018d5d1b52374c23c851d2995274e361870511bd1bc630b86f0931b1a5c38586ba8b471b1430489ea8aaf155c2d1488f8aba223a45cc24923311fb62b187ed13e912ae10b8b7b095522a62828a94901f54846be46578aaa186c82e46058d0e1a245cc4003800634ac12590b0891b12344ef42ed80620abc17646018dd64abca1041d7855a0d440eb927c8bff28eca7b442b88562b922f6c2ad1b39159e29b83571a2514de15683571b39148629a89d2891b07a44f042318d8a376a013c231004d0e6636283988747186c1d14429813a299214bc6d329b5082e003801709160a5c105832f199a032c214895c8417082c2b68b41041615b424642eb8b9e4e32105c48b000e005c10580ab065e333405e856d1bce032c9f6842905d633c2105c69f000e0bfc14d8297002e122c2b6934b0a4206cc29b929b041514de31786568a430a5c00380170d3e122c2e584ed0a92153417f853d0c1610dc36283d90a423c948f991fd13ee0e4422e898d033e4a9465d90048a4315242a682ff0a7a182c21b86c5080a115429083908a5308cc47340058c5e0012290c3d91e363c84792845d080a102c6c1953d1bed0e3e4078600852f172c0038017091615b414b80ab1bce02f419793ed19e21fe43e942eb8fc61f4a163d40314f50a5e175938d0a41001e2e5800683db0c145e840078916350c196869f0ada30440038709058e184c99981ed098a0a5c1c744c58e120d4ca698d930df90e3e19687090c2607b49998c1926ca4c8409742c7891615b40038c1111521a7c17e832d110206c427591f90bba1a643198c190cad02ee05d89e721dd02ee0d281a9222d001e245832d1a8606c40038613017a304434f856d052e)))) (q (q (ReplayFast.packedGroup 6 0x86606d829c813b45e404d809d013e3f1c89c9175089e0c1c49f4047802a3f548bb9061008e111439f87eb108235dc3228243048e453c8c4917503a2280411d917f0bca0e32023c34d1fa900568308445008e06b400d801d00a6453c10c91870ade09748bb8d7705e21cfc00a8f0484bb45f42228047071637441d785970fa227ec98e918515d212bc115d42121f5086606d808b0816460c1e1917c83f7117c22e918913f646120d6c0db24d9045e2a090608227022c06dc0db022d039ea018e5a81b706b4339866901be3b0c76280fb1faa039c8bd80db0dd61664232854909d613a4202880881b7039c8bd80db01be1f8c8bb895f20c203ec7ea9181022610dc21e925f22fd044e11481fa81cf036c06f87e322ee257c83080fb1faa06b43348675045246040738ec31d8a111410c91390456388c997818f0486092c856914f0226017450d8cc5071215b4a2a422b81f63f540d686730cd23b0c76286eb04ba166210cc0df12be41848c0844501b61f8c8bb80fb1faa06b4114822b265e086412ec549251d08668c182190b3108ae0d686730cd219d47618243048e0c648ba421982d239b485682ad1cb906b613a80fb1faa06b48c18219045645ec12e80db01be1f8c8bb80fb1faa08a48c08a7f265e1cbc121824b048e1f3c8a791750c8a4a748c485e50bfa2d948bf422b84ba036c06f87e322ee03ec7ea8229058e07ee99782430496091c8a7917500c207ec2c3822a858f03ec7ea81ad230608662cc81690431097621b8117230210f48bf844524be45ea0d6c0fb01ee41848c0917d022e08a406f80db1faa1f8c8bb81ad04560aac163825d22f50b1e0f080db01be1f8c8bb91810456170401d822907160b1c39f93750faa2ba40ad83af0c8a1a345698f2d1d0d0b1e06d80df0fc645dc2a4803b01ce21040538243048e06348ba81bd255a1e1c23242aba2ee453c17d94031aed097620288f2835b036c06f87e322ee10dc07b9061230211148bd8117087a45fc84f8c491d863b143238645230e46249c583350b5617cc33b86f30019045e08b81ad22f908ae8c08647230d06b68c0918508f206b48bf80df2302257c83080ff22ee08ac121824b048e453c8ba8a01061108ae06f895f20c203ec7ea8229058e21020d6d18101fe45dc06f895f20c203ec7ea845d04520e4c21e81ad189a1cfc39d93750f9e3e5428b841e835b460421e82290486092c123914f22ea4a742f28421069a1faa08bd18522fa03dc83080fb022e09748bf411781f63f5401d82ab230211741148cbb01fe45dc07d8fd5012201ac8c0845d0452039c06f8437088a0cd48bd9175072e09e421785e5022e4e0c3c7940f273606a41024117848e09e4035822b1e9a070c8a78be3069a2d3c0d481ad2272045c87d434d8e6629ea1a1d42321f50cd621b84450bd20e5c8bd42aba3120aac3229180861319148c442fb9faa2ce48a742ab81fe45da13ac0f720c109767ea803b23021174114843d197509561f1917c84530f648c0859b22fa0f6c692917a844b161c6ef4219a84642b2102d1391d2243ea100ce611cbe1b6a0fac0bd26d107ce0f08d3e83bf170c45041d7a5ae31cc2484189a5961f1c42c41718d1e0cec30f94be8267089430d83090a5e1eec32788671e5104560d1821f1d8102e623580b90229047615386a721a213c442a41158fd215148144107866a05c2062c6b7237902e60f08c2e816b07e414d9160810f1a5435c40818266291456781291859011654a8b13025227a2014c66b00421844014820126de162c1db804527124e443bf87970c8e1d2a022c6cd008a347c99240458cd6198c36186c50e962b54a5b87890f2e11bc1f285b5132e1efa014c6c50d8e00a402281f30481011636386c500523e6401093111cea1b34337866b0cc619b421b861104860e0c1db83b5040a489c3b5877100d2020413b875d0fb201146bd80c50f2e1efc0d4825c81031b1c3628f990ee201a404e8437017202d412b878d0f2e1dfc22c80f304f619143df89330f121e741c9846303520d32014c66b1afe1b3436280210c2200a413a8f530d9202e411440298c22161c22a86110b0e113401480b500424e243358d7f24da10743bf4029a78a10c43df4021a8ce19ec04380210d8a157408e8a39020e045428e8431065e27dc01483b70b0e06244e986970d52130c0408401112d062638e84ef0e22133c200869912e9047608e855d1afe471456c8529006d04761da842a810f077c19780bd0346008408a86c50aba19ec4fb8029020e021c3888cf11ed64bbc018811f0cee1a6c34c86ed0432447c3fc84eb03120bec1a141158042471433d832f13ee02f49b5895c810f0cbc05e81a300424714362867b13ee00a42ae810713a62a0467c81d70156045c08f811d095a19dc35586970d52097c26180808043021c01a803300421caa043c0bd0c2211440fa8e711caa095423791290366021ca33867b065e1d2408382ab0a3a161c2c0948d26ca1d1c1d691310e7a04b41af81150a9a0c045b38401132e299228ec10701550aae05e861108a239c472a8255065e2b6494082ab11ce1ffc0d142558c223a220fac10713fe032ca5b81df876a519a0ebc10715b202aa083c1070a3a02f4097832f0c2219ec71f866d0cc619ac337815918b20e0c0188a590345041e0eb8521017a0cbc3088cfd0402) (q (ReplayFast.packedGroup 6 0x42b4004804f20c245f48c0805501da063c89c87c11faa166c0ec872f1d2243ec009808b87a24612027d3b900963c442029181230e11bc087404b811a4184045804f01c246148c180c9215a036c8be84a301aa030421b8449230245ec574940d009503560709185230645f4251808b019242b406a9139020a02348308009031a04348bd8449230209545b48409230e21842cb85b914dd022e070918501164602070c0db0609035604f80db01aa461423680e481ab0234830819701aa023483091810116460c06490ad10e211248bd849d152903568c09183031a0324856854308ba002486b90fb094a14140e6408b9faa03c4045408d819242b40c980548117460c06490ad1faa00f4004918107fa01ec39a88070a860324856800922fa128c24d84e280f350c403d4055819242b40a18177230203248568043001203548c1808d072e095402a8fd50116211421b824300f201840ff83c10b0e105203cc24301b60a7403c4055a30202340bb8397027a10dc02a83c10812461c51186410c8e46248bb846f085e038469f413da30245f422d80d52306023412a80ed019242b402180db014e1d143fb847f0a8604e61829184811b03548c18177230203b406490ad0086002406d917f087a029c39f8755027204f47ea817b07b202320bdc0c9215a010c8c0918322fe10f407680a70e8a1fdc22c847f097650048be413d87fa022a06ad18101da03248568043001206047ea80d522fe2aa492940d583023f540bb918101da03248568043014200248be859b18f6022c422872f086e090c3ac818b08f203548c2813b21f65084748803102fe44e40d4817b060604f4a4c40d58192002407680a122fa31ec39c87f708b60e5c06a41818f8205de8c080c9215a010c004917b14921cfc3aa8145093e04e20a2c0c9215a050e0818105040901e67ea914f001201e48bb413d90c233ba086ca751a5e334a084cd6728be119a06ac46d17de4ee421b906101da11fa069c54704d5032609f80c9033a4182064d3f3031a203c0ca81b522720d0c7ea80e900ca02448c080c9017e116c8be40c99faa0024397859b14fd02fe0d280090eb2062c3f38825247a0cfc15f830306b245e2045ca7f01d23882040c5c30b8e2a12015c0090a6a298c8c24009a30200ac00480db1d863b140618fd5017e036c01580810372022c06480d30e1e0d8c7628ec30012030c8be8243021a09ac133917724560bea045c02b0012036c7618ec501863f5404580bfa5c202fc856801d02c608aa045cec51d86036c004802b0102030c7ea80f10e1e0d8c8be845b00d609ac086914f04c6099c04540c390e2144c9e1408181b606ec015c00901b60674856802b1faa058c87d80810382030c8c293ad14fa312c0988a711725030e9d68a7d0a6902761b18fd501e2024c7618ec5013a3da471f917922ee09f4a45409d80b6036c4e1844b229e4c5479e8263011745dc8cb9174810300240ce90ad00563f540b4918301e2065c89c81a122fa116c03580db1d863b142a4854d230a1b6c0d4808122f6016c4e1844b1e7a030c17d917704c61ccc4359174810300240cb9139033a42b40158fd502d2460c2a49185035214f401e859b020a024c8be838b01e2116c0bb8cbb17ca10e473f895f22fe011e2378621231100ae2a08008802b0fcc4794009805643ec040801522f6418406d808b0012460c2cc81651faa42b4732939d230e0f6404e917906e60d7c0dc80470ff102768be84a70e9e07ec03380ed012206ac04e918513f646242cb953926ea0f5204ed17d01da150c087818122fe10f492b4009802a45ec040802b21f6019c83080ed01b63b0c76287c11faa058c856805f1c1e45e404e81b90ff221a40c6819f0a92153489c86db230a042422e80091c8e45fc8ba83970bee09644b692fc813b00548bd802b21f61f047ea8163215a017c04e81b5028902760408385005643ec76180db002a45ec3e08fd502c642b470791790356019c83080ed1d8a06ec0c68195249e44e4084809d230a11740048e4722fe45d42fb825917a10276076809101b645f422d8e4722ea002c182918922fe0a2c9bf92528117383c174404781b6166423e8fd50e9e39948c3402b802a45ec7618ec5284642b406a8fd502d202748c1802b09da5084019801d275a1ab4523857b078900ae04080d51faa166c8309421005607ec06d9187008e45fc045810f8c82462206ad421003a06b204ec3d9284642b48308081284200ac0fd93ad002a45ec06d8169230610148c381d3008e45fc04585970b722ef44118f7f0bfd011e21e8046811711bc708408181b600548bd82110b3602040c6906101b600548bd82111faa00ec8bb808b229e0354a019482811702040c6906101b600548bd82111faa00ec8bb80ed00c229ec398939312d602948ba82432821020606d801522f608447ea917720c2191c8c3917d0b36022c202808121f6058c856813d028610dc2c382aa810310144b980812159022e06d82111faa460c2cc8169215a043c9f240478076520c398939301da029c65d818d2921005606d801507b20fcc0458fd4802b418422283a1002a011c10c8e0f013a4faa10cc1fb1faa01942228e0f0432090c72d87450fee215c29e87f906fa0e141218e5b0e7645e40fd8ec31d8a097464b82590db509768bc80ed01221f9c0d581a70409) (ReplayFast.packedGroup 6 0x1b0c2ad905901a62fdc0688d5327d24a8c1668ade81a331cc96b849101a216ea069d0590c5a156c3498fe910121c1c35c86790d862f6430893e905a203447cb8f01275e034c22840ed8e0e0d5c52840e38d2613b2070c2cf02b9036e64e858c81ab0ab468b40cf8abe1642064cab515ca063ca5140c384364c64a0440c196122bb40f48b34817f28ac5dc40ad891a27c2053c6db0cc20c6a04fc61303e902760db8c68811b18bc4a9408b825604a460b407b8d3e303c64d4079988a326a027c32f017a0454473404b8d0213242d24047866e28ea021c33b297d00ae14d81f9008e012c021804f00f24e340158291161901e602780430096011c2358aea809f010c1fd92b5009e0a4402ac50115ed013e0278043008e012c58a938d15f1013e02180470536015402783d9008e012c3418deb10f6117c14d83012362177420584050b2a3fac8d491ab007e0e2c11683d2809f012c14d85e3009d0156180848d099a46ba021c29b13fa010c02a85dd0bc616540fc830113e201e47f5816702d2441ca1190b480f30f642049159235246b48d5804d1ba2056c1c590730fb6336407a405593fa012c14d804f860246c2021c9fd008e012c35388550f9a010c1b492b4808727f40fc80428097011c79981d30b962cd44f884e71715011e6c681f9253e010e14d802b86024562012c1a729e9004e5b393b08013187c30d8bba800308a4015818d00aa41848c08001001203c40214009802645fc012917d1f2a507c39c802b031a01548308001019242b40048c130087033c7ea402b804a45f4009917f019242b40049181005649c47ea859b007a03c403c402ba30200948be801322fe036c7618ec50a7a00ac061906101da10f4a0383d9022500ae8c0801322fe45f42308fd50b36011a012c02b004a010c0004047802645fc06490ad001200f4078810900f645ec39c87f708fe10dc21e8a1d20c1010e0649183215a002406d81b9275a3a4493e92c52272276c07184b302e62042015c0250002004c8bf80c9215a002406d8e910c5244e48c284fb05c50096000801322fe03248568009031a00947ea803d0086051474893ad227200ac2a491852302166c0d484fb01e2342a015c0db00560702021c0011c72460c0008043008e4eb45068804808f130c8c14043a2fa460c2519185004a00040218047275a00ae53e802a808f00948be91830946461402180db0381010e0c680011d863b142a5942100aa103c019906114660e4422583c6804b38ec000d17d01b643ec0128001095e129c8c291830c5206342a0805520c100060128001019242b487d8103002645fc8be839308c201ac04b804b1f2a011c3ad8f1927262db421085e5009e461427d9139011606340cb9061008602b438b82430386088c11d917481170f640c2801d0109013e8be801322fe0e4c23090fb0002012c1eb80470eb63c6421085e50ec2106c9c993290b2a3e5406d804f001645d4046808b013a45e404f9139030a4c3c00e8033064a27ca04fc28306c616540d2830706961b7431b409d88e24eea046c0db001645d406490ad0206063404e91391c1602348bc81b50a7102760c680c9215a026c0cb89fb20c245dc02180eb014d023606d800b22ea0324856810300123a647058303194e45e2027d17d002645fc1c9846121f6000402583d7008e1d6c78c842116da1d8420d8f9507b2009406d91890bce189c31280d9229e013c27c91388117036c04e404f80d6004c8bf8097019242b4081839300921c5c0e184611e3210842f283d901b6013c8bc81ab0116023404ec1bf0a9246041f19182811b032485680490ea64e4c004818d032e04dc83081e30159022e1b1834b0606445495c404f862e0902023c01322fe45f487d800100963e541ec839308c2009406490ad020601ac04b800901b63b0c76281550276054c7b282bf230a44e48bc80d9229e012402384210fd61c640e181c722ea134c7a58ea7062e3d1c1b9836d06ee1bdc987892304c60e42023c0db013624cc0098ec30bca011a025c0c9215a040c009917f0726118400480db1d861f6c3ef8f19250610840aa813b02a63d942f282bf230a44e48bc809b1266011e2f384d31d4e0c5c37b8ae2804b43ec8be801322fe032485680091faa00f4023859b004a3e52023cfd5000243ec8be84af094e46148c1859b0a920324856803d002645fc8be839308c200248c080f100f61cbc98e87cf23d6108430c94e72311000687d8001230100963ef941f25061ce40128c5e800310dc06490ad0206004c8bf917d072601ac04b800901b610f421c906122f6016c50e9315088e063489c81a5008e03c40798fd522ee1f0412b8265230645d48a784a70002071c6874047834a0324856810322fa004c8bf80470eb64d5c9948c4702fa13ec8c2895f08e2462413f828522ee095c8ba4047834a0324856801322fe45f4230806b012e002462f84a723061f047ea859b007a01ec04e80bf0e5d004e8c0917d0012004c8bd804f1faa359c397931d0e6603c403280db02b6012c87d8e912272024c02381a90271011e22d809f01b64de402380e48097012c0a28009002645ec0278fd51ace1cbc3ac813b0115013e08b80c9215a013c89c818f00a9013e0258e9121f60f448c280c9215a040c009917b001246048be83db08b604ec2578763283e37fa009c04b0192))) (q (ReplayFast.packedGroup 6 0x8ce3638677063a4aa408f8490832f1a5c66640b7812a1e4c127408d816202dc05e8183046a0234119872482ab024c04b809502aa2a04197828b224a096413182af032e44fa157c32f15020a2c89282630cf21c2c46f812d0126025495094990866153c01981972842139489e913b21da024c04a914127220f6c7df888b12ae059c1d5914284b319e43858a810516237c09682591b9234a43858091012a4a84a4c906720da153c1ed84e50756255a12cca8105161c2c157870b0a9e024404b82bb065e2a04145912504b241dc0d9800b211e191484842bb95020a2c33c870b11be4a842a782af89ca0b1a145c091012a1b1c73a828b059e389a145d32d1ce90556048809502aa39d49ea8f6e82ab0aec0aa42518a1a0b8a0aac155065223741288501123d094612881310a020a2c4a2425181220254443887d110a3b9c3dc871b049d05563858679118a055446e850d04a221f44468ee313ee0aba128c131051623f449e8ee304a10abe1608251812202540988251051625220aac70b0cf2024404a82af0a1a0bec77181e512aa055448242fb812202544a888ff02ab055412742afa24a23143858901055e25c4171c503130d0aee40781b505750b3e89892d2858f2a0433c812d11be0b1c4ad898f131625c475e83a70b9a44da163c097012a14344ab897d105a25fa15dc80f11ea0b1c17182bb05e2242c28682ce85e3143c45342e3a62239d2167c50f115d0b1e40788f50576245c4488901116204a414589410d8e1444485897085770aec46e42af8c163b8c4c782af13150aee462850f057606d443b42c1913a0abc44c42bb8a1e024404a813104a204c4145850d036a22b445d88af0d8e0c945e242af8122025475e87911cc50aae37386611b390a764d8850113250a2e3db8ee6850b15b4141c69f005509d6919883d1b6909c685a910702c63faa03ac07511e508ce01a860d0ad208cc1324267810a05e2132c60310b6181a013c0270575095e11480ac8447304472d4205839e26da0a1c2050c1e050a014c13f27da31cc6f3802911bd08860df848a83eb2464a39406980d2488a045c9cb01162b140988ab083bb27ac40741cb9bce4fb2095c12b13c106fe0da880e82271a6c67040d39936044c25c869f14d2201430783b701a5044e9ef81eb02261264280834f2531044e61481eb022606fc2668a52837f30e49c68bea8227044c0f5946707424a643418c3928823f12089c10b099a1dda085ca970a1e2e12072c5cb0b8e2b040a78da6815f29b46c0408181022a0c2e58bbc805f00bc34985dd005e1a4c34d865b0e0e1b0c94d8265036a237c015402f87b210dc383853d0d8600bc33086730dd602bc37f8a73062a383c072929b0bba452c8d8911923e647f425580f300ce1174000847f04f60f3c3f840af805e1c1c2a481130bba06fc08580f7036e0bdc16582af0562344c3058a13015e2762085c5310a92044c085840f005e19cc29889670a921c1c089810b060a387c2ee81bf07620ee40e586d90c26112c0ee88812662344a0eec1f90d86198433986eb1322088c17b41cb8cc21d2472a837b13220bda085c541298a07d49368a130441039616582fc805f00bc07284e509161b6472a847c81cb00bc36c929b0bba03940ee83a10216072c865410b93b61bbc0858a1483bb11542a08cde81cb1b5c36c86c3065e27ac015402f805e077412b874925361774309802b04ce152438386ff036e4cdca69947b01c9099e73981b504cb0bf41a490ca84af00bc0ee929b0bba3c9418082fd0a924cda0eec5dd0227105407d840c805f0f6429e86c30cf23fa42728a73224a297c29886130c02099433b802f21fe07d4207839b08960ee412b81dd04ce11f4089426783f2088e0da822284cb1b0c892861303f219e42728a5f0c0229cc7f483d90a7a19c47c18b7b275e07d4207844b15be047c0d1943f0482044c111cc1904c9044e0fa861303f210dc7f18a53000627241118af90982044a111c2232156437c7d484591ad90996529811301ba143c544426195ea0a445a8425d963e07ac44942578cf217648928677078e182c2b5425589ca1c2c2ec86b90e3a499a129c32f073108b6328822b83a61a8a0c7c685031321345cb41098a36063c0c440c386520d5ca1581090fba030a114c045025604c45454223a04a44bc0b1813c84331394a8342058bb21d44218827083ff10c466e41fb8b9619220fad4c519a1046600292e881c3046407041e38aca36620ecc1a524d5073633d8bda838f01843eb41bf89ca266a068c5d301a106ee098887881070d6c36280831a0906c619b8778835b0ab42d841a78d0a0cec0d341a9865233b4587943e80db00fc0368c20834f07ac393419f83a621720c7c3531a4d06260108802830b1c1434985668303202c7e5417f8c121c520bec5c702f71a8c42588510f261ca406bd23101ae463a0bbc3b326b105ce0d8863282bb05540f4829104a606240c982bc82ab1c6c3e5885882a7527c6ba4145a21a3fd40b190ba82874e446928454827b431435b90e082773fac35b8ff48273187c2e390d8826f543c5b0411781d23ddc3f941159f4a1282089caf7000627a2087c4ff1565043634d832718ed0426a158357055a0b0408d8260810f174c0434105a5a21bea081c4e5101d03d6002800681a711542a0840e81a31a4c7f488090cf2) (q (ReplayFast.packedGroup 6 0x9c58b880f00de172c0498e45064e1c1c2458881021a005c25484b104a603e432f8dd681272ea41a7806f0b961a8c42587b52596333c0f08093168a498c091804f0915024e5d4834f00de3acc19785cb0d4621543e687071102024c34d80950df631a4689833306ce33ca04ac0df12b9024e383801704a20bfc164825280df024c0378d550a1a35ba037ccd71a0235bc6ca850f097e01bc573409393561c1c1938ac30c261d2432d8d6f0a1e2b9c065895d036607b2037c107023a074c64f4027901e009c58b832b00de18346598093267234c2049c34f000e2e1c7128a7880df2e946598b45069e0a9c0f58ba10d4621244688b86804f009c04a81b5000e34e419586c3178a3aca013c21911e60d4c7ef8093004e01bc944869906a618e4380406f86a61c24672402786a63f7c38480270dfa05cca6983530e121bf42388fdf012618e2013c3531fbe0abc0038093004e1c2433486650d32358441480d3043e060c5b580df00de36f43fd8dba80df0e1c03742af8d361312049c35301262f2a155cba904322e9a14ecba90432018c5d3428b86521d2212cc9991a99018e5d4825900c62bea0bdce1912c1018e10c88f3005607ac0ee8c9b133205ec0f0807900c505ee4cc836b16ae05ec031cba500c62e8a12ccba9162e08645d4825909160cb46a14289a7ae4e7c6354259974e2e841fd8cce84a3203c5f3801684332c5c4798a53170e04c42838b9f1e6a08645d18ba10fc20fec127c50d0a1e2de44e98a988187157406142498d260bb410b89a683bb4d0457d419f9fd2203a09dc13b1fe5061e194912482ab091c12591528173339c1cf824922b102de30c8bc0814f078403d409993c6326a04bca691b5102567069337157606dc005409386a629dc69680b10c610246091804e80870554021884b012208ac34188e28123010c425815511961a145cb408f8c862172021c0b7011e025c0aa8187008614dc1454043812e02440f080b7030e12c41448099011e055434f82ab0d46010c44180ae8087029c14680b90c2e24bc02189948123023c0aa809103ba4b2c0498917257624ba049c0b7011e4b2c04b81550a6e067c1159237124d024604887b52596029c049809506163b9c48641dd83ba140405b92cb012e061c15d8537257624da048c09104550776280808f2596055415d89b52576067c49b40998a0202dc0478097014e0d8c0aa81dd0132061c4da819f1c950776280850d12f1026605b80970132061a04ac90f257624a2048c7b52596024c04a8651061a0adc487408f8f6a025c0478251016e02444b8825912820774084898a83bb0554048825112e2082c0e980b710aa1f3448b81551c8a0772048c251016e025c04880950a02093c0c3850f046a22dc05e936524ba4192127c50112f1077604b8155014e061c701820a816f23741818091016e029a05cc097014e0d8c1af8d2c812f025c05c897f0a1a263a05cc1dd02aa07ac05c409783ba05540f580970173093c75e409782aa029c1b180170126025c15789c5017226ec38382c7135e212c3da87a505f6267414e921c817305540f581dd163e4e3448380b90a1622f205cc15503d6077405c80a6855f05540538363002e024c0cf884b0f4a025c15741dd83ba23ba127c827109a0b020eec1dd02aa029c1b18017059e23ea0eec1dd11da0b1c42587b502aa02541278c0105f5093e178867b03ba23b4163884b0f2605540538091012a093c600890712ca0c9c3a489bb0a16142445e802112fd0bc60ee88ed02aa025460089be85c70ab46c587dd06450776163884b03ba05540538363002e0d5c0c341dd858e212c0ee92f51dbe185c00c880e856b0b34a4f40a782aa029c5cb81550d0223b433f8683014e234c15581d30d4e034c9b989a285570554342868312690a2e0cf88fa84b33b9c48b41878f6a0aec12c8ee7030d09663da89411dce0aea0c3c5011289029e42587b511a605541718007030e09641558cb30e12090c4b2828b065626fc4908ee712920d4c11a80a68557212c0c3825902aa001c42492410f6a023c178893b137e2704342830f129208d4184830706660ad415580bd137214244be43078dc63ed4183430f8126025475643099176143c4c543078c2e4f4447642f1830e0a2c7c0880e84b30cac0aa800725ea025c04a85ef0be253bc76f86530caa23b430b825913820bc438789bd0a122604010850b117d0bc6145909884b31e943da8093012e0254384869925161bf428a833306a613f41878944830f0554003884b25ea1ed40498097012a061c2f794ef1dbe23b430b8259127624144e08c4f0e121a64715894884b34bd476f8617012a53bc47680970be219542f78c9b05e223ec3da8709065a1a6437e833306a632c412c42f19212240419682f0830f061c0eec98f0a0226ba0c3c093030e0772181c501120507764628155000e212c3da8ee703ba26a44a28c9b064a2f1440741dd8a02141464d860b131619ec0ee88b085c70b8c46942fb963e3b9c4a6428b8d8a0a2a171c84b05c6231442587b51dce233c00288ee85c74bd41678edf0c2e38344ca850113690b3e0aa8097012a3eac0cf42c782aa07ac160c0d30d4d0aee48f8501122d0a7628a8ed082ab055414e85050a1e261a157c9af1d26267214ec8b70a0222c212cc8ad0a1e25020aac29d02aa203a0b8c29102e1) (ReplayFast.packedGroup 6 0x4b2c931812914b506662878501153105de2878a8e8027004c0cc855b0132266404d8177035b1b1c15681d71eb10016156800506a20c940a94177812e212c96581e127ae06b44088176835b4f5c65b850d196905de04b884b2596078415b8a530ca24f840f093d7057a273440781b5158d004e04d809710964b2c2ad809903c24f5c4cc80130642250a009c1ad01a617540e9861103fe1d2c2ad8177043a004c33d8b67141249cc16d81d30e961a7c180821314a506b62ea81d30c2207fc3a5855b02ee026410e81990136025c42592cb03c24f5c00989990cf61a7c8e281ad0462282493982db19e6294c408821391463e04275419980260d8c2fc4113895a34942c8409b901e326c08981990666026c2ad869d248e2c8a04dc2130baa0664168809b02f21974133409b83320b44307811304261754104869f0666156c34e81d3013600643f68d6881370b44170860f0cf61a7c0108577013608ac2189391129627e413b422b91922782109c1990ab61a740e9869f042608242dd82d109da47e2109c11303320ccc2ad869d03a6266400982d10b6e185c92282f483331ebc4cc82090c1e044c2ad867b0d3a025c424924103a604940108bf712c6066458f82130dc214ac30b87ed1de20ab4194823284272c5c29185011871066690294cf036a07742918b328227084c0cc81130f5e183c72a842718d202cc092419986aa1c1c3618199024a0eec57542138eda19ec34e8cbd1b82094452f8abf042635e40924097849e074c353822d04561a0c34f824d100a266404b424d849e089c0e986a701a609346e0876d045608b4341867d1b62094631686c50cf63bc468c82dd1651093e11581d30d4e1a04530424d8456074c35386810d0609346d084d11ac9093611681d30d4e290c0e986a701a6089c316869f0d5e133a116c22d04561a0c0e986a701a6089c48e94ed0df60d3c04a8505156d08b60e986a704561a0c328864f045a510415c422d8f52206c2b884991709089e0e9885d103208aa10ecd7f1935067e1ae871e820b4aec065850118cd018e12181dd0a02538a02cc1e1043a1e54031819f00b1018e0e981e1043a1e5441a80d703c21824362867b043a218c40781051e8a185c24589eb16c6018c44d82ad06524b72082c24303c2203c30486c50cf608743ca821f2822504c1268061091627ac0ee85010a061154674406383a62d8ca0b8b3c80b3074c0f0821d106a3d1430b918f0c96157430486c50cf6090c34d8c732a4201642c38cf715bd01662ae8609197a4bcc8e2869f0b1617841ec92d718e61b74132806308aa141402c89911b8626940828a90833f0784121821f2822504c0e88061033e001411c421da562213411682b6833f48c45098cf28333074c34d880f0e0e2934353870d184a058e2808c26813719ec68a406981361b7a021c04300d10546021821c826f010ca454121808640aa06dc043033103260218f888137010c38b406b80861f9a012c04327b9004e2ea869d033e004c0e9825880271abc2ad80990baa341c8f280130b1e175421890050b1247cc01291ed08de0d1a012c0f108b6175403583d90b2a47ac3ef9375250603241568c1518f20b7404d919f239e00948a540c98baa3c9c2ad867b0d3a3d6456f8f27057e040408d811f147244648a590cb034a058c0a840138baa156c6838431200a078c793899907b219ec34e8609238a29549df80db02ee004c4b4811b023e28e421682652232452c8658a0b2826058c1218d0d211102e634e855b055a1b1c33d93aa803323cc11385e30b5a006434e81190172008c24540b98bc604dc64d8121077a16a451e86c7055a1a74a1986770b5a23cc10985c1006e047c4f38a39298a0ccc64d83bd0c1e006434e81190536084c156824f0e86034c0d4943f0d4e212c42492f5248223ac2288ab50192106405c8aad296a2aba127c60f0d8e3d1418886db141e164a113d4330d3a0ab43638c73267a10c40a584f680331b1c1568f5906ae006209bc8f30d3a04646c6829b160a089c19991ab0d3a04642e0813707ce0f6c7f594c52351089e2f18ef5055a1a74779855b13ce089c156874306dd089e77a869d1de6156c15689e7238a093c56f808880331c0c17180190e86089c778424f9dea31cc218814b0ee5086614c8cc683db14c44b341858d6e13da08ed53316f60902068c11d174208845d4821901a227b45d181ed004e2ea411082190b922d5c5ca84cb079a061414d81dd0189061658b87050d860eec0c28a99168a04a4496926306661e8c7cb87670a2a1bc2062c0c5237d07b65d4822104320924199835713da2c5c5d48b57170e2d141538da503da1f1c0ee836484332ea434994d5144a174c4f68b95004e12e458b8b31054a1a440a78b870902369440084b7079a2e8a08ec11d170d07b674289d3091504760c1811d049e2ea208ec0271752173408e836303ba009c1d485cd17522d641fd8578823b30ec08e8bec830708845ab417389ae0d8208ec2910ae622843e38e1c820f0884a6a406f827e00ba013cba9053a0aac013806f101d032e95d834080df2c5c361870700de23cc1dd809304d207841a780ca81f31a8c42592cb27ae3322065c1eb0d46212c96593d71592144466140938e0e19ec36180790132326c33986650abe24e4a84841280df1c1c3088d08804f2ea410c829d0556))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc5528dc104060ccc0bd40b3800a082c2e586a3016e212a054cbeb187212d46b140558cf618241454005801e001438383570dfa185c04b88510e52074c110864b015201540ee40a9819a122c0028329012e074c3838221001e1b0c9c6870d16a633cc2808ee30209001606580b3019a025c42592cb03a6088436e812724c60a9c0b18005004e30245f684d5092e3f9c0098c06800b08840e9809701960334059812702c60a9c2808bf5015200145f940a9812e212c97a81d3015213d49b341638e0e003c386881516a5049e383800f09261c345a98501197102ce065848b0d3e326c8e286fb016611f45e184ec82172574237839108a1041604b81d3044238bc68040cd812e074c3838221001e033428080f99b9e309a066c00f040e2d4a065c221050502de3d78ac30ae6049a053c00f16a61c345f6407b89da2752007c00f0f5e003c053807b0d26041203dc00f014e1a6c03d820b0a02314203dc67d0d261a64110880f0e0e029c05b800f0d86303c03d83bb024901ee0b181e10a02314c0be8bc8801f02dc053880f0e0e1a6c34c86930cfa199432d800f1936297c066807b0f8603e406581e1181d032e08585c71732032c6ab410b8d42212c065d2cb0a02032a07cc19908f501ee007822100f619f40c487c9107e21640a4407b901e033405b8c9b2696003c05387070d3219f433286c30776042403d810b03c2140407c40cd9936003c34d820b1b62003c34d8c9b0416105c00780a7097e196c34d880f016e326c33e8707041606b4a3a88550f9a21243d6884b0f6a17948da80cd036e1f0c6e381cd91e220ac1408db4836f029c0078c9b0d36082c69a41ad8442140468040e39586143428081e917d1003e3498d4d001e02dc40786651112038c0ccc3b713c631bc50940e3901e003c05b86930e0e1a6c34c86650cb6294c07193ad0c12303c08982fd0052097a007c1b70d261a645de819911e6003c92a80a709da06b20ccc0a70dba06620dbc693173506661ec8198835b12f4a8140b78d36052c05b41998a02009a0a5c221002d02de34980a7016e04162808c56816f1a4c053869b016e140465240b78d26029c05b85011b3502de3498699177a02dc15286930d322ef460d80a70cfa1b7428080271b8a17241e68556814f1a4c5c880a7193502e6351884b10a21e4c96587290209029e05c8221101e066434d8b53002e1c1c34c867d0cca196c0c286a3109621443c992cb0e5206b43e180a7020b052c9eb810482db1a8c42487ad10964b2c0b68bc7090a2f5445988f11b6a012414041ad8332088433e86650d32061405c8b530d4621543e68859107d052e06b8bc68173203c0cc87070d361a64349867d0d86090c1dd81ad0442005c2f2814b0ede01ec17c800103c202e4351884b25963acc444826904b617848cf842325762c4a05cc01700f63a0c2e380b8835b203c361870703320eec349840683331a4c5c88199144e1a6c110867d036e1a944258199002e203c38386990cb6122c0d6825311e6173c0e685730f5d07364e88bf2836f1a6c1108017101e1c1c32d81b70916094c0d6848511e60bac10441ad8332203c383869b0442005c245865b04a619f436e83d9035a009c351884b2596140c3d794d906e906de0cc8ac2835b1a6434980ae83331a6c1058b8a830b17042e385d11c2a34720a5c6650cd2367437a8d90823f06142ce4119836e11441828f088217170470a884281ab1bfc23886fc819b04d47e140c9a1aa3e8c1ff90da81732cdc5ae8b4903c24aec96587c71229026e19d8a3480c717647f4404ba53215542f540198c3e1b742e18553057e089c02590e302724df451d88511842207c39493b71f1a14fc22d80f30191004e64d869d00c6001412180130d8e19ec2ad82ad0cee00641ab82e3017228f435884910476047c04d86d32965006634e806300261b1c33d855b055a19dc0668a3d00320ab4248811f25220ca424540198ab603340098005048628f40318bf700321a74363867b055a19dc248811f01aa0b44766848a81ab018c00282430d3a1ac4363867b0ab60ab433b8013019a28f4248811b0476074c9ec8c910666185c9228bfc819b018c00282430359026e34e835728fd001604d80cd00262fdc34e8063000a1a7c1808018819b026c20140b9a5ae31cc0ff929c80331a7c00c80b8800b001408c409b8d3a156c03183210cf60ab419386110136074c0668c9b0042203c3a481cd1d2a035419981990215035619083270d8e0ab433b8233279a373406a811f2826052c22941cd80420ab419080cd0d8e19ec33b81d3039a047c9e7833302163a540ccc6e5248a148c0cc850f1531066630d8d72819b1b1c33d8aa7019a0424594409b80261372031c01309ba066434e809710aa1f340e98c3d101e06d404d806310b22d5a031c80f10aa1f34280806316a64fe44eb8bfc8137066464d802100aa066464d80210136025c4258c3d25964f5c0f0880f036a0a6c153926310aa1f344248fbb0426087433f87230456125c5ee422ba7f22ccc2408af6843b326c0cc80210136025c42592cb187a4f5c0f0880f036a0a6c7dd821c8427066440781b51936183c04d8097187a066401088492482074c10e821317bd087664d81990042203c7288c0c8427121c6918b0283ff156c33d86c50701066604d819916862a5428280971096) (ReplayFast.packedGroup 6 0x1cbc398931d26561dd49e38f0f1cee0a945c88efb1f0e056c389869109020e54980406d8cf20104026859501aa19ec36b86d500da01fc7048ded0c8e509c70987850bc6015ca0f83d904ee020670091eb02b6381203fc04d0cf20104036859501aa19ec36b86d5288601fc76986471db2178c02b83d904ee3b2c727872f263a05d40ad8ecf27ea3b2203fc04d0cf201b401f85950cf6509c995872f1e2e2384063406d8b2a01046f48e9b00fe3aba02bc04d0b2a19ec33c85e307b2015c2e0804101aa01b46f98ea11d7e510c1068e4f253e1a14397887b26564f1a036c5c10b2a19140368de91d3601fe69d8eaa80db03cc33d8679253e001405f92450dc209f422e81af01b637b401f813680af010406a8e091da63c0c7579443045e509a026c04101aa19ec33c85dd2536384c7858f631db2510c13d86451eea03341ec804d1a6e3d6c02b8eb500da393c15f873715b61e841b182950486032a02bc67b03f2504c1218e3d14f6500c626404d8cf219ec94d85dd1ec6035478586451eea510c36b86cf0daa3bbc02681c900ae078403f8bbd176e3a1c40e87ab01020afc65f803d03960802040c679164203547858adb06c64f5c31a407f8cf219ec2ee929b1dde013400286370bca20f4211937d273e032202bc04d01aa3c2c33d86d70cf21b5475a826f03e24a7c036802b057e001a020c0d50cf61b5c33c86d5040601042ee929b26323c2c7b1804d00ae3ad4137929f16022bfc322823680af035433d86d70daa073c076404d8cf6090c0fc80d51e163ad41228eee8083015c03f80a100fe031c020805701020132063c67b0cf20f642f18a06810319e433d802b03f2165404086170b5a3d8c7a780c71d6a116c0028d43007e02fc21b8f8706f232ea040c8f30cf219ec015836303f2165432f865b0b6a101404086451d6e3db401f929f01a63d4425f8f8681a7378458940819ece3d24757827f007e3c5c3978737263a1e848f580811eaa4fd471b404d8cf219ec02081f900ae01fc2ca80d30b5a178c02683d901ca3d22069ca0719a9013602685950cf6197c32d86790b6a178c1ec86451ea203e47a1404180ae01fc02080a19c2638242d686451c2d010602b807f00823d247a785ad0c8a3d42020c05700fe165406a86d70daa01042d68f63140e23cc20880ef04ee3ad49fa803f1e2e02847ad404180ae165433d865f0cb619e42da85e307b2034c07280f11e86010407cc15b283e1ce478b40f18c8a015a072c0d5288619e47b38f3f04fe054478d82fd05a20b5c79881ab1cf5034e06a86d70daa03bc13b93f501a63abc7aa803f16e23c5a069c6451d6e3d7401f8f1701433a8c0ba405781aa01fc6f98f0b1df63c0c0508e2901a63a8406a8df3007e3c0c77d83e711e603c42ca8057080a3be473e815a80af03547818df31df60f9c479840f1e0e4fd477f839300ad028606a8f0b1e06034c1f388f30cf61b5c33c86d5014209dc0158d4308aa101408c880e81a7035433d867901de08fc10281f91df200e47148243044501fe06a807f1be63c0c1ff88f30b821054072867905fa0c0427581d3036a034a072c0d51de601fe2e0859500fe191c7a483ed11e6104407280ef80c208fa072c0d5288619ec36b86790daa3abc01f8e811eaa4fd471b8277049636b494f407f8c8e382202bc03f07b2165406a80570e5e4c7499583d301de11a475f85ad1e19015e1ec80d500fa01fc072816900ae3922077c1c52781039606a80ef01d238a2026c0e51bfa01346f440d39722143c06940ed94ce07e2075c5e31ec50396020803f1d51035624593eb0cf20dfc0da89e52809034e33c8aa0818f19ec33c80c6819b281c47940cb8cf219ec0fc82fd1d4a4a7c06080ad000e2e2c2738b1a819319ec58d40c38d260d5c076824901863332012d2fb004901c63618071038102e63638186816f0a4469040b38c3e2282057c14f17a6290461840a98c360256413886325ca18aa049c32f09bd0206075824b0529015652e8e8d0191003e35b94a2800b203c002848b0e0e0cbc44080810126034c0e980550442003c04a80d5066614049c78b52812b0014245832f11022572040c48b000a0204383814b04a608845f386c307761a7c17f82c881031c1c0a5825304422f9c36183bb0d3e0bfc04093ad01ca39ba02ac1eb0dba009c02a848b000a0f643618707077602bc0548094815f088434f810c81530cbc4c483bf14b2029e05e8cf0812b122c002832f1102025463483d90d86122c383800507761a7c2ed84ed07e9024e04a86fa80ab1b7401383d904421b0c2458707000a0eec34f814b17ce094c2ed8abc800b122c110800f000a024c1a780a90d46212c96580af014e02cc02a80b7180a4aec10580e2816f08841a786a30e0e12d43868d0081671c1c07c40a78442024c054834f0d461c1c05340af8e0e31d43868bce80ab1b7401384d502960154110834f0d46212c96582890ada21543e688490f5a1ed42f28339026a02bc5eb81cd17bd02be383870d16ad02a636e85d1004d024e05780050296088405985010152157404985c10b8e2b2c0c28526812715b4002822116a6052c2f28707001e1a8c05c870d03c22f34049816c8167001434186850a023212057c0050296122c02a8501015300140a587070442003c5a980a90d0602cc6458bf1187e0a44244869f0b82)) (q (ReplayFast.packedGroup 6 0xea426a869f04160efc04ac2ff11b5020e002822111e613840418c5d044223cc2708083183e088447984e1010630ac47984e11f79020e0028095010602bc6458fbd16a5020e04188551452026c51f40af800a020c42592cb224e105a04ac005195a2a1c2738d8481073bac50240818a02009a031c6970d75009e1108b57004e2c5a027c5c911e5009e013880f0e1602bc02780b31e6a23cc03180950ba605fc04040638166294c057804f0106018c19d80cb11f2449a065c0271ade0a445d8817f1ae502ce057804f0106018c0598d7102e2321a059c0af009e02cc59840818106020469e40b394a604c43d38062815f020c121806314a60d8c013856d03d2203c05980cb026205cc15e88f30f52139440d8985015e1a5c7f481f903ba0a6c2e0915f09325182065c08300c635c430f81de8167009c04181e914a63cd44798173170d02be2b6808300c610d40598ca0812b013c64f4083901e2bec04180af11e600e404a804f004e1c2c245825300c6122c5d284570b9a186c04f905d16f102be0138083012a13945068f3509160cbc03180af06660cdc0cb8b44815f009c79a80631a362e8a04ac095004e139403180270e16153c28a8df91661025601c80270e16122c03186dd06c6025405788df03ca05841ad8f8b0e9902be01c8095004e1c2c245825311e6018c057833b1902195c65140af91e6018c0578c81194632542e684770d121682057c06314a6034405780ca81a3357c2868d50812b00e4013870b0916094c0318a531b7a327c0578d94810700e403186dd06c6009c245856d009e203c38580950776008430882551db6020a04aca530ada013c0318bcf17da04c43d34081804e122c1ba860f298e31ac41b8ca10b9231b2031c0811751013e0318afb0916013c01080d4809f203c0318c05009e2b0c245832f004e1c2c26f807f19ad018e40780270e16122c0408ba91742018c2e085d317461a1c30f8acd016e20cc4188b4525ea490419482ad0172531c97186090195018e013870b0d2e018c121848b172a2e1c3448e85298e2fdc5a28ba30c3e02da040c80f0dba013e068802680970ccc4c1402781ae03945d08ba7004e2ea433f8221009e020400b809710a21ca442592f503d60254069804b1869034e0278081163d02565d38027175219fc110804f01ae020400b809710964bd440b81eb091605ac58f4027809e035c5d382210102005c04b884b25ea205c0f5848b0dba009c58f80d318a207842aa93710ebe0e8430e8c34809f2e9c0028081174a08840408ba7002e025c426848b01ae0cbc5d4867f009e02540f5920505262e8406b848b174e02040f58ba9240a0a3433f8221002e025c42492411e520ccc4288729250e533c1d681af08ba090c42592f508d6079c025862b12ee11ca04acd011a0632e430d82ad0129013e5d38ba90cfe088424580d70102005c04b88510e52212c97a87b5259607ac9eb926319b607840918d011a06013c0258cea81af020411081dd174e00145d48c991749034e12e8c5080af12c46f8805680930cdc02490fc810308845d380d316622d5c342818f10c602040d3910b0136190c74f40d381a62e8406b80e58916036e0108c9a81af2bec64d8ba70442060c03ec02b012e2144394884b0f26074c06b81e100f9034e110856d0056034c0f08221091602ac06acb790a1a2e1a069cb17199e2e9a066c00703a6027c6a140cb98fa35ca064c28d06660eb2063c47711e502fe1d488f28143176434b8fe8811b12c40c884a8810300145d4407f807221d203ec013181d01b630d88931026025202ec5690062007c45285850661015e00b82350c1a0c9c18f8e4b09520234759404d8f464b2c92087c7112a1b8a024c67f248a4fc4a0b87270c460124122894e8083171c020883d12c20b143d88643259101066f792c10f76190c433889a8073010401c80fb0cf21b542a08211060211546a140419e360104479804d07ca3c52026c0410cf619e46d740419e3600e40208f250816102478a8f1f1e26294c1e185411c59010606a8ef30c8e3c6a01fc3ef11e500e602080d50cf619e40268595007e015c6f98edd1d7e510c9c0932b0e5e00e41ec88e10bc63c2a01cc0d50cf6393c03e8ea1007200f46f381411c91015e33c803f009a165402080d50cf61b5c36a806d03f2379c1218a67003e070c02b944300fe3b4c13d941b276e4cac3cf872f052a0d8c02e83d911c203aa03fc0d528861b5436b867b03f2299c0e1801f0486379c2ca807f01020d8c050807d007a05047218d3b1ca50286397873726561e84a0d829504f23aea040c07f0cf21b5406a86d70cf607e453381c3003e379c2ca805d0e5e4caca0d8301000101fe33d867907b2178c5d6405d80fa00f40a08e4c80af00fc36a80d50dae19ec03681f914ce070c1398679009a16540208e091bda191ca0d8e130f0a178ca0f83d9010100fe01f941303a239e4030805d007219ec0fc8243009a010433c805700fe38246ee8dfd0c8e396c2228e131156380203fc6d508aa19ec03f8e371e7e39641d283d90326045a03fc59500fe3b2469d8f3a80ff16540ab872f0e624c749c9815b1cb638c202bc0d51e0637cc7148ef901ce055a01fc04d0082197c32d85bb01aa01b475080411d7e37cc01f94431e0619e402685950cf617042f1805707b2090c727820d03e2) (q (ReplayFast.packedGroup 6 0x25c42592f5102e4dc41d085550c3a122a012c0450416025c42581d30ada00940f085750742379c04680390a6e03d4a338c5a811b15b401c8045004a082c04b884b03c2379c2de8123013a0cbc0534025804a00e40558039004a023404ec025000a082c0e9809d0a1e2a8c5488cdb151d02765a98b43000a082c0e98cdb1725020e309845119f61132038d263151d0156040828d01ae0da45a940518416025c425803900a201143da92cb012230f2028c0610416025c42592cb008a498c01c8613101e020ca2b805102320522028c0390c26082c04b884b2596011415c81d3054616f40f0926310aa1f34a2b8dfb004e141428083a315b9011609280450416025c425881703a600e405581e10af20e84a334045808a009636280250071011610581d3012e212c40b8b1f26e20e8412e81e125ea00e42aa861d0c2600141d1848e8073088414240338a022e42017c327041d0096407861301cd003e2d485af01a1000e0178549005e000c9d6869319c2139447980450e1600943e0803310da1d041df8e350072289417b85fb001e0604056825704e205044fe4039804a00bc2728033077e37943498ce1013a0dc4472403384421c2c01786930006009427287c111e61b0c51282f70b0615ec01994a300c202e42fd4025805e139447980250d6e3e2c27b402580061a4c670880906e22892001c02f09ca23cc0018f8b023d000e3498051005e1adc012867309ca4b64385921d11e61b0c3e080030e820efc4c480f100aa4ae402d82e708a21b640d18060800700bc02887c10d2633841aa86b7008a00940ea821905a64b6440684e50d861c2c2bf829b000604fc01c8d5a8007294c479805500c228cc001806f95d604c457b4051804a4b6434986c3101201c4028857b00dd01460128673005e1394427898900dd009601784e50d26338496c870b243a0d5402286c3016200cc02880c310120afc47987c1038e0a6c7db84d9030201c417780011ed6294c05d82d904e21174079827b004a3082061c6b7059603440a781d72546211c4c440518d861a4c01784e519c223cc08f805100de0b2c0688085003a1242037c02f09ca23cc08f872d1011014601784e511e6066c08f403391e603bc52c8051023d00be083899b1ef6058434986c301961d9c03794232842052c070801d006615ec2d380f1005e0f1a038c5ad02ad01be4cd8a53044201140658f970ece3dec0b094c500e2009c361870b24ba01bc04380c30b06034c4758331036632ac0f6842701ba0392037c99b01961d9c7bd925d044201140b094c500e2009c03788f310a604340d985050a59043630b85c102d631a42ef406f93363dec92e861700e21704110816b021a11f4037410d88fa3aca065c99b1ef60584a6280710442011434982d306ae05c496c853102e6176414d8a5312be032c06e823916f60432065c8c315fe11f40658eb282e705c496c899b05a23dec0b0833300e2088402288f3298a0afc2e0829b14a605cc2658b5516662be44d983fd2a1d05cea6288f310a6085429889471842257c42f8b6e82e31be4161416182c204720b6d2b5164e2d6c5868f8f16b905ae7dd88c711aa22844744161844203eca3b847d037103962818af480e33dec02281f90b0e10c408e406184524d6a022c04501ca04740388061008a3dec2c381fd0d261b0c0b0411d83de103c47940e5886201c2022c07109ca12b403886c30d26058427288f3004e1c2c072811d065e04fc08f810b0b0e01542808044823b1b0c038870b01ca1a4c0b084e511e6426408f810b877e01844c4861313b102c634986c3029501c603880ff00e2088415040718d261b0c058826d021607b41438d8719c24b64479816b11ae047421294d3064e0c5c688807103460efc6ac811e82d702c413689670217042c214847d1d6604bc245410b8162042c0b584e511e602c413680270d2615240d98ce125b220e40b6817109b22b9427d91e91ffa0f9c8ee4171827e23cc35b8a53045201520b6c5fd29e505ae2728f8a821710941ce40b18852042c058822119c502c627293910d861c2c1dd80b113a60efc2728c6911e6177c2ce410b9b0e14c44af4091a7ae498c0f08090807300e4085411d80720472014c0390051058e01c825282c300e45a0415b80724a520abc0390955054601c8398829f00e456f414b80721baa0a0c03903c904de01c82de826b00e43e14127807222d208cc0390c7d045e01c8748821b00e451841058072237a07cc039072103c601c8df481df00e451c40ed807228b2075c0391db5039e01c857681cb00e413540d7807238fa06ac0390735034e01c86da81a300e433b40cb8ada01bc01380050a02101a037cf3500dd02ce1668d40815f4f6c120409597f62e2a02bc14b004e1404596809500ae009c280848b101e19fc0f583c916a60cec699409580ae07ac0138501012a21543e68c9b091600840028bf9101e0f245c44095800a21746db86a28107001474a4057810623cc110869f04160efc02b84d50752025202bc8f30106173c065885d1092490442587b5102e19fc1058221000a02bc00b80d10166305c4988c7f0c1a4b6c23581b103c2015c63340d191e6020c2e780cb143202ba065c0830416001447985cf10de1a9c425942f259614346418a57224e30da059c005182e324c4d68bcc815f23cc041822116a6) (ReplayFast.packedGroup 6 0x24ac91a40778efa058c03b8c8e80d7001401585c300d501de30d877d013e036c63f40759f161e5a039c22105ed01ae79a8c8c80d3048c54a406784422d52032c2211619018e002870b15c100c60188a52807b112c07c403b94b200f43a040319e3a019c7ff803100760b6406680c914b21d04051803d800a1ab42bd80ee8077019c7ff942328424eb4862811b02d247bc00286971e3a0ac4068803100ce13a44c680c90af62622018c005044201ac0338fff1d22508ca1090c502d247bc27281bd0ff246b48ef80050442019c7ff90c502d247bc272803d007600c414b806280630014080803100ce3ffc01d82bf00ca175c2ec811f042e379c1c5800122ca09ec0e2806880d700140338fff2226059c08191ee80cf00147c5806709ca0492033c221223d00ee039806700d600ec842406b844206f40ce81a1139e0b62033c075275a0b6201dc03b275a444a01dc221037a00ec0748073028e0b640ca914704421fe48d681a5037a06344ff806715fa2bcc1478291014a1cec0c5806b03b2146429991f080eb0884002812509ca000c5d7939d027e444c7ff818d00ee01d45fe8af30a92067408891f1210a451c110812927d646b2094c067051e0a44052873b03160f3c29281d8824b00148f78a0d024a43145d7911302ce4fcc7ff412582d205947ff815f2225048e407800500062e4c589822116a6048ca3c8a528247011c5964121800a088468880030a75011e589804714a63acc002822102522d4c40780030e162e2c5c9815d10f22bdc03f8b42808f001440780a1027e294c4078b85008e3acc110800502522d4c001870b02862e4c43c8b4300fe0a6c5ff90b521723e6c35b90b700fa42ea04dcd25217e431404d90c0823f001425c84051221011602290c082330014001880e822f3e7404790c0821303bc3f7405f80be376202ac05500ae406a02cc10900fa016404c900e8213042480b809b2041043690f8091204d029e053874a82130054047920e81c33e2c0bc40a3814603848f2410781de296207ad11b23fe12948fd40f3894e2e62073c50111510396004823d177d038603e91de8073186c01c40db8aaa036c324900b106610fc31d40db888610ea06bc6b70f36175c3c480970f2d028e051807b01323ffa051c0a32009034e0698ff9011e474a069c09b002a3fea054c0a9217d033e7d390e500f64352066d11323de059c9ce8ffe809301247e440cb80923fea064d1d71ffe02448ef40c385221f343cc8de32461001600280268177401c8ed809123cd02c62a9829e81533e7404890c0814f1e2404c879680273df403d80128147023c8f9409d87b211fa04dc3db11e502661f288f2812f0f8c479409187c223ca047c3e711e502361f588f280ef01dc479407d87fe23ca03dc3ed11e501e61fb88f280e30fa4479405987e223ca02bc3df11e501561fc88f280a3135c479404b87ba23ca024c3fd11e5011e26588f2808b0f34479400d8d86003201cc0b7066e19440994033a05e3d047944013802600cc834824520e900ce0aa88b880571734479402596aa2e7400cc33b165d005e20088f28027454c82d824722b500160028032801b037c363819e800b5484002400780e22a2a002c48b002e001c34f880f000a2c6c0df8b5b00562b0c197809710aa1f34424924110961ed49658007012202f43098b47022e2ee433f800d176a3ca40648c98801b1f4c96385ec800b203c0da80db1936005c34f860f000a00640118329055a004c4cc83b7127239c40128c73001a028a012c60f181e164406785610351003601382ad0d8e4b5c0eb81f7282215f4a68831b111e140400682d5026e49ec5c2868b071d004e00b80130d3e178400b81d309ba01ea00cc017012e21543e68b0b002e025c42592cb003200940f0805927ae2d2c59e8b4d18063262012c017012e006442a87cd004a21645b140258c1e005c04b884903a61a7c33f8025167a4fc45a984971b7215440098099113d009600b81d30d3e336c1488c9900fa2d2a00cc1d315e22c1c66d8aee802f088400c80450072006406d8017151a063c43180051546069c04d910b10aa023a00bc0390032005c0028dbf0bca001c0128b09008e2c940f58048808f001c2f288d902121f9201cc019007201165868b2716a6015c00b807903c2131c8da4039803200e45768291000a2cb459d8139166e015c4cc8474808302045894039800a2ff4012c18f0f924d8200cc017000e1a7c58d8bab166a00ac152800716b6122c34285e504860cbc0b187071772286419d804d00820adc5a381e1046a183410740078102308c00c8039163217940038005004a090c5a98c7f1a9e1a142e5885d0dd2187c42588490c2e35243da87ad12a609d466040198102001401280391846353c0228cc10032352c30d80471d6603345a940198032185c0254019984600940028d4f0032352401c80451982025c42587b527a2087c0288def186501466118025008a33040028d4f066e350c5a9404b8072308c0128045198200146a7896f012e212492088510e52074c1218047147651ac0fd90d904fa06bc0904045800a353c00c8d490cfe025c4268039064e0ab40548d4b0bda012c4a94025811a011410581d308d6078402886c7004a025c42a87cd0072184c02a8039025e2a7a017c80f023200ba046c0450416074c23581e10072)))) (q (q (ReplayFast.packedGroup 6 0x408e80e900b20152000c1190016203c0c585c1000205245298bfd002a00742ef817900120184096801902622e34092800d15ed006658e806515d6003630f887e8013002c407800102922ff400a801d02f2062c2ef8019001a00ec26d882f011218dc00480ba801b13cc0008149216a003402281a0803305e44078001029204f41dd813f003100560008a53029204f40c38015003e2e2c58d81310062038408293ee8063002c0c58001029213cc0ca8ef5216a4e7401d8feb235202448d5401f827a061c00a800b03161704000814901022c4c05180c716ea009405584f3033e2fec8ac401580d22b44000800b00c204fc0a4818b002a429c034813d0972120469c80bf0a1a143c2508a930a5a1ff403f87ab000d00760058139010a007c00e82172842310c02e82e880174eb40054025943e07e2005c00b101d005625682250151002e0058061001604fc00a80352179005600180010016005409f81490136006608b8030802b2774045833b0306035c0958124801700040a48f8b006200d40008a5302f20524001800b031e3fdc3fa807d002a473c01d91c8801700d400180230016136c89589a1003a0092005c0350002294c0018bfd0fea1524a16800b0032019a01ac00302c10096000814914b2034a006cb01052203e2005c523004d00060468001001600d4018807900964e44006880f09e600946578aed00c60322012c03100160094063804b101e05349c8803f298a00042798873033a46a2012c0310016012c4078001001a009401a80790182018c0ba400d81b24cf496b8c7300a6003401b4025a2ce025c8b1400b80f2000401a880f029a170407781f902da018c0608b2d16122bb459b8b3522ce126c0584001806a4eb40b38161101e00040b3808d0c6e002c09e80cd0cd236740b38a53031e285a000c0c500020234021805f1a5a009403d80c5011a017c00080430016059c29a8d2d064e05e409e80cd0cd237340ab8031018a000403c826316e600246d18db30626401a03dc0c5011a017c0c880ff00f5009603c8167001203d4012407b92ce3734334807a8017032c04680c502ce002c0c8817101fa05844b3854102be017c6e6866905660334067819901de362202fc00102ce063c021d10f1dca472c07991cc8017032c0b3805f0812203c00581550c264c7c226400b901e04f429e80cb00be00c420484310486059c2a08b7304da153c07d800b02c2010c0af80de808700c406580c5000201e41828d97088202743f88043067a0d1409740dfa39a472c83e91c90a3e443a065c08d0196203c09e814d019a177c33286110225032e0258030818b031401a914d0196037c09b818d019a081464440df806a086a065c1911571031601a821b026e033436886d305c9023609b807b805a033203cc16717f9017e0a6880e80bb0ab408d404b8096032c8f0404b812e023c80040358312203a016c13d101d005e00b802d02760244062402d809601e47f740179fda46dc04691b8801b03ec00b880f00be046406f80fb023a25ec31e8583005a351407b800d006a04f477181b308a20174a5b405f81f6068c08e400f859a003a02ac05f00aa043202fd013242a01ec9054029a256356c014805e820f1d042bd81068347040c4bd410f833602b48ae40d78442043a012c2210049001606b8004801b0884006400380060012050c0a1000905b6110816c80bb088402e40b98172001209dc13b000906861108b32818b0314002419f84422ffa0cec22104c1066e11089de833308845f0419784421c720cac22113f9064e82c8004816b088405a4191844252320c7c221167d06364e38004831726340024189941a00120c3ca03000906161108cfe815708840554183844213fa0c0c2211a2105fe70d8004825b04b4002417d84422894002417b844239020bac221256905ce1108a2082e30884857416ba2a200120b4ca810009059e4cd800482cb3fa400240238442008a0b0c22106bd057679a800482af4494002415594e600120a7c22127d5053636080048293139400241478d7200120a1c6b3000904f6385800482731a5c00241378d2a0012097c22118e104a61108b5a824b08845a9411f84422a4208dc22106b904461108b5e8207174c00241018bae001207cc22116b903be2ec800481d31adc00240cf8d7e0012066c6bd000903261108af0810f1ad40024071844201c40438ccb044242dca4687e280e304645fe828d000a0884020808700ae01c42eb85d901922d6c5d9861f21ce18dc2588b471226498a064c00500ae01c403a80870bae04f428680c909320532064c22116fe02ac65440878442001402b80710bae17642e0829b216e27f40fc90a9256a0a445808aeb2a2e51f40018a7313ea2ff2038c0050442015c018880f0e3a3fa202bc00500ae439409e90d5011a3e9ca62800521a6015c872813d0096435202bc5c121aa033c038805721c21f04869407584420014064880f006201a417b8b8b014201d414d8bff010e1adc8e18f8b1fe201ec8dd408784420014064880f171600c438e870b010e1ae42a78b8d0b8227d203ac0050e1601d41dd40c9800a203c020803100e61a5c052c0050e16028c2e08fe90055028e03480a3106615cc57b8163171e186c04f80db16e9028e11080690c9a4a1c5ff8163171d01de11080050e162d4c0358077179a) (q (ReplayFast.packedGroup 5 0xbe3be86c7027a01fc096816918fe322c647806b005b186c06d402982e6319c0ed9263043e1e8c96592410f8e1b8c7948fb50ab2185c6478c8d27a22f32011c11917f900763068235005d006e24b849503ea0ae200bc2bf003d004e09482a9168d00060a98000801f050c000400981d20002002c001000a00240808f8b020603a41df811c800b00240808f8b000a000400480e9001e203c0a181210a9d00460918aaa801f007c00080090202040c0088989028604140e38f8b01d204dc08380132842003a009c4f3033602b4087804902fd0046000800901d204047c5811c800b0014000400b80160322004c009101d002e5fe8a5300462baa004c001026e05947c5817d0016005c04380b30012029c07883bf003600dc0d98013003a00040058087002e04dc0b28f8b001200dc009817d03c608ec0008137001605947c58017010e002401b801309e600a4053817d0166056c01680f100b600440378a52806f000409b81650016021c7c580090052005c053817d0166056c01680f100b60efc06a81e30032272403f8083015e053c136402d80e200b404c807d1f4500b67d6808f21b5007631781351495004e4bd83bf020a02f408581588023004c0084017901e0004245855b0016021c09b817d02ca06cc7c58017005a007419482b51a0d00760008087026e059401684b9008204dc0b280030ab62ff400e803581020492016c0a70775007652984f300460a443bf8a53004613cc0a581090039008e57781bb15ed007642c82910f9205143b2801d02622e3c01c8b42803b015c03e816e802f47143178192801704dc005400f803a003c00c883e801f003c000802d002e040c00e81f909e6050c08c81390cea008c53582f30cce00f40008329026a0ad2011c0010ce2005c0a1811902720b4401b8023024e153c2df895c801f000401680350286007400b810303f213cc08c8139001e03b401d8a6b05e60ab401ec17b0472037201dc00101da07e42798139059603442b180370476050406e8afe806f046408d402d800200d40a1801d002e040400480f7007a0f2a00bc0010202040c1df801d09e6170400b819d0a1a067a00ec0010202050c081802d006a0464082807f023629ac0348bfd002a0cdc00e8a8e806b1e6c3d98768806304645c9402d877e002200fc0730001007628780468033000409f819700e6018400c8a53101e01a42878a8b003a05940ae80a10b822a740588a9a803b000412184f3052201a42878051217203a485d804f003a2a742ad8eb328c6183c9f483bd0f0205aa00ec0510486143c54d8a8b0a5a02fc24181148033049400ac50f023d002e01681468013) (ReplayFast.packedGroup 4 0xe407800317fa000400785c10032010400f8c3d064e01fc0a88011101e000c5fe850d171600b45c7401196562df45c08b77055a004200fc80f00062ff401380e70a02140c092809316e90066407800317fa000400781030c22006407580690a1e2a2c08f8a8f153a181430f8cf48033000408180ef001e058c096863701ca1efc2568eb88003000452940118d1201b2000c00102320104098801f027200644078165004600440cf802b027a2bdc01294c7185100960928b43146e0a9c0998e6903e62e3a011c001008204c4614801f0272203c0b28001008204c40348021004a02aa00cc001008204c4018401180322722000c041006a0204011800100222bdc5a18a110ab100464078017004600a409c8165005e18443098010805f00044078017004600a409c8165023201a45c28b43030a3e2c197868924c6055c026874a8003203c00b8023005204e4000802f017201a2017c13d00fe0594308801196ea2e2c06380a480030ab409c8165033e00ac00880b906521824000833306ca1f1c3e292cb25ea490415c86550ca200cc5c7401180320042015c19f17162fec01580b480530464642877d0d1200a405c802f179a00dc64786090c16322c63f806b00ee110ca444037805e1df405c813d0bca00dc30785b2806f1df464581410c29))) (q (ReplayFast.packedGroup 3 0x4645fe80090a1e2a740c0861f0c7a43aa008c0070002001600285de800f04645fe8001001e170408080ef000e039400880130032006c00b8111013e005200dc6870a1e2eec04f8a9c803304645fe8069013e2e3a00bc001001e040408c80e500fe04645fe800303c202ac154817680272ecc343807f002500462e0808116ea2e2c06d8b8e800f001c000800f02c63aca003c00303c2007400080ef020204645fe85c1015601a403080110a1e2a7454780070d0e154c15387a300361c8a008c12910f22d1a001c017023202045fe8003000217040928069165a067c57b8b131cd22d0c19482ad018620ec56680051719) (q (ReplayFast.packedGroup 2 0x2d0a001c001000604640038009000a2ff400785c1020203bc00681e917f6002c28781410a5900360ba8aff001a2eca004c0070006000400480ef012a038c0014009800e020400085c1024a067c5ba80c70fd1001e08c8bfd000e00240408b75018e01d2004ca53000e0044010806900a204fc03080010206) (ReplayFast.packedGroup 1 0x410002003c08c8bfd000e00240018103010204940348af7171a531c343861f016e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36939 : (runProg 6 (evenMask 217) (s36939,get4 s36939 0) p36939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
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
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h64 h76 h79 h80 h84 h87 h90 h99 h104 h106 h107 h109 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s36939 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R Z6844 u28 28),(R u1 Z3 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4777 u76 76),(R Z7768 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨Z1838,(R Z5284 u107 107),Z1838,Z1838⟩,⟨Z2766,(R Z6002 u99 99),Z2766,Z2766⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z3988 u76 76) u90 90),(R (R Z6994 u28 28) u99 99),(R Z166 u20 20)⟩,⟨(R u7 Z1141 7),(R Z4888 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),(R Z5456 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),Z6232,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,(R Z4215 u106 106),Z7225,Z387⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5068 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5626 u109 109),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3261,Z6512,Z3261,Z3261⟩⟩,⟨⟨Z625,Z4551,(R (R Z7592 u28 28) u104 104),Z625⟩,⟨Z1650,(R (R Z5144 u20 20) u84 84),Z1650,Z1650⟩,⟨Z2596,(R Z5774 u106 106),Z2596,Z2596⟩,⟨Z3503,Z6719,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3789,(R Z6867 u99 99),(R u65 Z23 65)⟩,⟨Z1027,(R (R Z4803 u76 76) u106 106),(R Z7828 u99 99),Z1027⟩,⟨Z1894,(R (R Z5330 u90 90) u106 106),Z1894,Z1894⟩,⟨(R u56 Z2832 56),Z6040,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z247,(R Z4046 u76 76),(R Z7058 u28 28),Z247⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z4919 u20 20) u84 84),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R Z2160 u58 58),(R Z5483 u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6358,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z436,(R Z4291 u90 90),(R Z7267 u104 104),Z436⟩,⟨Z1498,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1498,Z1498⟩,⟨Z2412,(R Z5670 u106 106),Z2412,Z2412⟩,⟨Z3326,(R Z6558 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z692 80),(R Z4618 u107 107),Z7663,(R u80 Z692 80)⟩,⟨Z1712,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1712,Z1712⟩,⟨Z2633,(R Z5797 u107 107),Z2633,Z2633⟩,⟨Z3550,Z6740,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,Z6893,(R u1 Z39 1)⟩,⟨(R Z1075 u87 87),(R Z4836 u76 76),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1931,(R (R Z5377 u90 90) u106 106),Z1931,Z1931⟩,⟨(R u56 Z2884 56),Z6104,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z295,(R (R Z4122 u20 20) u84 84),(R (R Z7130 u28 28) u99 99),Z295⟩,⟨Z1355,(R Z4951 u90 90),Z1355,Z1355⟩,⟨Z2246,(R Z5532 u106 106),Z2246,Z2246⟩,⟨Z3123,Z6408,Z3123,Z3123⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4383 u106 106),(R Z7338 u104 104),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1566,(R (R Z5104 u20 20) u84 84),Z1566,Z1566⟩,⟨(R u46 Z2456 46),Z5704,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3376,Z6616,Z3376,Z3376⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),Z4691,(R Z7723 u104 104),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨(R Z1760 u106 106),(R (R Z5188 u20 20) u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2666,(R Z5828 u109 109),Z2666,Z2666⟩,⟨Z3611,(R Z6769 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R Z6961 u28 28),(R u65 Z71 65)⟩,⟨Z1110,(R (R Z4863 u76 76) u106 106),Z1110,Z1110⟩,⟨(R u7 Z1990 7),(R Z5413 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z6164,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7163 u104 104),(R u71 Z326 71)⟩,⟨Z1384,(R Z5020 u106 106),Z1384,Z1384⟩,⟨Z2262,Z5580,Z2262,Z2262⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6456 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4486,Z7520,(R (R Z545 u79 79) u107 107)⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R Z5125 u20 20) u84 84),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u121 Z2542 121),(R (R Z5754 u106 106) u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3428,(R Z6680 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z864,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R (R Z7750 u28 28) u99 99),Z864⟩,⟨Z1822,(R Z5248 u106 106),Z1822,Z1822⟩,⟨(R (R Z2717 u84 84) u120 120),Z5958,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3649,(R Z6819 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R Z6849 u99 99),(R u1 Z7 1)⟩,⟨(R Z938 u20 20),(R (R Z4785 u76 76) u90 90),Z7796,(R Z938 u20 20)⟩,⟨Z1860,(R Z5288 u109 109),Z1860,Z1860⟩,⟨(R u126 Z2803 126),(R Z6010 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4002 u76 76),(R Z6999 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R (R Z4904 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2099 57),(R Z5466 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3030 57),Z6252,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4251,(R Z7241 u99 99),(R u1 Z398 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5073 u20 20) u84 84) u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5637,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨(R u126 Z3294 126),Z6524,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4560 u106 106) u109 109),(R Z7596 u28 28),(R Z650 u109 109)⟩,⟨Z1659,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1659,Z1659⟩,⟨Z2605,(R Z5781 u106 106),Z2605,Z2605⟩,⟨Z3519,Z6723,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,(R Z6877 u104 104),(R u65 Z27 65)⟩,⟨Z1044,(R Z4807 u76 76),(R Z7844 u104 104),Z1044⟩,⟨Z1900,(R Z5345 u90 90),Z1900,Z1900⟩,⟨Z2842,Z6058,Z2842,Z2842⟩⟩,⟨⟨Z270,(R Z4060 u90 90),(R Z7090 u104 104),Z270⟩,⟨(R u57 Z1245 57),Z4926,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2200,Z5493,Z2200,Z2200⟩,⟨Z3103,Z6370,Z3103,Z3103⟩⟩,⟨⟨Z452,Z4315,(R Z7275 u99 99),Z452⟩,⟨(R u126 Z1536 126),(R (R Z5090 u20 20) u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2423,(R Z5676 u107 107),Z2423,Z2423⟩,⟨Z3335,(R Z6568 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z720 7),(R Z4627 u109 109),(R Z7689 u28 28),(R u7 Z720 7)⟩,⟨Z1726,(R (R (R Z5171 u20 20) u84 84) u109 109),Z1726,Z1726⟩,⟨Z2643,(R Z5805 u107 107),Z2643,Z2643⟩,⟨Z3568,Z6744,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,Z6897,(R u1 Z43 1)⟩,⟨Z1082,(R Z4842 u76 76),Z1082,Z1082⟩,⟨Z1957,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1957,Z1957⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6126,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4130 u20 20) u84 84),(R Z7134 u28 28),(R u7 Z304 7)⟩,⟨(R Z1365 u28 28),(R Z4971 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2250,(R (R Z5543 u106 106) u109 109),Z2250,Z2250⟩,⟨(R u126 Z3195 126),Z6418,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z496,Z4399,(R Z7359 u28 28),Z496⟩,⟨Z1575,(R (R Z5110 u20 20) u84 84),Z1575,Z1575⟩,⟨(R u80 Z2487 80),(R Z5712 u106 106),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3384,(R (R Z6634 u99 99) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z823 1),(R Z4734 u76 76),(R Z7733 u28 28),(R u1 Z823 1)⟩,⟨(R Z1764 u106 106),(R (R Z5200 u90 90) u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 Z2672 56),(R Z5837 u109 109),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3616,Z6795,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3895 u76 76),(R Z6975 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R (R (R Z4868 u76 76) u107 107) u109 109),Z1119,Z1119⟩,⟨(R u7 Z1996 7),(R Z5422 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6184,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4168 u20 20) u84 84),Z7168,(R u7 Z335 7)⟩,⟨Z1388,Z5047,Z1388,Z1388⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5598 u106 106),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3242,Z6472,Z3242,Z3242⟩⟩,⟨⟨Z561,Z4498,(R Z7529 u28 28),Z561⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5129 u20 20) u84 84) u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R (R Z5759 u106 106) u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3441,(R Z6688 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z882,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R (R Z7754 u28 28) u104 104),Z882⟩,⟨Z1826,(R Z5260 u109 109),Z1826,Z1826⟩,⟨Z2738,Z5974,Z2738,Z2738⟩,⟨Z3663,Z6827,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,Z6857,(R u1 Z15 1)⟩,⟨Z943,(R (R (R Z4791 u76 76) u90 90) u109 109),(R Z7808 u104 104),Z943⟩,⟨(R (R Z1867 u99 99) u104 104),Z5297,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u126 Z2816 126),Z6020,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4011 u76 76) u106 106),Z7026,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u56 Z1197 56),(R (R Z4908 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R Z5471 u106 106),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨(R u57 Z3034 57),(R Z6268 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4266 u90 90),(R (R Z7250 u28 28) u99 99),(R u65 Z418 65)⟩,⟨Z1475,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1475,Z1475⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5653 u106 106),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨(R Z3315 u120 120),(R Z6536 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4582 u106 106),(R Z7623 u104 104),(R u46 Z661 46)⟩,⟨(R u1 Z1669 1),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2611,(R Z5788 u106 106),Z2611,Z2611⟩,⟨Z3527,Z6727,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,Z6884,(R u65 Z31 65)⟩,⟨Z1054,(R (R Z4816 u76 76) u106 106),Z1054,Z1054⟩,⟨(R Z1921 u109 109),(R (R Z5355 u90 90) u109 109),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2865,(R Z6074 u99 99),Z2865,Z2865⟩⟩,⟨⟨Z287,(R Z4083 u106 106),Z7107,Z287⟩,⟨(R u121 Z1277 121),(R Z4937 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2208,Z5504,Z2208,Z2208⟩,⟨Z3114,(R Z6384 u104 104),Z3114,Z3114⟩⟩,⟨⟨Z456,(R Z4332 u106 106),(R Z7285 u104 104),Z456⟩,⟨(R Z1547 u90 90),(R (R (R Z5094 u20 20) u84 84) u109 109),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2435,(R Z5683 u109 109),Z2435,Z2435⟩,⟨Z3352,(R Z6582 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z798 80),(R Z4643 u109 109),(R Z7695 u28 28),(R u80 Z798 80)⟩,⟨Z1739,(R (R Z5177 u20 20) u84 84),Z1739,Z1739⟩,⟨Z2652,(R Z5817 u109 109),Z2652,Z2652⟩,⟨Z3575,(R Z6754 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,Z6903,(R u65 Z63 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4851 u76 76) u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z5391 u90 90) u109 109),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z2941 57),Z6136,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4138 u20 20) u84 84),(R Z7145 u99 99),(R u7 Z312 7)⟩,⟨Z1372,(R Z5004 u109 109),Z1372,Z1372⟩,⟨Z2254,(R Z5552 u107 107),Z2254,Z2254⟩,⟨(R u126 Z3201 126),Z6428,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z514,Z4427,(R Z7502 u28 28),Z514⟩,⟨Z1580,(R (R Z5116 u20 20) u84 84),Z1580,Z1580⟩,⟨Z2507,(R (R Z5717 u107 107) u109 109),Z2507,Z2507⟩,⟨Z3390,(R Z6650 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4741 u76 76) u106 106),(R Z7740 u28 28),(R u65 Z843 65)⟩,⟨Z1787,Z5215,Z1787,Z1787⟩,⟨(R u56 Z2683 56),Z5852,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3632,(R Z6801 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3931,Z6980,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1125,(R (R Z4872 u76 76) u107 107),Z1125,Z1125⟩,⟨(R u71 Z2023 71),Z5432,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),(R Z6196 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4176 u20 20) u84 84),(R Z7181 u99 99),(R u7 Z341 7)⟩,⟨Z1392,(R (R Z5060 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u46 Z2297 46),(R Z5612 u106 106),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3247,Z6492,Z3247,Z3247⟩⟩,⟨⟨Z599,(R Z4515 u106 106),(R Z7557 u104 104),Z599⟩,⟨(R u80 Z1638 80),(R (R Z5134 u20 20) u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z5763 u106 106) u109 109),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3447,Z6702,Z3447,Z3447⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z4762 u20 20) u76 76) u84 84),(R (R Z7760 u28 28) u104 104),(R Z887 u20 20)⟩,⟨Z1830,(R Z5271 u106 106),Z1830,Z1830⟩,⟨(R (R Z2744 u54 54) u61 61),Z5984,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3689,(R Z6834 u104 104),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3778,(R Z6863 u99 99),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R (R Z4797 u76 76) u90 90),(R Z7822 u99 99),(R Z967 u84 84)⟩,⟨Z1871,(R (R Z5318 u90 90) u107 107),Z1871,Z1871⟩,⟨(R u56 Z2826 56),Z6028,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4027 u76 76),Z7041,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z4913 u20 20) u84 84) u109 109),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u46 Z2147 46),(R Z5479 u107 107),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z3055 121),Z6292,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4276 u90 90) u106 106),(R Z7255 u28 28),(R u65 Z427 65)⟩,⟨Z1490,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1490,Z1490⟩,⟨Z2403,(R (R Z5664 u106 106) u109 109),Z2403,Z2403⟩,⟨Z3321,(R Z6548 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z681 80),(R Z4598 u107 107),(R Z7636 u99 99),(R u80 Z681 80)⟩,⟨(R u65 Z1694 65),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,(R (R Z5792 u107 107) u109 109),Z2620,Z2620⟩,⟨Z3534,Z6735,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z6889,Z35⟩,⟨(R Z1070 u87 87),(R (R Z4828 u76 76) u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1925,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1925,Z1925⟩,⟨(R (R Z2874 u87 87) u120 120),(R Z6084 u104 104),(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩⟩,⟨⟨Z291,(R Z4092 u109 109),Z7124,Z291⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4944 u90 90) u109 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2242,(R Z5513 u109 109),Z2242,Z2242⟩,⟨Z3118,Z6400,Z3118,Z3118⟩⟩,⟨⟨Z462,Z4342,(R Z7322 u28 28),Z462⟩,⟨Z1559,(R (R Z5098 u20 20) u84 84),Z1559,Z1559⟩,⟨(R (R Z2452 u79 79) u107 107),Z5696,(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,⟨Z3359,Z6600,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),Z4651,Z7708,(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1751,(R (R Z5182 u20 20) u84 84),Z1751,Z1751⟩,⟨(R Z2662 u99 99),(R Z5822 u109 109),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3594,(R Z6759 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R Z6912 u104 104),(R u65 Z67 65)⟩,⟨Z1106,(R (R (R Z4859 u76 76) u106 106) u107 107),Z1106,Z1106⟩,⟨(R u7 Z1981 7),(R (R Z5396 u90 90) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6150 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4144 u20 20) u84 84),(R Z7155 u99 99),(R u7 Z317 7)⟩,⟨Z1376,(R Z5015 u106 106),Z1376,Z1376⟩,⟨Z2258,(R Z5561 u109 109),Z2258,Z2258⟩,⟨(R u126 Z3208 126),Z6442,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4474 u106 106),(R Z7512 u28 28),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R Z1600 u79 79) u87 87),(R (R Z5120 u20 20) u84 84),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u57 Z2524 57),(R Z5730 u109 109),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3422,Z6664,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),(R Z4746 u76 76),(R Z7744 u28 28),(R u65 Z851 65)⟩,⟨Z1818,Z5231,Z1818,Z1818⟩,⟨Z2706,Z5868,Z2706,Z2706⟩,⟨Z3642,(R Z6813 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3976 u76 76),Z6988,(R Z162 u20 20)⟩,⟨(R u7 Z1132 7),(R (R Z4877 u76 76) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2044 56),Z5439,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6212,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4186 u20 20) u84 84),(R Z7210 u104 104),(R u71 Z363 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5064 u20 20) u84 84) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u46 Z2304 46),(R (R Z5617 u107 107) u109 109),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3257,Z6502,Z3257,Z3257⟩⟩,⟨⟨Z618,(R Z4523 u109 109),(R Z7588 u28 28),Z618⟩,⟨Z1643,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1643,Z1643⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5768 u106 106),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3495,Z6713,Z3495,Z3495⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4768 u76 76) u90 90),(R Z7764 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨Z1834,(R Z5276 u106 106),Z1834,Z1834⟩,⟨Z2757,(R Z5992 u28 28),Z2757,Z2757⟩,⟨Z3703,(R Z6840 u28 28),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R Z6845 u28 28),(R u1 Z4 1)⟩,⟨Z917,(R Z4780 u76 76),(R (R Z7777 u99 99) u104 104),Z917⟩,⟨Z1842,(R Z5285 u109 109),Z1842,Z1842⟩,⟨Z2767,(R Z6004 u99 99),Z2767,Z2767⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z3990 u76 76),(R Z6995 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z4889 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z5463,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),Z6240,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4223 u109 109),Z7227,(R u1 Z389 1)⟩,⟨Z1447,(R (R Z5069 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5628 u109 109),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3263,(R Z6514 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z631,(R (R Z4554 u106 106) u107 107),(R Z7593 u28 28),Z631⟩,⟨(R u80 Z1651 80),(R (R Z5146 u20 20) u84 84),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2598,(R Z5777 u106 106),Z2598,Z2598⟩,⟨Z3505,Z6720,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3801,(R Z6868 u99 99),(R u65 Z24 65)⟩,⟨Z1030,(R (R Z4804 u76 76) u107 107),(R Z7829 u99 99),Z1030⟩,⟨Z1895,(R Z5333 u90 90),Z1895,Z1895⟩,⟨(R u56 Z2834 56),Z6048,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z267,(R (R Z4050 u20 20) u84 84),Z7083,Z267⟩,⟨Z1235,(R (R Z4920 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2194,(R Z5484 u109 109),Z2194,Z2194⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6360,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z440,(R Z4294 u90 90),(R Z7272 u99 99),Z440⟩,⟨Z1499,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1499,Z1499⟩,⟨Z2413,(R Z5671 u106 106),Z2413,Z2413⟩,⟨Z3327,(R Z6560 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z703 u110 110),(R Z4619 u107 107),(R Z7669 u99 99),(R Z703 u110 110)⟩,⟨Z1715,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1715,Z1715⟩,⟨Z2634,(R Z5800 u107 107),Z2634,Z2634⟩,⟨Z3563,(R Z6741 u99 99),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3839,(R Z6894 u99 99),(R u1 Z40 1)⟩,⟨Z1076,(R Z4837 u76 76),Z1076,Z1076⟩,⟨(R u46 Z1935 46),(R (R Z5378 u90 90) u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u56 Z2885 56),Z6118,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z296,(R (R Z4124 u20 20) u84 84),(R Z7131 u28 28),Z296⟩,⟨Z1358,Z4955,Z1358,Z1358⟩,⟨Z2247,(R Z5534 u109 109),Z2247,Z2247⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6410 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4384 u106 106),Z7339,(R (R Z491 u90 90) u106 106)⟩,⟨Z1568,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1568,Z1568⟩,⟨Z2459,(R (R Z5709 u106 106) u109 109),Z2459,Z2459⟩,⟨Z3378,Z6626,Z3378,Z3378⟩⟩,⟨⟨Z811,Z4707,(R Z7725 u104 104),Z811⟩,⟨Z1761,(R (R Z5189 u20 20) u84 84),Z1761,Z1761⟩,⟨(R u56 Z2667 56),(R Z5831 u109 109),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3613,(R Z6772 u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3883,Z6967,Z88⟩,⟨Z1112,(R (R Z4864 u76 76) u106 106),Z1112,Z1112⟩,⟨(R u7 Z1992 7),Z5419,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),Z6168,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7164 u104 104),(R u71 Z329 71)⟩,⟨Z1385,(R (R Z5021 u107 107) u109 109),Z1385,Z1385⟩,⟨Z2264,Z5583,Z2264,Z2264⟩,⟨(R (R Z3233 u61 61) u64 64),Z6460,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z548,Z4490,(R (R Z7524 u28 28) u99 99),Z548⟩,⟨Z1606,(R (R Z5126 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u121 Z2544 121),(R (R Z5755 u106 106) u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3430,(R Z6682 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z869,(R (R (R Z4754 u20 20) u76 76) u84 84),(R (R Z7751 u28 28) u99 99),Z869⟩,⟨Z1823,(R Z5249 u107 107),Z1823,Z1823⟩,⟨(R (R Z2718 u84 84) u120 120),Z5960,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3651,Z6821,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3742,Z6852,(R u1 Z12 1)⟩,⟨(R Z940 u20 20),(R (R Z4787 u76 76) u90 90),(R (R Z7798 u99 99) u104 104),(R Z940 u20 20)⟩,⟨Z1864,(R Z5290 u109 109),Z1864,Z1864⟩,⟨(R u126 Z2806 126),(R Z6012 u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4003 u76 76),(R (R Z7017 u99 99) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2100 57),(R Z5467 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3031 57),(R Z6256 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4254 u90 90),(R Z7243 u104 104),(R u1 Z401 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5074 u20 20) u84 84) u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5646,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨(R u126 Z3302 126),Z6526,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4567 u106 106),(R (R Z7613 u99 99) u104 104),(R (R Z651 u79 79) u109 109)⟩,⟨(R u1 Z1663 1),(R (R (R Z5151 u20 20) u84 84) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,(R Z5782 u106 106),Z2607,Z2607⟩,⟨Z3521,(R Z6724 u99 99),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3809,Z6878,(R u65 Z28 65)⟩,⟨Z1046,(R Z4811 u76 76),(R Z7845 u104 104),Z1046⟩,⟨Z1903,(R Z5346 u90 90),Z1903,Z1903⟩,⟨Z2851,Z6060,Z2851,Z2851⟩⟩,⟨⟨Z271,Z4064,Z7091,Z271⟩,⟨(R u57 Z1248 57),(R Z4927 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2202,Z5494,Z2202,Z2202⟩,⟨Z3104,(R Z6374 u99 99),Z3104,Z3104⟩⟩,⟨⟨Z453,Z4322,(R Z7276 u99 99),Z453⟩,⟨(R u126 Z1541 126),(R (R Z5091 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2425,(R Z5678 u107 107),Z2425,Z2425⟩,⟨Z3337,Z6572,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z722 7),(R Z4628 u109 109),(R (R Z7690 u28 28) u99 99),(R u7 Z722 7)⟩,⟨Z1729,(R (R Z5172 u20 20) u84 84),Z1729,Z1729⟩,⟨Z2644,(R Z5806 u107 107),Z2644,Z2644⟩,⟨Z3570,Z6745,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,Z6898,(R u1 Z44 1)⟩,⟨Z1088,(R Z4845 u76 76),Z1088,Z1088⟩,⟨Z1969,(R (R Z5383 u90 90) u107 107),Z1969,Z1969⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z6128,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4131 u20 20) u84 84),(R Z7135 u28 28),(R u7 Z308 7)⟩,⟨Z1368,(R Z4981 u106 106),Z1368,Z1368⟩,⟨Z2251,(R Z5544 u106 106),Z2251,Z2251⟩,⟨(R u126 Z3197 126),(R Z6422 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z499,Z4402,(R Z7360 u28 28),Z499⟩,⟨Z1577,(R (R Z5111 u20 20) u84 84),Z1577,Z1577⟩,⟨(R u80 Z2490 80),(R Z5713 u106 106),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3385,(R (R Z6636 u99 99) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z825 1),(R Z4736 u76 76),(R (R Z7734 u28 28) u99 99),(R u1 Z825 1)⟩,⟨Z1771,(R Z5201 u90 90),Z1771,Z1771⟩,⟨(R u56 Z2677 56),Z5841,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3617,(R Z6796 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3903 u20 20) u84 84),Z6976,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R (R Z4869 u76 76) u107 107),Z1121,Z1121⟩,⟨(R u7 Z1997 7),(R Z5423 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),Z6188,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4170 u20 20) u84 84),Z7169,(R u7 Z337 7)⟩,⟨Z1389,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1389,Z1389⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5600 u109 109),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3243,(R Z6476 u104 104),Z3243,Z3243⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4506,(R Z7532 u99 99),(R (R Z569 u16 16) u28 28)⟩,⟨Z1633,(R (R (R Z5130 u20 20) u84 84) u109 109),Z1633,Z1633⟩,⟨Z2556,(R (R Z5760 u106 106) u107 107),Z2556,Z2556⟩,⟨Z3443,Z6692,Z3443,Z3443⟩⟩,⟨⟨Z883,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R Z7755 u28 28),Z883⟩,⟨Z1827,(R (R Z5268 u106 106) u107 107),Z1827,Z1827⟩,⟨(R (R Z2740 u54 54) u61 61),Z5976,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3665,(R Z6829 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R Z6858 u104 104),(R u1 Z16 1)⟩,⟨Z958,(R (R Z4792 u76 76) u90 90),(R Z7809 u104 104),Z958⟩,⟨(R Z1868 u99 99),Z5305,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u126 Z2818 126),Z6022,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4012 u76 76) u106 106),(R Z7027 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 Z1202 56),(R (R Z4910 u20 20) u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2140,(R Z5472 u106 106),Z2140,Z2140⟩,⟨(R u121 Z3045 121),Z6272,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4273 u90 90) u106 106),(R (R Z7252 u28 28) u104 104),(R u65 Z421 65)⟩,⟨Z1476,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z1476,Z1476⟩,⟨(R u46 Z2370 46),(R Z5655 u109 109),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3317,(R Z6538 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u46 Z670 46),(R Z4583 u106 106),Z7628,(R u46 Z670 46)⟩,⟨(R u1 Z1672 1),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2612,(R (R Z5789 u107 107) u109 109),Z2612,Z2612⟩,⟨Z3528,Z6729,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,Z6885,(R u65 Z32 65)⟩,⟨Z1056,(R (R Z4817 u76 76) u107 107),Z1056,Z1056⟩,⟨(R Z1922 u109 109),(R (R Z5363 u90 90) u106 106),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2868,(R Z6076 u99 99),Z2868,Z2868⟩⟩,⟨⟨Z288,(R Z4084 u106 106),(R Z7108 u28 28),Z288⟩,⟨(R u121 Z1279 121),(R Z4939 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,Z5505,Z2210,Z2210⟩,⟨Z3115,Z6392,Z3115,Z3115⟩⟩,⟨⟨Z459,(R Z4334 u107 107),Z7288,Z459⟩,⟨Z1553,(R (R Z5095 u20 20) u84 84),Z1553,Z1553⟩,⟨(R (R (R Z2449 u79 79) u107 107) u109 109),(R Z5686 u109 109),(R (R (R Z2449 u79 79) u107 107) u109 109),(R (R (R Z2449 u79 79) u107 107) u109 109)⟩,⟨Z3353,(R Z6584 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z799 80),(R Z4646 u109 109),(R Z7696 u28 28),(R u80 Z799 80)⟩,⟨Z1741,(R (R Z5178 u20 20) u84 84),Z1741,Z1741⟩,⟨Z2657,(R Z5818 u109 109),Z2657,Z2657⟩,⟨Z3589,Z6755,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,Z6905,(R u65 Z64 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4852 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1975 u110 110),(R (R Z5392 u90 90) u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2945 57),(R Z6142 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4139 u20 20) u84 84),(R Z7147 u104 104),(R u7 Z314 7)⟩,⟨Z1373,(R (R Z5012 u106 106) u107 107),Z1373,Z1373⟩,⟨Z2255,(R Z5558 u107 107),Z2255,Z2255⟩,⟨(R u126 Z3203 126),(R Z6430 u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z515,(R Z4434 u107 107),(R Z7505 u99 99),Z515⟩,⟨Z1583,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1583,Z1583⟩,⟨(R u57 Z2509 57),(R Z5725 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3413,(R Z6652 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4742 u76 76) u107 107),(R (R Z7741 u28 28) u99 99),(R u65 Z845 65)⟩,⟨Z1788,Z5224,Z1788,Z1788⟩,⟨Z2694,Z5855,Z2694,Z2694⟩,⟨Z3633,Z6802,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,(R Z3935 u106 106),(R Z6982 u28 28),Z141⟩,⟨Z1126,(R (R Z4874 u76 76) u107 107),Z1126,Z1126⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5433 u106 106),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2962 121),Z6200,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4182 u20 20) u84 84),Z7203,(R u7 Z344 7)⟩,⟨Z1393,(R (R Z5061 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u46 Z2299 46),(R Z5613 u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3254,(R Z6494 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z609,(R Z4516 u106 106),Z7564,Z609⟩,⟨(R u80 Z1640 80),(R (R Z5136 u20 20) u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z5764 u106 106) u109 109),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3449,Z6708,Z3449,Z3449⟩⟩,⟨⟨Z897,(R (R (R Z4763 u20 20) u76 76) u84 84),(R (R Z7761 u28 28) u104 104),Z897⟩,⟨Z1831,(R Z5272 u106 106),Z1831,Z1831⟩,⟨Z2748,Z5986,Z2748,Z2748⟩,⟨Z3690,Z6835,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R (R Z6864 u99 99) u104 104),(R u65 Z20 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z4798 u76 76) u90 90),(R (R Z7823 u99 99) u104 104),(R (R Z968 u84 84) u87 87)⟩,⟨Z1879,(R (R Z5319 u90 90) u109 109),Z1879,Z1879⟩,⟨(R u56 Z2827 56),Z6030,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4030 u76 76),(R Z7043 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z4915 u20 20) u84 84),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u46 Z2149 46),(R Z5480 u107 107),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z3057 121),Z6350,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4278 u90 90) u107 107),(R Z7256 u28 28),(R u65 Z428 65)⟩,⟨Z1495,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1495,Z1495⟩,⟨Z2404,(R Z5665 u106 106),Z2404,Z2404⟩,⟨Z3322,(R (R Z6550 u28 28) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z683,(R Z4603 u107 107),Z7639,Z683⟩,⟨(R u65 Z1695 65),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,(R (R Z5794 u107 107) u109 109),Z2623,Z2623⟩,⟨Z3545,Z6737,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3832,Z6890,(R u1 Z36 1)⟩,⟨(R Z1072 u87 87),(R (R Z4829 u76 76) u107 107),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u46 Z1926 46),(R (R (R Z5374 u90 90) u106 106) u109 109),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z2875 u87 87) u120 120),Z6092,(R (R Z2875 u87 87) u120 120),(R (R Z2875 u87 87) u120 120)⟩⟩,⟨⟨Z292,Z4099,Z7126,Z292⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4946 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2243,Z5517,Z2243,Z2243⟩,⟨Z3119,Z6402,Z3119,Z3119⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4347,Z7335,(R (R Z487 u76 76) u90 90)⟩,⟨Z1560,(R (R Z5101 u20 20) u84 84),Z1560,Z1560⟩,⟨(R (R (R Z2453 u79 79) u107 107) u109 109),Z5698,(R (R (R Z2453 u79 79) u107 107) u109 109),(R (R (R Z2453 u79 79) u107 107) u109 109)⟩,⟨Z3372,(R Z6602 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),Z4659,(R (R Z7713 u99 99) u104 104),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1754,(R (R Z5183 u20 20) u84 84),Z1754,Z1754⟩,⟨(R Z2663 u99 99),(R Z5823 u109 109),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3596,Z6760,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R Z6952 u99 99),(R u65 Z68 65)⟩,⟨Z1107,(R (R (R Z4860 u76 76) u106 106) u109 109),Z1107,Z1107⟩,⟨(R u7 Z1984 7),(R Z5402 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),(R Z6152 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z7156 u99 99),(R u71 Z318 71)⟩,⟨Z1377,(R Z5016 u106 106),Z1377,Z1377⟩,⟨Z2259,(R Z5562 u109 109),Z2259,Z2259⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6448,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z4475 u106 106),(R Z7515 u99 99),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R Z1601 u87 87),(R (R Z5121 u20 20) u84 84),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u121 Z2535 121),(R Z5731 u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3424,Z6666,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z853 65),(R Z4749 u76 76),(R Z7747 u28 28),(R u65 Z853 65)⟩,⟨Z1819,Z5234,Z1819,Z1819⟩,⟨(R Z2713 u120 120),Z5871,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3644,Z6814,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z3978 u20 20) u76 76) u84 84),Z6990,Z163⟩,⟨(R u7 Z1135 7),(R (R Z4881 u76 76) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2047 56),(R Z5444 u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6214 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4187 u20 20) u84 84),(R Z7217 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5065 u20 20) u84 84) u109 109),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2310,(R Z5618 u107 107),Z2310,Z2310⟩,⟨Z3258,(R Z6506 u99 99),Z3258,Z3258⟩⟩,⟨⟨Z620,(R Z4524 u109 109),(R Z7589 u28 28),Z620⟩,⟨(R u80 Z1644 80),(R (R Z5141 u20 20) u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2589,(R Z5770 u106 106),Z2589,Z2589⟩,⟨Z3498,Z6715,Z3498,Z3498⟩⟩,⟨⟨(R Z913 u84 84),(R Z4772 u76 76),(R Z7765 u28 28),(R Z913 u84 84)⟩,⟨Z1835,(R (R Z5277 u107 107) u109 109),Z1835,Z1835⟩,⟨Z2758,Z5996,Z2758,Z2758⟩,⟨Z3712,(R (R Z6841 u28 28) u99 99),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R Z6846 u28 28),(R u1 Z5 1)⟩,⟨Z932,(R Z4782 u76 76),(R Z7780 u99 99),Z932⟩,⟨Z1858,(R Z5286 u109 109),Z1858,Z1858⟩,⟨Z2769,Z6006,Z2769,Z2769⟩⟩,⟨⟨(R Z189 u76 76),(R Z3995 u76 76),(R (R Z6996 u28 28) u104 104),(R Z189 u76 76)⟩,⟨(R u7 Z1145 7),(R Z4892 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),(R (R Z5464 u106 106) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3022 57),Z6244,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4231,(R Z7231 u99 99),(R u1 Z392 1)⟩,⟨Z1458,(R (R Z5071 u20 20) u84 84),Z1458,Z1458⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5630 u109 109),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨(R u126 Z3291 126),(R Z6516 u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R Z4556 u106 106) u107 107),(R Z7594 u28 28),(R (R Z647 u79 79) u109 109)⟩,⟨(R u80 Z1652 80),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2599,(R Z5778 u106 106),Z2599,Z2599⟩,⟨Z3506,(R Z6721 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3803,(R Z6874 u104 104),(R u65 Z25 65)⟩,⟨Z1032,(R (R Z4805 u76 76) u109 109),(R Z7830 u99 99),Z1032⟩,⟨Z1897,(R (R Z5342 u90 90) u106 106),Z1897,Z1897⟩,⟨Z2836,Z6052,Z2836,Z2836⟩⟩,⟨⟨Z268,(R (R Z4052 u20 20) u84 84),Z7084,Z268⟩,⟨(R u57 Z1239 57),(R Z4921 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,(R Z5486 u109 109),Z2196,Z2196⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6362 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z443,(R Z4306 u90 90),(R (R Z7273 u99 99) u104 104),Z443⟩,⟨(R u126 Z1530 126),(R (R Z5088 u20 20) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2415,(R (R Z5672 u107 107) u109 109),Z2415,Z2415⟩,⟨Z3328,(R Z6562 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z716 7),(R Z4622 u109 109),(R Z7678 u104 104),(R u7 Z716 7)⟩,⟨Z1723,(R (R (R Z5168 u20 20) u84 84) u109 109),Z1723,Z1723⟩,⟨Z2635,(R Z5801 u107 107),Z2635,Z2635⟩,⟨Z3564,Z6742,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,Z6895,(R u1 Z41 1)⟩,⟨Z1077,(R (R Z4839 u76 76) u106 106),Z1077,Z1077⟩,⟨Z1937,(R (R Z5380 u90 90) u106 106),Z1937,Z1937⟩,⟨(R u56 Z2888 56),Z6120,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z297,(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R Z7132 u28 28) u104 104),Z297⟩,⟨(R Z1363 u28 28),(R Z4956 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2248,Z5541,Z2248,Z2248⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6412 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4391 u109 109),(R (R Z7355 u28 28) u99 99),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1572,(R (R (R Z5107 u20 20) u84 84) u109 109),Z1572,Z1572⟩,⟨(R u46 Z2465 46),(R Z5710 u106 106),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3380,Z6628,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z814 1),Z4719,Z7729,(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),(R Z5194 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2668,(R Z5833 u109 109),Z2668,Z2668⟩,⟨Z3614,Z6775,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R Z6972 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R (R Z4866 u76 76) u106 106),Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z5420,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z6172,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R (R Z4162 u20 20) u84 84),(R Z7165 u104 104),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1386,(R Z5029 u109 109),Z1386,Z1386⟩,⟨Z2285,(R Z5588 u106 106),Z2285,Z2285⟩,⟨(R (R Z3234 u61 61) u64 64),Z6464,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z550,Z4491,(R (R Z7526 u28 28) u104 104),Z550⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5127 u20 20) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R (R Z5756 u106 106) u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3434,(R Z6684 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z871,(R (R (R Z4755 u20 20) u76 76) u84 84),(R (R Z7752 u28 28) u99 99),Z871⟩,⟨Z1824,(R Z5250 u109 109),Z1824,Z1824⟩,⟨Z2719,Z5964,Z2719,Z2719⟩,⟨Z3658,(R Z6822 u99 99),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,Z6854,(R u1 Z13 1)⟩,⟨(R Z941 u20 20),(R (R (R Z4789 u76 76) u90 90) u106 106),(R Z7799 u99 99),(R Z941 u20 20)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z5291 u109 109),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u126 Z2807 126),Z6014,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4007 u76 76),(R Z7018 u99 99),(R (R Z193 u76 76) u84 84)⟩,⟨Z1182,(R (R Z4906 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u57 Z2102 57),(R Z5468 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3032 57),Z6260,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4255 u90 90),Z7246,(R u1 Z402 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5075 u20 20) u84 84) u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5648,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨(R u126 Z3303 126),Z6530,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z652,(R Z4570 u106 106),(R Z7614 u99 99),Z652⟩,⟨(R u1 Z1666 1),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2608,(R Z5784 u106 106),Z2608,Z2608⟩,⟨Z3522,Z6725,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,Z6879,(R u65 Z29 65)⟩,⟨Z1047,(R Z4812 u76 76),Z7851,Z1047⟩,⟨(R Z1919 u109 109),(R (R Z5353 u90 90) u106 106),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2862,(R Z6062 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z272,Z4067,(R Z7097 u28 28),Z272⟩,⟨(R u121 Z1274 121),Z4933,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2206,Z5498,Z2206,Z2206⟩,⟨Z3105,Z6380,Z3105,Z3105⟩⟩,⟨⟨Z454,(R Z4330 u106 106),(R Z7277 u99 99),Z454⟩,⟨(R u126 Z1542 126),(R (R (R Z5092 u20 20) u84 84) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2426,(R Z5679 u107 107),Z2426,Z2426⟩,⟨Z3341,(R Z6576 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z723 7),(R Z4631 u109 109),(R (R Z7692 u28 28) u104 104),(R u7 Z723 7)⟩,⟨Z1734,(R (R Z5173 u20 20) u84 84),Z1734,Z1734⟩,⟨Z2646,(R Z5810 u107 107),Z2646,Z2646⟩,⟨Z3572,Z6746,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,Z6899,(R u1 Z45 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4847 u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z5389 u90 90) u107 107),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z6130 u28 28),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4133 u20 20) u84 84),(R Z7136 u28 28),(R u7 Z309 7)⟩,⟨Z1369,(R Z4983 u109 109),Z1369,Z1369⟩,⟨Z2252,(R Z5550 u106 106),Z2252,Z2252⟩,⟨(R u126 Z3199 126),(R Z6424 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z500,Z4407,Z7394,Z500⟩,⟨Z1578,(R (R Z5114 u20 20) u84 84),Z1578,Z1578⟩,⟨(R u80 Z2499 80),(R Z5715 u106 106),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3386,(R Z6644 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z827 1),(R Z4737 u76 76),(R Z7737 u28 28),(R u1 Z827 1)⟩,⟨Z1773,(R Z5212 u106 106),Z1773,Z1773⟩,⟨(R u56 Z2678 56),Z5842,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3619,Z6798,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3907,(R Z6977 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1123,(R (R Z4870 u76 76) u107 107),Z1123,Z1123⟩,⟨(R u71 Z2018 71),Z5426,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2959 121),Z6192,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4171 u20 20) u84 84),Z7176,(R u7 Z338 7)⟩,⟨Z1390,(R (R Z5058 u20 20) u84 84),Z1390,Z1390⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R Z5608 u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3244,Z6484,Z3244,Z3244⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4510,(R (R Z7547 u99 99) u104 104),(R (R Z571 u16 16) u28 28)⟩,⟨(R u80 Z1635 80),(R (R Z5132 u20 20) u84 84),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2560,(R (R Z5761 u106 106) u109 109),Z2560,Z2560⟩,⟨Z3445,Z6698,Z3445,Z3445⟩⟩,⟨⟨Z884,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R Z7757 u28 28),Z884⟩,⟨Z1828,(R (R Z5269 u106 106) u109 109),Z1828,Z1828⟩,⟨(R (R Z2741 u54 54) u61 61),Z5978,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3668,Z6831,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,Z6859,(R u1 Z17 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z4793 u76 76) u90 90),(R Z7810 u104 104),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z1869 u99 99) u104 104),Z5308,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R Z2821 u120 120),Z6024,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4014 u76 76) u107 107),Z7033,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1203 u20 20),(R (R (R Z4911 u20 20) u84 84) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z2141 46),(R (R Z5473 u107 107) u109 109),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z3046 121),(R Z6276 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4274 u90 90) u106 106),(R Z7253 u28 28),(R u65 Z422 65)⟩,⟨Z1485,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1485,Z1485⟩,⟨Z2401,Z5656,Z2401,Z2401⟩,⟨Z3318,(R (R Z6542 u28 28) u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z679 80),(R Z4587 u106 106),Z7630,(R u80 Z679 80)⟩,⟨(R u1 Z1675 1),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,(R (R Z5790 u107 107) u109 109),Z2613,Z2613⟩,⟨Z3530,Z6731,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,Z6887,(R u65 Z33 65)⟩,⟨Z1058,(R (R Z4818 u76 76) u109 109),Z1058,Z1058⟩,⟨(R Z1923 u109 109),(R (R Z5365 u90 90) u109 109),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R Z2872 u120 120),Z6080,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z289,(R Z4086 u107 107),(R Z7118 u28 28),Z289⟩,⟨(R u121 Z1280 121),(R Z4940 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,Z5510,Z2212,Z2212⟩,⟨Z3116,Z6394,Z3116,Z3116⟩⟩,⟨⟨Z460,(R Z4335 u107 107),Z7292,Z460⟩,⟨Z1554,(R (R Z5096 u20 20) u84 84),Z1554,Z1554⟩,⟨(R (R (R Z2450 u79 79) u107 107) u109 109),Z5691,(R (R (R Z2450 u79 79) u107 107) u109 109),(R (R (R Z2450 u79 79) u107 107) u109 109)⟩,⟨Z3355,Z6592,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z800 80),(R Z4647 u109 109),(R Z7698 u99 99),(R u80 Z800 80)⟩,⟨Z1744,(R (R Z5179 u20 20) u84 84),Z1744,Z1744⟩,⟨(R Z2660 u99 99),(R Z5819 u109 109),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3591,Z6756,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,Z6906,(R u65 Z65 65)⟩,⟨Z1103,(R Z4857 u76 76),Z1103,Z1103⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z5393 u90 90) u109 109),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z2946 57),(R Z6144 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4140 u20 20) u84 84),(R (R Z7153 u99 99) u104 104),(R u7 Z315 7)⟩,⟨Z1374,(R (R Z5013 u106 106) u109 109),Z1374,Z1374⟩,⟨Z2256,(R Z5559 u109 109),Z2256,Z2256⟩,⟨(R u126 Z3204 126),(R Z6432 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z517,Z4447,Z7508,Z517⟩,⟨Z1586,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1586,Z1586⟩,⟨(R u57 Z2512 57),(R Z5726 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3415,(R Z6654 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4743 u76 76) u109 109),(R Z7742 u28 28),(R u65 Z847 65)⟩,⟨Z1790,(R Z5225 u106 106),Z1790,Z1790⟩,⟨Z2695,Z5862,Z2695,Z2695⟩,⟨Z3635,(R Z6808 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z156,(R Z3939 u107 107),(R Z6985 u99 99),Z156⟩,⟨Z1127,(R (R Z4875 u76 76) u107 107),Z1127,Z1127⟩,⟨(R u56 Z2036 56),(R Z5435 u109 109),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2963 121),Z6202,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4183 u20 20) u84 84),Z7204,(R u71 Z361 71)⟩,⟨Z1427,(R (R Z5062 u20 20) u84 84),Z1427,Z1427⟩,⟨(R u46 Z2300 46),(R Z5615 u106 106),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3255,(R Z6496 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z612,(R Z4518 u107 107),(R Z7568 u28 28),Z612⟩,⟨Z1641,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1641,Z1641⟩,⟨(R Z2584 u58 58),(R (R Z5766 u106 106) u109 109),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3489,Z6710,Z3489,Z3489⟩⟩,⟨⟨Z909,(R (R (R Z4764 u20 20) u76 76) u84 84),(R (R Z7762 u28 28) u104 104),Z909⟩,⟨Z1832,(R Z5273 u106 106),Z1832,Z1832⟩,⟨Z2749,Z5988,Z2749,Z2749⟩,⟨Z3691,Z6837,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R Z6865 u99 99),(R u65 Z21 65)⟩,⟨(R Z969 u87 87),(R Z4799 u76 76),(R (R Z7824 u99 99) u104 104),(R Z969 u87 87)⟩,⟨Z1888,(R Z5320 u90 90),Z1888,Z1888⟩,⟨(R u56 Z2829 56),Z6032,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4035 u76 76),Z7044,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z4916 u20 20) u84 84),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2151,(R Z5481 u109 109),Z2151,Z2151⟩,⟨(R u121 Z3059 121),Z6352,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4280 u90 90) u107 107),(R Z7258 u99 99),(R u65 Z430 65)⟩,⟨Z1496,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1496,Z1496⟩,⟨Z2407,(R Z5667 u106 106),Z2407,Z2407⟩,⟨Z3323,(R (R Z6552 u28 28) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u80 Z689 80),(R Z4607 u107 107),Z7641,(R u80 Z689 80)⟩,⟨(R u65 Z1703 65),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2629,(R (R Z5795 u107 107) u109 109),Z2629,Z2629⟩,⟨Z3546,(R Z6738 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R Z6891 u28 28),(R u1 Z37 1)⟩,⟨(R Z1073 u87 87),(R Z4831 u76 76),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z1928,(R (R Z5375 u90 90) u106 106),Z1928,Z1928⟩,⟨(R (R Z2876 u87 87) u120 120),Z6094,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩⟩,⟨⟨Z293,Z4107,(R Z7128 u28 28),Z293⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4947 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2244,(R Z5524 u109 109),Z2244,Z2244⟩,⟨Z3120,Z6404,Z3120,Z3120⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4379,(R Z7336 u99 99),(R (R Z488 u76 76) u106 106)⟩,⟨Z1563,(R (R Z5102 u20 20) u84 84),Z1563,Z1563⟩,⟨Z2454,Z5700,Z2454,Z2454⟩,⟨Z3373,(R Z6604 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),Z4671,(R Z7714 u99 99),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1757,(R (R Z5185 u20 20) u84 84),Z1757,Z1757⟩,⟨(R Z2664 u99 99),(R Z5824 u109 109),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3609,Z6762,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,Z6955,(R u65 Z69 65)⟩,⟨Z1108,(R (R Z4861 u76 76) u106 106),Z1108,Z1108⟩,⟨(R u7 Z1986 7),(R Z5407 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2950 121),Z6160,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7158 u104 104),(R u71 Z319 71)⟩,⟨Z1378,(R Z5017 u106 106),Z1378,Z1378⟩,⟨Z2260,(R Z5565 u109 109),Z2260,Z2260⟩,⟨Z3211,Z6450,Z3211,Z3211⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4478 u107 107),(R Z7517 u104 104),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1603 u79 79) u87 87),(R (R Z5122 u20 20) u84 84),(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨(R u121 Z2538 121),Z5741,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3425,Z6670,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z854 65),(R Z4750 u76 76),(R (R Z7748 u28 28) u99 99),(R u65 Z854 65)⟩,⟨Z1820,(R Z5237 u106 106),Z1820,Z1820⟩,⟨(R (R Z2714 u84 84) u120 120),Z5954,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3645,Z6816,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3983 u76 76),(R Z6992 u28 28),(R Z164 u20 20)⟩,⟨(R u7 Z1137 7),(R (R Z4882 u76 76) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2049 56),(R Z5446 u109 109),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3018,(R Z6216 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),Z4199,(R Z7220 u99 99),(R u71 Z366 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5066 u20 20) u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2321 u61 61),(R Z5623 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3259,(R Z6508 u99 99),Z3259,Z3259⟩⟩,⟨⟨Z621,Z4531,(R (R Z7590 u28 28) u99 99),Z621⟩,⟨(R u80 Z1646 80),(R (R Z5142 u20 20) u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2590,(R Z5772 u106 106),Z2590,Z2590⟩,⟨Z3500,Z6717,Z3500,Z3500⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4774 u76 76) u106 106),(R Z7766 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨Z1836,(R Z5278 u107 107),Z1836,Z1836⟩,⟨Z2761,Z5998,Z2761,Z2761⟩,⟨Z3715,(R Z6842 u28 28),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,(R Z6847 u28 28),(R u1 Z6 1)⟩,⟨Z935,(R (R Z4784 u76 76) u90 90),Z7791,Z935⟩,⟨Z1859,(R Z5287 u109 109),Z1859,Z1859⟩,⟨Z2770,Z6008,Z2770,Z2770⟩⟩,⟨⟨(R Z190 u84 84),(R Z3999 u76 76),(R Z6997 u28 28),(R Z190 u84 84)⟩,⟨(R u7 Z1146 7),(R Z4893 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2097 57),(R (R Z5465 u106 106) u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3029 57),Z6248,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4239,(R Z7238 u28 28),(R u1 Z396 1)⟩,⟨Z1461,(R (R Z5072 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5631 u109 109),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨(R u126 Z3293 126),Z6518,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z4559 u106 106) u109 109),(R Z7595 u28 28),(R (R Z649 u79 79) u109 109)⟩,⟨Z1654,(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),Z1654,Z1654⟩,⟨Z2602,(R Z5779 u106 106),Z2602,Z2602⟩,⟨Z3517,Z6722,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3805,(R Z6876 u104 104),(R u65 Z26 65)⟩,⟨Z1038,(R Z4806 u76 76),Z7839,Z1038⟩,⟨Z1898,(R (R Z5344 u90 90) u109 109),Z1898,Z1898⟩,⟨Z2838,Z6056,Z2838,Z2838⟩⟩,⟨⟨Z269,Z4055,(R Z7085 u28 28),Z269⟩,⟨(R u57 Z1242 57),Z4923,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R Z5487 u109 109),Z2198,Z2198⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6368,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z446,(R Z4311 u90 90),(R Z7274 u99 99),Z446⟩,⟨(R u126 Z1535 126),(R (R Z5089 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2418,(R Z5673 u107 107),Z2418,Z2418⟩,⟨Z3333,(R Z6564 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z719 7),(R Z4624 u109 109),(R Z7688 u28 28),(R u7 Z719 7)⟩,⟨Z1724,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1724,Z1724⟩,⟨Z2640,(R Z5802 u107 107),Z2640,Z2640⟩,⟨Z3566,(R Z6743 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R Z6896 u104 104),(R u1 Z42 1)⟩,⟨Z1079,(R (R Z4840 u76 76) u107 107),Z1079,Z1079⟩,⟨Z1956,(R (R Z5381 u90 90) u106 106),Z1956,Z1956⟩,⟨(R u56 Z2897 56),Z6124,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z298,(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7133 u28 28),Z298⟩,⟨(R Z1364 u28 28),(R Z4969 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2249,(R (R Z5542 u106 106) u107 107),Z2249,Z2249⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6416,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z493,(R Z4392 u109 109),(R (R Z7357 u28 28) u104 104),Z493⟩,⟨Z1574,(R (R Z5109 u20 20) u84 84),Z1574,Z1574⟩,⟨Z2486,(R Z5711 u106 106),Z2486,Z2486⟩,⟨Z3382,(R Z6632 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4733 u20 20) u76 76) u84 84),Z7732,(R u1 Z817 1)⟩,⟨(R Z1763 u106 106),(R (R Z5198 u90 90) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2671 56),(R Z5834 u109 109),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3615,Z6794,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,Z6974,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R (R Z4867 u76 76) u106 106),Z1118,Z1118⟩,⟨(R u7 Z1995 7),(R Z5421 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z6180,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,(R (R Z4166 u20 20) u84 84),(R Z7166 u104 104),Z334⟩,⟨Z1387,(R Z5030 u109 109),Z1387,Z1387⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5590 u109 109),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6468 u99 99),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z555,Z4494,(R Z7527 u28 28),Z555⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5128 u20 20) u84 84) u106 106),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R (R Z5757 u106 106) u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3437,(R Z6686 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z873,(R (R (R Z4757 u20 20) u76 76) u84 84),(R (R Z7753 u28 28) u99 99),Z873⟩,⟨Z1825,(R Z5258 u106 106),Z1825,Z1825⟩,⟨Z2735,Z5968,Z2735,Z2735⟩,⟨Z3661,Z6825,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R Z6856 u99 99),(R u1 Z14 1)⟩,⟨(R Z942 u20 20),(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z7801 u99 99),(R Z942 u20 20)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5296,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u126 Z2815 126),Z6016,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z194,(R (R Z4010 u76 76) u106 106),(R Z7022 u104 104),Z194⟩,⟨(R u56 Z1191 56),(R (R Z4907 u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2105,(R Z5469 u106 106),Z2105,Z2105⟩,⟨(R u57 Z3033 57),Z6264,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4259 u90 90),(R Z7248 u28 28),(R u65 Z415 65)⟩,⟨(R Z1473 u61 61),(R (R (R Z5076 u20 20) u84 84) u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5649,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨(R u126 Z3306 126),Z6532,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z657,(R Z4575 u106 106),(R Z7616 u99 99),Z657⟩,⟨(R u1 Z1668 1),(R (R (R Z5153 u20 20) u84 84) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2610,(R Z5785 u106 106),Z2610,Z2610⟩,⟨Z3524,(R Z6726 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,Z6881,(R u65 Z30 65)⟩,⟨Z1049,(R Z4813 u76 76),Z7852,Z1049⟩,⟨Z1920,(R (R Z5354 u90 90) u107 107),Z1920,Z1920⟩,⟨Z2863,Z6068,Z2863,Z2863⟩⟩,⟨⟨Z286,Z4079,(R Z7102 u104 104),Z286⟩,⟨(R u121 Z1276 121),Z4936,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z5502,Z2207,Z2207⟩,⟨Z3107,(R Z6382 u104 104),Z3107,Z3107⟩⟩,⟨⟨Z455,(R Z4331 u106 106),(R Z7283 u104 104),Z455⟩,⟨(R u126 Z1546 126),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2427,(R Z5680 u109 109),Z2427,Z2427⟩,⟨Z3351,Z6580,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z725 7),(R Z4635 u109 109),(R Z7693 u28 28),(R u7 Z725 7)⟩,⟨Z1735,(R (R Z5174 u20 20) u84 84),Z1735,Z1735⟩,⟨Z2648,(R Z5816 u107 107),Z2648,Z2648⟩,⟨Z3574,Z6747,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,Z6900,(R u65 Z62 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4849 u76 76) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z5390 u90 90) u109 109),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z2939 57),(R Z6132 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4135 u20 20) u84 84),Z7141,(R u7 Z311 7)⟩,⟨Z1370,(R Z4992 u106 106),Z1370,Z1370⟩,⟨Z2253,(R (R Z5551 u107 107) u109 109),Z2253,Z2253⟩,⟨(R u126 Z3200 126),Z6426,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z503,Z4408,(R Z7491 u28 28),Z503⟩,⟨Z1579,(R (R Z5115 u20 20) u84 84),Z1579,Z1579⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z5716 u106 106),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3388,(R Z6646 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z840 65),(R Z4739 u76 76),(R Z7739 u28 28),(R u65 Z840 65)⟩,⟨Z1779,(R Z5214 u109 109),Z1779,Z1779⟩,⟨Z2680,Z5846,Z2680,Z2680⟩,⟨Z3620,(R Z6799 u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3915,Z6978,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1124,(R (R Z4871 u76 76) u107 107),Z1124,Z1124⟩,⟨(R u71 Z2019 71),Z5427,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),(R Z6194 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4175 u20 20) u84 84),(R Z7178 u28 28),(R u7 Z340 7)⟩,⟨Z1391,(R (R Z5059 u20 20) u84 84),Z1391,Z1391⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z5609 u106 106) u109 109),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3246,Z6486,Z3246,Z3246⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4513 u106 106),(R Z7548 u99 99),(R (R Z572 u16 16) u28 28)⟩,⟨Z1637,(R (R Z5133 u20 20) u84 84),Z1637,Z1637⟩,⟨Z2576,(R (R Z5762 u106 106) u109 109),Z2576,Z2576⟩,⟨Z3446,Z6700,Z3446,Z3446⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z4761 u20 20) u76 76) u84 84),(R (R Z7759 u28 28) u104 104),(R Z885 u20 20)⟩,⟨Z1829,(R Z5270 u106 106),Z1829,Z1829⟩,⟨(R (R Z2743 u54 54) u61 61),Z5980,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3670,(R Z6832 u99 99),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,Z6861,(R u1 Z18 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z4794 u76 76) u90 90),Z7813,(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1870 u104 104),(R (R Z5317 u90 90) u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2825,Z6026,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4018 u76 76) u109 109),Z7037,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,(R (R (R Z4912 u20 20) u84 84) u107 107),Z1222,Z1222⟩,⟨(R u46 Z2143 46),(R Z5474 u107 107),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z3048 121),Z6284,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4275 u90 90) u106 106),(R Z7254 u28 28),(R u65 Z424 65)⟩,⟨Z1487,(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),Z1487,Z1487⟩,⟨Z2402,(R (R Z5663 u106 106) u107 107),Z2402,Z2402⟩,⟨Z3319,(R (R Z6544 u28 28) u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4590 u107 107) u109 109),(R Z7633 u28 28),(R u80 Z680 80)⟩,⟨(R u65 Z1692 65),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,(R (R Z5791 u107 107) u109 109),Z2619,Z2619⟩,⟨Z3531,Z6734,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,Z6888,(R u65 Z34 65)⟩,⟨Z1067,(R Z4825 u76 76),Z1067,Z1067⟩,⟨Z1924,(R Z5372 u90 90),Z1924,Z1924⟩,⟨(R (R Z2873 u87 87) u120 120),(R Z6082 u104 104),(R (R Z2873 u87 87) u120 120),(R (R Z2873 u87 87) u120 120)⟩⟩,⟨⟨Z290,(R Z4091 u109 109),(R Z7123 u104 104),Z290⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z4943 u90 90) u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2213,(R Z5511 u106 106),Z2213,Z2213⟩,⟨Z3117,Z6398,Z3117,Z3117⟩⟩,⟨⟨Z461,(R Z4339 u109 109),(R Z7313 u99 99),Z461⟩,⟨Z1557,(R (R Z5097 u20 20) u84 84),Z1557,Z1557⟩,⟨(R (R Z2451 u79 79) u109 109),Z5693,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3357,Z6594,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z804 80),(R Z4648 u109 109),(R Z7705 u99 99),(R u80 Z804 80)⟩,⟨Z1750,(R (R Z5181 u20 20) u84 84),Z1750,Z1750⟩,⟨Z2661,(R Z5821 u109 109),Z2661,Z2661⟩,⟨Z3593,(R Z6757 u99 99),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R Z6910 u99 99),(R u65 Z66 65)⟩,⟨Z1105,(R Z4858 u76 76),Z1105,Z1105⟩,⟨Z1977,(R (R Z5395 u90 90) u109 109),Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z6148,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4142 u20 20) u84 84),(R Z7154 u99 99),(R u7 Z316 7)⟩,⟨Z1375,(R Z5014 u106 106),Z1375,Z1375⟩,⟨Z2257,(R Z5560 u109 109),Z2257,Z2257⟩,⟨(R u126 Z3206 126),Z6440,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z519,Z4471,Z7510,Z519⟩,⟨Z1592,(R (R (R Z5119 u20 20) u84 84) u109 109),Z1592,Z1592⟩,⟨(R u57 Z2518 57),(R Z5728 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3417,(R Z6656 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z849 65),(R Z4745 u76 76),(R (R Z7743 u28 28) u104 104),(R u65 Z849 65)⟩,⟨Z1791,(R Z5227 u109 109),Z1791,Z1791⟩,⟨Z2700,Z5864,Z2700,Z2700⟩,⟨Z3641,(R Z6811 u99 99),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z159,(R Z3975 u76 76),Z6986,Z159⟩,⟨Z1128,(R (R Z4876 u76 76) u109 109),Z1128,Z1128⟩,⟨(R u56 Z2042 56),Z5436,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2964 121),(R Z6208 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4184 u20 20) u84 84),(R Z7208 u99 99),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5063 u20 20) u84 84) u106 106),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u46 Z2302 46),(R Z5616 u106 106),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3256,Z6500,Z3256,Z3256⟩⟩,⟨⟨Z615,(R Z4521 u109 109),(R Z7578 u28 28),Z615⟩,⟨(R u80 Z1642 80),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5767 u106 106) u109 109),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3491,Z6712,Z3491,Z3491⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4767 u20 20) u76 76) u84 84),(R Z7763 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨Z1833,(R Z5275 u106 106),Z1833,Z1833⟩,⟨Z2755,(R Z5990 u28 28),Z2755,Z2755⟩,⟨Z3696,(R Z6839 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R Z6866 u99 99),(R u65 Z22 65)⟩,⟨Z1023,(R Z4800 u76 76),(R (R Z7825 u99 99) u104 104),Z1023⟩,⟨Z1893,(R Z5321 u90 90),Z1893,Z1893⟩,⟨(R u56 Z2830 56),Z6036,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4042 u76 76),(R Z7048 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z4917 u20 20) u84 84),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u46 Z2154 46),(R Z5482 u109 109),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3071,Z6356,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4283 u90 90) u109 109),Z7261,(R u65 Z431 65)⟩,⟨Z1497,(R (R (R Z5084 u20 20) u84 84) u90 90),Z1497,Z1497⟩,⟨Z2408,(R Z5668 u106 106),Z2408,Z2408⟩,⟨Z3325,(R Z6554 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z690 80),(R Z4614 u107 107),(R Z7650 u28 28),(R u80 Z690 80)⟩,⟨(R u65 Z1704 65),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R Z5796 u107 107),Z2632,Z2632⟩,⟨Z3547,Z6739,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,Z6892,(R u1 Z38 1)⟩,⟨Z1074,(R Z4832 u76 76),Z1074,Z1074⟩,⟨(R u46 Z1929 46),(R (R Z5376 u90 90) u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R Z2877 u87 87),Z6100,(R Z2877 u87 87),(R Z2877 u87 87)⟩⟩,⟨⟨Z294,Z4119,(R Z7129 u28 28),Z294⟩,⟨Z1341,(R Z4950 u90 90),Z1341,Z1341⟩,⟨Z2245,Z5527,Z2245,Z2245⟩,⟨Z3121,Z6406,Z3121,Z3121⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4380,Z7337,(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1564,(R (R Z5103 u20 20) u84 84),Z1564,Z1564⟩,⟨(R u46 Z2455 46),Z5701,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3375,(R Z6610 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),Z4679,(R Z7716 u99 99),(R u80 (R Z808 u79 79) 80)⟩,⟨(R Z1759 u106 106),(R (R Z5186 u20 20) u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2665 u99 99),(R Z5827 u109 109),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3610,Z6767,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,Z6957,(R u65 Z70 65)⟩,⟨Z1109,(R (R Z4862 u76 76) u106 106),Z1109,Z1109⟩,⟨(R u7 Z1987 7),(R Z5410 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z6162,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4152 u20 20) u84 84) u106 106),Z7159,(R u71 Z322 71)⟩,⟨Z1379,(R Z5019 u106 106),Z1379,Z1379⟩,⟨Z2261,Z5577,Z2261,Z2261⟩,⟨Z3231,Z6452,Z3231,Z3231⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z4482 u109 109),Z7518,(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R (R Z1604 u79 79) u87 87),(R (R Z5123 u20 20) u84 84),(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨(R u121 Z2541 121),(R (R (R Z5753 u106 106) u107 107) u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3427,Z6672,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4751 u20 20) u76 76) u84 84),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u65 Z856 65)⟩,⟨Z1821,(R Z5239 u109 109),Z1821,Z1821⟩,⟨(R (R Z2715 u84 84) u120 120),Z5956,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3647,Z6818,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z3986 u76 76) u90 90),(R Z6993 u28 28),(R Z165 u20 20)⟩,⟨(R u7 Z1139 7),(R Z4887 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,(R Z5454 u106 106),Z2052,Z2052⟩,⟨(R u57 Z3019 57),Z6224,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4211,(R Z7222 u104 104),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5067 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5625 u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3260,Z6510,Z3260,Z3260⟩⟩,⟨⟨Z623,Z4539,(R Z7591 u28 28),Z623⟩,⟨(R u80 Z1649 80),(R (R Z5143 u20 20) u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2592,(R Z5773 u106 106),Z2592,Z2592⟩,⟨Z3501,Z6718,Z3501,Z3501⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4775 u76 76) u107 107),(R Z7767 u28 28),(R Z915 u90 90)⟩,⟨Z1837,(R Z5283 u107 107),Z1837,Z1837⟩,⟨Z2764,Z6000,Z2764,Z2764⟩,⟨Z3716,(R (R Z6843 u28 28) u104 104),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36939 ok36939)
