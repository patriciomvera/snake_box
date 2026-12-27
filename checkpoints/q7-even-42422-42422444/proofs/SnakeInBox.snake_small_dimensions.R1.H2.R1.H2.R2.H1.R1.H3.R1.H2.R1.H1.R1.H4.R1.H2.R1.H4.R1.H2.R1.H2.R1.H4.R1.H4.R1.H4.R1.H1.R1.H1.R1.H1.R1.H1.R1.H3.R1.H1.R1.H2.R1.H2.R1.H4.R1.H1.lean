import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s33565 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375457) (lf 7453250308979743342630) (lf 90117)) (node (lf 1035927981061849222) (lf 123151745384476) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 954865381221695546) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040878283) (lf 101164465766412) (lf 16040878283) (lf 16040878283))) (node (node (lf 81000834017446539126980612) (lf 119856096296988) (lf 909834889216999492) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 981894675969933352) (lf 16040452263) (lf 16040452263)) (node (lf 101553310987325458780586000) (lf 981901273039798348) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007253) (lf 7969741118750436147220) (lf 2007253) (lf 2007253))) (node (node (lf 14228299922) (lf 17046757502) (lf 14228299922) (lf 14228299922)) (node (lf 1531963) (lf 1144008871808434220) (lf 1531963) (lf 1531963)) (node (lf 66526963769417) (lf 972858891627593748) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 7453232285785140805654) (lf 3211529) (lf 3211529))) (node (node (lf 12819112095) (lf 1026943869671735392) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421857) (lf 126458065109076) (lf 106115691421857) (lf 106115691421857)) (node (lf 12986944728738600517664) (lf 1103512765085892696) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522871) (lf 7231862355198526914592) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335431) (lf 3244399) (lf 7674728331454972461094) (lf 1335431)) (node (lf 11745468587) (lf 1144050653250650140) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013061) (lf 8043681241621995257920) (lf 119311039013061) (lf 119311039013061)) (node (lf 1648386740299874350) (lf 828744804740546580) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1302667) (lf 9060401192) (lf 7453376422963449479230) (lf 1302667)) (node (lf 11879686289) (lf 1144030862041055272) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 1008922871206690900) (lf 14698569923) (lf 14698569923)) (node (lf 17114783927) (lf 7453340371076686266388) (lf 17114783927) (lf 17114783927))) (node (node (lf 188437) (lf 102259682131979) (lf 188437) (lf 188437)) (node (lf 846779546229620890) (lf 12214517814) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 52232909840411) (lf 1103473179177041956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 936849887629803542) (lf 3195157) (lf 3195157))) (node (node (lf 123708011454609) (lf 126450682626076) (lf 123708011454609) (lf 123708011454609)) (node (lf 6644342851) (lf 139653010145376) (lf 6644342851) (lf 6644342851)) (node (lf 15504023779) (lf 666609716973174796) (lf 15504023779) (lf 15504023779)) (node (lf 3506497) (lf 936849888300892192) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 7674728333653995716650) (lf 4630618117)) (node (lf 11068532859376786292748) (lf 12482723880) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535388921869) (lf 1144019866924793920) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958097) (lf 7305604288900155785236) (lf 1958097) (lf 1958097))) (node (node (lf 401425) (lf 12214255627) (lf 972886377472131142) (lf 401425)) (node (lf 11437512784544503578662) (lf 102266124582956) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510330671253) (lf 1035951066443415638) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007725) (lf 972858889681436692) (lf 1007725) (lf 1007725))) (node (node (lf 85232590957989897410068490) (lf 981894679258415176) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251527134608588390430) (lf 136351925076026) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6241869901) (lf 1103490771497566246) (lf 6241869901) (lf 6241869901)) (node (lf 3522845) (lf 8781559988681230073878) (lf 3522845) (lf 3522845))) (node (node (lf 12013838499) (lf 704540) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 864791189114060854) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099004218327990436) (lf 828747003226963980) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490121) (lf 7969930276531855818784) (lf 3490121) (lf 3490121)))) (node (node (node (lf 106507) (lf 1105931) (lf 7969876242132420296752) (lf 106507)) (node (lf 4228259887) (lf 1035927976698888232) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 8486457146985404858440) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 6272631656766815633428) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 704523) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 9371765739143089799212) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 9372063008604333998182) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114775742) (lf 7453205264187376533526) (lf 17114775742) (lf 17114775742))) (node (node (lf 10478164982626875817996) (lf 1008922874092453972) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 140200551833775) (lf 125357748158536) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701911) (lf 134704671424600) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244331) (lf 828755800259641370) (lf 3244331) (lf 3244331))) (node (node (lf 125355869642914) (lf 1144016568389681180) (lf 125355869642914) (lf 125355869642914)) (node (lf 56629748359235) (lf 1144014369366655030) (lf 56629748359235) (lf 56629748359235)) (node (lf 16577781927) (lf 7969714092754625363980) (lf 16577781927) (lf 16577781927)) (node (lf 3391829) (lf 882806693040783396) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 7674638259462424887334) (lf 286731)) (node (lf 2751782949) (lf 981901273039798300) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 8486457139288823463994) (lf 5436416071) (lf 5436416071)) (node (lf 15973761226) (lf 891789698342109196) (lf 15973761226) (lf 15973761226))) (node (node (lf 774698310208405636) (lf 125353654517788) (lf 909835988728627270) (lf 774698310208405636)) (node (lf 35737416622121) (lf 116553870311464) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101206735) (lf 119852807929932) (lf 15101206735) (lf 15101206735)) (node (lf 8121147479) (lf 7305703368091958116372) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 100060658843659) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957843482) (lf 1144008871808516140) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709622493385) (lf 134702523662358) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178765) (lf 6494019608349008805910) (lf 3178765) (lf 3178765))) (node (node (lf 855771900802187414) (lf 1144039658134208523) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115557171377) (lf 15033172054) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709890961569) (lf 5903624713299868942348) (lf 123709890961569) (lf 123709890961569)) (node (lf 3506491) (lf 828753601639006240) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3342703) (lf 891803991993270310) (lf 1597579)) (node (lf 12550758563) (lf 864785690750451752) (lf 12550758563) (lf 12550758563)) (node (lf 972891882211819716) (lf 954868679756578880) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2089199) (lf 7453160227091591118868) (lf 2089199) (lf 2089199))) (node (node (lf 1433735) (lf 126453166161960) (lf 909831584642318398) (lf 1433735)) (node (lf 3959873587) (lf 136347495612456) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632900) (lf 9371927890719907987540) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988264583256) (lf 7674728321559367811092) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5972959253) (lf 1026922976333217803) (lf 5972959253) (lf 5972959253)) (node (lf 12953559213) (lf 126456051843126) (lf 12953559213) (lf 12953559213)) (node (lf 104576584816600607743361050) (lf 101166076616740) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326231) (lf 7305766419586253045782) (lf 3326231) (lf 3326231))) (node (node (lf 1008911880453079184) (lf 837764092583575580) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161584323) (lf 136354877866086) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 6051207673089068548108) (lf 1892579) (lf 1892579)) (node (lf 3195205) (lf 7453340377673756033056) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 909820589526040618) (lf 11074183301)) (node (lf 103915728511147) (lf 14227767336) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 9371954901322555981888) (lf 44535388872717) (lf 44535388872717)) (node (lf 15973613744) (lf 693635712783958036) (lf 15973613744) (lf 15973613744))) (node (node (lf 5436219409) (lf 12483387450) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091763) (lf 116559775957036) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002017000365523092) (lf 1144040757645852758) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 7231817313704694988822) (lf 2007261) (lf 2007261))) (node (node (lf 981871590588432522) (lf 1035937874518523976) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691405471) (lf 116561118134336) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321693) (lf 101166479269930) (lf 6510321693) (lf 6510321693)) (node (lf 3195173) (lf 6125039693076896153626) (lf 3195173) (lf 3195173))) (node (node (lf 15235080355) (lf 15435874332) (lf 15235080355) (lf 15235080355)) (node (lf 125908377215173) (lf 8265006136212335362102) (lf 125908377215173) (lf 125908377215173)) (node (lf 65427854647335) (lf 7453178237092054122508) (lf 65427854647335) (lf 65427854647335)) (node (lf 3293515) (lf 7305658340891777351716) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1155211) (lf 1138716) (lf 891809489551409200) (lf 1155211)) (node (lf 7449468971) (lf 1008908577555300392) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 1035937872303800392) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 7231862348601457147924) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 15033491552) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 9371783753541599313964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 792710508083281932) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195139) (lf 6125057705276382412822) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 123154631229526) (lf 2214846491) (lf 2214846491)) (node (lf 9371810785588751548574) (lf 14227767372) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 69825364451415) (lf 1103490773510832196) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391789) (lf 882806692369694746) (lf 3391789) (lf 3391789))) (node (node (lf 125355869642884) (lf 105558888153116) (lf 125355869642884) (lf 125355869642884)) (node (lf 56630151012419) (lf 9371981917422762115126) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407143297191) (lf 7453232280287582666764) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359063) (lf 972878685588357156) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548899) (lf 3424613) (lf 891813892429758502) (lf 548899)) (node (lf 1400875) (lf 123151745466396) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 9371927876426256826426) (lf 5973286981) (lf 5973286981)) (node (lf 130857051963562) (lf 7969930265536739541004) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 647199) (lf 327691) (lf 936859785516154954) (lf 647199)) (node (lf 11215841098488869093392) (lf 125351037075496) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008921229322158224) (lf 1008926169741606988) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800631) (lf 855785094202769428) (lf 8523800631) (lf 8523800631))) (node (node (lf 5838921751) (lf 100064886964278) (lf 5838921751) (lf 5838921751)) (node (lf 103916399583387) (lf 9150611975841031946284) (lf 103916399583387) (lf 103916399583387)) (node (lf 1117015867454554312) (lf 1103496267982045206) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293453) (lf 7305703369191469744150) (lf 3293453) (lf 3293453))) (node (node (lf 4362346525) (lf 94560953106460) (lf 4362346525) (lf 4362346525)) (node (lf 869299194305118384) (lf 17046683734) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709823844512) (lf 6493920523659648335884) (lf 123709823844512) (lf 123709823844512)) (node (lf 3277119) (lf 747685505382268960) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7969930279830390702118) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 94563771711528) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175202411205714526218) (lf 1144019866924712000) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040911023) (lf 8781325800401094754324) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695919) (lf 11543863340) (lf 7969885260326791331908) (lf 1695919)) (node (lf 12282388643) (lf 1026943867054456872) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530437) (lf 9371954912317672259668) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130777) (lf 7674737328758622568468) (lf 16712130777) (lf 16712130777))) (node (node (lf 1269787) (lf 105562176667712) (lf 1269787) (lf 1269787)) (node (lf 35738356244527) (lf 109963645616186) (lf 35738356244527) (lf 35738356244527)) (node (lf 120960977617098) (lf 1103496268921569316) (lf 120960977617098) (lf 120960977617098)) (node (lf 3244315) (lf 7453367393773962166294) (lf 3244315) (lf 3244315))) (node (node (lf 2617548835) (lf 1035922479140667420) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 837769591349788726) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418382426180) (lf 7231799293808627335180) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211591) (lf 7969876233336327274528) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 3539325) (lf 891813893100847152) (lf 1368199)) (node (lf 846773498580123812) (lf 15301640232) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 100344827885064449117683724) (lf 109956934762568) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 974899) (lf 7010483405318030360596) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 13422362635) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091735) (lf 125355869110316) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 9150593986731289870426) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 6051252714582900473878) (lf 2089087) (lf 2089087))) (node (node (lf 18143888236565) (lf 119856096297036) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117047) (lf 125357211287616) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305051) (lf 1103489672657010736) (lf 15101305051) (lf 15101305051)) (node (lf 3211559) (lf 7305631313796454940698) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 864791188308672540) (lf 1351717) (lf 1351717)) (node (lf 954873085387358340) (lf 8043681236124437119030) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13208400242012120989734) (lf 6051252709085342334988) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490125) (lf 828755800930730020) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1155085) (lf 109960223064092) (lf 882809992917844030) (lf 1155085)) (node (lf 11879702699) (lf 1008911876090232872) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 8486484168583169130568) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 7969732111551181389844) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 15301640203) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 7822320301741961707564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401673) (lf 1103469879568367636) (lf 5973401673) (lf 5973401673)) (node (lf 3293443) (lf 7010501420816051503126) (lf 3293443) (lf 3293443))) (node (node (lf 2080595991) (lf 136348502523990) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 15301640268) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424664121374) (lf 1103500669249847366) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211569) (lf 972878684917268506) (lf 3211569) (lf 3211569))) (node (node (lf 56628540153895) (lf 109956934729756) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736550504854511682) (lf 7822284280641524072506) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2040039) (lf 828759097855049740) (lf 2040039) (lf 2040039)) (node (lf 3539287) (lf 855774095462613028) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 101166210596902) (lf 1204357)) (node (lf 10994466657705893576714) (lf 1026943867054456860) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13490512069) (lf 9372062984415078187066) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 6051207677487115059220) (lf 1957999) (lf 1957999))) (node (node (lf 1187975) (lf 102263909990440) (lf 118759604600920) (lf 1187975)) (node (lf 11879702701) (lf 116554004594728) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 1035953265466703948) (lf 6107619411) (lf 6107619411)) (node (lf 17114800375) (lf 936849887495585812) (lf 17114800375) (lf 17114800375))) (node (node (lf 100065692762246) (lf 1026920779927552054) (lf 100065692762246) (lf 100065692762246)) (node (lf 102816351084699) (lf 105565330604086) (lf 102816351084699) (lf 102816351084699)) (node (lf 136354476007624) (lf 134702523744288) (lf 136354476007624) (lf 136354476007624)) (node (lf 3244303) (lf 855785094336987158) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293661) (lf 5100601372) (lf 53330676293661) (lf 53330676293661)) (node (lf 869298094524989600) (lf 139652607492186) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1859683) (lf 7305577262904345001996) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 855785095008075808) (lf 3375425) (lf 3375425)))) (node (node (node (lf 303109) (lf 3449251) (lf 909828291207708714) (lf 303109)) (node (lf 59926672416781) (lf 1035922479140667432) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698537163) (lf 9371900858127027437632) (lf 14698537163) (lf 14698537163)) (node (lf 16040911055) (lf 6493947549655459119124) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731789) (lf 981879286095626284) (lf 972885277960503364) (lf 2214731789)) (node (lf 837769598262853778) (lf 1117019159478976552) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 117112149942421) (lf 1026940568519524438) (lf 117112149942421) (lf 117112149942421)) (node (lf 1121531563521802424) (lf 7674755343157132083220) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 50031738740763) (lf 1144019866924613643) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956063) (lf 119859250413626) (lf 69823350956063) (lf 69823350956063)) (node (lf 120410617757850) (lf 1103478676869480486) (lf 120410617757850) (lf 120410617757850)) (node (lf 3375389) (lf 7969885235038023893014) (lf 3375389) (lf 3375389))) (node (node (lf 6644097059) (lf 12885426204) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 8264979114614571089974) (lf 1613893) (lf 1613893)) (node (lf 13134604257418382180388) (lf 7969669056758351577100) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3342663) (lf 7969885240535582031904) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598033) (lf 3441023) (lf 1071957878195994672) (lf 598033)) (node (lf 846773498580074636) (lf 837769590141796392) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 1117002666804346952) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 7674566191972782178324) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 14228185172) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 6863008545114027376684) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641372183) (lf 9371972933313251541088) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902398014) (lf 828750302432985110) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18143888187405) (lf 139647305891916) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309471) (lf 116561655005256) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690034775) (lf 134701986332720) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326247) (lf 828752501724708890) (lf 3326247) (lf 3326247))) (node (node (lf 88255274378863047984037892) (lf 1116992771199516700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276696404100) (lf 1116992771199696950) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16577847527) (lf 7231844329804901122060) (lf 16577847527) (lf 16577847527)) (node (lf 3244369) (lf 7453277329477995986980) (lf 3244369) (lf 3244369)))) (node (node (node (lf 42334217674757) (lf 9328754716) (lf 972881985465417790) (lf 42334217674757)) (node (lf 11745452199) (lf 1144019866924613672) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 9150611991234194735176) (lf 16040714439) (lf 16040714439)) (node (lf 958565) (lf 828753600833699860) (lf 958565) (lf 958565))) (node (node (lf 5704425477) (lf 15436177510) (lf 5704425477) (lf 5704425477)) (node (lf 136352328261814) (lf 94563771973676) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510288981) (lf 1103478675661520916) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 6494001593950499291158) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 1008926172627337306) (lf 6375596055) (lf 6375596055)) (node (lf 1441187619047604256) (lf 14227783764) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690018385) (lf 1103500669920936016) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359031) (lf 6125057710773940551712) (lf 3359031) (lf 3359031))) (node (node (lf 10847144912193109426215) (lf 1144024264971190300) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1035937878814244998) (lf 9150449853951027707962) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876169) (lf 891813890684928012) (lf 1876169) (lf 1876169)) (node (lf 3162463) (lf 7969930278730879074340) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 828759099599880230) (lf 286725)) (node (lf 1035927981531652230) (lf 125351037075484) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964805) (lf 1116994970222952506) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040878251) (lf 7453340366678639755276) (lf 16040878251) (lf 16040878251))) (node (node (lf 95117487743109) (lf 123151744991243) (lf 936856486981271620) (lf 95117487743109)) (node (lf 16040583343) (lf 1026930672914726952) (lf 16040583343) (lf 16040583343)) (node (lf 12396576851988690042896) (lf 1008922871206674508) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023543) (lf 6494019607249497178132) (lf 2023543) (lf 2023543))) (node (node (lf 116558232961156) (lf 17046683659) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576050203) (lf 1008900880974135340) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288969) (lf 720658411603361814) (lf 6510288969) (lf 6510288969)) (node (lf 3227913) (lf 7674593214670058078230) (lf 3227913) (lf 3227913))) (node (node (lf 10671579287) (lf 1035951068658057312) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 136353669906516) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738332016672) (lf 1071975466825269336) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3359035) (lf 7969732118148251156512) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3260783) (lf 7969876236634862157862) (lf 1597575)) (node (lf 11611234467) (lf 11543085096) (lf 11611234467) (lf 11611234467)) (node (lf 14027399365) (lf 8265042170506912530496) (lf 14027399365) (lf 14027399365)) (node (lf 13503584176538181550126) (lf 7010438369321756573716) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433739) (lf 5771689995) (lf 7969885257028256448574) (lf 1433739)) (node (lf 12953460881) (lf 123151745466408) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 1117009263874195540) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 855765299369590804) (lf 16577781943) (lf 16577781943))) (node (node (lf 270359) (lf 102263910137914) (lf 270359) (lf 270359)) (node (lf 855786745484361882) (lf 119858981978166) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825608357357961290) (lf 1103475378200330276) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227927) (lf 972878684648833046) (lf 3227927) (lf 3227927))) (node (node (lf 105563922088080) (lf 136347495235612) (lf 105563922088080) (lf 105563922088080)) (node (lf 5033746499) (lf 126459138850916) (lf 5033746499) (lf 5033746499)) (node (lf 1876195) (lf 8781316788803793485836) (lf 1876195) (lf 1876195)) (node (lf 3522881) (lf 972878685319921696) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 7453376411968333201450) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 12885426216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 42336231399437) (lf 9371927879724791709760) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958065) (lf 7453178241490100633620) (lf 1958065) (lf 1958065))) (node (node (lf 663569) (lf 12214951990) (lf 8781623065464292442182) (lf 663569)) (node (lf 11437512784544503578646) (lf 105564659515436) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002018649834406084) (lf 1117015860944044118) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007709) (lf 5903651740395191353366) (lf 1007709) (lf 1007709))) (node (node (lf 120409073901723) (lf 1008916276754251848) (lf 120409073901723) (lf 120409073901723)) (node (lf 96114251522628260181950494) (lf 139650460008506) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6241869853) (lf 1103500667102363686) (lf 6241869853) (lf 6241869853)) (node (lf 3178785) (lf 7969930271034297679894) (lf 3178785) (lf 3178785))) (node (node (lf 15235063971) (lf 14630469660) (lf 15235063971) (lf 15235063971)) (node (lf 97926090784102505085681668) (lf 7822284278442500816950) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 7010456379322219577356) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 972865486751203360) (lf 3162443) (lf 3162443)))) (node (node (node (lf 221195) (lf 94567328481308) (lf 7453376415266868084784) (lf 221195)) (node (lf 7449485359) (lf 1144014369366392872) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 9150539933640156676168) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 6493992585651732906004) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 1138774) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 7084387488397454164012) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106603593) (lf 1103463281961631756) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114710206) (lf 7674566193072293806102) (lf 17114710206) (lf 17114710206))) (node (node (lf 10478164980977407000588) (lf 1026937272601968724) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200551833759) (lf 126457259802696) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690001951) (lf 12349038686) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260715) (lf 7453250302382673575962) (lf 3260715) (lf 3260715))) (node (node (lf 1026915284114751620) (lf 900825483422728220) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 47834058006599) (lf 9371927874227233570870) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 828752500785184780) (lf 15503777959) (lf 15503777959)) (node (lf 3424597) (lf 891813892295540772) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548875) (lf 3539297) (lf 7969786164642314584102) (lf 548875)) (node (lf 3288670247) (lf 1008922871206674460) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 9371900854828492554298) (lf 5973286983) (lf 5973286983)) (node (lf 15973761194) (lf 7674755338759085572108) (lf 15973761194) (lf 15973761194))) (node (node (lf 94567664820362) (lf 136348502523932) (lf 936857586492899398) (lf 94567664820362)) (node (lf 35737416605737) (lf 5771984936) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206729) (lf 123151745466444) (lf 15101206729) (lf 15101206729)) (node (lf 8121147447) (lf 7453277320681902964756) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838659603) (lf 100064886882358) (lf 5838659603) (lf 5838659603)) (node (lf 11585104749883086422042) (lf 9150566939844758159404) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136904298930389) (lf 101165137092630) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195149) (lf 7453250300183650320406) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 1144039659006836836) (lf 1318945) (lf 1318945)) (node (lf 106115557171361) (lf 15301640278) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709890896033) (lf 6051198665889813790732) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522875) (lf 7305658338692754096160) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3482023) (lf 7674755353052736733222) (lf 1335443)) (node (lf 6862972516324592599178) (lf 900814488306286632) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 105558888251456) (lf 1663051) (lf 1663051)) (node (lf 1958095) (lf 7674521155976508391444) (lf 1958095) (lf 1958095))) (node (node (lf 1695879) (lf 136348502523944) (lf 7969930293024530235454) (lf 1695879)) (node (lf 3959840803) (lf 1008926169741606952) (lf 3959840803) (lf 3959840803)) (node (lf 102762974726248130400632852) (lf 8412724220483030745172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 206716307161204) (lf 7969876226739257507860) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 729109) (lf 1026922978950807610) (lf 729109) (lf 729109)) (node (lf 105565801365676) (lf 136351656640566) (lf 105565801365676) (lf 105565801365676)) (node (lf 121510733439179) (lf 1103486373316771876) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522841) (lf 7453340372176197894166) (lf 3522841) (lf 3522841))) (node (node (lf 1008911880453079184) (lf 900814488306286620) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235326147) (lf 139653412798566) (lf 15235326147) (lf 15235326147)) (node (lf 1859779) (lf 6124994649384040972300) (lf 1859779) (lf 1859779)) (node (lf 3227973) (lf 7969849211738563002400) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 8781559999676346351658) (lf 13221666949)) (node (lf 97318390292621) (lf 704552) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162573) (lf 9371972915721065496640) (lf 59928820162573) (lf 59928820162573)) (node (lf 1007735) (lf 6051252713483388846100) (lf 1007735) (lf 1007735))) (node (node (lf 10805715085) (lf 12886007872) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 11543429164) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834291348) (lf 1144050653250650198) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007229) (lf 7453178242589612261398) (lf 2007229) (lf 2007229))) (node (node (lf 981886983952621706) (lf 1144024265575612488) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 140200686117051) (lf 12885606464) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241820749) (lf 909820591069544490) (lf 6241820749) (lf 6241820749)) (node (lf 3227941) (lf 828750302701420570) (lf 3227941) (lf 3227941))) (node (node (lf 12013887651) (lf 16643981340) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853765) (lf 9150449851752004452406) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400242012121219142) (lf 7674539165976971395084) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342667) (lf 7453232293481722200100) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1269899) (lf 100064886702108) (lf 7969903263730184568880) (lf 1269899)) (node (lf 4228243495) (lf 1144016568389681192) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 1117002666804428872) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 7305649324896429572116) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 15033171979) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 8412580083304722071596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 101164466003980) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 6272631657866327261206) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 125351037157387) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588751483038) (lf 704588) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825364451407) (lf 1103500669115629636) (lf 69825364451407) (lf 69825364451407)) (node (lf 3457325) (lf 891813891624452122) (lf 3457325) (lf 3457325))) (node (node (lf 1368103) (lf 1035933474257109020) (lf 1368103) (lf 1368103)) (node (lf 12027664488512367419458) (lf 9372062982216054931510) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 9076870067985174806694) (lf 7969741114352389636108) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408215) (lf 101166076379172) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 9518817198302440800260) (lf 3457381) (lf 909828290939273254) (lf 9518817198302440800260)) (node (lf 32438747504683) (lf 136347495612444) (lf 32438747504683) (lf 32438747504683)) (node (lf 5973352521) (lf 8412724206189379584058) (lf 5973352521) (lf 5973352521)) (node (lf 7315693645) (lf 972854491634925580) (lf 7315693645) (lf 7315693645))) (node (node (lf 647215) (lf 1138728) (lf 972891881070067792) (lf 647215)) (node (lf 11215908654132681342992) (lf 126450682921000) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 1117012562409111628) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 882806691967041556) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777044239291965458) (lf 981884783653765174) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 105015911276715) (lf 9371972904725949218860) (lf 105015911276715) (lf 105015911276715)) (node (lf 123159866671304) (lf 1103500666028621846) (lf 123159866671304) (lf 123159866671304)) (node (lf 3326221) (lf 7453277321781414592534) (lf 3326221) (lf 3326221))) (node (node (lf 6509830173) (lf 327708) (lf 6509830173) (lf 6509830173)) (node (lf 869299194305118368) (lf 123159932829786) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123709823778976) (lf 828743704692031500) (lf 123709823778976) (lf 123709823778976)) (node (lf 3309887) (lf 7453250305681208459296) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1089541) (lf 3375481) (lf 972868785286086694) (lf 1089541)) (node (lf 24741897609229) (lf 981879282806915112) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175256455500821782538) (lf 954868679890862144) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 17114718415) (lf 6051225691885624573972) (lf 17114718415) (lf 17114718415))) (node (node (lf 7600842271574581133446) (lf 837764098019508268) (lf 891820484667686980) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 1035951066443415592) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530389) (lf 9150611997831264501844) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130745) (lf 7969885233938512265236) (lf 16712130745) (lf 16712130745))) (node (node (lf 50029859676187) (lf 105558888153099) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738356244511) (lf 12482871354) (lf 35738356244511) (lf 35738356244511)) (node (lf 120960977617050) (lf 936838890701586468) (lf 120960977617050) (lf 120960977617050)) (node (lf 3277083) (lf 7674728322658879438870) (lf 3277083) (lf 3277083))) (node (node (lf 2885984291) (lf 1116987273641295900) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 7822257256844736544822) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382426148) (lf 7305586270103599759372) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3227975) (lf 882793494203629600) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1630343) (lf 3359103) (lf 909828291610361904) (lf 1630343)) (node (lf 792728653582860428) (lf 15435874344) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827939109294114947084) (lf 981894675969966152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1007715) (lf 7231844334202947633172) (lf 1007715) (lf 1007715))) (node (node (lf 14027071633) (lf 13422911560) (lf 14027071633) (lf 14027071633)) (node (lf 135802505339063) (lf 126455380754476) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232641470535) (lf 9371972930014716657754) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826438225983) (lf 6125039690877872898070) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888236557) (lf 123151745384459) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117039) (lf 136352327729216) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832853205) (lf 1103490772168654896) (lf 14832853205) (lf 14832853205)) (node (lf 3227943) (lf 7453205266386399789082) (lf 3227943) (lf 3227943))) (node (node (lf 55528357404707) (lf 100060658843676) (lf 55528357404707) (lf 55528357404707)) (node (lf 1026930679425286276) (lf 9150485880549023481910) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911075) (lf 6125039685380314759180) (lf 16040911075) (lf 16040911075)) (node (lf 3539277) (lf 7453250307880231714852) (lf 3539277) (lf 3539277)))) (node (node (node (lf 24740957921293) (lf 109955994845195) (lf 891817192172601406) (lf 24740957921293)) (node (lf 11879702695) (lf 1026926274868150312) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 9150566955237920948296) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 738671709057744916) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 15301959780) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 900814489246040108) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901719) (lf 1103472078591655956) (lf 8120901719) (lf 8120901719)) (node (lf 3318163) (lf 7305649325995941199894) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 139647037456470) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 15435874380) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658228184424395685918) (lf 972886379418288198) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244337) (lf 101165405290522) (lf 3244337) (lf 3244337))) (node (node (lf 10846928735012546469922) (lf 981894675969933340) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 127007486189767) (lf 864793388808405050) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892553) (lf 7453277316283856453644) (lf 1892553) (lf 1892553)) (node (lf 3359067) (lf 7674737337554715590692) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 1071957877524906022) (lf 1335429)) (node (lf 10994520702001000833034) (lf 1035951066443415580) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 119311039013063) (lf 900825483691229248) (lf 119311039013063) (lf 119311039013063)) (node (lf 69826438291535) (lf 6124994653782087483412) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302673) (lf 109960223064104) (lf 1071975470918910040) (lf 1302673)) (node (lf 12953460911) (lf 1026937269984591912) (lf 12953460911) (lf 12953460911)) (node (lf 14698586323) (lf 1117018059967332428) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 972878684514615316) (lf 16712130791) (lf 16712130791))) (node (node (lf 100066162565254) (lf 1116992772206690358) (lf 100066162565254) (lf 100066162565254)) (node (lf 855787295844221098) (lf 109963377180726) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1117015867454554312) (lf 101165808181280) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260687) (lf 882806692101259286) (lf 3260687) (lf 3260687))) (node (node (lf 6510092321) (lf 116553870016540) (lf 6510092321) (lf 6510092321)) (node (lf 1597507) (lf 125359358771296) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 7453151215494289850380) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 882806692772347936) (lf 3408193) (lf 3408193)))) (node (node (node (lf 565253) (lf 3473785) (lf 101166479032362) (lf 565253)) (node (lf 59926403915789) (lf 1116987273641295912) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698504387) (lf 1008911876090413120) (lf 14698504387) (lf 14698504387)) (node (lf 17114718415) (lf 828747003763834900) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473613) (lf 1008900883859898412) (lf 8781623064364780814404) (lf 3288473613)) (node (lf 1499191) (lf 1144040757645852712) (lf 1499191) (lf 1499191)) (node (lf 121510599237829) (lf 1035947767908483158) (lf 121510599237829) (lf 121510599237829)) (node (lf 1040507) (lf 909808494898135060) (lf 1040507) (lf 1040507))) (node (node (lf 85231410240267290920763402) (lf 109960491532360) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705591) (lf 123157785346106) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810525) (lf 134702523793446) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 891795195900248086) (lf 3391773) (lf 3391773))) (node (node (lf 6644129827) (lf 13422362652) (lf 6644129827) (lf 6644129827)) (node (lf 46734412161093) (lf 8412553067204515938358) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789637) (lf 6051225687487578062860) (lf 15369789637) (lf 15369789637)) (node (lf 3408201) (lf 891800693458386976) (lf 3408201) (lf 3408201)))) (node (node (node (lf 598057) (lf 3506559) (lf 7453340386469849055280) (lf 598057)) (node (lf 1433647) (lf 864791188308672552) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 1144024264971223112) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 7969714097152671875092) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 14227767307) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 7084369473998944649260) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215151174) (lf 9150621011627589025888) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310388927) (lf 7010483406417541988374) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 51129505521685) (lf 116554004594699) (lf 51129505521685) (lf 51129505521685)) (node (lf 140200551866551) (lf 13422477384) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690034767) (lf 104465953677374) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457321) (lf 7453223280784909303834) (lf 3457321) (lf 3457321))) (node (node (lf 125905692565667) (lf 1144014369366392860) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 9371900852629469298742) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 7305631306099873546252) (lf 16040911047) (lf 16040911047)) (node (lf 3293521) (lf 7969786163542802956324) (lf 3293521) (lf 3293521)))) (node (node (node (lf 42334217805837) (lf 116557561364508) (lf 104465953439806) (lf 42334217805837)) (node (lf 12819226795) (lf 109956263641128) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 9150620998433449492552) (lf 1712209) (lf 1712209)) (node (lf 958549) (lf 7305658332095684329492) (lf 958549) (lf 958549))) (node (node (lf 10182981046450943836164) (lf 16644104312) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16644513974) (lf 1008900880974053420) (lf 16644513974) (lf 16644513974)) (node (lf 66526426865737) (lf 134702523645972) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 828753600967917590) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 1144034160575987723) (lf 6375858207) (lf 6375858207)) (node (lf 175926222913568) (lf 119860995244116) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332689952801) (lf 972891876976427088) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 6493992592248802672672) (lf 3408183) (lf 3408183))) (node (node (lf 10847144912193109418018) (lf 116553870311452) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1035941177416278150) (lf 7822320309438543102010) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16711983305) (lf 909828289194442764) (lf 16711983305) (lf 16711983305)) (node (lf 3277151) (lf 972867685774458916) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 7305703377987562766374) (lf 548869)) (node (lf 8486322024707295297670) (lf 136347495530524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899528773) (lf 954865381355978810) (lf 4899528773) (lf 4899528773)) (node (lf 16040681643) (lf 7674728317161321299980) (lf 16040681643) (lf 16040681643))) (node (node (lf 774698310208405636) (lf 123154631229468) (lf 972885284000301124) (lf 774698310208405636)) (node (lf 1450033) (lf 1117002666804314152) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502259728) (lf 1117009263874179148) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 7453250299084138692628) (lf 8523817079) (lf 8523817079))) (node (node (lf 116558232961156) (lf 837769595577647158) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104751532957909034) (lf 1026915279752052780) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8120967257) (lf 720658412006014998) (lf 8120967257) (lf 8120967257)) (node (lf 3293449) (lf 7969741119849947774998) (lf 3293449) (lf 3293449))) (node (node (lf 12819095707) (lf 1117015860944044043) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389089) (lf 139652204838996) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944727638820388896) (lf 5534689831825006821388) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391803) (lf 738678306127511584) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3285391) (lf 7674737338654227218470) (lf 1204363)) (node (lf 12550774955) (lf 819749693805658152) (lf 12550774955) (lf 12550774955)) (node (lf 14564270277) (lf 9150485886046581620800) (lf 14564270277) (lf 14564270277)) (node (lf 13503584176538181550126) (lf 7231799298206673846292) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695883) (lf 123154362794024) (lf 7674755366246876266558) (lf 1695883)) (node (lf 864788446912544912) (lf 125351037157416) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 981901281160872082) (lf 1144030862041071700) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1144050661371723958) (lf 7305793440084505690132) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 729111) (lf 102260353220619) (lf 729111) (lf 729111)) (node (lf 12953559227) (lf 123157516910646) (lf 12953559227) (lf 12953559227)) (node (lf 104576584825608357357961242) (lf 1103478676735262756) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277079) (lf 101165136855062) (lf 3277079) (lf 3277079))) (node (node (lf 123156108132496) (lf 139646432772124) (lf 123156108132496) (lf 123156108132496)) (node (lf 13356277955) (lf 136354743648356) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 5682272791614206427148) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 101165807943712) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 7674755355251759988778) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 13422362664) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 51132458688525) (lf 8412724209487914467392) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040730801) (lf 7674539170375017906196) (lf 16040730801) (lf 16040730801))) (node (node (lf 3288604689) (lf 12483354682) (lf 972891875030270032) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 109962706092076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002018649834406036) (lf 1117018059967332438) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 893021) (lf 6125012669280108625942) (lf 893021) (lf 893021))) (node (node (lf 120409073868947) (lf 1008916277022687304) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405495) (lf 109964048269376) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321749) (lf 972868787232243750) (lf 6510321749) (lf 6510321749)) (node (lf 3211553) (lf 972859989193064470) (lf 3211553) (lf 3211553))) (node (node (lf 11476983971) (lf 15033171996) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 864791189785149494) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 56631493189671) (lf 7231817308207136849932) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195211) (lf 8781623044573571514400) (lf 3195211) (lf 3195211)))) (node (node (node (lf 352267) (lf 1105948) (lf 7674737344151785357360) (lf 352267)) (node (lf 3154468903) (lf 864793387331960872) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 9371900862525073948744) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 828752501322055700) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 14630469643) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 837764094462738476) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882133) (lf 720652914045222924) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162371) (lf 7969714098252183502870) (lf 3162371) (lf 3162371))) (node (node (lf 10478164982626875768844) (lf 119856096297046) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 7084410014100092207262) (lf 136352864600136) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 69825498701855) (lf 1103492972131467326) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309867) (lf 7453277323980437848090) (lf 3309867) (lf 3309867))) (node (node (lf 125355399856260) (lf 105558217064476) (lf 125355399856260) (lf 125355399856260)) (node (lf 56630151028807) (lf 9150593966940080570422) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526599) (lf 7231862344203410636812) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473749) (lf 909828290805055524) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286739) (lf 3375461) (lf 855785095410728998) (lf 286739)) (node (lf 3288670245) (lf 1117009263874179100) (lf 3288670245) (lf 3288670245)) (node (lf 48933703852101) (lf 1026922976333447226) (lf 48933703852101) (lf 48933703852101)) (node (lf 15973564586) (lf 7969903243938975268876) (lf 15973564586) (lf 15973564586))) (node (node (lf 94567463469188) (lf 139647305891868) (lf 972886383511928902) (lf 94567463469188)) (node (lf 35737416572945) (lf 119852807847976) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027399313) (lf 136347495612492) (lf 14027399313) (lf 14027399313)) (node (lf 8523800679) (lf 7969786154746709934100) (lf 8523800679) (lf 8523800679))) (node (node (lf 3691241495) (lf 954863185889493046) (lf 3691241495) (lf 3691241495)) (node (lf 105016045559979) (lf 8412724198492798189612) (lf 105016045559979) (lf 105016045559979)) (node (lf 136903762026697) (lf 1103486372377247766) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244301) (lf 7969759134248457289750) (lf 3244301) (lf 3244301))) (node (node (lf 2214846493) (lf 1117019160485757030) (lf 2214846493) (lf 2214846493)) (node (lf 106115557105825) (lf 15435874390) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709622460577) (lf 6124985642184786214924) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211583) (lf 7453232291282698944544) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597587) (lf 3359091) (lf 7969903258232626429990) (lf 1597587)) (node (lf 1417261) (lf 94563100622888) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 1008911876090331200) (lf 50033081294923) (lf 50033081294923)) (node (lf 1958063) (lf 7969669061156398088212) (lf 1958063) (lf 1958063))) (node (node (lf 1433759) (lf 11543830572) (lf 972881979425620030) (lf 1433759)) (node (lf 3959840787) (lf 1117012562409111592) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726246480931749908) (lf 8486511196778003169364) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988264583256) (lf 882786897133862932) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 729121) (lf 1035930178205564986) (lf 729121) (lf 729121)) (node (lf 1564735) (lf 139650191573046) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 1103489671851704356) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162395) (lf 7969849206241004863510) (lf 3162395) (lf 3162395))) (node (node (lf 123158188531856) (lf 94563100622876) (lf 123158188531856) (lf 123158188531856)) (node (lf 13624729795) (lf 139654620758136) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 6272568601973985820684) (lf 1859747) (lf 1859747)) (node (lf 3342661) (lf 7305793446681575456800) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 855785096081817648) (lf 13221798021)) (node (lf 103915460059301) (lf 14630469672) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947140) (lf 9372062987713613070400) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974947) (lf 6125039689778361270292) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 12885426187) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957911) (lf 119858310889516) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775721031) (lf 8412724223781565628506) (lf 52232775721031) (lf 52232775721031)) (node (lf 1810621) (lf 7674539171474529533974) (lf 1810621) (lf 1810621))) (node (node (lf 981886983751221386) (lf 116557561364556) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115691372719) (lf 119859653066816) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241820701) (lf 1103492970789290026) (lf 6241820701) (lf 6241820701)) (node (lf 3309861) (lf 7010483408616565243930) (lf 3309861) (lf 3309861))) (node (node (lf 15235113123) (lf 17046683676) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 900819986133090358) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012121219110) (lf 7969687071156861091852) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391821) (lf 7969741127546529169444) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1400971) (lf 102258473926667) (lf 7969930285327948841008) (lf 1400971)) (node (lf 7449468967) (lf 900825483422728232) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 1144024264971305032) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 7453223277486374420500) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 15033524320) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 9371810775139363586092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288983) (lf 936825696159399948) (lf 6510288983) (lf 6510288983)) (node (lf 3252619) (lf 6493992586751244533782) (lf 3252619) (lf 3252619))) (node (node (lf 4228128799) (lf 125353654517846) (lf 4228128799) (lf 4228128799)) (node (lf 9371810785588483047582) (lf 14630469708) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69825364418639) (lf 972885279906660420) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522861) (lf 909828290133966874) (lf 3522861) (lf 3522861))) (node (node (lf 30239321546787) (lf 1144019866924613660) (lf 30239321546787) (lf 30239321546787)) (node (lf 12027736546106405347394) (lf 7379562422871689527354) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1892581) (lf 828755799320117260) (lf 1892581) (lf 1892581)) (node (lf 3424599) (lf 1071957877390688292) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 936849888703545382) (lf 1106053)) (node (lf 32438613270563) (lf 139646433148956) (lf 32438613270563) (lf 32438613270563)) (node (lf 12101460473106039095364) (lf 9371954898024021098554) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7315693613) (lf 5682272796012252938260) (lf 7315693613) (lf 7315693613))) (node (node (lf 9961593105864873607178) (lf 100064618266664) (lf 114361558089808) (lf 9961593105864873607178)) (node (lf 11215908654132681310224) (lf 136347495530536) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5839167571) (lf 1026943867054456908) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 891813891221798932) (lf 7986798647) (lf 7986798647))) (node (node (lf 819742003734659206) (lf 1008906381149601846) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911276699) (lf 9372062976718496792620) (lf 105015911276699) (lf 105015911276699)) (node (lf 136354476007636) (lf 972859991139221526) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162383) (lf 7969786155846221561878) (lf 3162383) (lf 3162383))) (node (node (lf 35736342732817) (lf 105557411561500) (lf 35736342732817) (lf 35736342732817)) (node (lf 869299194305052832) (lf 125358956118106) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123709555343520) (lf 7010429357724455305228) (lf 123709555343520) (lf 123709555343520)) (node (lf 3326271) (lf 7453277327278972731424) (lf 3326271) (lf 3326271)))) (node (node (node (lf 106501) (lf 3408249) (lf 828759099868315690) (lf 106501)) (node (lf 59926403964941) (lf 1008900880973791272) (lf 59926403964941) (lf 59926403964941)) (node (lf 12175256455500754599946) (lf 8265096213702441074752) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114718383) (lf 6125012668180596998164) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 954857688331354156) (lf 7969930296323065118788) (lf 1187857)) (node (lf 12550824099) (lf 1117015860944044072) (lf 12550824099) (lf 12550824099)) (node (lf 121510330785989) (lf 9371972926716181774420) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775325369) (lf 891794096388620308) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 32437539397651) (lf 1116998269764829248) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823350956091) (lf 116560715481146) (lf 69823350956091) (lf 69823350956091)) (node (lf 120960977551514) (lf 1103500666968145956) (lf 120960977551514) (lf 120960977551514)) (node (lf 3293467) (lf 7969876227838769135638) (lf 3293467) (lf 3293467))) (node (node (lf 2886000675) (lf 12214255644) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 837769592020877366) (lf 15235375299) (lf 15235375299)) (node (lf 13134604253569890156580) (lf 7453160222693544607756) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3260743) (lf 7453376406470775062560) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598021) (lf 3383707) (lf 972878686393663536) (lf 598021)) (node (lf 846773498580123788) (lf 16643981352) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 100344827939107644646129676) (lf 1008916274136842312) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007699) (lf 7305631310497920057364) (lf 1007699) (lf 1007699))) (node (node (lf 14027202705) (lf 622603) (lf 14027202705) (lf 14027202705)) (node (lf 101717107859607) (lf 136350985551916) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 9371981937213971415130) (lf 47834326425623) (lf 47834326425623)) (node (lf 14093884496544902529118) (lf 6272613643467817746454) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 51129505521691) (lf 123154631229516) (lf 51129505521691) (lf 51129505521691)) (node (lf 140200686117023) (lf 139650862661696) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305045) (lf 1103496269726875696) (lf 15101305045) (lf 15101305045)) (node (lf 3260711) (lf 7674566195271317061658) (lf 3260711) (lf 3260711))) (node (node (lf 55528357437477) (lf 954863182198259740) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670170696942895236) (lf 9371846809433940754486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007367) (lf 828750301761896460) (lf 15504007367) (lf 15504007367)) (node (lf 3178833) (lf 828759099465662500) (lf 3178833) (lf 3178833)))) (node (node (node (lf 42334217707533) (lf 109960491499548) (lf 909831590682116158) (lf 42334217707533)) (node (lf 12819243183) (lf 1035933474257109032) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 9371927884122838220872) (lf 13893198023) (lf 13893198023)) (node (lf 1108019663920054450) (lf 8781388850795878055956) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5704425491) (lf 15436144742) (lf 5704425491) (lf 5704425491)) (node (lf 12886417590) (lf 8043681230626878980140) (lf 12886417590) (lf 12886417590)) (node (lf 53332287332425) (lf 738671711003901972) (lf 53332287332425) (lf 53332287332425)) (node (lf 3350935) (lf 7969732112650693017622) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 139646433148939) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028272) (lf 16643981388) (lf 175926223028272) (lf 175926223028272)) (node (lf 105785658223678075989245982) (lf 108859503657030) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309873) (lf 7453340374375221149722) (lf 3309873) (lf 3309873))) (node (node (lf 10847144907794660253730) (lf 1008916274136809500) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 927851487757353094) (lf 8265006138411358617658) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16711999689) (lf 855785093665898508) (lf 16711999689) (lf 16711999689)) (node (lf 3391835) (lf 7969885242734605287460) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 7453340380972290916390) (lf 1597573)) (node (lf 10994520702000933650442) (lf 1117015860944044060) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027399367) (lf 7822320312737077985344) (lf 14027399367) (lf 14027399367)) (node (lf 69826438291503) (lf 6272568606372032331796) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433745) (lf 109960491499560) (lf 7305793463174249873470) (lf 1433745)) (node (lf 106114751766673) (lf 1035944469373550632) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 1144039658134208588) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 101165002637332) (lf 16712130743) (lf 16712130743))) (node (node (lf 819742003734659206) (lf 1144014369970962486) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855787295844221082) (lf 12214435894) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1794139) (lf 1103500666699710496) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 891813891356016662) (lf 3293455) (lf 3293455))) (node (node (lf 87046201075363972919820304) (lf 5771690012) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4765294659) (lf 126458870415456) (lf 4765294659) (lf 4765294659)) (node (lf 6913024067) (lf 7674512144379207122956) (lf 6913024067) (lf 6913024067)) (node (lf 3440961) (lf 891813892027105312) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 7453340383171314171946) (lf 1409392645)) (node (lf 11068262641749675245580) (lf 1144008871808172072) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 981897982089117834) (lf 1026926274868330560) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114718383) (lf 7010456383720266088468) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957261) (lf 1026915279751708683) (lf 7969930297422576746566) (lf 5435957261)) (node (lf 34638307581975) (lf 1144050653250650152) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510599237781) (lf 1117012562409111638) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007707) (lf 7969930269934786052116) (lf 1007707) (lf 1007707))) (node (node (lf 85232590831888008332066826) (lf 109960223178824) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96111964126363120197550110) (lf 125356808634426) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321755) (lf 101166210834470) (lf 6510321755) (lf 6510321755)) (node (lf 3440925) (lf 7674755344256643710998) (lf 3440925) (lf 3440925))) (node (node (lf 11208532131) (lf 622620) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 9150422830154240180278) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789605) (lf 6125012663782550487052) (lf 15369789605) (lf 15369789605)) (node (lf 3424585) (lf 7674755349754201849888) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1188989886728896516) (lf 3539327) (lf 7305793455477668479024) (lf 1188989886728896516)) (node (lf 3288719403) (lf 100060658843688) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 954873077937373256) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 720657310548230164) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 14228217940) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 819749695953223724) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 9371981940512506298464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114775790) (lf 7231844335302459260950) (lf 17114775790) (lf 17114775790))) (node (node (lf 85837127537679366701088780) (lf 116557561380948) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 140200551866543) (lf 119860189937736) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701915) (lf 108864000188486) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522857) (lf 828753601236353050) (lf 3522857) (lf 3522857))) (node (node (lf 125905692565637) (lf 864793387331960860) (lf 125905692565637) (lf 125905692565637)) (node (lf 43435608825923) (lf 1008906378532274230) (lf 43435608825923) (lf 43435608825923)) (node (lf 16040911015) (lf 7453205258689818394636) (lf 16040911015) (lf 16040911015)) (node (lf 3342673) (lf 792723700679311396) (lf 3342673) (lf 3342673)))) (node (node (node (lf 80999653353768227677749252) (lf 5771591691) (lf 1071961177267748926) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 954873077803057192) (lf 16040452267) (lf 16040452267)) (node (lf 44535523156041) (lf 9371981927318366765128) (lf 44535523156041) (lf 44535523156041)) (node (lf 2040053) (lf 7453232284685629177876) (lf 2040053) (lf 2040053))) (node (node (lf 10000416900) (lf 16643981323) (lf 10000416900) (lf 10000416900)) (node (lf 136352328261814) (lf 1035922479140929580) (lf 136352328261814) (lf 136352328261814)) (node (lf 5973385289) (lf 101165002874900) (lf 5973385289) (lf 5973385289)) (node (lf 3383707) (lf 7231871356900223533078) (lf 3383707) (lf 3383707))) (node (node (lf 10805829787) (lf 1144034161448697946) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421881) (lf 123159530176596) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332287299617) (lf 134704133816400) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424567) (lf 828752502127362080) (lf 3424567) (lf 3424567))) (node (node (lf 819750800901554310) (lf 5771984924) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035941177349128326) (lf 8043681238323460374586) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2040009) (lf 936849886958714892) (lf 2040009) (lf 2040009)) (node (lf 3318163) (lf 1071946878650400804) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155659) (lf 3490145) (lf 7453277330577507614758) (lf 155659)) (node (lf 26940786663461) (lf 139646433067036) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933703852103) (lf 8265096210403906191418) (lf 48933703852103) (lf 48933703852103)) (node (lf 15235375275) (lf 7969885229540465754124) (lf 15235375275) (lf 15235375275))) (node (node (lf 79174300680324) (lf 125351036682251) (lf 107764488323140) (lf 79174300680324)) (node (lf 26941189365801) (lf 1144024264971190312) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448521) (lf 1144030862041055308) (lf 14027448521) (lf 14027448521)) (node (lf 8121147495) (lf 828759098391920660) (lf 8121147495) (lf 8121147495))) (node (node (lf 14228299908) (lf 900819990092513334) (lf 14228299908) (lf 14228299908)) (node (lf 11585104751532957909018) (lf 1116987273641639980) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8120901705) (lf 1103478675795738646) (lf 8120901705) (lf 8120901705)) (node (lf 3326217) (lf 747680007824130070) (lf 3326217) (lf 3326217))) (node (node (lf 12819095703) (lf 1144037459983581280) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 14630469718) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709890961617) (lf 5682263784414951669772) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440955) (lf 6494001599448057430048) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3309935) (lf 7969885243834116915238) (lf 1335435)) (node (lf 12550791339) (lf 837764092583575592) (lf 12550791339) (lf 12550791339)) (node (lf 14564335817) (lf 9371846814931498893376) (lf 14564335817) (lf 14564335817)) (node (lf 1958119) (lf 7305586274501646270484) (lf 1958119) (lf 1958119))) (node (node (lf 1302663) (lf 126452897726504) (lf 7969903271426765963326) (lf 1302663)) (node (lf 1466419) (lf 126450683002920) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 9150566961834990714964) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 7453367392674450538516) (lf 2039929) (lf 2039929))) (node (node (lf 270357) (lf 981886979388424203) (lf 270357) (lf 270357)) (node (lf 12685107373) (lf 125356540198966) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357895706) (lf 134702523777060) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293463) (lf 1071957876451164182) (lf 3293463) (lf 3293463))) (node (node (lf 123158188531870) (lf 11543085084) (lf 123158188531870) (lf 123158188531870)) (node (lf 13624713411) (lf 139653278580836) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 5903633720499123699724) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 1071957877122252832) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 7969903260431649685546) (lf 13221601413)) (node (lf 97318390292645) (lf 622632) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 9150593972437638709312) (lf 59928820162629) (lf 59928820162629)) (node (lf 1712305) (lf 7969687075554907602964) (lf 1712305) (lf 1712305))) (node (node (lf 5436088337) (lf 12482723851) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503480342) (lf 11543347244) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9002984002601856041108) (lf 1144039658134208598) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711434936395595868) (lf 828747003898052630) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 837756402512576650) (lf 1026930675532202056) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691405487) (lf 12885524544) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510321741) (lf 134701315244070) (lf 6510321741) (lf 6510321741)) (node (lf 3244321) (lf 6051252716781923729434) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 15301640220) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182403) (lf 8043645207327418089526) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 7305604284502109274124) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244363) (lf 828753601907441700) (lf 3244363) (lf 3244363)))) (node (node (node (lf 614411) (lf 229387) (lf 7969885249331675054128) (lf 614411)) (node (lf 4228243499) (lf 954865381221548072) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 1008916274136924232) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 7010501419716539875348) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 14630871130) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 9150422824656682041388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401685) (lf 720652914447876108) (lf 5973401685) (lf 5973401685)) (node (lf 3187075) (lf 720658410059857942) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 123154362794070) (lf 1302559) (lf 1302559)) (node (lf 9371810785588751548590) (lf 139651399532616) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 52232909938767) (lf 1103500668712976446) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326251) (lf 855785094605422618) (lf 3326251) (lf 3326251))) (node (node (lf 1026915284114751620) (lf 954868679756480540) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687899719) (lf 9371954895824997842998) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 828753600296828940) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490133) (lf 936849888569327652) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548883) (lf 3391845) (lf 882806693175001126) (lf 548883)) (node (lf 1333091880732508196) (lf 1144030862041055260) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436416069) (lf 1144016568389910586) (lf 5436416069) (lf 5436416069)) (node (lf 15168258218) (lf 909804096851623948) (lf 15168258218) (lf 15168258218))) (node (node (lf 647185) (lf 1105960) (lf 108863999950918) (lf 647185)) (node (lf 91880723694654925561987088) (lf 123151745384488) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101206673) (lf 139646433149004) (lf 15101206673) (lf 15101206673)) (node (lf 8523800663) (lf 792714904586289172) (lf 8523800663) (lf 8523800663))) (node (node (lf 5838725143) (lf 100064618528822) (lf 5838725143) (lf 5838725143)) (node (lf 105016045559963) (lf 9150593961442522431532) (lf 105016045559963) (lf 105016045559963)) (node (lf 136904298930377) (lf 1103489670912180246) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260685) (lf 765694406333644822) (lf 3260685) (lf 3260685))) (node (node (lf 35736342749213) (lf 1144050653854679160) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115288670369) (lf 16643981398) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709823844560) (lf 6272559594774731063308) (lf 123709823844560) (lf 123709823844560)) (node (lf 3244351) (lf 7969741125347505913888) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597603) (lf 3391859) (lf 909818390502785062) (lf 1597603)) (node (lf 26941055131685) (lf 954857684640038952) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 1116998268757835840) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718439) (lf 675621314274443284) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695903) (lf 11543085067) (lf 7674737355146901635140) (lf 1695903)) (node (lf 12550856883) (lf 1144034160575987752) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400518164) (lf 9150593983432754987092) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 206716307144792) (lf 7453376399873705295892) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1261056276323024916) (lf 1144016568389681163) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 35738356244535) (lf 105565599039546) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410684874907) (lf 1103490771363348516) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 7305793441184017317910) (lf 3195163) (lf 3195163))) (node (node (lf 1335331) (lf 1026915279751708700) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 7379535399074901999670) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 6493929530858903093260) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 7674728328156437577760) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 3506557) (lf 882806693846089776) (lf 1237127)) (node (lf 95119232770189) (lf 15033172008) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 954873077803089992) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 974931) (lf 828750302298767380) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 13422878792) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 123156845821996) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775720983) (lf 8486511200076538052698) (lf 52232775720983) (lf 52232775720983)) (node (lf 16376365244) (lf 7969687076654419230742) (lf 16376365244) (lf 16376365244))) (node (node (lf 8043618172539877081226) (lf 9328836684) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691372703) (lf 123158187999296) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241755165) (lf 909820591472197674) (lf 6241755165) (lf 6241755165)) (node (lf 3162407) (lf 7231844337501482516506) (lf 3162407) (lf 3162407))) (node (node (lf 8338730055520019054755) (lf 837769590141796380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276696404162) (lf 7822320307239519846454) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13208400238163494748198) (lf 8781343810401557757964) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457357) (lf 747687704405524516) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1663115) (lf 105557411463179) (lf 972874282844225584) (lf 1663115)) (node (lf 7449600047) (lf 954868679756480552) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 8265123239698251857992) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 7674584206371291693076) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 15301927012) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 900814488574951468) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882121) (lf 1103464382010146836) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260675) (lf 828752501456273430) (lf 3260675) (lf 3260675))) (node (node (lf 6375612447) (lf 126452897726550) (lf 6375612447) (lf 6375612447)) (node (lf 9371806279240076607646) (lf 15033172044) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 105784551419033653416149022) (lf 1103496271203270726) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178801) (lf 936849887898239002) (lf 3178801) (lf 3178801))) (node (node (lf 30239724216359) (lf 109956263641116) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736550504854519879) (lf 864793388137316410) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16711999717) (lf 7453250294686092181516) (lf 16711999717) (lf 16711999717)) (node (lf 3490135) (lf 7453340379872779288612) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 972878685722574886) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 1117012562409111580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502125765) (lf 9371972912422530613306) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315497005) (lf 5903633724897170210836) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187979) (lf 100059182333963) (lf 1071971072872398928) (lf 1187979)) (node (lf 11215908654132547092496) (lf 139646433067048) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 6107603027) (lf 1117015860944044108) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 909828289731313684) (lf 7986667575) (lf 7986667575))) (node (node (lf 86871553228934) (lf 1026920777309929483) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911211163) (lf 102266795671606) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354006204616) (lf 134700241502230) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211535) (lf 792716004097916950) (lf 3211535) (lf 3211535))) (node (node (lf 53328528777233) (lf 109955994943516) (lf 53328528777233) (lf 53328528777233)) (node (lf 869299194036617376) (lf 136354072559706) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1013430876934635680) (lf 7231790286609372577804) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3350935) (lf 7969786161343779700768) (lf 3350935) (lf 3350935)))) (node (node (node (lf 172037) (lf 3424633) (lf 7453277332776530870314) (lf 172037)) (node (lf 26941055082509) (lf 1026915279751708712) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 8486457142587358347328) (lf 13893198019) (lf 13893198019)) (node (lf 17114718439) (lf 6272586620770541846548) (lf 17114718439) (lf 17114718439))) (node (node (lf 139277) (lf 94567328825388) (lf 936856480941473860) (lf 139277)) (node (lf 12550824083) (lf 1144039658134208552) (lf 12550824083) (lf 12550824083)) (node (lf 121510330785941) (lf 9371981933915436531796) (lf 121510330785941) (lf 121510330785941)) (node (lf 16711884985) (lf 8781541973183208931348) (lf 16711884985) (lf 16711884985))) (node (node (lf 50031738724379) (lf 1144019867529101376) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956087) (lf 12482953274) (lf 69823350956087) (lf 69823350956087)) (node (lf 990912328639266970) (lf 134701181026340) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326235) (lf 7674737329858134196246) (lf 3326235) (lf 3326235))) (node (node (lf 3422871587) (lf 12482723868) (lf 3422871587) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 8043618185729653817398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 7674521151578461880332) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293511) (lf 7674737335355692335136) (lf 3293511) (lf 3293511)))) (node (node (node (lf 335889) (lf 3408255) (lf 101166881685552) (lf 335889)) (node (lf 846771849111306380) (lf 17046683688) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114897932) (lf 1035937872303718472) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007667) (lf 7453205263087864905748) (lf 1007667) (lf 1007667))) (node (node (lf 936845490254913676) (lf 1138764) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 135802102669479) (lf 139649520484396) (lf 135802102669479) (lf 135802102669479)) (node (lf 65427317907527) (lf 9372063002007264231514) (lf 65427317907527) (lf 65427317907527)) (node (lf 14093884496544902529086) (lf 6493974572352735019030) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15944730714125) (lf 125353654517836) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309487) (lf 13422395464) (lf 105015911309487) (lf 105015911309487)) (node (lf 123160135155924) (lf 1103500667773452336) (lf 123160135155924) (lf 123160135155924)) (node (lf 3309863) (lf 7969714100451206758426) (lf 3309863) (lf 3309863))) (node (node (lf 10773096719422698307588) (lf 1008906378532012060) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1026937276495052932) (lf 954863182198439990) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504007335) (lf 7010483400919983849484) (lf 15504007335) (lf 15504007335)) (node (lf 3211601) (lf 7305703376888051138596) (lf 3211601) (lf 3211601)))) (node (node (node (lf 24740957888517) (lf 5100503051) (lf 936853188446388286) (lf 24740957888517)) (node (lf 16040468655) (lf 1116998268757737512) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 9150593976835685220424) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 6494001592850987663380) (lf 991349) (lf 991349))) (node (node (lf 5704491029) (lf 15435874315) (lf 5704491029) (lf 5704491029)) (node (lf 136352328261814) (lf 9150485875051465343020) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769429) (lf 1103473178103300116) (lf 66526963769429) (lf 66526963769429)) (node (lf 3449251) (lf 738672808569372694) (lf 3449251) (lf 3449251))) (node (node (lf 4228112407) (lf 139647305891926) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 17046683724) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843297) (lf 134703462727750) (lf 1843297) (lf 1843297)) (node (lf 3326257) (lf 7674728324857902694426) (lf 3326257) (lf 3326257))) (node (node (lf 10847144912192706764834) (lf 1117002666804314140) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8486430125394151096454) (lf 8412580091001303466042) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2040037) (lf 882806691430170636) (lf 2040037) (lf 2040037)) (node (lf 3440987) (lf 891802892481642532) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204359) (lf 3162479) (lf 7305793449980110340134) (lf 1204359)) (node (lf 102816082665643) (lf 1117019159478976540) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564270279) (lf 900825484362317888) (lf 14564270279) (lf 14564270279)) (node (lf 1648378493358686254) (lf 6493929535256949604372) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695889) (lf 9060319272) (lf 7969876249829001691198) (lf 1695889)) (node (lf 12953460909) (lf 1117009263874179112) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 1144050653250650188) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 7305766418486741418004) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214780949) (lf 900822184887795723) (lf 2214780949) (lf 2214780949)) (node (lf 855787295844155546) (lf 116560447045686) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52233044189211) (lf 972865488697360416) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326223) (lf 909828289865531414) (lf 3326223) (lf 3326223))) (node (node (lf 123708011454623) (lf 123151745089564) (lf 123708011454623) (lf 123708011454623)) (node (lf 5033730115) (lf 136354475212896) (lf 5033730115) (lf 5033730115)) (node (lf 6913024035) (lf 7969660049559096819724) (lf 6913024035) (lf 6913024035)) (node (lf 3473729) (lf 909828290536620064) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 7453367404769078444074) (lf 2483134469)) (node (lf 11068532859376786292772) (lf 12214255656) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388921925) (lf 1116998268757917760) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773452495) (lf 7231817312605183361044) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 270353) (lf 12214919222) (lf 936857580453101638) (lf 270353)) (node (lf 11437260579116744491030) (lf 100067101294636) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311307415701) (lf 1026943867054456918) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007675) (lf 936830092662407188) (lf 1007675) (lf 1007675))) (node (node (lf 85232590957989897477251082) (lf 109960491614280) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96114251527134608856825886) (lf 126456320278586) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6241869909) (lf 882796794684669990) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 909809594409762838) (lf 3490077) (lf 3490077))) (node (node (lf 11476967587) (lf 14227767324) (lf 11476967587) (lf 11476967587)) (node (lf 55531042054213) (lf 7379562420672666271798) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369543845) (lf 6272586616372495335436) (lf 15369543845) (lf 15369543845)) (node (lf 3457353) (lf 909815091967901728) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1138699) (lf 9060024331) (lf 7674728336952530599984) (lf 1138699)) (node (lf 3288719399) (lf 981884780365135912) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 8265096218100487585864) (lf 6376005711) (lf 6376005711)) (node (lf 111830139851395718072385586) (lf 6125057704176870785044) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812127763) (lf 1106006) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 9150404810258172526636) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 9372063005305799114848) (lf 1777753) (lf 1777753)) (node (lf 140204243271870) (lf 7305631311597431685142) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10478164982626875818004) (lf 981901276328181844) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 140200551866527) (lf 123158724870216) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690001999) (lf 114361558327376) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195179) (lf 7453232287984164061210) (lf 3195179) (lf 3195179))) (node (node (lf 94569074278532) (lf 1026922976333217820) (lf 94569074278532) (lf 94569074278532)) (node (lf 47833655337027) (lf 1026920777310191670) (lf 47833655337027) (lf 47833655337027)) (node (lf 16577781959) (lf 7674566187574735667212) (lf 16577781959) (lf 16577781959)) (node (lf 3375445) (lf 855785095276511268) (lf 3375445) (lf 3375445)))) (node (node (node (lf 81000833945388945089052676) (lf 9328836636) (lf 891820490707484740) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 109956934729768) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 9372062992111659581512) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007269) (lf 7674593213570546450452) (lf 2007269) (lf 2007269))) (node (node (lf 116558232961156) (lf 16644137080) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644571321) (lf 1116987273641558060) (lf 16644571321) (lf 16644571321)) (node (lf 8120901717) (lf 1103500665894404116) (lf 8120901717) (lf 8120901717)) (node (lf 3178761) (lf 7305658333195195957270) (lf 3178761) (lf 3178761))) (node (node (lf 10805829783) (lf 1026943867054456843) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421873) (lf 125358553464916) (lf 106115691421873) (lf 106115691421873)) (node (lf 12986944728738600517712) (lf 134704670687320) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473719) (lf 7010501426313609642016) (lf 3473719) (lf 3473719))) (node (node (lf 1035923583015338118) (lf 119852807847964) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 9371846811632964010042) (lf 1646665) (lf 1646665)) (node (lf 136354878750920) (lf 972878683977744396) (lf 136354878750920) (lf 136354878750920)) (node (lf 3342687) (lf 828755801064947750) (lf 3342687) (lf 3342687)))))))
set_option maxRecDepth 524288 in
private def p33565 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35423880b29913136464449dd8e9e02024e7c9cf066e277292dc409090549661168290a4af17740ff52558f5e1bfa8adc09522b61c52379c0670de648da929c72f0f6148c6028841d24611d5e3ab8094a4a309948ba524f81aa49323e2c8430f89493603682710165492e04a871510821bfc02e800303d1492615080b2a48f03440d25245809a0f4a87bd0f70909490e0288273016549062078480a47f05cc03180df057a465a91ec035010148ee04a871d24731ff44138622a46f116c1d1923588120fb238cc0950e3248ce8db805ca463178c1fd471f8e3e0252917c6d3068548b604d80a1010d43d62bd90f4a4571c5404a41e983d207d290ad215012948a635b82f8905f2124417865e94b30cd452c5227874a12fc1e85225809203f2911c29f07294886181833ca43f46dc3b9521d8086021a90dc373052948662bd84848eaf1d5c0fc52178da60d0290ac71b0f2320943c85213812a1c54420876f0529484611682a4a30b004c04a91850dd1483e3fe8764a41b013c08c5205809e038490247ab90621eaa905c1bf04a948260709176a40f013c902c17f022d1ee63cb87b8a407109428b474f8e9e0252900c1bf03bd47fe38b8094a1eb025424290f50e2947f68ed837aa31b06f48c651fb809e061c08a51f98d4e0bfa8fbd1b70e19085e1818216a3eb14f424c85590a4947ce2ac8cd8a3e309d41b551efa39a083c3ad883aa39b19dc8e651ed85160dea8f5c33506e91e164248784a3d320943b151e789be16428f2c5ed03c9478e35b82fea3c31f743cb871287eb014c23883a507e9477e03e91dd8eca1ff438851db906e1e728ecc27303f9475e35591d58d8e20d442488468eb720ac3ad51d3809e474607081188df31be43f351cfa25216028e6c6850d551fd642487f4906f20e441b51cb8e3a02523f7c7ef1012216a3f0c8490fc146a60da91a922e91b6634785610db147260c2836ea38f0aa419d8306a38b032c8b7485390aa214c8af5177809e061c8bb51c38432470604a91850ebd46fe0da85c703f546f64188752a377061c8dcc2d1023546de41887028237013c08d51b586e20a528cbc095232e044a3c1c8550f0546ce069858d035546c6057836ea35f01a404451ad8ebe467c148470b90861c2a8b8d171052143ae32f86c721d620b28d5c6fd0db145ee32f917b101902160228084a35308648cac7512323210c3af4757a32a1d4a3a7c71510821c2237ac23705211bce3dc80950dea1c7a373c74f0eae1b9c37986ff0f6e46423d9c71901291bb604a87150e321b9c37686ff0f6646468c8805ca34f20c43d951a5836a07d28d1c3a309b20fc28d0c07d051e1c2c8cfc8430ee14676037919b88de02ca8ccc8310e45465e391919590621c628c9c0950e3a0a4c3bac6f30ee9464600283eca31f01140ef516f80d245ba8c6c27f00a20b3c0fe518b904a1cca8c4c069010d45f68be874ea30f21043a7472f90861cba3d7c8410f5d46164218716a3070e1c1b5414b80d6052a8c0c09b054945fe07081148e4b1c944128754a2fb210437f472190861c828bdc855105945e63798756a2ef0b4408a41e98eae0254379871c83c3078400d81e8a2eb06d40f95173851e45c604a876f10821c528b7c043010945b604d809d06dd45ae34286d721bf437c354516980a60e941fc5167803a00bc0ef50e18dae1bf642986fd108b2114363414f80d6053a1b4c68521c10d9e1b480ad06cd4596057836a8f0318bc36f46fb8df61e028b1c1c7039219d237cc6f9107945862a481930b01457e3429146a27744ec3c146f7906e1bdc3ce8374a2bb0a141ba515b8dce1f54241515981a606a28abc69307ce136a8aac69d0cfa0bcc35c5153a20600c28a8c1bf008a078a8a7c6910db145363cc877990aa1de28a5c7e11092200a8a4c19906ed451e35d86d8a28b0444161514383e20b028a0c73d0fc720e43f147f38fe6215439c513f8d321b7a3efc7df227b21543f9513b90aa20ca89cc0d1054944de37b877d058544d626d91338fbe1fa642a87e8a2630a8c14d80b2a25f1a5c276811109b944b613d822aa2571aa42bf9129906e20e440251278cf6138c24a84a8a24b006401683d0a247012c1ec5121838206fc190511f837e0934115511d8d9a15540d381a503020e4288dc0e501f943ce1d690f2a233038407e511781fa00ac0f2511585221d3c420876ea2270c9c190511186521b3a887c09f015e0692886c05307e91ed63da910b904a1c92884c3f70bbf17542ef8674a20f19e42dc91058d8e204441c884aa20707040e18674a203014c23a83f4a1ff1adc28d50fd9d8238bc2688eb4a1f705fc0d247f990821fe20d6c099014e06a20d3c1ad0136069a87cc67d0d321ae287bc7af21eb21043ea50f380de11d421e50f18b161b3a877c06f074e11bc21e50ed8d8e0dd442388490f351ab634585050d5943ae42a8844a1d3071411550e78cee1aac2d98835101f212440750e58d8e1dac415884ca1c714f429250e18d561b5c86fc83321bb215442950db8cee1a2427986aca1b303c40a450d78cee140435750d58cee1a2c35650d3893a127c01850d18d7e0aa41978304a19f071413c8204a19b14f435e85590932148a61dc4e908fe431a611cc3b09d613bc6114c3b983e140461d50cb987e311c2748c24a19307c410746a98cee1aa2863c3e70829) (ReplayFast.packedGroup 6 0x1f3a3dfc82b0f7d204e41588128cbf215432f481990aa20623cbc79710511ffe3cb87fe8fbb1e5c3ee47ad8f2e1eb23fec7fd104d1d363fe874c8ff720943fd46e990861ba23d4c8430f511d2642187488d8f2144363482d909e1b1a3c9c8470d8d1e3e42686c68de3212c363465f905a197a009c6f100251bbe37780128dd31ba400946e58dca004a38bc1690e2d1dae23892308ecb01448ec47538d7a47d236cc6bb0db11cd6036912c8e67012488d471580da447a21ec06f08790236034808c83fb01440fe420580a20812100c051040107fe02881fe84070144101422b80da08aa388c06d21d1131634084c487ef014c1fb411d809e0472045c0690115045e02781168b8319fc2e044cb8d02132a263c681098d130e34084c289931a0426446b98cfa1ae2381c06b21b105260358148828f01ac0a3414d80d605321fcc05307f10fee02983fa867f0eb4880411980a2433a04ac33f012a297c7d4812723a63a8204ac33f012a04647b29007206e37cc031817304d60c0c0da821d0eca1ff439a878f0f261d4a08cc26114be04647af8dc91ec63d4c1058061046206d410c87150e4d0466388870304c2013c0da873302311c46031826120023e346f483030182054c01a82310e211d7e11681de827701946f48e7d046203740ab821b23d204ea08ac04f22fd025619f80951eca401c81b806302e60c0c13581b5043a1d943fe8735022a1d4e7ca871723a63a2a38bc06301ba054409d4115809e05fc08a8019010d025619f809514be1c0e7c9812723a63a12375c5ab00610f86415876a812b0cfc5db804f1e8202547a9812723a2390a04ac04f012a4744815409584c201940da8303043a1d7c42187170ec220c43a987030dd605cc06e871d02a203041058037012a4694009805d08b2170c1cd83e107fe0fdc7da502b84c201940da8303043a1d7c42187711cae0304105921a9e83013c7c6812723a239f279fc32904a12ede19f8a5f82fe046a3c9c04f02fe04523c7c06301b2038409d81571d151cce06c80e10e3a1ccc0a981511b351cce6ee81571cad1c9e13080c506e60a3a391c2190ebe210c3b8828f06e2068a38ec06502e60c0c5db813a8e2b467c3af4711a3be086a1a0c20705210cfe1a0833f203a416c7ba903d1e56097c1058063036a03040b88123024a04847d490a71d42032c388408780d2032c043408980d208b40444711a2de08b485482190ebe210c38b877124be0a3c85283710b1a069a19fc3410e22401c8008f5f1e020194181817301be1c540a0833f02463e3219fc06504c2032c042902f0ebe210c3c68717067d02160328069043a086c0d9822d010a3f2a38ac30300ca098439988250ec6087410d81af036608b48c78fca8ad7037c0b980c1060601941308715028240bc2b39197022615ac39392730685159e2b48567242a0d0a38ac0650e6620943b1821b024604841168f8d238a39f2388c34104d61c4415e8ecb1e263c2c0318173060606d410e875f10861c5c79f80c1012a497c2368f3d0c823d02388c26b0e223d947b18ecb041601940da812322ea3d4c3a981211062390c3b091c5045a0862388c26b00c605cc3888303036a08743b0875f1062210c3a9878d22ea4884936837105e91c460348f0b02463e4c0658121243a3a121a0d1a914be0d0438a900720023d7c7808de904c2019418180c102e600d4118821b0ebe1d9442187fd0e2e1e34388807d02a63e34817833f8182098404a925f0ad640ac19f8371024a069c2c6902c8e2b0af493a8eca868346a48ca91a914be018c0b98341200e40047808de904c20c0c06f823104361d843af883110861c8c3c6811306860fa62b4902e868305cc031826b068240dc7898df3060606d406f80b7006a08743b0875f1062210c37587530e2e004c0fd809507360fa42e1845920c60ff602983fc868309ac0318341060606d410e876110621d4c105917486833c2c6f780c1068240e401a90490e2a1b8434c82f88e2b030493b817304d6082c092904702463e4c031926f123a1634822925f08be1c5491f8757108213642e186ff208601741ff840f07f20e9481f434186e2412406f826b02e6018c93b83410f1e1e4c41887fd0e461c740898567012949de135856b0ad248fa937c26b24de48fc2b5855b17cd49be2b4855917cd46a680e905b1eea40f4701825f00c606d410580c1046246b410c4a5fa4f2297c8cacf5f1eca37247b1826b0416018411891a894bf49e4031817324ee05cc031826b14be40dc7898303036a037c0a08bb7a3d2087252fcbb706e2082c93791950242297a93ec6b70a31297e7428a5f0a72128c24d8100a32b09ac0318f0b1b6a0c0c8ba8231232a086a5dbcbb724f718a43715279a4f23d7c15e8ecaa4f3018c0b9927524ef401c8008f011bd2098418180df0462050410d91e9a3d21cca93ac06304d60af47898f0b1b6a082c0608303036a08c48d6821ca4e71ff43c9526f84d605cc910926f22e949c63668390a4df1d4c418878ea4db082c8294bc78cd61b825dbd26d0a6a2f1c5f18335176e0c8c338860ea4db1b34307831f0cde14e45db8bc7066a2f8a3e5c7970f951cb6420872ca4d700b41eb526980a205fc16a8114a4cf06f4932c28124af014492b526382fe02ca8e0d1c10439498611b80bb22e5497e064845f01291c6e38d8094a4bb)) (q (ReplayFast.packedGroup 6 0x1cce01581e68e5b06d4393c25d01091c861ff84908e3b061c08d46f5808a1726067918887570eac7c6800d2026049c73e920902463c022b5c5bf03c112ce021808c87cb01f48ee82188757003480983850756482478082ff0d6e049481643ab870a39f417a82d102423c021d4c0d303490b9e363821b8f460dda06ec3ab075219d204ac175101102168d68218801b025404280dd001a3d9481b8df320b606d410d8e8b04ce0c0c15d8173043a1d8c3c8833d06e21d848de81f324da08247ec82ff0d3a0124399911905e1086e0ab821a801b03740428095001a0b9c81e83e5207111f641688070afd0f966f78f9306e63d8c0a980131fa602ec6a6825f041600d4091812720563c2c742812d045a0b6416680e10092411c08184b3220619d42d181e68027097c10380bb007e08dc815400d810a082c04a808505ce3d8c06e8def0026003481e40fb81a61242006c035017605cc031825f001a1d448bc870b0e0a472c02e80fb1fa615ac03f847d208a41242368641209503ee05d91870ede097c37a400d82fe05cc12f82bb03e607e400681b9036e06c47e9856b01f63a1411cc0e1022d03ee01a80bb00c6352c6a7825f07ca47fc3d9870b0e421cbc8db807d00fe04f402e82390a8204ac37887e301f6125c1dd84a887cb170c01a80bb1a96353c22c83e50dfe1c04396870b0e4204f403e807f0472150442280fb092e04ac32f90470b92410c38bc41f07f50f961f2805c8ad7055c1f48e84802740f409d8f0b04160aec0318173006a02ec12f8125208e004c0fc875722f23594382805d07fe49f2009c2bb0176097c0b9806301be04847428035002606c47e98049024a411c0d7875f0b8602ec15d856b06e248940d38825005a359428483f9232e412426c90428ad700d405d828f22e61dcc6b291b71e56069a009c1f30eaa45e488587052396044c22c805d00260ffc1f1839b0e390fa6070922485cf02140da825f01ba025415d82e71b9208c410c8761041646f492842e7836a097c1738761237a082c0f942e7843a086418182311c05037604280950576037482d8f65206e099c18181b5043a1d843b191bd231607cc1048fd9008a0b9c7ca87171d16048c88c8f1285cf0aec81b81b520b6099c7b28303043a1d848de81f304123f64043c045010d0376042809505ce3d8c81e806302e603747c981271d0a0aec0918f0b008640f41b980c10416353412f8069025a411c81c90490ad607cc0d781b11fa60fa4821846922e608b4415456ba2f2461c8e5876f08be1c9c822822d07bb033c8d740dd84be082c060856b02fe032c81e817300c60aec1778e8501ba00dc1ee81af03623f4c0959039208e37a40fc875722f2359438281ab1e57017417983ff0a3137a602280cb018237a404491709bd305fc06083e500ba1c143ba8d6503560dc43af828e9acb1634824845f20890f9622c85c307fe0f941fd904287bb0bbc74280370182082c12f81f30ea245e438291cb08b2017437483ff07360f7438ed10d208515ae78581211d0a0bbe021808685cf021412f8095057601940da82e705de3dd47d4820b0182048c0b4812724a23cac750875122f246448e58219045e3fbc0218d6500d204b485390a908d2428483a83e981c2013c16c82cd020612cc33a9103076200c2177c20b036a097c15d92510ea2464410e8219060608bc7a98f5b024e048c7218ecb01c2011407e42e7836a097c15d80cb05de082c928875123220864116822f05ce3fba177c2bb0416032c0da825f24a21d448c8821d04320c0c116822f1eb60b9e02291ae8437037438e413b85ce19b41774085812a0aec7af901d2002401c181826702e602146f4813b046202ec10d87610ec646448cc918b0f221dc41a183e91e0203849128fcb041a0a421f4c0df02260fa40a040859ebe40740b9900104ce0c0c8038095057602147c68373067a049c3c68e7d2322010c10d822d011902167af856b1e0205fc0b983030196099c0d1808506e21d8c3c8833ca05701848d04fb580c249824eec06113b93d0635d91aa9847014c8844bb78192496a379c4630de51c76133871c842f019410b485581864902428c45f2431213e130921a909b09ac91f484b88ca468a1b4c6bb06d121260249116908f308c865484380a64972420c45d246920e6030923c90631afc8e3482b8092077a414c6bb22d5209e35d914e904b012408345278d7a149a291c6bd0a4516d633c85b48b6f19e42db408180c2020210cc065043104f6031813c8283018c0a0407d80c201f2218c067086104fe031813e885f019c217443380ce10ca03fc06100fd12be33d84ae895b19ec25644ab8cf612aa10ec065043910d603384348d5719dc35546d58d761b52182c6bf060914a635e85288a4b1af4292481f8d7a438a185c6bf06150c2635f8308860f1afc18346af8cee1aba254c67b09511b5e35d86d68437019410d45b98cf216e22d8c6790b6116ce33c85b28fdb20e43f647bd90721ef23bec8390ef9204641c88108f2721243c947cd90921f323b4c8490ed11cee424873a8e9720c43a54809908248aa372c8410dc91f0e420881e8f4b21043e147a38f4a1e8a3c5c7a50f151db63d2876c8ebb1e943ae47418f4a1d02395c7a50e55201e40488068fcf20243f347d190121f423e0c8090f811cfe404873e903b20ac40e47cf9056) (q (ReplayFast.packedGroup 6 0x203c3c986530b654a1671e81591b854a0e0a881531b294a060ab8de0a4ff3a6c7b881571bfd49f613c81c503fd49e61399274839b2a6c54483bd14f9072e0e581cd0ce949de032825d239549d60de81fea4e703441c782a4a4df09ac0bd87b2a4db08240d881d6a4c7061418b8146a4c3034492fc1810165497687785330976161c28d525ba10a103c849525588f20fea924c1bf045549060c08275070e0d92429c853106548fe220843f1b2d48f66cf81251b0948d621e8610a4630bd435c42c781a6032c6ce42bf857e1944163522b8a4210ba913c413081e3cd2910c04902054876403882ca43701b413d80b281b7036c06f8d86a43301342df81e4a42b013401852138d4619d2904c25d036608bc10c51f5830603a408e43d988ea0f628f4c185062e09ec1b251df868a0abc18d51d9a1ba1b528e8c1f1201947262cd85b2a38f125427084aaa383201c42d51b98aaa1b3a8d6c555098546ae07181468203041c00c8100a353126c26151a384fa1c528d0c50b22f90f661d683f6879f0f3c00e83d8a33f011c1d383d0a32b1f9c416518f831616428bfc53d0b0145f62a9849b098945de3f0880f0b62196425451758a960f0422a516f893613228b5c3350611453e3208608a29b15842758580a25b0894889511f8b46182288dc73f1059149e2ae8526a22f1f8c25551098d0a1aa2880c27b06d543fe3d487d6a0b7152482d50e9893614c2871c2992491436619386cea08f14fc82350cf8c6a02ca865d1db06ed42a62729062a14f0cb41bb50a5844a182a850c225063541d614f8648a0d718a436f5063a3aa1aa282dc06300c2414e0cc8160a0971fdc824c8370d51411e24b8528a08b09ec18b91c8a0871edc8d391790f6600240fa503f80ce119c404503d80d2032c05950398032077a81bc3a5082e4432817c04723110d0e1818342a05b01240f2502b87da495402e47b589b2212c3da8112a03b19fc0f250078b521822800c551029200648c44fef830603a40a34fd98b7e0f4c1eb84250aa613127e9c0e31f9705f40a34fbf817a010422480809f7b051c0a580f10a611bae0c381168bcf16b437545e58bca179c33a4fa981a239f27cfc6a10db90ec61d883af0ce93e560328267060647027c9d17d03e93e361c686ce9eeb11c41fb4f6da2fa07ca7b2c45f10113d7e0278187016500367af800c9ec700ac07e4f5f8c8618327adc3890d9d3d4e15d811a9e5745341ba4f1f8c761b72789c6290c193c2e02792629d2f02b40d14e8b81621242742c015231139f602191889bd3163487f4d4f8302068a3b0c36d055e0c82374c39d07d5021631580b2801b0214006905287cb1e5c3ac43ab873a1ba2006c085001a40e2044c5a30c1d00360428f6d0ec20214006812702463a5c78f81870471021600680851cfa0e141d58e8b24123c4c09280888757060409091b91e2502268f1906a810b021400683ab04be353c6f48f631b9206d404480c502b200f41f24de99bd2049c0918e8524123c2a6f4c25f036a3cac01a8de89e57049c6cd9209024636d26f7c44900fd37a6062815307cb08c41f24d4f875602146a78f631b9206d411880bb04161c9a6a7c3ab04be021400687611bde3e4c05d81810416353c8dc8f0a9a9f0e140c0806302e204840928e85208e46cc6f78035208a37a440486ff00ba0ffc2078409207e410c0259226810b00340428d4f1cfb39f47ca4f01883a4432765c471221939f609381231d1648247894e438bb60ff2706c4710921021600680851c1a3a149048f0b05de048c7c94e0d9c1a049c7c94e0d9c1a04847854e0d830246e2042c3ab04160212044ce432412048c76540858112032c04283ab1c1a003272bc3a52219383605a8e0d0e5a08b425941e783ce383e01783d29c1b026c0938123237238a2701c8090e3e1bfc3dc8e0c810b02147a940898756082c70183ab001a022400c804322ee049c0918e289c1b017400283ea9c1719f43674e03801a02147a9818105de390c8dc81211d9537ee26c81129bd3117c8244ddd8ffa18823b0c3ab041602123afc3a507f915ce01081de810b0eac0da80c1010a15cc3af8ddc8ae702141d5800d0ae6027406980c1036a1d846f480c1036a09741c292090ebe06040da80651c1636d40b88e0306020d9415d925122f237ec8e54e0380ca08748c891ff1bf7117c7074de9836a380c6f48dfa9c0706040da8de91b3604848dc8db49bd303043af472386020d922b9c085075600346f48181018206d412e87231bf606040da8065070a48240d58db50aee05c40928e0d0b1a382c707845f23961c6c8bc920f0ff607cc10e82bb02220c042b986d106cd37a60068181010a0eac0da87231b3637a46fd812105a236d26f4c3ab036a00340c08723010a1d8c6fd47238182097403282310e45021606083ab04ba019400680851c06395c7cf92091cfa3b8404e809b019e05c47de8f01057649448bc8de923953c069048ee102e206d412e80651e020874180836506e237a49094f01a32237a48ff4e7d810a00341d58e031cae010c044c0c101121cb2701c1211dc246ec7cf4df3808a46226f4c45f1f7d02161d5800d1a9e030404280871fc9359688181e69a9f032c0c08d4d870a068a6a5c479074a0fda412c39d07d91d8e1c282f48ec337ec3afc2310e4d02160da825d045e02123aad1050b6d) (ReplayFast.packedGroup 6 0x1e0428e8137001a01de3f586b8801b01ac0348dc100f6009400b850b0a1e03fc947858d1ee6005c037802900da01ac044800d07aa253c08880768f032324469806f00da01ac00687eb0d72142c287806f00da022494880690052005c1ea87810aa2161c4b28951022201d23f5c06f00da19a43074781a52201a4012801701fe23e44b2895f12a201ec07b81111b0908d634c86e0842b153407b929684271a7c3c0407380e604d611a88fe814b08dc6f6407983aa16e2039c0a500e6232409a929300f221fa09ac07310fe01cc09a407980d601e44b24135919201a40148017116e2574449893f129e01ec1dd83d11bed029603988c9014a025c0348029002e04d494988b712d221fc4ae889307a212444a7893f00f60eec23f8e04826b01cc464896511a601bc035806d001a14840348dc1116e4a8c43f407780d201ac03a895112761484766840f1d9101d603a8db7087e36c203ac44108863cca039c8c31192028c050806b116201cc34c836f00ea3dcc83d833b250604dc446407580ea25e42b0897c80eb15642b4898680e7029405088b1118623249488097005201ac35c80750a1a44340d287eb02223b1c03988850ab22202039c17500de01a402f806d026e04d445c89790abe064c76a8da71dc23b7c109821500e601dc1d191848fd704447924075919222c4035807510f6258444e895e80f304dc7b94075a522232446188b11176224c46986b909be12543f5807500f2221203ac56100e91fae34b82a9252201a470087eb11da40623f5c4950cf61afc037806d09ba3c3c3f58231105e3c5c2cc86430c2123b605180a100da0af481d907b04620dbc82b86430db9234e051802703f922ee03588bb10c622e444ec1370ab23dca449c025002e009c2fd81e301fe23744498e6480f325142a6867b0d7e262c4aa83bb232901d646980a5012e01a402f8029002e01b4013806b221a12441e8807510ea01ec2fb894703c622741e081d51bc901d61dd847f1eee3ccc82090af1c0a05c406f8213042a0f7c1f1807900ea4612458c06f00da22c4337860e916301ac037853890d748742c048698bfa144a11ac6bf119219dc4588235251a21ac434890d0a9a2444473c689215121e641a86a890d34a4c489813700d201ac4858dc0846b4a4446488b110d221e411a929311cd08d633b80a300d201b4013806b0a8604dc15486bf1ec2370476382350d8e1e2c18382bd03fa3d7243cd2931102258c34586770d7e21e42a091d691a739444ac486991622324476886900de01a403588d3129a01ec6e0813712ad234e45888c911da21a42a682a90d1619dc35f806f00d201b4035860d0c1e186433785990a6e234c30b807b1b8218a44228137250625f486e86d691db22c447689190aa214ec154868b0cee1afc4b68677119201bc034801700da009c044860f0b32078c469807b1126378a4b6c06f00da258c43d8881092e183c2cc90ea91a7234c4a690eb092e254248cc8c9110a255403d896100de01a4014801700da02244c083d7078237da476c8b11232230c4b688ec92c701bc036896292db4a4c33b86bf00de01b4440853d0d5a20d43c989638c2a022444448ed918601bc03588ed0a76151429e89578a6a257a476c5770d7e23b427b895691db01bc03688ed0c2a02244b149578cee1afc86a883513161e4a48cc8b10cee1afc2a4891912ae4a344868845252644f448981370ea624424abc9190a9222c433b86bf12da18543c9883512ae4354275895c92af22c433b85490d7e25b430a8793106a1b1c3c582a92526255c183813721aa13ac4b24957a5260cb44ab813712ed255e196929312ae25de93d928292af0cec19692911162152433b86bf12da1854422913d014601a4013806b0ea625dc370869f040a255c951c07b129d25b634585490cee1afc037806d13161e4c41a86a909d602244b6498b8c2e234a48cc549116219dc35f806f00da13dc95092a30d161aa441a88330f26437430a8e510c1a262c48c92a58c321b5a951c4f70a9219dc9468793106a1aa43448910921701ec48552a180de01b40444e3b9c9e38ec0a98d92a53f154447c529d80d2005c036802703ca095a94dc50909854a56194806900da0a7c12a4ec588ce48ea6e1c7fd2395369672581531b15246648c833b1315255e6d28dbd057a370a449c89303aa23ca464c8c905f523e6037806b0a6923b633b890d12c2475435648d380de01b430a89569193028c01381fd252223b443488c32526232444988e7026e234c08888e291a701ac76281f100b623e42fa88d2a52701bc0358553252523b646e88ed1185237643480f711b923b646e88691192009400b80fd252223b494a52999c2a36140a98e16a52b01ac47388e3026e044470a51458d2e4512476c06f00d614d4012801701fa028404b8551034a4a544765297892a139c255529589f2064c35b8e5aa267153434b811109ce03dc26e913309554a4e24d8536a5230284012811c8ba7174c33a501da03a095a942c78f102616c2941c97d0676244a7a6c017004e07924abc08912ad3c4e35f87929ca301bc0368f129baf3d349418e5102ae375a89bd13710b13d369428f4ca51f01a40358f4b1b82056471d46fb8df620fa946c06f00da185404489189b9705640a88dcaa22f445c3785195a32a12a2945c6cd07314a263148648a50f)))) (q (q (ReplayFast.packedGroup 6 0x16344b252a3809e048c7105299a45e4a644528e98a53310249178053114a3a52948c40b082241fa947c6890d514a3675984051d5548be027928d081648bc7e48e2ca45f06e494684d9245e102c9488fc9251e3a32948c0511f923a02946c05300a24a347e48e7aa51b014c027928d1f92389a946d22f00a64a347e48e88a51b082c0dc928d00a63f24759528f84162282946c4cf11414a0e1ff8964a4d71b3c1c58590a45f3f243238053245e3acc2098eb0a45f102c2048ebca43f487c20584092125487e846921d8826422a8efcd71082235a285ac409080a102c85a51d9836a07a28d2c265234906e67e481b8a347214c8e651858e921dc28a0c23722e107d68de81f492bf081c4af513380460054340867f07a93ebe157831c93031a844c04ebf9e76048c7dd4e7f9f4210247ce4e019f5a10247d748a5897e3b1a44fc2091fcd197e0918e548373014c75a889f07fe06e44b2840508123aa432f896d1cdd197e0288e7f041222920dcc40b0812013c7608ebf1c5e163470041b7837206dc32f50c58b8a1aa432f8832913f15dc44f502b83e222aa445c88b033224d27e4c01f002a03f244fd02b113e0ffc7e4840b0156026424890c4a1d7166c2d8503ba076082410690310c8e402a81dcfcd1ff2082c3238fda9f93225481d889f112a014c02890bd204e191c833820b1156014c0278f390d5e20f440381230b053d46202908292db16fc4b64e8581323a126edcfc91ea2055c6ed4fc982b205446e3489f881e104c7e4847f07fe225402985192162014c0289027004600541e985bf1fea082444f50a98cfe1b3a82bc053009e3b7c0908e54a0831a1436a503b8a0213a44b84fc9880e3f24815c3ff112a146280ec0a7013240260d58942a00b15142c04f778022000c81540798c2a01e27acc329053e0e62797c40f1e5d250e0278ec8912b3d644a186b7112a143446784091b853d6643489429dab1024207907e92d3102484749438bee3ddc4b4894300a200540108ed503ca3d647878fcd071e3f96106900a9eb308241058f59071e3f6a7bbcfe51eed25a67f289431eee029c04c81ab002a0084787820912d23d627f2c943112a3f26029840921813e4e24a84a89eef17f444d4ee989a23ba27b9cfc9041a40126f2c20d201125be90f8290912b17dc44a80a7013206ac6f28015004207944b789431eb208244474f59809e3c6e77a81231f053c5e105812b1cc5250e2fe894292df25bc787c051009e245678281231f1d22567878de500a2013c00a802105e624544b78f050bee07947e681231f1e0e3c805820d1129259e028804f12cd25be46f84ed11d1259e0928ee8922b3c3c1798f17128617d448a896e9287250c4b385031279250e27684f112853c5e7878de51e2e013c7a182f3112a082c836838f02463f0278bcf0f1bca013c78b86471e2a082c4474f1792ca005401085fb03ca0bcc44a86471307082c1048fda914f0f9c453491589da24544c181f111493c3e6f2804f00a642648478f2508161344770c5fd127925be4b7890f03e2228276ac04f213204947924ec99d923b3609181271c413b2672781211db1044e0fd872502253b1e00f801502053b160908f209bcb1adc6f280ab0132124484a4e2b82463e92702c0a701320692700c121024639726fbcf2502423a726f2c6b7084e4252400d1d91001370e029908e9b6f1e8c42e4db18246049c715498b848e0a924c3c34b116b0c941ca48ad916a22b24c0c051009e0d6c15782f092fb014c0278f1d02463e7244ac8a1022222524bcc20b04123f524bbc20b20a125b600a802103c925a62fb81e492cb02ac04c849092c714b421e49618d9640724afc25f03d11b9e37381f492bb19bc33981ce92b30abc4abc327063925560c1811692a30e7420183ea929f06c44a6c26d03e9251e2408945a4661f6249fc01d004600a401790d3098d24ee23c83f6925b178c93a492b874e10f2491c6a10dbd1f26218861f0ffa1f2248cc5210281244e0bd826f245d24460b880df022524360bc91ca92170ed433a490584ca07ea477c0ed02391d66477875891f308643b388ef8f2e187a476cdc30c3d234e1e680490b81232686586ae9187045c17848bb864a477a45cc9c701ee2dfa45bc86501ee236245ac8ef03aa223a459c05103fe009c05948b1906a203c2d847f38fe6058243dc07b10f5227619286ce8c5f18bc34f86dc9127184c44948998d420d443704893877a16c2446c49b0b1a14cc7e9917c9113060490d4885877e45da440c5a30112468c304444d8b36184c2d8844d0fa2205243fc5a30442182a43dc165228212b2431c01924d51fae30a81d5051609123c0c33706ed07be023808c826b403c202901080ef4a5400640739f260172006c8c9001a22cc4829291014601a400b802703fa226403981ef03e224b42f6892b03c607546f180b71dde01ac7ac806f1fca24b448280a30142017c15e8fdf06de05c4368862f1d8a3fb2039c8b300de01a400b806d004e3ffc6f39013046208cc8018fc70c8e078c2df9015201e10fc491400d91924a444618073026a003445b807710c601bc0348025002e01ac28580ff116a125407b81112266385471492990a42162429a88b8801b2324948800d10fe01bc014801700da02243f588890d72142c287887b10ea0f5408883bf1e35003646488d32522) (ReplayFast.packedGroup 6 0x164a97fc2490c9132e62b08cb8a0931a1482452fd8652382a97dc0e301f94be633b867917493f4e7e98590a5ef0cbc96452f5806e252a979c33725914bc633b88faa5371a2494d52ef830a0daa976c02d003a040a0a7c02b029d47f68fe86a8a5d71a4419b86d6a5d31f9c40a52e78d3e17aa962d2c510b14b9617592e3830603a40a452bf8d764afa970c8350d5d446e88d8164a5bf138c5c447df892e411c3ef84a8998315a466052dd8aba468a96dc0c922b54b6600e81e4a5af198436752d588ee1922969c4f7095d4b4689486ae90a7214c35452cf8d122e42966c3bf224d4b2e342868f171d4b2686590d4a58f07742e052c5906e4732961c6770cf62e0a960c17d01654afe3c9883523994af601b88cea57706640af52b989ea13845ad51ef83e247ba760ce5b1d7a15ec76052b78d761a1483151d5a3aa1aba95ac6850d162cb2959c4f509ee2d9294dc4eb20c521ee2a6887a928f030c4a347c988ce1f227ecc04d1fb13e560b98f94889b0ef422647b582f21ed21a1c26706852ede2308bb68de7030c379491982ea2462446c555111937be05e8deea4c309d493045278a7a149a10bc267042d21460638850909f031442751bf84d246fa1b4c67706d13cce2aa929a9d87013479948a188b63b0a01ec03d114125560748954a5630cdc41351c78a8a471a41cc0b710711ab633b86ac92db175c4b64f1184f63c422e4c0430b911c4613c8710a55f171c37347d38eda1f4a956c6bb0f1d4aae35d86bd12f54aa6336831aa54f1be486d52998a12163a941c8370d554a060de81fca4df142c35c50cd8a521264470504ba0964332917c509245d49b60ea8890a45f126c8d651df86a2248a899c1d50c2a472287fc2730405437e015801903c942f60de8200a163030437350af8ce60bb282bc18b0b053f5e1c78da69eef033c04546e79eee1b9a482c1b512093d5e29f854d0a9627fa6e6cdcd25023d5a7cfc5550989338634986890d1e33827b9c3c1077e29ea79ac1b104d607ca799c2471e5f16fc0df81e29dc7154476ec49b0a653b6e05e846113b93b5e3428f2e9d870e7c21f842e9d3f0dbc1b6832506413a162ed893a914f3dcc10588a69bd30dac7cf83649b63264c4d381d5138d369e06881a29a1f0894128496d8cd2198c337916312a309cc0ff494d808e46ba3d4c40d0892010405e845d073a25344a887b1234e1ea43ec83c309f212024a6c40d0892010405e84e709da0f0c87f84809163139c27684f3195d1d2e88881a28e93184c2d8465f8d0e166c45886aa8373171c4a640378156026402783ff0e963a7c01b840b08123d0c24880371d3e1d2c6f483ff009e102c2028f350cbe16441ff840b009e101479a865f1a2649ac0538099034500de01b8e9f0e9606e4702804f01e610249418db0806f3a7c3a581b907fe3b8c20280370b0e013c8998d0e806f163401b8127009e029c00f8ee702ea05ec7618edb061e051a01bc405006e16340278051024e3b747698ee71d0a191c2348da71dae018405b820b04be47fc3a4896d1da206c411b81d69dc70ffc3a58e9f1e66013c6f481b901e610247eb8db19b623b8a7ebc65f2266029c04c86cf0716068a799c04f080a10247994f378a7e125c2544f2fa1be1b524afc1b112bd3ca637b86ae8b0f161c3674f11861a1c52779c1df0b813b1615d91e88e43188c1c187209d6f129433a4e9f824206e26e6c15902a23732744c66b0ce60bc26f4c1b9024237a43a5804f08163c8a6f4c1b901e6250c3a583ff009e10249538ec49b6712ec367474b8372013c029874b12cb048478e474b8e9606e409089648a3f147c09e4d4d8b7643bc304496580a6013c0958f388e970ffc6f481b912ca3a24029804f254e25b409080591e6e3c447798d4d1e521d2c7428db28e97013c029805102423bfc01b8061046e49b479d874b08be49ba6a6c0a7013235326f4c1b912ca37a40908e9e9d630aec9144e9f80a6013c7978f369bd34a0c2c583ff00a637a4953926b1d3d37a61ff86811bd2477a74fc053009e3a7c09581211e713a7e2c681ac9d1303cc1c786430c8e478c1ff80ab00a6008c00a8e7b07a20f4c8be85bb087a182273dce7b082610448574e7ba162103c85e4e4f813200548d7496583722594079905692cb049c0dc48a784123f5a2b9c0150ae522860ac80b900fd1c86368836c8cbf008c00a855507a106e632f922f03721c842c688a100a6013c7e488a58246389a450c053003e005407e8e548e4302ac0dc80990e4106e60dc840f0cbe014c7e48eb08373197c0dc80531f923a9232fc409080a06e491783ff1f92013c7548e2512ca16340918e5283730ffc011801507a606e42f6805b114e22820dcce4f245e06e4029865f114a3ac473d85770af6381472a4e7b80a63a2435b804f1c4e05e422f80c300a239ec1ff8023002a3adc94c87b3237a0f4c2df8e6b041206c409181f31caa0aec15e82f9070a3a7a75bc51d00a63a2435b804f1c4e05e422f80c307fe3adc3d9871f237a1ffc2b785170962014c0278e2700a239ec01180151fb2016c0888e6b254706c40f94eb78132014c00a806123123662744c05100a639ec12f826d1d12190c75b52998156014c033892b1d5d2296452922e8cbf48bc94188a500a61634027865f1c4d393e1ff8023002a0f4494c83ff245e12fc9518e4f254f)) (q (ReplayFast.packedGroup 6 0x3fa46ff823720a946060569180a877190c88f5439813e0a926f7c0411bdd50de96a911ea80302740589400a86b168c321860aa07300ac81c4ec19d82049c7e15433874e00c2a18c3a725aa10f2a17c01b005e320aa13d4271cb6048c716542d8c421e5c3ca542b876a10f2a14c29f04b1509e09081271dc90c4e18993eea84b0bec7ac4cd18b4617021d9c3b308791bae17686eb05d132f69b98cbd0ac23342a11c617151d508682a820b202d507e28b8590a83b09fc0ff541b8ac22d2a5f5cc19065e2faaa0cc33506ed505e2d1911f0c1e06fca064fab9f56048c79653438876447a856cfc3215a0dcc8375065a0be1014832533da0f24264369909a994f4d0c99e8ca6a82b185c54b4bcb8b8e2ae25deca85156a11fc54a4baf8d46502c33a4a65977a2f2a52dc335175d29665328a5914b54fe6a06911e92f34fe44bc8fc698cf1414633541385da50460768674a81f027404d836aa81b183c316822aa8170ac4a0553ed80a202a49f643dd808e0f729fcc20d27f1502e159803094cb0cdc19d8a64a81300dc44d5407850207faa02d38d16bd38ae0cd85858a8e16125fcce2b1e492f2e5fc833b1795161623f8584a807061c1b55401892219229ffc4990ad2455a9fec67305d12ed619a833717694fee83c905506e63e8a9d8c33506094ae695c93b0a7f325e48014bf18096040a5e1cbf106762f0a5dec337066a2ef242cc77d10b14fde34e93f2a7eb03940738674a7174e2c52a53f385660ba29f8c18106d54fbe35286749f2b06d47ca4cdb956a07c466d53ed809e029c1b5813aa7d70bfc9cb53e98d0e33229b4c6ab239a4da2962c33506d1307e962904089fb4fa427e8c1ea7d330cc2788c1c983f139c60f53e7802a008c02983d708514f869f084fd09ce31aa9f2cb6709de2e429f1c4f30a0e2bca9f0cca309e2318a9efcc1f02222efa9eec2ff02754f6e04e809b06d93df677781231ef94f660888f22a7af0cdc1ba53cd87824f329eac4890b2d4f4e5b483bd16b14f462a08b68a74f4e9c42246d58d1e1fbc36a53cf8f8a1f5a9e6c3bf18b14f2e1de80788dbf0d7431a86dea687125c9a14cbf89e632fa94dc6772535079e02681e68fdf1fbc26e53c98cba1492429c68510a5412636c904910b14f1e0cd81111db14f163b4879aa787032424147a58f4a1c229e0c0c9277f098c8b853bd87822dd240ac71b0ff615ba3e0c7c110294eee145823ea773048478a48019002160210dc21b0db14ede0f885cca14f429c11a53b5877e2d5a85fc4990ab242fc3a953b387620ff29d8c50309da31729d7c0af09214eb627e8b5ea75709f437153a981da483295bc677256d4cae99586c6a74f44f429253a58932156489753a3859e0c6a9d0c02b005e12929cfc56919151e9e1dd91268dcb1b943d383c48ddf462c377539d87763cda9cdc01b005e0f42909c64f2329168633f85a124254b4e14583748fbf1514969453f8a7e1f7a994d37f06354ace99492b30a0a22c46515329a73a4ca49cd539d994232bc2778c5ea73731dc2718cc2a7333c8c0908e9a97d31a14345868717d14e5e08b813aa72b1a649be539388ee4c8a9c8c68b0d122c829c7c50309da2d6a9c6d38d173215645c8538d8ac215745c3538b8a0a13cc5c453898cee47529c3c5470a7a2db29c2c31d063e01b49bf538389da2c1a9c0c06b00da0c7a633c4f30a0e319a9bfc2b5056e00c29bec34b0dc14dee2b49040a6f315842758ed6a6ef15848b050bf8fee1fb489750b7a16e101485f52bb8a924aea65cc55d19714dd60668648a6e715a42ae8cc2a6e32dbc9b7c54117254db65ca853d17354dae23f857ea6d31a1c3448cc8a0c719dc8315367815e05229b2d0df0ec14d8e338831aa6c3154c24d84c322fa0e9c9afc04b07a54d769ae8a050a8e28729aec54f0a92325a4afc0c512bd325664a85470a92280a9adc54f133d325664a854f14314d660cc8780a6af4d5c5b7854f13894d5e2a3854913794d565b8854f138d4d4e2a9849b26a3013402484c8a69f19f4157869d0ce94d3614286f78dee1aaa9a5c61926930a143245347850a4b529a2c2af06454d0e24c8ca2a68318543c9533b8a7e4cea99fc6cd02920c8299ec49519794cee1e087dea673184c1e09194a2ef0f048bb53378ad232fa99ac0cb235d1d860a48761063d4cce26c8da08fcf1f9c40a53318ac21b525e3c14306be2f1c299532f8b361a1c87344f789ee2e728aec32d22b94cb635182eca6571e8c8f6532989ca13ec633532781a23a5c15251958cf64652992c67d11394c8e34c86dca6431a1c355531f8a9615344de531d88f64c6e30c864892170ecc48543b5805e00741da53198ac22b2a3a4c3c10e914c5e37888110e914c562a78b689de70c941578345063920b615292d48fa301ec41687d108a90ed61da83a71de5320e2e085f907a1241e01b890694174c5464189fb0a8e282a641c5490a9e320a98ac54b0a8a15345004c29941a153c64249e79852153c4f3531383320b9a829c28504a10de63a087a303320c9c889831b02620cb4829837900e20a1412a47e78fce12ba96ac46f25a94c4625181450a654c3e23f844ca61b0d6c985c6a10dc121ae2b0886a8437086c42e476182921d82954d2a90dc14c26889831b030a0522983d1050b654c161418648a607018c03088f724fa171c6de53018346) (q (ReplayFast.packedGroup 6 0x150c3c948958cee153c95f488b8652488a432c6770a9e4752430c04d28651eee027938501d200c23bbc25f21611bbe0be806b01a6466a35ac1812305160e8b182008abf178c3af44d781920a4424187dd0eed135623183a307d50eae0bc8dfa8743049c0918e1e8667168c30542c38c52182a0ddc5531db906de0f885d0835b1f843dd40f581ea237a085c1231de903e680b82bd20f103d607a810b057623a4028804f257a13b40888f051e460bec2fa8f0681eb042c34b82bb10ca06b447480a9014e137c0db88950ac61564370832d0222218495e850d11b219ec2a2849506660d9446282c30d7e0aa43bd882f0f0a1f848e38f9301f203dc07a83a1060e0c1409e81bb0ddd0cce0d688e9014e02649be81ab1196370c19993c6836f042c34b8865035a04440db88fb21b620cc3bc82c38dc24df419688c505520b0a198c0c100b906de15d88e9014e02640d58e04821721940858899117d042e432810b036e23a40d680a7013206ac276855f006e014c028804f117e232c4c0819b118a1afc1d584d51a063b6476f833309ae134c1bb837b065a0cc410580c1046a0bc437388fb054e431226ac19b075621842af8563006e014c00f801509b225f409083331caa0ddc1bd8103097e0cc410580c11f5a1ecc01d92328757014c028804f1da613647c543338f3a20dc86d86b711f506de47484ed014e026445f8899119606ac0cd8053009e3b9426c8fb8821721940d688e9014e026402784ed02161ad47a281231f8606ac1c286e082172254432851511d213b444a92f1014e02640298051009e23ec43088bf251e1a2444c8981106620f441f88cb0356231440387a30336243c35f91fd06ee3b9c2c18f911f7612fc13080c106661354085845d1f6647fc0db803b07552196474888b09be247446f928f107a201c480856122c2219249ac5a9214924c600f80150a1a040a48ec8df11d223ec48085611129243e027890f1cba246e0918e2e921f04840938ee691eb1a3c89b86d891173f244748053009e240447a888b11bd23d647a88e9121e13b448d490f92023f24487891b92e200dc770490f91d2014c027888b8ac23d1409090fc8d6b014c0278f252132134484741ad91d206b427688de857f36dca0c41ad857e252c0d680a7112a24c447480990356066c17f8fa4835b0afc4a5893111d202a405381ad12e21a6434e836d121e25cc19b8037127a1ad435990788d6b0afc0538099003e005428686b5020640220d6c91d129623a44c786a1057e1a7c4c682f7123623a40298935111606b47ce493580a2013c26c902b1df5247615f894b12621a7447485610d3224740538099009e06ac0cd81111db21ad4772493191d224d444a8699126e1584498494b857e232c79d88e9129622fc86a883f0f4641a448093c7290b0cb493d53c7a2922192834c8e90ac2237a4a5c6a11296237a814c5470f253cee15f8099014e06ac353804f1e760be45fc4f3b9e76029c15f86a700a2007c429832d27d53cee46f8f3b0d42240279dc8e9057e026405381ab0d4e381617c8dc3809e232c9e388be91eb141447442c58aa6227215fc8df11d240a46e1948509d61a0c354883b106620743bc8e051e761a8445f869f11ea1a0c16282bf0cb60cb437186190b993816341869f11ea1a8445f84d91c0a13ac35488330ef220ec40e9069065a0d2c462912f85520b02834c6e30c321742814cdc30d4222fc46f805300a2013c79d902902223bfa814c8e9290a370c79d86a1117e237c27586830d5220cc3bc90290cba1354162502991be1a0ca4288e909d6370c35088bf0d5220cc3f4912e9e771a8445f869f1e0f23d4702c1f1111d370e47488df00a6014402789010ac2381479d90291b86048c7dd888f071e082c8344e0591d2237c4808561290a13aca4388e911be24042b08051009e3c1c0918e051f21521ea4488f50d4622fc353885305f6521aa44c5c71dad521e02782bd1e49521647488fb11be225434c894b8ac2240249ec93d0ac2252a4c7c98f0ac225c2487c90f0ac22472a41c051009e19c433482eca9030aa419782c0a8ff18a488f50a1864e42829b1d0a5044a4d8aa3ec5e9280d0d0e0b983429a1f0c9c687544b8d76512a8d4c55323514976210925c9e2f082478b53418cf24d028e0c57f2382451a943c679250d51ee2a086f0a8f315442c95477809651d689280fea8e714242c85471893204dc29247a78a961e9aa37c04b07a151b60d09468a19f432c35546338c66433a982c275260951ae31a86e2a8d30d541a980b2a8cf06642a48580a8cb1574413546391760d141238394a8c3182c38885ea802741547f48dff0026405a9c3c2d30ce94dc69c39370a8bf0cd4598545d88de1242a2dc54725352fae5f58c4ca8b3082480653e98b4e50ba670cce127d111f62b0847ca8af0b6433a54558c5a510c32453d19eae4f445bd5383a7062c3aa29c47b218d51465248a450776291aa27cac90a962b1aa26c6bf1685512e35e86bf182151261e3849d0991511e313860aa88b1b4c7ef50b98302503c0d5503580d601b41904fd1a172427a052d035014a3f420a7c14f045550ce03794329c273fec709823720dd2b6619b833515b142ee19a83068147025c05182a4a17342e436990baa87302c4a1c544384e209dc305544184e208aaa1fc2fd20f14ebe04d93aea87b) (ReplayFast.packedGroup 6 0x12aa18fc06f00da01ac18f83230d9a19cc29b4dcda1aa44ec86848759b9a21d292ec5091f3d36de6db92b0a4a708cc1188e62a06b0c9481a445780f6115a919c54926253d1e0908e909baf0cdc6eb4da59b4a38ca6e8cdd11e8e055c7254525893214926edc06d00d60abc8894dd382ae374a438cddb10e1488e037806d0c1d01de03b91fd80da01ac192831ea3bf212c9298918a3ab18a497f82c2a33700bc01682b884970c9c1258275064206140595185806205149c251838b4600b411282b7214a02248898477028a10f28bfc3cd258d45ee11283271a1e095c89bc0cd231144d693e896d0c1544be2a48792a22b4ef45c150fd881235c2862c681218a2de26aac0c3018235520fbc1b1041207da862c4f9171142c65278b9b03aa2b3a834c68116f9418611288baa0a745ec2d850498b364a12804c67d171d3fce0df88609f9319fc34093d316fd3ed634590ce995b141465648dd8d0223727d9c5a90c153e4634a93b69f1705f49234f4f8b5218dc3054f4b865e43441ba821120a53b9e17482ed030e504c08b4ee386960e42766c40b1fe5383e00d8e0e9d7718dc8ef4eb5881e4182757c33b0d163a8c37d91cc9d4707c4897428f87ae14241e941d7818209740d98039045e0834147918503ad06762bd819c9d431a042a986ce9d3b15748204e8f8d12156489547ef8d1e1fbc8a34e4d8aa20522724c6cd04a9391e02584c29c833e4c24a91349c7b0cec15483049c4f012c07e47ad8b52511a3a3ce270e8e1eb271ac23701764452718c0e301ce14ca717c627200d389e0ac87ac9b7b05640a88dbc9c4719ac9fe4e1f88d64aba70ec0b700b9385634a81f12901376623883fa9bab51a43704db79b6e1e026e2c58f01a6164248dc91b02ae05446ec491b9b8a05647a7487190e23662452c7f91b1921d66cf8e4702a6396a438ce5502a639023fcce3502a639323d6cdd502a237023a3c1571e951d160ea8ba4888b2c9c0ea8abe885b04b40918f22821704b408543f5840607fc16b916287434fd407e40df81be04f205cc55503163e4405c416b839608aa05cc127031615542c980b902d205bc0b589551c9102e605c83a1031611142aa80350b22142428589f107ea12c41b8812300c215dc340819d0e8e1d143a191b70e16017403f807d0912123c3d689551dc649744f987f91d3a3aec7ad842d1d1e0a1c40447f990ea21c42b489f928d249ea3d6ce2f1c4e3b342348f5b10120a1c70f444583160e842aa85770d0211144aa9009096205ac3fc803512aa02e40308371033a1d143a1870b00fa08b43d681231c5e11a471888a510111eb64aa80b900c20f8c3d68809114a136448d8ea2914b246c71147f992aa0ffc1fa88a4888b0ffc1fa818b01720e841b885550aee1a0470a8169033a1d143a1870b0ff2387401a807f00fa185c2c88ee31d6a137c28590ef1d5e11942224e298746148421a4e1d9c3a0dc405c83a10aee1a042aa818b1c2a05a40ce87430ff21d1438583ff006a102c03f807d0b223b8c28590ef02463ed430b81691c5e38a423484449c3b0e8434085551c2a0dc405c83a10aee05a40ce87450e161d0c0c580610aaa1a042c88ee309be142c8778e1d1d463aec01a846300fa2024116891a9c3b0dc405c8169033a1d0c03084691c3a202271bc1c524ad38768778371017205a40ce87430ff21d14385803500fe01f4116861712363a84222c521088a285c95b85709237062c130826b04ce246c7ad83951cee3874741491b8316246a70ac3ff07ea02e4030818b06e215dc72080351c9205bc234819d0e8a1d0c385880900fa08b470a8fb51c7a3ecc1358267072638d471b8e1d864a1c421d0c18b20123e2c77383ff1f920e840a981590aaa1a042588e1d1c2a3ed60c3871d022e0b4416f82db05c6006401694130b760f4a70ec15912aa38740b5c16f02d638ba70ec95507fe0fd40ac87ad024638bc2348e268f5b255405c8123030a0dc48248531074e38e47ec8e1f1c3208347da87ad1c3938c60c28955017201840918e2f20921474298856f0ff638e438d8e1f04ba38761318e1d0c0a38c2824c89d029540ae28e8148a01315542c84fc9831615547c84fbb83961cd271cc37f0d9d0e867c5818b0742246e3238396874315543408f5b0aaa062c2c886811f163b9c25f83ff07ea38e40ac895507fe0fd425f8fbb114a0e8448d826102da02e403088090ede016c4274fbb8246388a48dc469123538e60a98159017201c4030818b1c92375c720816f08d2016c7d988090ede3d6c4278e389f6709847ad8e389f5b0f4c01680fc9dcf15540c58ee71f2312fc2c84ee78aaa1a047c88f9f0a123b9a7c8c18b0aaa12c42c84f8b83163cee2aa85929e4b051c76fc0191dbd3c1e15483069dcf4444562807b16ad28e6549807b147138560918e149dc301940318dbe9dbf00b41e94edd823e364a3d6c06504ba08bc8b947138f5a1c4a4f5ca1b033627aa769c1c504f207f272ec69b1c0b080c056811a9bf711d41d683fc9b87002c00881e893d3066c0c989e89a0725b493c85c0931f11b4230857e931b11b431249818aa214ca4bec281040525be060896f00b925ce2ac917e8df31be4947497188b6120a4a5c4eb209124f62aa848b253115b62b6871a926f1864414491da5aa18ac304490f8c56182a480c6cd098923a61a78396918b))))) (q (q (q (ReplayFast.packedGroup 6 0x4b46c480db1fad003e007817b02de36546c494a901b6369a007c409018611ac13480650e36202438f910b0dfe1ee48ad91bf0b8e363493c90ff1b160aec01c805d299e361426c800f075546fe032826908d6456c06191cb22f21c7c3dc840901b61bb4a708d85299e36348df811aa2b7030c38f87b90812036c2e186ed29c2361408b811b056603b4a5a85a121be362a426c26904311c5e032822f22e1036e06d94ef1b3a21346cc80af0826103ca688d9e81b753bc6ce80db109a52da06dd4df1b12036c0318d870306071a06dc0db1b1a1c5c6d194cb0e2e368ca778d9d0186456c06d8d8d02ce492ca64c20b2991537ea778d9d0186456c06d8d8d02ce05f40c08d871b2a018c135924b04161c5ca578d90a2b7170c4268d9929de36740b380af29ce537c1fb83d9074a366c033923f22b5539e06d8d8d04d6539aa6fd4df109a107c6cc484da9de367406d8d8d02ce21346c28187030605fc6ca8d871b4236241358063018e102487a54f188021ba2426d4c329de367422e80db1b1a05f40c08d871b42365406184d91099539ea738d94a9df1c5ca76c6411b4553a610594eaa9cf06040c381c71b11534681b8d96a8fb106c6ec40db81b602b4a688d92944f52846ca43ef8bc607fa06dc0db0e2e368a06dd4e901b6071e0918d8481b706f40e28d8f038e036c6c4817d0302361c1918d950606190c6c78d8b1b22094c1178a2681b7036c6c280ad0e2e368c6c994e705aa4a0206dc0ad29da0aec38b812300b6368c6c494e702fa06f493a80db1b4251f42e18d990756136423487290f720fbaa76c0ad03fa06f438b94e71b4553ae3238d90a9d302b492b54e79b160834a6447178e2e537e6cf923d025a05fc6c447178e2e537c6c44717815a048c6c28d930e2e53446c64717815e539c0918d85017e059c0c38d9504de060c6c3806323961ff46d086d3131a170c2e387171b31537ea73817f02fa06046c28d871b423654a6f8d8d29c609bc369806302ce02bc38f884d0f2e13643118d990b861c5aa73c46d1b41534616a94d0a9cb11ac23084671b3236746cd841b067d537e0918d8929be538e06080c329ba3642a70c4d907dd537e0c08d9504de3684369846d02fa361c0318167015a1c6c38f87910f2e188c2e1820324fa0aec1a18d8ea9bb191c6ce54db8016363c1f885c324f9536676980651b1d535e15d81fca9ab030c38c54d3a98a3642a48d4911b1153460fe802b2419533e1399279040652d46c554cd81a23c2a218c45b073e10c2a65c25f2993190c6c852778b8609e46c782731b220a046d1825b24ee1ff431181138da63682003c0070012044a488c1fb0e4a2442a63c253045e083451542df9b0a0b7c6ca429184ba08bc148541181d65042a62c0d12987048c6c454c19b3637ec6cc54bf8246529aa5ec4d9294d43d622f90f4a977019413387b2a49f097c1328d91249e363aa5cc2c708ba52de22d84611b32366c6d185db1bf552d61048d9305aa363290ac0dd242952ce0bb8d9305aa3612a58c0e9022d52be3218da2a95b36144aa8d869c6f096c12e825f04c6363c6c68e371b4538ee0bc81751c76361219cc339090952ae1638409041a00e476c54a98706364aa53c11d1b0952962348da0a94706046d352ff871e364a76cc0c300b91f0e0648484868308bc1a04767a93236340de80c90f861f5441091a70ffa11ac20484850672170c93e92751b1e09fc93b8d9502ee3614100856385aa364a19cc40908d621041f78ed90ac63682149c25d00ca4824117876723221e5c3b891ff25fe0ce414948f984d223e2a4ec6051b4636842368271054a091ca4e8d8b1b1a06c4136861f104246f40fd82bb05ea364aa50c2cf1b25527e057843ca93b49f42f882ff1b25476603291d8a93747a46c35499819209b410594978812387aa4ac25f11d9444e0bd8da080e7000400480729db3001400582630192117438f87970c3e18842e185c71b1a368406482630da6365413f92750e3208346c54e3ba3ea361a655c1670235174e2ec85d297eb10647424bbb9e3e02ca576c6150c262c02570c4ff0a0a32aa3a3c7471c752b6e19b833517752b6656c8adb15c60cec5764ad995b22b841978ae897d73e8c0928ed894cb29945f54bc997920cec5fa4e17824a04ac0968e169b5f0c9c8894da99b5208cc1178dae9b5336a41188eeca927269c07b8ac89d5348fc7544eb9a9263ae42218d9ca927112421f8d9a928b030c4a28970a85f00bc0e4942f07ad17a623c947d0bd200bc1fe549188ba15f42038484a1fb43f46bc548f8d9252363238592a90f0e7ca43548b80860412a44d4470905521e21f8971288f1f5c3e28430a7fb01341eb51bf857646fa4b8c43f12e1346668c86810201346614f867d05fe4ef41508121024e342468c817f03454f4e0bf91b2a77b19f417f8cfaa18b137c364858f20d3431433e868120d213842758b82a0d319f49de9068a78f11e41fe53bd89ca2e7a9dbd1e109054c4e93e927904ad4bfe1348620801f003c1f55113a226061418d4c418b1603ea61cc0f713992ee633886031d3d29c619a833717712656538819b03262652538ca710322267a607c0ef028d302e0ff82f094b70cdc52d4bdb97b6302c1978c3897c3303c5f0832f18814bc630b8242a58f126426d52af8c262bba86ac01b005e0f52255c49509ca) (ReplayFast.packedGroup 6 0x486c6c741f980ae00b42b883f883ef015c6c2809301b200b42f2845908ea11c46d08d9b1b3a05e403380c30e3e465c3ee84cf1b3e07dc1fc83ff082e25c46cb41f78bca368402b8d8508b205e42388d9d0186036404984751b36019c8cb84cf1b3e472c8bc85c307e6048c6c98d890bc61adc6c685190a2e24140fc81f70b12127c6c7820b1b1613247618d908bcb00b42f2910c8e4b1c9402e475184160cc4392c00303e51b9e0bc8da08bcb015c2b8c41f2479158e3928904886b5314059421d84e600aca6b408f8576080202bc08f00ae368c1408d8d043a09f46c782771b22082c92882bb144d10ce0d58d88843b023c02b8da3050236340748d870506365413e8d8f060606d4049821d0ea1015e21980e91b0e018c07680eb0126338c21a8d910ac6015c2b885df1b3115c623591ff0186537202bc5630ea2023c21a8d9104e636340748d8704e2363c0da843300c6024c76e91ff0ae2366402b81b88ae3023c058802d07f9158e0748d87011e10d46c882751b2a09c46c7830304e636340da8093043b464410e4435886a36346c982d5144d10d6105802d086a11842358d9d296e366221ac0c1086603a46c380630126023c058802d01b610d46cc85c71ea61d5a21ac3fd221a170c1ff924a886703a4201c7fb1b0d023e07680eb005a338c21a808f1b32177c1fe41699b3604e62e18dfa811f04e46d18403004a007c06d8435016602d40478d95086636340748d870126171c23585631b1205a47144563816a525c16341398806009400f80db086a02cc05a808f1b2a10cc6c680e91b0e018c07680eb012600b46718c23131a366c2f286e70ae219d43018bb91b1e0aec0da92510ea246f48c887c50f66087409c85628dcf308c21a8ce301b603a407580ed011e36544c68d9b0806009400f80b3016a361c04980d905c60dbc1b6830106e244c46c882950ee21cbc48c45e599c6036c07480eb01da023c6ca898d1b36170c2f286e71b3126363008605131a19d2373c403004a007c06d8435016602d40478d95086636340748d870126118c71481691b120b1c20486e69c53018c3ab82bb0e39308e012801f01b610d405980b5011e36540748d8700c603b40758093005a338c36d86751b4205d43008d9b08ca148438f87cb0ac716a42b14403804a007c21a808f1b2a10cc6c680e91b0e018c07680eb012600b46718e291b32308c1ff8419083a107c6cb8d9d1b3e082c6c892611b1205a42018da09c53009400f80db086a02cc05a808f1b2a10cc6c680e91b0e018c0498e291b46171c105846b1b2249846c481691b26472c16883830ffa4f6c36886249c5310cca648d8c931b1b6c1718e9e8ff705d46d04435a9c6023c6ca84351b260b44655443588b210cc6c680e91b0e018c04991cb0e3e1ff43e587fb1b4610d423a8d990b8e187a21ac0e91b0e018c04984590e3e1f2c3fd8434923324646d044359b36116403180930e3e1f2c88f84350a42368221ac459005a006421a83a3073e36646cb841907a51fee22c847908ee36646d08e291b35023e04780ed01d6338c2e9808f032e03a46c38063012605cc2198d8d005a15c438f87cb1b421fec6cd85210ac710d41d185628ff7361c3028f951b1d15c66d084690ac74f1c6cc4197803e009406d80b5018602cc2398d9c811f03a46c381730866363404980d9003e009406d8da30ac602d406180b31b3a11c46cc8da10b8e1b4c04788231319023e0618d9d1b4211bc6cd8521011e462c3fd813d0ae215dc0cb910f1b11158e6d1856301d2361c031809302e610cc6c68edd0e3e1f2c8e587fd005a368492785c71b3237ec1fc94b71b3610646ce85211142365a927c6d30126263276ec46b08ce53022b1c0db0ac61a8c08d456381da03ac67185a90ce910ce2b18432944f036c08d4433805607f2049c09304b600ac21981fc8d6b24646cd4433812610cc6d1826f144d10ce049825b0056495a049cda11b1a09946c7826d1b4618146cd826b1b2a3b7418b8d870602097c6c880250d6a007c9308d89249e367404980d90a42246439b87cb086a10cc1d1923f1b3240dc0968d9e9dbb363412f8d9101b6009412d86b504d6365400f92611b1202cc1328d8f04da368c0158ce30e6a0a741b291010566537c07681c68d6b36341328d8f04be36441358d9504da368c12d80db19c65384a73836f0d6a0dac1598d890706180ca0982e31dba3612a73c26d1b4611dc6cd84791b320e8c6d082651b1e09ac6ca809301b20c0418b8d870a42246439b87cb08695386136863b1b45493e1368da301b611cc92754df8db6180c33a54ad82f632ac1688d94975f05e40ba94ac8807014c2bc84df08be030c06d8ce310121f54201923d00de0eb423a90f30a3a0ff4a6f811b0baa00642518baea9bf15e406180db102a133ca68c1171b09511e230847b1b363ae4201839f288d532e01783fd1bf60fe422c8d9b29963682a67c16f21e9532e20f84191b3e365c91f8579073e511c42a54b7883a3b2a488c26d09b2171c48854b588c211ac2338d9d1b32366c0378842a8af118413787b2a4f3444c6ca51bf81b6045a8adc5c707d90cc61058330a2170acc07694568807030c23d8d9b1d72116c240426984d253a46c64269873a11ac20185c307da469c26f82691b2203041068d8b247a463416a8d951da632aca5d8d8e84d3)) (q (ReplayFast.packedGroup 6 0x65e02b86431b46191c6ce9439000e036c2338d8d1b260e3c6c48197297d119e204845904da364c1c783831b1236546d088510da648e43ed44359b32338c23384352871119e67186430c8e368c6ce86cf04920fc61f88d8e886b3d6c6c9443388123b62200c40f1289015e02b94dc83ef52fc6c440578186190c6d181f71b1a171c6cc85c300ae0f646cd840122d2365a200c467081e521a02bc3ff00ae190c6d1841d083e10646cb8d9f0b8637ec6ce80db288e15dc2be843280af07dc6c685c30c86191c14d8da31b3a09b42e38d9900ae030c06d94b507b2366c6d0806729523654369817b0e3e1e5c3104057883e367c096805683b308240d880391db207643a6870483ef53742e1927d1b1e036c3218da304e622cc0fb8d9907e3003c6d041f784e607ec0fb43efa2c607fa1d5c45d080220921b2cd991b1a097c0618459000e036ca4c8da308ee366c6d08067074610245d791cb10121ecc8bc86ff234e0faca5e82bb0e4907166d080c308b206f40e28d8b1b1e097438b82df9c7608760bc817b05bd07eea6583ee83eb03446c481c79b26065e16a81c68283097c00380db236e46f43a8923d05760472078cd9f04c6030420580f11b1a082c70f40f1a17a0b5491e409385021774459408f874a2fd202bd2ff1b11002e8df800783ea3664a528da10056001c6c6819704fe535c0038d8d032e09fc02b8d8502f207d46cc84d9011e361c07880ef012603640158ce307561ca43dc8141232e0194033800b1b1e366c1f885c3040a181c1708674828300ac0a04197800e36340158d95032e07ec0608d9104e605060a085c303fd07ee6ca81fb03ea366406c80571b0a065c1d587290f7246640038d8d02f213640478d8701de024c01591972976002c6c783f104f2170c1b282051b460bac35086d312e907ee0fa8d9901b2015c6c2819707561ca43dc9199000e36340bc84d9012607ec8cb94bb29b507ee0478d8701e2338c0608d9104e60fd42e18140832f001c6c6821d1b22030415d80571b0a05e4015820124ee07f2003c0571b0a001c15e85631b29001e0fd8d9103ea36640cb8da30b8e10d402b8d8502f2136404980d90282001c8cb456383f636440fa8d99032e368c2e3843501b60aec6c9838306da4c8c17e443583ea366402b8d8501b209c413a8d8f1b2a0af42b183aa832f07ec6c880571b0a05e40fa8d9909b2024c06c80db04ee065c1b29197086a0af46c48d95070e369a21ac057038d07e62e3820b03f107ee06080571b0a05e40fa8d9909b2024c10581f90b8e368c0fd836580ca019c3908d8e83f7015c6c2809302f2364c0fa8d9909b203648cb8123247a0aec15e8d891b2a0e1491441f9a086370c1f8408f811e07e46d180571b0a007c01280db04ee065c21a81f91b46015c6c2817100c607d46cc809308b211dc239871f1b3636846ce87b903f5023e0fc8da300ae36140b8806303ea36640498d91018215c438f87b9011e11dc2398d9b1b4236740fdc3a309b210241f5408f9b22030402b8d8502e2024c03185710e3e1ffc0478d8d06ca0af46ca82bb03f604c40168019003e009406d8da10d6a17940fa8d9900ae361426c8171005a1b442ba851d0a4210f46cd46b583ea366402b8d8503f2368c6c881fb06ca0aec0478d8d057a36546d084d9018205c404980630ae21c7c3ff91ff0e5e036435a86d10aea1484390c6051b351ad606d836f0c0a0c0435a45e586de4dfc74f436583ea3664a528d9101820d920fdc0c103f2368c0478d8d00ae36140fa8d990506365415e94a506c907e60478d8d00ae36140b881f51b32024c2e3846b03f617946c880c103f20af43b88d948bcb07ec0fa8d99011e363402b8d8504e209d46c78d95036a0af44888da083f707d46cc808f1b1a171c02b8d8501b2007c01280db03f6179405a80c3018205040598d9d1b220af42378d951b2636846cd83830e46477a2f2c1f51b3211ac0478d8d0b8e015c6c2817100c6024c8e5871f22f21ee40fc85e51b22082c0dc801102220fc22f2c0571b0a023c6c681f91b260af46ca81f51b3211ac0b8809300c6472c3fe81fb0b8e036c39041f983ea07e46cc41fb83ea3664235808f1b1a171c02b8d8502e2018c04982bb0282472c38f875722f21ee40fd801100b60fb20a0c1f51b32015c6c280d9003e009406d80b5018602cc6ce846f1b421ed46cd408f8056050404780c112a23642047c1410ae200ac04783648ae307d4a528d98828300ac0a0827f294207f20a0d4e31b2a175c2ee814103ea36646d181f988d607e21b2c1f51b3207e602b8d8500c605c406c80932666465a0a0c1f51b32368c23580571b0a05c4031809301b200b401582bb043a364406081fd1da647fc0588d8f0e5e0c0c0a0851d246907de2388d9c83eb015c6c286e700ae36140fb85e51b1a364c15e8d950ae207e42e182bb012600b400c801f004a036c671877103ea364442183831b3a0db41b280c30da21a7c9bf85d50bb619d46d180f11b0e018c91d41f58ae207e42e18093005a030410581f508f244341ff8073249507d604980c10ae207e42e1820b23b2363c02b8d8503ee0af46ca82bb1b4652540fa806306e2526a0fac0c1292a0a5400481f50ee51dc613a827b1b22363c060820b23b117962f181f88ae307e42b88d9d08c2176c6d14571805a116478043f39b2a) (q (ReplayFast.packedGroup 6 0x362c49692751b32170c1d540938016361400782c7298501760058d8502ee003c05a88090dfe027c04c8097000e338c23d80571b22035c6c982cb05ae01746c58073a956157c6cc405d837a485202bc1f5001d00a63af8d9880030aec0058d851b2a05dc00780b5013e48f40918d89058e03446c8820b0052365c81b8d990812024c00080091eda0cc2014c03b0122103c38c86ff0012461c0f9400f8186015c6ce811300ba366400780291b1a097c10580c10282365c01d840f0e3201cc03381688283044c02e8d99001e00a46c6825f041603041d281410f66019c6cd81a90b8601cc1ff833e835301746cc80671b3611d43af414180ba36640a0910d0282044c02e8d99001e00a46c680c108f211d46d18d9b00ce0fe42e194948283003c0148d8d0416015c6ce91b70122365c02e8d9907fe105c0a040918076103c76c40578c82024402e8d99038a368c02e8d9908e2036c029805724f2486c6c780291b1a044c007825f04161d648d240578352366c033805d1b3211c40898053001e00a46c6825f0416030406d81c723b2015c1f941c780ba366404881c58b86376202bc113001e00a46c6825f0416030400380db00ae1d5a048c05d012106a602e81979b32107419f4113801648f402e8d9900a6036ca728da31b42117c2328d9d1b36106c8ce863107b104362ed925481e30aec00380db021a529a02ec05d0187001c06d81170dce361202ec00701b6045c02e8d9d29da003c0148d8d1b0a097c060846b266607e202ec3db001e00a46c6825f0416030406d949906ca102422e8da300ba363c036827d0166013c6c286e710be024e3d987191c0646f4001811103e501760148d8d001e082ca4c8da307b60d9402e8d950506024c3738d851ebe01ac2014093805236340da806508ba1024007825f0416030400380db0f66380c8de81f30222534202ec0291b1a06d4032845d001e097c10580c1000e036c88987b3237a07cc02bc2bd29a100a6007802905024d2401482791b1e0a046d1800f0182015c1ff805d1b16024c6c9841d084e108c6cc8d9f1b2e09a4078409384b609e46c7827f1b2a030400380db0126030c3b7884f052a364c6c48371236649a491e40c380ca0304889880881270a046d1846b012310746cc405d8072083402e87050eea0a4202bc0570ed6366202bc02904f2363c1408da300ae11ac13f8d95001e030404882931b1502460de921880af365c2028057005209e46c7800f050a024485e94c71b1502466cb84050076015c01482811b4611ac13c8d8f00ca09fc6ca825b001e071c6c48091041a362c6c980f10d6e163428c4091818252cc38c4057805209e43d6402980a2003c06080db00ae36748ce8d9b00ce00a46cc809108c608343208d8b1b26368c93a918d25020b5413185c31b2a36140bb87b3234e212c6d0402980ae367402880db08e202cc01485e3083a3dd2048cda100ae3674007800701b6024c20586411b3e368c0488263018240fc3b7800701b6030c6c481c7297d030e13191b52365024e231806700ae367400780c10c82368c13182df0dda1c642e1803924ea362a048c21d02f2529a02bc00f0122366422e80570b8617746d182630126030c1068d8b1b261d9c8c6862302263652061c0c1086600cc002803b007221046cb8d8b0f6e16fc0de877524b2078a049c45d0812030437f87070f5e1f7419c4057801e036c93a8d8b041a07fc0e288b2801f364400794eb1b3a015c6c682730123178c0fd4057a9d636746c8800f00a6036c0d4805708c2116c6d18d9b04ee01bc05940579b2252bc6c880570126363c13294eb1b3a030c0cb80931b1e06d46c98d9100ae024493c82750706190c1528da3045a23e20d4c0931b1e09946c994eb1b3a030c6c8800f00ae116423c8da11b46065ca5681791b09065e03288ec8127024c6c982091b1653ac6ce80c31b22003c02980db249a065c761847508f20e3c1c18d971b42366c6d18d891b2a103c033826d02da43d2049d4eb1b3a030c6c8800f00a6015c06d8d9303524934049845908ea11e46c58da11b36368c0d88067129e09b48bc83f103d106a66c994eb1b3a030c6c8800f00a6015c06d8d8f00ca09948d291bd22f209c40d480b308b2472c6d083f1a95a24346c241a980de06a445442719b1e0194061827704ea368c6ca927928ad06a62ea85db0c21024ea758d9d1b22003c02980db249a3b0c23a8d971b3600ec200400f8c8e003c6cc805701b63674061840908ba06a46cd9237234e1f640498d8f00da490c6c686430906368c91f826d0ac63b0c1048d8a8127366402b8d9d0352366c91b87b722f20fc40498d8d04ca241413886f3057632ac6c24093842206a400780db01250fc610881a91b3636646ce800f01b60fc46c6809392da024c30843f180ae48dc3d89191036a099437986431b4649e44268275242109c622e80c31b260e0c6ca9279057a52ec8de89048353003c06d806f248636346ce8d990c86368c13685630412362c0d4829f0ae644c20d4c6431b46367413685630412362c1f8819784e2262a007cd9900ae116421a86cd032e119c32186471b4636742b88d8d262617cc2f681a91b363684007949d1b1d06a620480c301b648dc8d387d9090a25c42bb8d97079e12ec6cf81a9292115c613685630412362c12383f08ac7030ca4b4467853e) (ReplayFast.packedGroup 6 0x3ac8fd45758aea14da26dc4990ad2136a66bccbd19ad225e309889688e7034c2394baf82f62eba6c9c68f2661364634e8e5c9b1f11849e1451f82ea147a4a8c43f086123b62aa88ec8cc7198c4a84d8d88ba53c26c5c24f22a1362614f8f3e9b0f00d470e4cab8d4e32aa6c2c55321d135960308ee099cf033c81748e78cf6239a671c2b32825338623093c0999f0ca4a314cbb86a64eaa656c551267d32ae3428ce099470ca4a144ca18f5e4f82644c4f525bd317e2a3930e98bb0c949c24c2783c207940df8e489847032c8174bf58cee2e5a5f5c04922a5119607e8101009646a21d8c465087e15ec45093cf10a90b76016920d05ba0b941d84bc582ee472a5dcc0bb22812ebe13792169507061490d4a278cd642ba4c6c17b0da648ea4c5d0b51cf525c676a908a92db1554285858e92a319a433882de929f09fc10149458a0a4b448b047c18f8230ea372c5612381167e2cd859f0dc91a5634a8ea2926b107c742492d8d0e18548314919a39e4a3a488c29f0c4650a2482c1991b6d1a5e83a888b08f6415a27cc19b09f240120dbc69707ce06da477c2a9228923b628584c4916723bc08a84c49163150c09b93a691530644a0c48978a9645da42fc677257d214627d939c909f166c7c8447388e600a2426c4f327b1212e33c859b0c26441444947f18b36224a395c72b0fe1210e2a680f7254e12aa420c681237120be0c890db104b476ca0c45cb8b36172a400d3531ac903c619480f08b67203c3f085b30d8a4a5a3fdcfa702463c9a3e8c2af01de3f2a3e5c2071c691ede78f8dd4848b01ec2a790e504891ed628a848b0a2d1ec630b912e8f5f141c27984ff18b91dce95c93ad18be13c46504771897e448a3b3c065238515ce2b98da91b591d8e81c92208eb308a40e74757809612fca3a475188c24b6a3a6c2eb05da09fc1f747379f12048c77d472984fe0812392c59b0e911c8e33d91168e431a2c38bc67723ad1bce1928ee28ddb1afc154882e8dcf01041e1871300fd1ad62cc864d254a182a329c85d228d18fe275928e8c630cd436c462383c2482c0f245e58bce183a009d3fb0025175e2a3936a8bab17744be45d18d3e18fc36e457da2be215c3c287f527920c1a2bac531029910d603a8f30839b10d40e68a908ae701c46d48eeb046e3c222b8c071046202922b1c3b12219157e04e8e9689ef2d84233cb5708c70f045ac41cd839a10d41dd8a82886b3dcc0e6442f939203dc5c044038196022a200c32f0676309a1f9c46f08790fc620e8e0c87b7119491543ab8de2194c2d843a5864e08948c1930886cb0ca4750433981c60522174c0e302fa052216fc3b107f10b1e5da8bc4852b157440042938c1e0a4623b892a850732f466f427989d61a24825427584ea08341048f8684eb3dec1058f7884e31afc8314269844a0c9c12b425b865e06447da421d8c4e24d2042c62d010907f632990e683f71a245c341f9832223220fbc02d003a03f20facb7b01ee270a0e3c8b1038e13fc2828ca083e713dc65641c79162330c45884f91945071679081211d3106a665d8561199d065e9cc8125025638820b4c66b0ce60baa0a0d4070c15044e1f385d081e30a7c1c840db8d3a255417540c399ca339c88d4093885a2faa048c6170fa101ce24a83c10a9612a202ec2250c1d015e338866905d1015622f817b101100a6141925e801f0404764400588be02f42208521027a1cdc8c587cb0e1e10bc002807e801714846444009818e3d92003c0472865000e9598e9a8003002c6c294c30002003c0688e371b210006007800129720004001800f01ae001c6cd94a5032d001e2328da080070004a528d99001e027c04e80db01aa52d46ce8da308b6366c1d68e428003000c6c68001001636140918d931b120b3c3b14003801636140018d8b0362015400386ff230e07cc6c98001001e02d409180f11b1220241c28008800f000c6c5803900aa002c6c2800f013e48f40918d89058e024421980291b2d000e02a800b1b0a003c04c80070246362416380570dfe02446cb800322f2017403280671b1e3fcc6cd405d801e002c6c280b5121a3682001c055001e002c6c281231b120b1c02b86ff0122365c02680030002364c1c2923d1d6207ca001c0911b2e003c04c8097000e06bc001803108660e946cc40578002002c6c28d93024636241c28055001e02d4003918700122024078817124a2361c9318d8e8013019403180091b1e361c76281f280ab002c6c2800f0416534a014d0371b3100060058d85001e534c0008029041a082c0618d8b037a3632014c00f016a002c6c28d9502ee015c3d991bd10121bfc000809f00e6365c02e8d8d057a1d5c3a880930b860154219802880bb00040058d851b2a05dc00780b500ae202437f80731b2e027400380db297e3624940805d1b15015e0008d9500163614007809d0132001c03280670012363c6cd80571b1606fc4308d97018601cc37f918702264a046c64113857a07ca061c00f013a082c0fe8d8c80e7003c00380db01220b1c0fb40578002002c6c28d95041a015c6c682bd112d015ea6c80019b2a000402b8d8c80bb003c04f807280af015c0318d8700ce366c0328d8f001e027c671927d1b26175c35182cb0cea14bc1d94057801636140bb800f016a027440487b30dfe469c049805700ba36446cb8091041a)))) (q (q (ReplayFast.packedGroup 6 0xadc9bf94330c220c6429b4749a90a4522391c5a30585030e1ae87490e4603cc10b80f5034e1df4024804304d22b145a286c30d8226ec5ab807b0322030a3bec21706ba1d2439181a701ea154c34c849b0d021df433a80fd028a038429b860706460d6c5a28b1b16b626ec088888e8efb0adc07e47238d32154c28587228e930d7424d821701ea1d2419f877d13024c344aa82f91aba358c68584d916b51df6005835d2526154c24d85190986012c07a8749074e4dfc1e18681042e069c68f89e326c2168c33a86a123a634540c893de8e9336141ae45e78016179a391c00b253e11cc36e43d79ac6361426c833f1ab901ce3a492e900e50d76a4283d70f3a1af41ae8c6f042e30841bb819913e5195e0f88d3e87af1af431480f50cae192c41b877d0d5631cc89f85f1065a0d6c5408c7122862f421aec6290e4619a433680f507ae02b4058835d044e48d401689da87af1b8c00588ad0d7a03d4391821718421a6463989410c960f5a456c0f50e4619a48528217013e0a9448e472381ea1b7c78f8722911f0644682472380161af43918c73042e30844a080f50cae192c314906b0be22a04196835b06be31c45e880b303e23c0416082851e551c8e00586bd042e30844a080f50c9618a483583d7865a0d7c059934d1e010f0e7518c6a842f03d40f1c34b24f506ce9be866b06961b8c19292a90aa2181429840f58d7e2cc2055c317029500fe01f8233036601f48ee8216814f0e1ca514099a822045a029c405204101461ce83c2809f155428b4037892a1c8a005c00b111d008e84690170043171c84d401f8c26232a005c00b257900567fd82092065002e07a800b006e17e41948099002a4624488400b8bf2007c028848b0aaa154472780a71c9a005401183d70042078c00f80ff015610f4029804f116e22b470c8e6b1cd239bc7368e33000239cc224800a80a3014400a801f01fa00840ef80370bf222b44a488b719e63d6c7324949806e1a047c68f5280a3005400f80fd0042077c24585f9115a01447bc88b6928713fc07b87e680a3014472f820b1cc524c673b82091cc5246607b8e1a915710147db4037806e478c45549078aa21b3a47dc55322dd22ae48c88aa91bf4ee474648ab91be22ac01b80a7041623ec7eb890691bf237c45580a700a23c3c7e68da71fc9237e45580a711be24646d388fb041608344b3491980424af400a81e5123200da46fd2bd006e00844a1893111bd250e48388ab00a204b413a4931a05a24662fd82fe920f03d495e86470bf23d4c9f348fb9156014447d81251fb6082480548fb80a2013c37fceed04123be2198d1870dfe0cc246cc51d0879233e33f90f09157233c46c88aa91bf013c70b48d98bfa5022467d1f9006d232e35e947a917f13ac48c46f989ca1be42a68f64909b184c2cd9316885b184c38b4037814e0264027801f002a00dc253810303463b2201bc8d9006e4af4465804f119e10b442688de885b013c2168051009e22fc46f813b21b60cb486548cf8a1203d201bc03711f503e607c8f229137145c0cb40a9897e2fc201bc037119e02a40278051144e520c9a793ed21f224c4287901c8153232c05480a70bfa250c1b689070be2226c19b92f4913700dc028894923a2226a483c5fd120d3b1e34d86b8928703d487c80a70132142c76381a312853dee19b91d09ef3155494c4f738aaa163a7b6c5431e25167e7ee820b1f9d16762ce859e9ecb13947c94f538aaa51ca79fc49b0e053cf633a831902d53966343868b14c1377e304860f04fa05aa6e8c59b1e7d36ee22088389b4b36ec6d24dc99b92055c0a98e589b9300040a88dde80d701ac9604dbb9ba205640a88dba9b6b4e347758b92894b15442aa84a493fb1b242c7422f845e378a4fdc06100ce37223c6c3270635020622d844109024784040472f8a120d0e2aa84ca82e705cc1a183030f1a1cbc09f44a18cea10d625184a1006101d603a84351b6a112479e48e793f628144fe8f5711cd1186230848488e71b842c884730b1d3cfe409881d0b6a08242e74f3180ba11dc8524f27808a0792784c54726b53c06247864898331aec35f8c18981f16b4111860a93c30c9c112825493b70524191409580c6025218ac185062a303a3bbc4090eed273e4e789db13c13bae5d085691711336699b8cd89dc7217c5cf4ee194ae3b760ea8ad6985330a42a6854b140918462d5843b0c213b1692980009d87502c9c34eb180ca09743d94ea398ce13b463b4e9f844a0cca3f3c54b07821f9c3a44c6b98ce31ac2818cc296233a7c64d861716213a7e30a861315fd105630a8613158d06b62719127035a105274bc09f015e068a73dc5630bd5397631486dc9c931af435f8b38903f04dc6d043078f0a1fd4183865d103d2ffe52d8bfe8afb0cd42be4e3b866a38726dbc0bd1b6d38de04483331c6b11dc21e4e2984160732710d30506d538761bb91db239938360ff927d04e6094a61ccc391709380e01280fc9bab08443d64dc38b2205fc6d6457d826e150c2be49ed853219224e7c9cf13b7276c4f6833b13a136de220845b13b936b66e281a30b2136a64e580f71705368e3c18651217536861978f0693b70cd419789da9b3f0664a0c4d9d9736366e4e3819916a1209641291089b3309ac1338ffe93c7278c0cd89f48503046410282810665365e09885329b2b) (ReplayFast.packedGroup 6 0x36f625c90068157061405549fb80c627ea6cac2db1b291f2e25e81008ea3097c3e542938526182a06dc2f301b50eae33c83aa86f315241bc40918a9e024214ac53d05291b061318750849701a412541fd8d8207f22b8c2850ae100260b780089a0b006ca17434184ba0d02002c17500090c7e18f8d049acb09b470f419d82de06723ddd3810f75356e9818d6499fb4e0467e49d78336275a666c19b138933062a18b6c997f19ac6ad4ca58ce642d44c04bb980c22ee207ac0f509de13ec6524c818a0a32fa504cb730a962e02458c4990ad222c2361cf570d86153c2a18c8091cf14f450046c38d863d5c50488e697bf1a243458bde87970f2c02484ca997332e46664bd786523d946c44a0f917212aa452c8a51b7a374c7a441a9835215746604a0785f60e424f3c9e7141e152c50349e78a9a153c64349e593ce15342a589e4951f3c24547854913312a4e0cf8592931b11b44c645b78cb216da4ead31f262a26fa4e9c9d317ae153c4ea49d38a9a152c4e9499b9336153480249a19342153c54950db8d024362869c0cb04a9432e5ab854f137514de29b917ca16b0c5437050afa27638f252cca5914ad1b5e34286d68c9f195432750578202000232ac6550951412e52c86d6a08715442ba503f86de0e5281ec32720673d94128502d85fe49fa814c6890d0e2e3280ec333011218ec21e49238d122de231ac0ad01310d861b0863512451bf62a386fd1b25401e0738bf093372a242a7899aa00b152c4cc4ff3a82a28f21bec37d0d9d3f962aa80af26013f767c685929ebf123c2448f5e9fb72cec19a8b4e828349f40a04e7792aa39da7ebc1ff280e21fa7e9c09d23113ef65b5861715953e9e0cc8584935726ac30b89ee9f2b185c5624f87a75e45627b2cdf304a93d4e2ac8cdc84e709cc1fa43638d420d8c3704f2b8c2640a266cd27d24ea09420b4c16907dd333666c8ccc9e4b23ec79281ba8a6f126c2a9857501c614da793c66f0a6128262a08a0892230ca44884f0f8d02126c33a4487890e12340594f0786ae0d640594ef982463c82776c2511e4e0952768cd192301391e72384c49d8744e42cb4ead8d0a14f42ae912a9003126c400447188e2158a752c2af068a4b9477942458c2e0912751c95505e13a3e196894a90031a044004e8d84c2015273dc6bb21c139de07088749c670d3c05948bf8332158445f4e25864e4d8a5ffd2eb26964f5a577c9ab0a9e2bba4f9ce331c4a27ca183c33b28ca157409b830710ad0b9e8c782e697db184c42f40f581ea31925eac6df16cd2efe19d8783177d23d608888f4977f3c1c09881ba94b73c4c41a440194b62efc52d840117d9296e5ff832f14b62f524a4c949200d1e3615783270f1a255c750927d25c60bc2727c5490e2d1fce3f98528916f22dc5b0447388e61b72718c555093645f47e9898088cb45f471884649c67150c2a78c529c4b15044f749f593ea153c2a48c5493eb27d42a389ee8217042c7c181251da10d460ea8b60801b0d440068c789b0b31ac33a4d8396ca13cc5ad4d6d89e631426b1c53d1d1d35769978b629ab719bc3398e7a9a8b0a8c6a24d49842617fa6a2c6330dc534fe0d080b280d70334045400b801601aa250c00b094110d6005843488e7002c2394beb80162faa62ec00b18b9347e0058ec29507002c54147b780161eda2f2c00b0bc9021600580849a2b002c8ce40078016001a685c00b2429218600588608053002c0144bbb80162eea125c00b04953416005918499fb002c9944c79801651a2639c00b28d91bbe00586ee8c67002c3194c71801650ca636c00b281531ae005937e9113002c4444c6980164932631c00b2435318600590e297a3002c81e4bc7801644c2059c00b016500c600580309503002c8694973833225ca513cea51d5a136471249e38c52429433486dc93b706441bd49679eee4dd40454949867e17aa4a0c61316ad22de30a92ae915b18a493d86dd0cd619a4350853323d20b0a447c6290dba0adc93d866b0d420b0c8f489808a6b3ef429a464fa32a193c8314879912e21e2308c4ff0c21208610882c28f3b10ac717477d8b52518236fc63d0caf18a4991463d8c5e17fa308c89725c113de3358f1f07650f5e194839886bb02340f780430991099e04681ef008a3342061c6bb01862d9a07ac4e518d9030e07a82670d321b7c061906b0bee17c41ad8203079e2d8c27b8a450cae2c6a133c0c306ba03d41eb85a304ce085c959426787ae168c06186c30c961aec13386290bda0b0c88f8511067e360c6b9846b24fa351413685c70c4a31ec6348c6110421aa48d3883522b61f841ce8f9284cf0f5c2d182668c03318c9e68c7887af0f5c06192b307ae030c28880c3079e13dc6b643d786ba099c15bc5510cde19a429886010db9099e1ae80f5042f154431486e305861b7418692d6818703d41ae8553056e2f1c0618267042e46840d38019022e45f435b8ec8856f0d74061917d0a3203d41ae82170936030c4c0930d12aa0be467e81211a15099e005835d0936154c06184c922fa4a4c340821701ea1af415b86110b4651249bf867522d21a8434c85190aee26043678d85178e2554188830f08720be41998d491aba356c6858d630c7a0194133817b07ae11a405980b5102918461ae849b0aa6030c26483d3074e361215bc00b0d3e16a431b8675056a)) (q (ReplayFast.packedGroup 6 0x44a44e749eb99a207bc2d185f91892438c35382f7058618a46a6888f1d420cac188851913d52ec65ed84fb01852b6621285108cab19543c949cf86ce33440f78dff20f22b644e78bb100f62dda894c4b127dd438680690771fbe43840ec5123a1c61d6275bc6a51d6d446e93e93a2926f24dc19951178b464e6c0a08a910a2e260a6a6d11f12861924a1c892a99333fa4104820d202e41543219134928719046a6490f8456243a47cc517194250fa27fc94309fe193443c41ed867647344198779106a1e141b491a308da1a1475782a91c7a0b0410881ed0f5a23e430b8c98946f105451b4c158d0a1aec8e68717106a28dc9a0861314592ec656c89cf1762185c60a4a6394c63fcc390511389da4dda548d441286928de51b86171521439ea2c8fdea15700b40158cd70c160fcca2a822a84b7269453c8a6304b629aa851c333223e08ac058892a89df0b1c2778400a13f088c1494bc38b462f0a84ec641131532164ca8c848a0b14149c14fef811a022c00c8fee9ee3192453fc48b0bfd210e53e899714fe210c5424f498cde170425892029477268c54a807b14752526314869f0be616a44a449eb834e405c7d18dff213642347b881530b8e27aa514c23f278a4b4a4b9ca35146228a45198973132136be6d781489c2b1e4c3bd8e149927027414c827b20650ade24d82b71e91285e6498a170a822812649c54f0a86324a836c1d519b941964c885491469417e38e811b02fe222a426c3c110993a9e93d862916070d4c1aa89d1890e41d2282c50509e62c0a0e4c2011da607241614159834e37fc80b8e9b1f4626540ac89d103e227aa65dc355028d24660f881111231304e65d924897ef3a9c8324bc39d6e1702300cbc30c01243e4878cd6829702bc0a547558cf21d524efcbf7182606644ef504988ee1b721dbc3b700613cd680e83a701111d463a88f34a047146c9599426a04323ec8be84250a313fbe04d81468b57182c30685ab08793f168bd804304d110ce01c84329cc33b147304eb781ba3ada31dc63b08793ec62a7884a9e8f021430543b7886a0eda589cfef03752bb65768b129c034bbc2994cd5806210ec2f24cbd8c2a26b2659c43d19531b8c0578de89793193466e45cd8b3617320afc19102bd2ed630986c694e32ed45388bc89627327430b8b12993719e48244c859f2e3f147c78fb91f6203042028d649157380420788aa839f168c0e7902093cf152c99c432186360c841b640759caa048403a43218636061419046f9939e2ecc16386f914c927964f3902313c931261ec8d4b0c11081605882048ae704842b94be3865e2f8a60ac89517612fce30b8a0297df05fc4594be797ce104466a4be7a13a102c84f4bc1a41a065a5d8cbb106760cdc5f74bb197620cd45e04be19e8e3e6a5dacc1518920cbc5f342c797c20b1c19d8bb517e506a60d48cbc97b71aec35e8ca8876f10ec1db4bc3990a326c6594bb397b62f0c19a83371765326e1dd83bf193532161de83bf1909417633792231501408e19b89d2a01742ac20490a29e8f10147ce4cdd8cf24c1a66bd40d0c11335620290a28c7718ec3714cd3a3e6334a664c43b2085305e35f8c16835306a466a8559199132f60d48cdc850732f41418cd70ab2332a78ccf471e313ae62df85fe9d6b1eb41ec4e53a016408a708d0e71c2138fe75a84110826417a48acf1b0412245248dc871080a246c0008e5302a638fa754c3d91276447a753c40f0812417272aceb91d523a9a515ca2b150e185c53d4e539ca6101472a43d5805a0f527a1d2271e85419e836840920cd37866dc81231bc143d623c86dc9b4b068406b477d8c4e1df2543ca7b150a265c44a8a86914b369410488a4a1d3153c9a050e78826102470350e5867e495488f490f921e10f2871ced30baa0cca281d10f01f50f0e28183c2a0df3d441cb4cc38a0e330a281cc670a0541462aa9110a09f405c0928efa9eaf4a447ab5031a9aa1c6405b8dfca04333446388088a017104c20890209ff728ec51a8a3126f228f27fcc7ad066617fa477d011081240522f3c60b0c1a01bc2f346fb8d521bec47749839306402c1068fcc9feb3fe42048ff49d033fec106906e8c67068431948df9d02082c46f4e819d02048478243a9a1e20ea275aceb520d9409e7f184091fcd408e811840f2061409681384092061407e8288405209d3d4604e80ad03493b5695b8aa080a7014c2078409203d014e0299024998713c45544aad95522af42b48aac92e325c476a8f508a07140c2788cc2a1c3102c90e4f579eae421286bccc30326284a85ac0b1236125a64b490949eaf10148464dd3877606b2648c3bb07ce06b2473c8e70a8e4dba473c6c51916239c6e98543192133067ab854f1981401e2a185411401401628085852252435a1d5c6ab106a20dc40783aa9fb71afc3904f6589ca21e212bc06d00d2095a361c6c50d85322e7b2850109de322a7b2cc5109d631527abc9bd0a82270a6cbcd9725753d2634f8ca50ce925f687f897d0c913c2687f820312fa500270fc5f90a31374e2a49388999b290c0ea8ac295273f6c5d049ffa8b62e6a4ebc1911999239e47389fe93a3275c4e843af87f20ebc26144618aa22a4a006c34b0019085e15b82168193032423044db8d1e136a0fec64b03f934160de8d049ac713ac6b1419d818e0672652c66d1949) (q (ReplayFast.packedGroup 6 0x168c314872304da182414f9441076a085c1a5863a8bc30cb444542c589f612a20dbd3910e2d06c62fc81b700661a9c0d88d89053e3b4c17d8978837319fc6d98cd0836306c40db8033149e2914523847f06ca29346b18a4a836f06c40db80330cfe17b464586f90372185c16245d98bb21e4c35f86bd155629a411dc3251d4106de0d881b7159e2b14563847f157e18cc11d80330cfe17b42d18cd121c631243d88ad30c8e12ec0f88f5b11dd06de319823b036200cc33b81b70d5e20d42f08b1d163626d430b847f11f244ba2f0c1b1047618cc0db86af106a4d5c01985e119661b0c23f938911f319fc66887b10c8e12ec7ad8d5e8bc308ec31980330cfe185c2f685a319a2438c6248b5716e6191c0f8902511de12ec7ad41b7a6ae01ac0198b25138a2d7c5b7868b00f6185c354885f10762e842f6881d21fe2e745c481f1036e379c30c83830dc508ee0d885e1047600cc2f6867f03720b1634393570cee4c8438b8835106e030c28082c48bc308ec0d88cb3036208ec01986330cfe19dc3578835106e0b14361847f0bc21ec2361d3570cee3c4c95b8b3303c62dda2f0c6770cfe00cc0d8823b0d5e20d441b82c526ae18cc23f87930bc21b0c69942c5a6ae2dbc78988cb16760b145c9423b836208ec37c861719151ec6871903a8d87438c2f082091bc908ee357883b0f7e17b431981b1006633448718267077208ec5628acf158e2b4c61d8aca847733442f6867f0c2e2dcc58e8b5703e21b0c44e84bb1f9a08ec6f546c38bda2dcc5998eaf16ee1b0c5b546f9958a140456746c399a24a241dc94528c6700cc0d885ed1cb209c2312ca3115161ec44ce45e1a75e19fc2d18cd1123a250c25d8641092206ec44e8333013a051c015822a8bb3508c51a4271951e293c56c8a450a02217c1388a5703c629022e9c7b1148d06c62aa803303620ca485441b1836200cc33f85550a6f3e34a4644ef970e04dc4e044619fd2083482a42b992f20ae21f2c19f0c650ae65228a2314a6264c5258a4700f60f9c6fc41b18066099c35382fb0bda33442aa867f113a09b415c858f0c82250c446833309361a940d842c78342021215cccd104da155433f889d079a0f1c2d192a122523d2435289eb057219042c681b106650ae6a2a846102d636947a3426d8b46247495086291e0231e493d41cb90be4e2435f8a6a83732d8c2808b9c8363072c7dd9441072d05660618d73081235ea019c033036233440ac81d906ce08b41dc85af0d4e06e417b90e30f5e106421186f921c106e601984df036233440ac81d906ce08b42d1867f0b5e1a9c1e484ef05ee438c0dc917d0a6e0cfc2f686a51e1e4fd415c8c0f0c8243820dcd0e30d4e0bdc0d8803319a205640ec83c909de0d9c11685a30b5e17b44a18c4921c100ce3538159037206c466881d906ce0ee495a80330d5220d43f088f913ca2ecc7c982c684b744949cd83d1086a3322019c1b1256a00cc35385a30bda1a9478786a70d5220cc86e90e305ee33441e385a302b245fc01981b103b24a8412d8c0f006203bc0dd425b8c32190c4bc825a806706c4668815903b2512c35381b906ce08b41dc85a30cfe4ad41f2939b224a0ae40a68bc31d6e17842ec82f7223e1be436190ef233e31c483d8df5201a41dc7b3907d20c600cc0ba844b04da3b6a1f2ccd1078e38dc66883c70b4605648bf86a7036207641b3822307ca174c17b907921320b1c53885590ac2310c5f18c108ba74a840188a810b4619fc3538f9f23a64fd407282f90d4a174c88f843d1d2e024a1f2c1590d4e06e428c815919a206c495a86a703b20be4354883321ba250c42090e3049225e4324861904b506c62fc81b085031b3412c41b18362298c3538bb11b0906c60ac86a7037206c20ecd17b008e09a20dcc22d19a216bc1ff842508460bdc87181d8836318bc5318cd127360a042d18c491b0a1b443538629111e0bdc2888fe9202e423484d8c99036211ac0dc826d0b8e0f943124d8582b2334479a82251b0907667f4901703b2424a6c2c15919a23cd411089cf8c52273c1d3911e94c7298c456c553115932ce06189f52711298e0ac85a322fe45ec66883c7203a08844e7c6291966447a0acc5ed02b1096e825825a82b3168c2fc90e30d4e0bdc0ac84df139e298c5d88ec3256615446c289789d871a9c4cd8ad910be2a1c27d8aa09b0b191ca218ec29763223c9594a6382b2273c2fc8cd117d22ec45ed90e30d4e0bdc6c289791336217c5314d8599a22f6c87186a705ee25e456c49cf82b2273c2fc8c6697d318a46a649cf99a20f341e381590b461a9c950867f139e223c6c249cf89be33444a18f7282b31a9c17b85f919a20ee44e7947702b22fa435488350fc244ec76a82f722613b564cd864f1da944fe0cc9004945f1b145174ad995b2291a89dc6c50d4e334417b89cf0bf251dc0ac8be90d5220d43f083b9226228be5178f93149544c62fc8517193128be517861715112f6e3218d4c95b3185c511415983de438c3148d4d111e2b640ac49cfa54233441e383cd17b6273c635912386563a827d1c6a51e1d377e7d18c991329361624d884106561a946c24bdb99a20f341e385a3254219fc4e789eb8ce619b46358ddf087a02c404f80af02d63d1a4e7c6a713d633441e685a3254219fc4e7912315024fba4e7c6a713d6334417b85a30cfe) (ReplayFast.packedGroup 6 0x4a8466883c7079a31b465586a9107620741e480310eb208a40f583330c32193c3d881131f790b5e66883c910820a4e28c81a71bbd09c63078291066507d605c91f8839719dc0e588350d52192c90941cb8fc21952009c03303ea004c05c86a704b633441b089cf111e072a12dc1d919a107d635381f50df2096c65580b903ea1aac41990dd10761efc0098cd103b217e41dc827116f20a4c16b8cb7190e319461d8cb085af18c45be4293980e30046048c3b17f509c65a38c35186630dc61d8c1c84b732ac0fa86ab106a1f843c28a0b002602e466881d9077212a47c9865d166e2d2c5c893b1066a084449b41f581721a9c66885f921ca0bfc28b8ca1211a32640fa884304b610244a1909284b732ac35488350fc21f343c285f919a251dc89283b900264fa42d1814121ca076495080b904b6011c13a821104920a4c4ea8270852732ac35488350f0a2d241498b85104a45ac0c58a49137e04c44524293980a2fec6048a6707ce229a138c4a9095e3e4c249865d16962cdc138904284eb0ccc321825284e310ac10882490c0a4ec41858649191e28540ab847b089d07d600980b90cfe1a9c66885a303b2072c1dc86cf120e14ec4a1829328aa08444e786af106a1e143f081f5169226fc5c28b7b166a085e09b916a83eb12bc79b81f4802702e435380130397069c2fc82ff2566146c6ef40138bf2004a0c1c4f70c1103d605891648027099c05c8013039600cc1ab835906b60cb4668939b0b464a8405c86a705fe05040c1891d12f202cc2478f0101ae18640c5836901ea232453c41cb99a24e6c0e541838cfe190c5ed8333061a241a009c0b900661a9c6689125273651dc13385a305fe050409d9397230205fc0c18517194221d400941cb8656168c33f8a9119ae241ca18415b91763bcc93e92e30275056661185928173056c66880b90792319c2f6815b19a20f2405c86a70a3202e401986a719a2056c1e488990b460f340e58c4902b20a7c3218609125602bc89a8217215609c44a19099211a424c204940484e30e3c28c80fd022e509a10bc643066633441e383cd0cfe0c941a2889d04521eec0dc84c102760e3ca13415999a2056c01981cb079a0f1c2d192a10cfe05641948259213e0e64611905d1a3e222a0acc03319a2056c1e488990b4632ac0e589430c921864a18860f24fa31240ac81cb2896056c66883c901721a9c35488e70a3220d44198983042d056666881cb1286192430c80331132056c1e480b90cfe0c9444e81b90a7605644c186a9106a20cc10bd0dd0cee4e242ec8ff31b2618920e5ccd102b60f1c9508033079a31b424d85a10396154c33f90a9042e0dfc7ad8643226a2c4c09d42178d4e33440ad83c7254200cc1e68c6d093616841e483650b463c3c34180b90a32408407e802b0282260c138415b82b602e43d3415b8bf2056a0e5c325068a22ec114831e82b700cc22b85ed19a200cc35380b90a364e6c2d1867f028222640e5815b1139072e66883b91522260c0e5415b81721a9c2ab8267006622642d18cd127360504624851b07720aec1a28ef30a5a32ac88f86a90c86190441a89830fc228bc543902520ce3fd480587511c2102e666880330172056c33f905107924f8c44c81cf042e153c136c50709e627c210bc61710be4f920e7c5071ad9056e13680b9842e334401980b90cfe414413385550b464a840e7894328aa3f7448e815b033e34fa0e7c555113a14dc48e815b033e22340d080850c91056e4748397069a02cc24780d6817300cc44c8cd1042e19fc2aa86cf071602e44a18592817300cc2d1821719a20f3495083c718da17b465586a910761efc41a87cd079219fc2aa86cf07160df47ad905104ce22741dc82bb0d4e3c3c16b82d9039e00ac66b842b01721d5c0ad85928173260c6f08fab01723e3c7c187511f2d073e01985a3042e33441e692a1078e31b478782d7093617b465586a910761efc41a87cd079219fc2aa86cf07163d6c8288267113a0ee435380fd0aea073c21586050c92056e23d87af0d8a056c4d08a87218e26742a78a8a82b71b141dc827501720004228815b13791ebe65586a910761efc41a87cd07721ebc47c80b904ea28f44d2807b152d23e62278b768f5f0f241dc885f0f5e02e413a8ad88f5f113c3d8864f218e2daa1ccc32904b2308c1cc42178066085c22bc5a319a219fc6518c23008e3d644458c8305920b4c06e4217a7d217e4019889919a20ee43538217064a115c0e5c99b0d5e072c41a87e1145d18ce42f8a5688af33442fc85ed222d085e892867f0b461b3c4838943042e2a44a188cd6842f3bcc726817d0a2e16520d8c2a9061500ce0d8821700662c7a136c5f90f5d00ce2f681b1042e4fa410080330d4e334413681ef14922e044df8b69159207c403d82fb1bcd085e2f6863316521a1c4da8b1d0362274c9f4803319a217e41dc826d16362afc27d86170d524adc41a8b2d0f9a085c22b847f164918ce34586330d5620d43f081b113aa00cc66885f9077209b432791271f791ec6569861716e5193e7ca8b568c6706c44ea868b0c661e9c35488350fc233441dc864e8f4f1a9c37cc5f9256518ce0d889d50d164fa401985f9042e18cc27d86c390be2d9a319c6a9106a1f8495b8b7716ce1e9c5c8426d86520a7c0ec8ca31b1208848178ce71846026c944903e842f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20cc41f8bbf0f4626dc969835b134d06de30982f907560ef41e082b903aa217c03880130d4e0bdc5ea81b70e420dfc35f85f3039234f40f883930df62b4a1bfc61306fe3b741ad8b84836f004c2228b1f06b62c5c35f81b68f4f01c43d3854f13711e9e3d3868b0f5e0be23d8c7ad1da625223d7c61300e20ae41d5871703aa0f0435f8ac316920d6c59747a780e22c623bbc21127610be6523807100260be42a7899285f3184c52183ab07720f041de885f0d4e28fc5ea8a490e421af4526849b1e660be23acc32d1c490be60d382f913ae346a3abcb47163a2dbc4de868b03321aac7da883f066e1e8c3a48b768c9b13ac5b543ab8cee0eac326864b2509057e5a389bd16da06ec47d813101e6057a3a8c5092352330237dc35b167d1bce5a38b1d137a2ccc40f8b6c86ff19dc5a192b5139a0dfc35546e594962b2c8998b8c84f702b413d8f468cab1afc66e462597e626ba2eccb730a9e27222bac4c51c8e3eb4261453d8b5a1d62231c20b08c514de29e900685cf1aec17345078cf2414a27fc09b207913ee04f8fe489ef150c3f944f384de2632257c0c7299d119614f8bd688c711743bb44578d1e1b92125c0cd0495113e2a9846487e306ec8d58f2487cb10146b5407796e227fc5c5407180e2226403880771b12328c00986290d4e0f24769929520ea033c1f883e50bfe2c0c37143e58b524b9a1e4d29507920f94a1243c9a52a0a7c83a8f010912122c63c8d4880ef01c444c8071002601dc0f19357079228dc5208fdb147d0f2603b807126ae0f240f18415089e11460ea82b8889f2afc345845086ff153c52d407786fe01dc520844f147e1a2c1968a4b09e61bea227d27b00e10dfe9c880710792105403b8013089e114431486a713aa21047b8837f24f5114638b82b90d7e075456040778d4e01dc03843c980e222641e4807103c6004c64a8ad116e22c9c59e86171fb501de192834b23fa22642288d45015e0bec03b445185f61bca227c9490e221eb21e4c6a7002601c4314896715a22dc44e3807b079221043178899164e294431481c917463dc40f883891bcd0f2603888992722004c5c5935516fe139435488350fc2283a1cccd57041a34d21adc22522f607647e28019003a23ec1a386711b5e44b21a3c05d1e6210f213ac3c1170901c60388013174e2ddc13a89cd06b62e842a7861307320d1c5a143998d7e4a6c5c8435b80e209d44e68b7700262e9c27f831d17090d1e14f8d0e863f4b3c38b42d78c92172421384c680e309d403882d682cb3a7498e8eac80e301c41a3935706ca2fb44de8b6f063e2db2038c34726ae473441a873b17da26f45b48b6f194601c40b24347863a27548e688350fc22fb44de8b69042a2daa16bc27500260b5c4e3831d17360d945ca831f8aba251218ec68120a10b5e0098b7116fe152c8e688350fc222e42558b8a82cb03dc0c98164857307f45e4871684eb004c15c827514ae3b740fe8b7715ae2bb433b89cd0a9e44148e493cb175617cc5b34275857209d416b91cd106a1aec1ad42d785720b5c13a91cd106a203c35d831d148e01e49a083b91982126c799805b16ad0c768e68835101e1aec874899300f24f2c1dc831f13750b5e15c801305ae0c741a3439396e60f045c0431da39a20d4407861503aa0c7489986bb268217cc50442b980260ae45d3437d9eee100c79d4361867e1df215cc01315a21a1435d82b926aa1c5a1add35726810d1e4cd8c14863b203c18e85b8863f14248d48cc1268109d620a8274863b0c749da8b68863b4f2c23142d7882a0b5a172c3c10b710b6627d888485af513c42f42b98c2e2dc2149c5010bad09d642f89a70a9e2b1a138c32d06920d1c4148487263501de03b8393033e2f1a136c54b09f60eec0e540138bda004a0fac32d050a3ca20e7d2050b2105661578ea30639020605e808080670f9c70340138066004c089c6a11cb9004e0098cd1079205640898c6682b3004c66883c901721a9c08982ff0525044e0098cd10792044c0ac81b996ce016c52b41598026334435380b905fe21042aa825b0372073c19982750c8205620e7d27d049225e20dcca4b1326290c4178a408227044c13380b90026334465583c903721a9c17f81cf04da4f8c03d854f19d61c5a0dcccd10792073c30b93e28227099c0098cd10172044c19591f903ea3a845ed81b9287907d605c801319a2044c8fc832b108232ac354883d100e448c5ed81eb12e61c444bc41eb8b4609c2089c1f50226099c05c85a3002633441e48c4917b650c4307927d0571044e0098cd1079a07d413392a1078e00cc63685a31e1e044c172801319a20f3435380b903ea0b5c36692a1078e0c7a089c3610d4e00cc05c801303ea0b5c36682d90b464a8466883c7079a31b465586a9107620741e48ad70d764adc577835b0eb208a40f583330c32044c4d8886515f90d8600992a119a20f1c01983cd18da168c78786a7017207d416b86cd04ce2b2c1ad82e580561d6411480fd05ca0ccc32180a50ae63b121add2a1063f4c4401842d98b46004c65586a91066437405c86a703ea0b5c36682d9005605047de831f0c2e4c4466880b917b635344bc86191fe64dec546431f8172168c0098cab0d5207d435382d71f7a0b6401581410d9a20cc86e931119a202e45ed8d4d12f2186451e937b14650b6601980130b46) (ReplayFast.packedGroup 6 0x1e1439d8b57077e2da47e4855521b21bcc28e815e84e3065413a9357163a1a2c03b81d103fa1aac41a878526822b1c13887ad1c5e189c14f821d04224b5483a8b330be60aa407d85e1060909c60ca827526ae01dc0e881fd163a1a2c355883526822b1c194880f1066437441d881d0f0a2dcc2cd85b5053e09c45bb92890dea278412a8b3304220aa4a42830484e32dbc16c864d053e2dcc46b8b1d148e213c7578619166609c471242d9853e2dbc5ab8c8b077e05945b4836516d909d61c98341032a01dc1b188350be609d45ab89d505b22da21c9c341032a01dc0e8932f16e50d8e35391cd16ee0f240f04341832a2c74345807703a21a9c20a834116e61eb410e83c904222ccc5bb90af0d550d06990859b082a0c745b488351076203c40e85b5077e2d5c2458a4720ea186442742b980ee074499785d905710cbe264831f80920ade39980fc84eb0c740f04195832a153c30981f580ee074415c4195832a27344da868b0c2607d403b81d103fa09d4146d3570e2d09d6340807703a24cbc15c89c9056e33020fac9bf1eca27020cac07703a2184c8e68835101e16e41de83b90da24a1c13a89bb0ea24d5a03bc013031e2dc40ca818f002607d464a807717162e6c275929b256e0a3203bc01300e2063c1f881f5032a01dc1c986bb0d7a2e9c4568b9483eb063c00993550026063c0fa819510be2e2c3448717051b1afc5d3930d1679092e15a853c83eb07d4228854f002601c40c78195164e2e9c4478b950d7a1c820fac4510a9e065442f41838cde060a0cac1950c2e063c038801304960a3418f832f055e063c009834106b6343c8508ae103e90cbe57589e318950c7e0098071031e0abc18f91cd107e1e8c15586c5031e004c3128b0d117e2c1218fcc3d15d6311474790a0851b004c0c7824b00e22d4418f818f0026271c14684ee863f2cf419a83628497065418f83f083db13ac97b419587e2185c0c7801303da065412580710026063c5ef89c7065e0a3425644ef971618fc5cd432f97be0cbc256cc810d510d8e5c5894b17350cbe56d86d1106620fc59390dd0f46451c3c08cb9177e277a146c83f0f462e9c3a48b9a84970d6c56841ed80e2004c0c783f10726065630b83f108a20a34009818f03da2e9c317819506c63294125419597be1aac41f87a310661de441a8785164e2cf419790d129020ddc1ba81b5032a1c9c0f88ba283db0a340f6832706fd07b6009818f17be1aac41f87a310661de441a8785051a2b6c1bb8375031606545938b3d1e96520436691e7031e004c6e681ed0e591146009818f138d0fc60388013031e2d421d5c6bb182d0e4e5938d9d15c24b24979832d24f62e9a1bfcd0f06c634644834363849645ec338801d068d0c7e009818f138e185c1468363167a044c0c88e3b174d0a36009818f15a106de1e084ac831f06dc146831f031d0be62aa90da851b0be40db8071137a0a341ad8b47158e473441f87a3032247b452342f993aa0be21b1c2af04950be60db818f05f20c7a125c26922f644b48508d0f049600640c281491c9a3cc421c8f2686834c34576431f82262dda17cc1b7031e01c442f91cd0c2a20fc3d1828d055e2d1c56382aba1424574687428d836e01c44de8b471666064471d428980f61faa0dbc1b7031e4c340c781b7055e0a244ea854f0c2627349ab8cc1239a126c41a880f051a197c2d885d90b321a8c787428d87720ef479989ba851301c400982750c26217c4e68b5507560ee41de8bd5063e1af43258b990d56154c24d88fb106a3ccc079873b1b2e2e820dbc341045a06dc0c7801306fe0a24146836313a90a360db8341045a0dfc1448613002619dc1d583b907821b7c14682ab0d7e1c5c36393890ca21a243c584df235240a47a7821109de0c2a155c9b70556192c22842ab8e2e1a2459b428d966a1afc49187168513184c17c8275072614ec2a78cc110ce273424d91cd066a38ec41a883f23460da43c287a308da05bc8f58533051a0a2409891ff217645ac8c882ab04310e4e35f885f063d0dfe1a081b7031e004c1bf83930c660d8e9ab8cc106c638c428483f08c6706dc1a0837f0726290435f86130cee0eac38b86c727120ee4328878b09be46a481486371f6608441858993026e2932228c6ab1c9220d42a9849b11f61cec79980f31b2e2cea1bfc22d0c260be41bf854f10ce27348e683351c7620fc8d183690f4611b40b791eb018a4efa1bfc6130c650d060c7807106560dfc089861304ea1a041a089cd1dba153c15c437f80e20cac0c7811306fd0e4e30989d507560f04524437f84ea1a0452b83418c26217c29d86ce84eb184c4ea885f04ea0eaa17cc9b7112a2d0a0dbc0710c2626e4597854f0d7e1c5c3448b4a831f0be40c7837f036e01c44ea935719822c7434586ab106620fc3d18341111e2dda1a0cbbf066e2ccc969835b158d063e1bf81b705f2063c58e868b0d5620d441f87a306820e4c68782850c861d641ba4393958e105422843418f0a01c4379888f0ead063e0db8b7700e21a9c17c82f706fe06dc34291cd10be20d4419883f082a1e1486e87790f462c7419b92b125d64f5c1bb89bd11aa11b4142828d0512063c687880916660d9c3b790d129020d047ef437f836e01c45a341b780e206dc1bf9357111e33021bfc1b70a9e0be43d389d5198226d44e691cd066e)) (q (ReplayFast.packedGroup 6 0xc1e1ec806f060e40cc30286488afb2d745b38b45166215f44dd43078d9a51543248619060e1c84141875b16c91c862c98f0b27b90c1e183875b0d87307c5b3443780de052c0a781dd086e31b21c4c68718f90c1e0ec82a596ba2d6c2b48b6683b30bfc4b8414f829601bc1da843d0b4602c404f80af1e8e053c48c81d92491053e0a583b507e610f41838477015e027c05885f90cfe33440a781d925c60ce40a491250c920a947ad927309761bfa0a7c3b5087a027c668801302960fcc18385a300de02bc7a38477016217dc2fc82670cfe053c11593e9071219241528f5b24e613044644389908250c41c4832a860f027c2d1806f015e3d1c058813b25c60764115802b272d07664168fae829749ec2fb85f90bda0f640ec81d10b7e052c183916707e610f417d86c312e22b12361c3d912e227cc9a386c314f62f3462b91ef18b51b0e30b86c2880326ac42f89f8860f17dc17d822d03b216fc93d85f90bda0f6407883071be60d1c35287210802296409a820b203d1a96321824706650c1e07885f724f617b433f809d0136027c21e802d0542466c352890a85430c9c1128760829707642df927b0bda17e41ec85f70296027c21e83b5045a0a8417d80f1060e19047128a650e4341c48069073209a00ec12f8405041625ba183c5f70bf21c820a5c1d90b7a16fc93d814b0bee17e42f683d900de37cc183916707e610f405880af08ee3d1c90080490e4219249398b650fd6014c4ec8a1f03e2268a390c97116c90c1e0ec85f90b7e49ec2f683d90bee0c1c17b872112e22f4c63f8a85184a3dec63d47218bf249ec2fb8df30cfe191c320846f09222784199887f0e2a299446785871f3204b483c43078bf2119414f83291116181496a8649119e03ea0ecd27b0bee17e42f683d90026334449590ef013e11dc817830703b2328c17b8a6511ae41f480690731bea439c05e84091ac90c1e668927b0bee17e4495809f205e07ac10880af016243bc1dc80130bda0f64215867f11361c8400d802b27d2047417d80fd126e25e43e9828509761554183493785f62a1451d87e68fa725e41528f8d1d910c1e50b89cb060e24dc03d861708aa1f4c1204937a43e3162183cb0b162a2b7c587830715cd232646489a3177a1eba44dccd124f617dc2fc892b015e0e9c0a589370032012c1e6811d05f6226a416c09f01620c944164937813e02c462e882c829717dc2f6867f1246168c668892b074e07ac05880af02961c0c3528f3c924716f448c814b005a05240a6809b1be60d1e1938e9f044a190c12a414b887a0d1c0a54919a2ce40e49b3843c878717e41e148f9a8be2d12473c675220603bc43048d79fce4054845909704122f2a464c8a51395217644583290ea1216e2f685f907b1081e12f820725451dde6668b50823f399c08f8ef08e431c8485146d5919232e466346b5a25a19c402e465b8cb61ddc35a454590ba18c2270c4950a8a15842708d930daa215c42d87e1100e471c08f8580914310fc9e788a090ab16a4305824703c102ee05d8eb088b717dc36f443f88b610fc42a48c99972334a268c4d1114e08341058ee8917f04ac78b81251c351bfe70b942689a3229c26886fe915b3f2c4c04885a41a4ea400c802d0b6121ae1458a288ac7158c4c5484f9306321227ec0c30abe44e427e898315e2139c57944fd8316157c89c8983265613f2421ced321fe094a1eac01907a920ee485843c8c7f18fc539482f813a3a2a412c98b0d660b7a40fc075179a29ec4f78c4f18ae246462847f383e2044470d47eb8f5e102443847e79bf210246fe47c1a23a4a2a2f0c66b0bc11efe808846920311d9e88091f104a909961f3807b1c0d00ce5428ab9155228ec6618032848b27dc57b828b048906d60da82650ecd1eee23f8c908f5f37247aa8dc91b9639123d3d27d03fe340c04e9032863749f4a0e831a8eb71d6c85b476f86520e1c3a8475b8812103c85945a78b4e076c2e047598cde45fc540475783ee24fa3a8d0d320651cce03a8a948e5b340c68281fe8e4f1a7493747218c0618149fc46fb837a0502379c19114211b460ff93a107dd19ee33d8b7e88a31a8c228465f8cf23caa0adc15b0d463a92328c7e716ad19368e3914b2225192e44b88031c5518fe53783bf14d905a634e867d02d204ea31cc0011d8a08dc74146378d7621aa319c137172d189665781931419036e157834501b63bca1f8c3bf07e1178633786731dcd17661df8b688b970ef43e087f08b630f4c263447d8d7611f21f8c3e70d263e4c3f2881d07e21b722ccc2af214113d627a868d07ce1584720453d89ea12542b0915689f7122427d44efa6a601da256c56928e1114699680e10dd50fc630c85ca86c30d8471743e5810a27421d9cfb30c1e18e41d9427b891e09ec7af43c9883e17aa1c9c3e51ae10d5601792d886a70d541a98c79177619a448e43638b5e0d060f080708643185483642ab83a20aaa182c22506410b661148cfc858f1a9c2ff42b985f603c20afc5af02bd09d60cf82c684e31aec35e8aae832b08941bc415f82be0654138875682bf06541388b47163a1a2c03b86ab106a1e140af87ad04224344599821d03c1057e5a38b1d0d161aac41f87a31066437441d875b106a203c03b81d116e60ae42cd86c5082a16d40af848b17fe291c5bb90c9050a4a220afc3b9106a) (q (ReplayFast.packedGroup 6 0xe7c1ec800107863aac75e844916ad0f667b98100878704e435381971ee632821cfc13900ee065c7b983808523065c09c80771ee60e040cb8290839b3dcc0cb83388273065c7b98139073e073419cc9bb01ee2d620e6c197027207342ca8f730b1e0e7c366833916ad0e7e14883818b7e0f3a19cc5f70c860f3c86f81e10ea248846c586051ca90a46086909c839b0a440cb858f0aa214ec7b98b9716ea2e0c5b281cd092e06dc3f288130c4e1fc45d442918272065c2c785510d9a3dcc2ca818b174a272c5cb8b7517062d9424b83bb039a21ec56a81db14aa190c2df85ed0f4e38fc1058e52839b3dcc6d441398b2a3dcc0cb8257039a23fc13a82ff027107360cb829116b6065c32189fd0b2a163c08682910be23dcc1e785510a761b3419c81010c5a0e0419e81cd132e29f407b8a26870325f434e86d0867b13444c1433982fe045c015940702fe063c08d91550abe3a5c5e88259116e13f45224291832e04347b983cf1315095e2fb8f7327d217b4a0381970c862d9412b8d4b14aa260c20588a684af065c5b285c10b4a3a144c541978b2a3dcc2c783390c560404366829104ae190c12c87510bfa032c13e8bd11e16067c17f81968523163c2a885951ee60ce4148842921e6190c20185f9020201dc2bb85fd1b521a440008e551cca398c7378e731cda39a40308a3b15fe0bfc1c280c1087e0a1c73380550fa90a462c78551052216546118f7302020ce403b83ff0d9a15dc32185f904b217f40478da90d2239ac7318e6f1ce239cc73684690182133487b84d486733dcc2fc83550be64ff49e38428863713c48ab43018b322cf203fc39f08860f6c3d2807e84e30aec08886b7045206a452f91d31f72049c759422987fe45a41fc8dd9005a48347a141a98d6e3ce20c7c6790cf505de2b9816d8c7239820adc01b1ec5000e28d800282871b341c08592827304041e780770c0236a4749411f82024cf461c8e9a80f3418405c81e100e2056c45d82271de60c941a280790c0a05641579035178e050c44c90610172078411480db06e21a4408f81391ffa05b4420828282db04046d48e74823f34ac7ef86cf0a5a4b8c1c78f7f087a07dc08f41598c921bbc1ca413986020aec09c826f08da244c369942c827309bc18082bb1a6e1b3c29692e31dee05dc19e87950f2e04e423590f31fed04e613782af0c3e04e40ac415b917601e4302860720c202e40f0889904523bcc1a28325055e036c1b882bb08b2247423a843900e2056c9718691071e063c1418ffd1fe20c04137815910461e4419e8baf02da3e120acc26f0c42187c36985c31fee0c6c2e38fce80f30c9445d8229055e38bc18d834500f219a40ac805680f30c9445d8229055e38bc18d90610172078444c90351de60d1406d86090c3218ac03c81431d422f1c1ca8275020201c43488b111b5233d472f8e63041616f203cc325117608a41578e2f0636418405c8899044e40d4779834501b64b8c17892d70a7601e41a283250c5622ec1138ef30016190c1ca418f83c2210408080711b521a4470c81231c9501e6971862b0c3238bc0f0809b0546052419c8395005a034c13a8bd107fa01e403882830e661a442cf40798bfe4be40f083b9084a0f6403c8983078609c47fd81a9125a0a0a03cc5052716185403c84d1031e204c9568cca87b31b541e18c812716134466243c39306384c7fd40b9913222ec1138229055e40d48308ef3068a0c9406d85a321521a5471786090636186431585f90c82190c1ca817d04ea2f4427085c10ebe02e41e18e1f13063fec709940507b2384411b90668173154c05c92b30a361abe4c1803289c318648b381df20720124026893b029223ec28d8955213a2d6c03a8c5518b613846274695864a42a4779852d20c20ed445d8229068a527c15787030b420c6c0a7469194aa1d1456a45bda5f22ad455e8aa90dfa2a52173c61305cd0b0634882c110b2209a15fc2bf0c61056619281588afb0cec34a4159855e446c0ac41c3864a089414f8d8913c23bb486f8355008a070c89085e51e62258a21bc67916c10f667fa84131d990c1e877858e842f222c2df86470c820e541998715037e02b44158147123501be2fb85f900de06260098b6480df49ec2fb85f90bda01bc2df821716ca2d9c342830703ba076c19387a7214231ac21d8188860f2d5c4dd854f0186193c38b42a58b7e17b433f81db064e1e9c483892312b2052a10bd27b0bee17e433f8b6516ce26ec5ab854f10be193c35282170652222c367872125aa310210bc5ed0b7a17e493d8b670bee2d945ab89bb0a9e2cc442f864f03b605048e6883f0f4620cc86e867f168a23e471d8d9f0dae062c5af8619054a0ccc2a8821124f617e40a5814f124625642f68389106a2d9c3c28b5d168a2cc410b89ba854b1b3c2c9824d0c823fe20c4c14b029e49ec2fb85f9124625640ee85bf0bda0f64037867f18da10dc18386410dea0ccc43f8211049a1b3c620888b0afa123c2c38841016606241668ca11eae0a9484c457d988211ec15385570ec21abc2be43898d5647341c4457da80a15f2357c7d3127e246c26f86af106a1e144dc89cd276226da3e9c53b097a2f9c6558db518ce44ac549476196ca272c0fb891a860f053c21b86a5029649ec2fb85f90b7a16fc2f683070e4321743029074860f0c1c04d82b327d5) (ReplayFast.packedGroup 6 0x4d401d839d01fa07dc0218de702a601fc373844920260fcc80a403f8316255439b403d831604b480b9019024e39e439b80e1017e34ec339866d0ce202546f3803501ca0aec16d82af05624034054900f01d200fc80887bf0c6a12bc01a901902de02fc0a9807f202604c480680352032037c03e8fff1b3200f203ec06104561814116901b00fa09bc3a7403f81c234ec08b895501423d740a9807f20260eb46fd833f17d60f247e38605007e3ffa074c0e10152403c1ff8135081e40540fb8eca81cb062c0938e7923a61cda06fc3c31eba403401a8061203201fc3749013234e52ec3d98fff04de181480d40958316049c73c87370103010c88c403d8606018c2b3830300c604fc0b9918b0ad900261ec803d1cf2002409080bb1df500f604d809d013e2f446f38035007a4064004866d0ce6101c2259015012e34ec07282e91eba05d4040809503822fac1cd81e503be16bc2df822d201e11247df87130789025604d809d013e2f446f38061006a0344801844b202a406422f840712f23f1c6c39031046e1c04131825d0e16406c7ff8dbb0c0a404a040c0d12006026c04e809f17a2379c203844b202a012402589791f8e403c6c3823723ee3efa01ec0090ce6112c80a851d007a02047ae85330d9a02546f3815302ae3e2473c80d12006037c024804b12f23f1c12c900f046e112451640df8012147401e80811eba02546f381571cf203940dd8104812b002428e808103763d7401e80cb1f12054473c80e529150206004809b01de051c15780811bce032c08a408189aa0024077809b028e0c647ff8065062a40346cc901902f60a14118844b202a406422f80090ce219b43398407016a34ec01a94d51b6e27744bc90130892239c807403d8896405480c845f0012101c05a80811bce01841ed8f8901a2400c01a809501763bec0ce80df1eba00f4074807d201a3a34384419d806a0184398918b236e1c3c38d8d87050e01f2074c315001102ee0759206812b4064004817502f205ec7ae8efb201a0b6c8fa40818896405480c845f001202d406680cb20063e240408d95201a0dcc130819d099a1d0a040c0cb0e6d00f600486710cda19cc04e8d3b045a08c479e8ffe802316fc4bc40098896405404f8d3b203200242bc90170022404420f810d07f632fc2ef40118136027404f844b202a40642bd8f8917a2379c01a80d1200615e480b8407007a404c04084490022403c80d83a704c602544b789790b7e10949224095a02a11248079003045a08dc1188fc71ffe01347974081807a404c04d809d013e112c80a857b1f122f446f3806101a2400c22f8407010208c47ff86052036098c3608bb70aca37743ed40818136027404f844b202a15ec7c48bd11bce117c20380b5276e20e201ec44b202a15ec7c4809b013a027c5e88de708be0e8c22590150882101c05a94888013112c80a901908be101c0049011007a379c1ed8f8901a2400c01a80952026110418b8081050e251a04ac0d120060254225901508be101c05a801109021f5c38588390462125a008c0d120060184225901508be101c05a809f01361124302900f1ffe24ac12e80112322483c8ff890d02ea3beca588f5c802308c412e83a7043248240d780111f8e2184251840d017605d40bc8f5d01d23bea206d1a707d613647ec92051df50f6e0c583da878702a48074095a036025426a40c98a3a24aa04ac0610896405422f8407016a098c06487d510120254148c179078500f60049011203200f4809844b202a40642068291201d103621f87d70f8a2542148d01300ce032c7c480cd2006112c80a8407081a0a447ff440d808e03342259015081a10cc1278f2e886725e42198fc6881b1c1c3ee840c807b112c80a845f080e02d401e8484881b101c225901508be02d4242403d8196112c80a845f016a1f5426880cd0819002680c803d001110362069002807b00f4809840d09ab400c06883d887b70f6c0938e78881b098c12e849720350f6e04d84e0807b112c80a845f013610343eb87c50e16135480180cd01a2379c7c48441007a0f6a270c2390e6d1356131901b089640540478951201d1036203844b202a02d424084411bce03343e190028013112c80a901908be00246f380cd0196400c206844b202a117c05a87d509a302542578736881b101c22587c32029002622590152032117c20380b5013e01840048efb02f2202438f87d50ffe12042248441201e404c879851d0ade133c81b90168013112c80a901908be02d404f809d012e00247c494cd20061034266c095095f25547ae4443825639e2206c4070896405405a87d509020324224901b011e403a18bc03520060184225901508be101c05a809d088202042408947045a08c43ea89791ffe025402a92491eba0c5c806400980c2112c80a901908be0024203844b202a02d404f87d50902112480790370885101e2259015013e0ffc2579017081a101c8078e57202112be257809f099a40dc80744cd8896103c80a44af889623ba24bc6051ffd11ae086901a8897034c1ecc09b1f121cdc09383d8888704b480b43db8e6e0f6611c8e7887873d744aa8efa822b3e2439b8127022a39e21cfc02d1dbe23ec21e4145828a3352148c25d095d07365e88ca2832f030c8498dff284229ec4cb844b10c904e62ca8197027201dc0438291039a)))) (q (q (ReplayFast.packedGroup 6 0x52a083c5a3123a04d408341718bee17e428b414b805217dc00385f90bda168c48e83fb2542052c320859304ea145c0b380130b82308c25881710a62181417f82530fce016c51d41718b46170400986290bda07ac93e82ff12d225e455641678b7e07620a5c67f0d9e0ccc0a5824d2401052e2d180070bf224742fb85ed07f6004c5d480130bee0ccc93e814b114e0f9c5c7414b802617dc52a413f95063c442e09431074e06ec1e840298b46001c48e92a1027e054c0a58dc5111200a419941538b1604e4324414b827e001c2d1891d254219fc3678dc50b1e190419981530016052c9a18533037610d40df8c828297190488f814b0665054e2f6858f0c820ccc93e911f027e17e443f814f10fe0ccc1139343111a0f440a9413f827e16420a9c5a3240217020a5c5a3128610f42e0824d076904fe0038551027e054c88f94310b4617dc00385f90bda24741fd82ff1ead04fe36685f7000e4a2c1ca813f0296054e32081388297168c48e83331e02318a09fc34f05f5001e2fc943b0b4619fc003829f076a17dc2f68643226a04fc199801b0032510403c8325113a241c252814f06960c4a09fd43b053e0ed42d1867f0c8e04fc64185551fb9001ea1d85a32886001c3238643066604fc2e083a707a2155442082492272164a09fc64306661a949004007a876001c2d194430c8e190c8529139287251e409f4007803650ec2d194430cfe052c3218a91066609240038907195204fa0a5c5a30b821a9454840078bda17dc00c801b2876168ca21867f000e0f34396864315220ccc1248907027e02bc3b393eb029504fe2d1843d12560ed435285c0826b0d2445a411592f224da087d4391239041ea0b9167087903fe5d48aa907ce2a12077cf07268903a62228a3e81cf3b845d340e58d22349a071cdb1216206643bb40e185c20fba06fc71d0dc103666d49056817f03dc58f40318b4601740ed81dd230610ec01840bd83e2001205dca1307ce27da05bd439230231a2054cbe71fa2101486086d32185029e1059058812b08e408b80ed098d023e20c91688103292c0ea8aca80ff4f1c8cd93b2808339941068e86807b2ea421781f31d3500d624880118aaa0f3a004c5ff0c8e0042002c03d1f12010401a8de7016e01840029015007a3e24004858d034a059c0c0817f2032403477d807f07fe106c21090110f7e403c26c839d07d6469c3d9826f04c2406c322900280ff00f47c48009000a40542c693af034900fe08080fd01ce130a01ac005202a00f47c48009006a06942c69017209e04ac0408e78806b00f47c4817f1df6048401f400580fe001401e8f89001200d40d28589202e39f4221403580fe001401e8f89030205fc01a8efb034e04849388fa91cf101fe004803d1f1201fc01a808f034500d601a9011007a3e240bf8efb2032136423d88ef209e048473c81010a122d6a047c07f000a00f47c4819f011e471499a8e790032048408b8efa811f34ec004803d1f1201fc0cf874a80ff00f47c48009034a05fc77d8181034e00140908e7901e2471201ac005007a3e2401a803f85de39e201ac03d1f12048477d817f0256405c01a900f0176481c016841f12aa3d7469d811b0bc2103c19f83f916b6404c2d090190a721b7c2908c750ac2228201ac005007a3e2469d82ef1cf204840958efb202e05fc05d8417023617842ef9168800b0014827803f201e001477d81211cf212fc0258106800b00d46f3847b007a3e24004817f240a046c08b89551cf2009406c8f5d02ae023c477809520320014809807f2036029c17186a1201a1b4c4fc40a7a7e60e1c0d14095807a3e249028e79007e403c0958425202d023e01e8f89240a39e46f389551eba055c0bf811701b200fc807808f082e04ac80b408f867e4064002901280ff09dc23b8f0a80a303840544035807e403c01a842500a100d601f900f006a014680b904f025639e40708e26806b002401f900f007a3e2469d803512f216fc3b88e7902423bec0bf81a50346162488881e0806b00f47c4901908be00fc80790031bce018423d803511de023c80d826300a233845dc822d1f8e16fc0f3405182ea0a4201ac035017a3b644cb87050e0e1dd43ee87c3090615dc03d81a706e20a5a020d017209e04ac9028e78807f103c6f38041007e112405e8051045a4edc7df4051807a3e24053900d007e112405e932709061f5c3ea870b1bde01441c680bd00c211ec69d807f203609bc02a901880ff1b3c03ec5890271014601e8f89264e0e3469d92471f1605fc7ae904f02ae39e43e586ce8083379c80180510f56400c6f3804100a3112438687c70fb220e46c7823120363ffc30284312025010680184490082018401e8f89234e46dc6c38979041a01f473c804900fe014480892051df6413c20f80950d8211aa04ac10f16b5014673c8051094e03fa03fce79005a036407080e31df6413c7ae81710d82406c49a9011073a11741f680511b1a0f14349859d0b9a16cc40d407d807a3e2469d812b0242405c77d807d2022107c05d9207005a03b42ef83f880fb0e741e285af21be481a01fc45f203100f60c58127025a1cdc73c901701c2406401e803f241a045c4aa8451015e3d743af8dfb07f6403c809841b0a420ec480a403f831604b480b9019024e39e439b80e1017e404401f8f5d0202129c25f81bb201e) (ReplayFast.packedGroup 6 0x4f40ba85f9033905d60ba8b9a831342f408c8d8882cf03c44a7800482ab12ec1e7413d82622e740c481ad02622e743178ba116de087459d86bf0f5a084433c8613027a2c940aa8e3c827b2dbc3098131173a18bc5d0813d26e217c4771413d82622e743518b6f0c2619e40d6813d0c5e2e8410e8b3b0d7e1eb410885a9169e3c3c15393b102ab1e2c9ab86c6827b2dbc0988b9d14162df42f68b9b0c260f042f885f3032e2e7a098c5c3169e06b4116819f17421a340d08b9f26d220d4419883f0f0a43743bc87a302622c9497592b10c32186c09e8b3b283247ac868948102de03140da413d835a3a7c0af8b9a8263055436285c30342067c5cf9369107e1e8c41990dd106a1f843c28ba10d1a2d3c0d681cb06d2457c86783750c32186c30e80c5027a0894098413d8666059c5cd4131967605bc5cf8ba1169e23ac10893b106120ab4098813d02a204dc5c98815037612ac5be413d91d605bc38d918b1dd604f20aac5c30342067c5cf9369107e1e8c41990dd106a1e1433b8ba10d762d3c47581cb06d2457c30c861b0c3a076459d941923d61e4c0b780c50e36462c0ef821127620c2415681550a3d077e1998b9b022a4cba0ecc1ad055e3a7c5cd82ab265d072e0d6832d0b322a4a0d9c3270609067e0d08113033d06be1538674833f170c0e4819e833b067452741ad82e62e7c0d0ca4f0bfa067602d8b5e831317b45cd4173831206745cd815f159e18540b98b9d0d0e4c3459d86bf051906760c4819d0e46078c6098012833b06240b986a7033a2e74391930d0232067e5928a4f05ee02f20cec173173a1a1c5678b3b0d7e2dbc9ab86170e2d05ce2f68b9b02be17b45cd8acf149e42c40b986151d76084c5a7832d1baa21aa0b9c5ed2162293c5678b9b0c2a1a9c5d091cd106a1da43d6817304224eec5a74197a566072a0c4cb6f159e2e8434286bb0cee2714941813e82eb2dbc3098b9f11322e8444a89c482e72e7c75d8ba1239a20d45cd816706822e7c05d8b3b0be605cc5c9836516de2df4959889682e719dc7b689c482cf184c5b7414b92fa00120a1c03104b504560e8807681b30efc6e8400d801a223a059cda902be22e2006d29f01b200340cf8c73034251ac059400da8f2123c06c8143001a49ea06cc1b30aa202bc06c947908de14d206cc5d1015e027c0a188990366154429a808b08de11dc23a939320921b8c33588ad070a0e1c015872901b240e403b811481b33de481c807712f228ec06c4143836615440a1814b0a6210e42a881b30286052c298929f06521b3c33086e10dba1edc6398605053a51e40678254829719ac2518cbb0dc1050e2a889810cca444209ad0f9070a08d2083c54b259a4ba43f840bb80f2057a054ca5f0e3a0e52042c6430dc501be2f6926727d2501a027c2cd241901163468693199500cea228fea8053080c93e9344800f00a40b9804f000e4d4c2a885f70bf2507a003c1730052013c9a9867f120e168c02685f702ea012400385f90bda24741fd80330c821634199911f1e2201bc65080a918724a32019c1730052013c9a980330b4617dc00385ed0df601142fc891d07f64a8432482750a2e0bfc0b38ca1032d013e01985a3005205cc02685f702ea001c2f6814b003a17e448e83fb254210f488f8641009e09d417f897113e6050c562404f8b4600a400e8007123a10f488f86410bee17e42ca804f0b2500ce2d1802902e601342fb80070bda01140e8814b0bf224741fd92a1006602ec32080d7010a51e408381d9026902ee01980290bee001c2f68ba90b4605cc0268049008a052c00e80190bf224741fd867f0666447c324843d08f6241c9a98f1116ca02ec48d8311042e0caa05dcc29141a284c50280bb1ba505d60b98029003a168c003891d0cfe1c8c314911f087a49ec78889068067168c0148173008a052c2fb80070bf217b448e83fb02ea16345b2805b006505d62d1802902e617dc02281d10296001c2fc85ed123a0fec950864904ea059c09ac135150905ce0a580290bee006c00385f90bda168c48e83fb002617040a08047079a328428b86ae8297001c01481dd0b46170402382530442004c2fb89cb19460ee48bf8c290bda2ea400e85f928de006c7eb8019123a0fec0b9847b0c82447c0a58b8f02ea498c03783e7114e06b454f4175914a03fc438414b8b1a1bbc0a541738052077400385a3002645fc2fb85f90c92145c12b414b994240b20a1ca2b08020e2441f87a3106e19dc061813f18360a2c4ed413f8a9e185c37841358186316457b89f7184a01ec1458ce9048900a609a80290bee17e42d1813f00de183c9008188827f04d42fb8007027e19242fc81430a2e04e20a1c8410aaa001c94485a328aa24742c9814327e20c341878089037650aa09fc1350052168c003891d0bf2123c3208333223e480403783b5190604fc42041358052001c2d1891d0bf24a8433f8135091e1904199911f00de222413d813f120e21042c3843d25da1bfa09ac0070bf217dc95086492512186409a827511160cb45b2836916cd04d60a58135000e192430c92890bf22d6c2fb85ed0b4605cc02e89e1074a0a948c482af27b505ce5b28389106643745b3937b18424b145fe414b826a076c00392890b465154950867f0aa2241c018843522222204700806e826b17e42fb8188805317dc2fc8029009e)) (q (ReplayFast.packedGroup 6 0x33ec36740018be217dc00a82db002a04bc02c91550002021c2fe8773105e080c0549155008202f40978001010e17f46ec882f040600543b98059050e0cf41c7807f02ad021e08d85fd275d000600a80590082455433e85fd010e47d48e9804f241a297c82f882500560064016816d011a0ce410083f90001021e09780150bfa1dcc02c9155010e42f4054d0df047e488446f4087817a04bc00a877300b2455414381351dea044414b407fa16213b448a4015802a01fc02685bf06aa17f41e9407f80821acc2fb9155025e00542fe8757089e19f442484c7110a19cc37f910f010e03ec03f843d00ea2d5a03fd10f01f6158a00ac01500fe113c8aa8133098e4ea40544133a2aa474c227807f015304bc05e915502ce36d42768f45022226d40c981331f85005603f812f089e016405e9155015206340b38db509da00520c6d0ff0eca17bc2fa8e0e81530104054818d0d6617c48aa812f0cfa160c1018dbd1ea21bfa054d1552752474c48080a8831b01644c1812f017a13b40d040dfa162064c6d8407f80b202f402091550cfa1a6411a932326fa037c1c185d5067a43d42ed807e82af0ab477a412f808204bc2aa867d24d504be020915502ae46ec52f812f0b2a1b34323839482af17c42fe805922aa055c19f83fb040a45a41fc8dd9013e00748c4810100b6207a0b6c05b16c5055e08085fd017a45540ab842f16c613c471681111651055e0208157020219f437f838b21e1055e02081010bfa016405e915502ae05b44c583390dfe0e3c04382a5080505b69cd902f040203341c0833c82af04042fe915502ae4e6c100804100b20e0410841578bfa05b4020810100b202f48aa90bd13161bfc0ab87f3071e2f3c27388de82db010408085fd00b245544c5821106723b4c87f81f302da2b120abc0bf085e07c40888f051dfe3bf46d587a91e0504d602d8351158904ce05e804102ce13b402c838f026a36d4740412f94be164202cc0bd00b213c42fe8a4480b301640c682e105c602f48aa80f3132628fc18e8111149a059c0c993a50e5604ba02cc18d0652264c15582e122fa06341168993008202f41b882b502221bfc7168385071e3cb478a8891149a09842fe8a4500b206a40ab81331b7245cc6118459068603ec7a141a982223b3c85f817d03423cfc476418da2aa28fc8aa80bd05c2264c0c681a90222288c37f81d3080636e20e9c07b148d06a69d4920d14be39dc0f784c6831b288c1b89155008202f44c991d302b607dc4158229056a044477a85fd148a084c2e181a914a2264c7728193148a0164170915506e2074c44881a10aaa06347828ed30eca3c340eb8f1483530e3c8e28236831b01045228993017a3b949ea818d221a06a41f181e912be09ac78a83831e5908de6dc82371e2908a607985ef0bf629141fc84b304522974512826514c108a60888229147236e2171c2e10cfa154c88842e18462040405e915505c228fc4c981111c5a483408d8a5f05c50aae8aa920d14be0aac73b42e39cee006491642e1817a139c52442db8bfa0f3a15ad155147d0ab6088810901d23c6a05ec0bd1495084637f838f04210aae90680a9003244da152c2710402080c0f9801b1fa50a766138258800300040f0829d1ce239bc73487a91cd50a766d8844503e21fe2148c5bf009a24440f040bf817e26d211fc29f03c1089e1fc9169127d04a64c1812904e1084645f8982810302045c540d99d0a3dd483a40bd8bfa016c5ad4041844e17dc0208b8b0b36292c8aa8b2111c643e435c86691d8e0a440f08acb01021b9430a880d102e20643b68f910c32182c1088119047e0a144bc40418bfa089c06c8ec722aa010451f8229148901062fe822701b23b1c8aa8041017a0a5e02d8b1a808308040ad8040845304441f384f104523ce48e98eb2808342f487f804085230ca40788f5905220604649836e840b0fe41fd802f04090a460e192fc82a719f48888f59053e054a146c07d0c91089e76382271d8e016c52942278bfa2d8a06cc0d91d8e10bc2fb85fd0d7203cc14b40d98d7203cc335915501b2131c2fe85f70521036611380d91d8e4554146800503e22922146c5d50232080400d802b0bcd089e06c86b9051a089c2738111017a3644791428d81ee270206cc6b901e61a0c76391550bfa17dc5908b29147e2c6c59383e7053a2c7c146849509c60efc2a684a901b21f9214ec5f70bfa1ae414bc66b22aa131c148cedf17810a368aa89b4850f45542f8829f0312260a13dccc7181a0cd461e4277800e17fa138c931041a082c72f425d9f0604ac72542578d6e25e2129c4e908f9091601f84ca82a716240a942319492089e07b899284330ef42ec40fd809607dc07e935f0b764fd210bc00714a1084e5218a5305e60f9c1388a3e840f081c54d8b7d0be217f454e82131489081e505869d10d245542f885fd148a32240ba8207042e2adc3258a96842f29442b092cd0fc2200c27c42138b962a22103ca4514de18fc5398a7507e213d453c4143a542050a0f9d0bd108506de2a581b6809f03ac02740458d0e01120f5c6791099077e35e88b083b3166c1e0850683970cd432d41b5855e00c41d2403980720cc4103419f856a3bb20a4d0df0291067666d8be4832f16fc8178ca282cf06b409e81a1173e293c0ba8b2502be0bec5cd85ed173a07c40b341758342) (q (ReplayFast.packedGroup 6 0x2caa033c48b00fa4442032c61303bd018e11281452259018623d844c80bb4284112832d06f2194a02bcb75139601ec56a402180424232018c057006220d4355868911c100c601887690e76015c0308065115e017400388f10c2a0454121405d80d6015c11f817280630174018873b00d60dc417c823f0279017e0a183a4806300c446a405d8f0a01ac0318065118e45ac6d0830912062304196930a80631f343b480570cee019c0308065011a236c2a5803100ba004c45e86170482114c3c9828508f61aec944898880bb1da40e880b9115d00c60188057002623c2018c0f30fea1e14035805f00ca23c4460805d21a200c446340f38fea1e14035805f00c60194478805d0cfe168c0ee81db036a10d4463916b12060c2c35081ae8173018403292f0811b1f3405c88da80d701ac02b808d239a053c481408d80ae03cc345808c81e701ac079414f91322332079c6ab00ad0236035805702be245c2f6932111ed01ae4668835011a01ac079836511e21da40308065115e1854936824281e723c446d87cd11aa02e603380610c2645d2035c835017220d43fa806300ce053c03c889911e201ac42080f3124e24bc2938b3a829f015c0af88f081731fd402e406b80ae0ca44578615120601ac42f408d811a02e40a78143106a1fd433f889d0a76018c03390cd11c9053e2d1867f113a018c030806504ce05741da814f02da14b46df414f82ba099c0f1867f113a181476985ed10b60584822852d029d058603180611b8e356c6e7415d80ae1a9c13385a303c6182404489fb208a0c943218a06811b231c41a808d000e03ce02b88350f0a05d435f873b106e19dc031806100ca219c2a481610612062c196888b115e04fc46a405d80c6019c02e408d8f0a018c03288c10362231a02ec8db208e239202cc1010d020e8202bc057119a0164457889110ce018c03080650516023402e82410d8a058439f87a123d9023643388fd0332068404681d5000e23c2046c28b10ce0184032823d032201761f0879f23d90166433805d00b2015c031806700c22394466816711c2066424c84f680bb016402e806b91ca150c433405d91fa017434c805f00d61554285847280d7018c033806b0e7244f4046805911c901ae035806300c20574433408da08e14a424c895a80bb23f402e81a1000e0164472886700b24aac46a80f3011a25ac2a1806300c2063c3a0815d83220582079c06300ce126402b806109ee0644466408d80ae24ca02ec86700ae0164031806700c201744bd8939033213dc24c897480bb0164031806700d6416c39c913d0a4e239202cc059120623f402b800d10ce23340d0905b03321cfc3d090a680b301ac02c815d0d7623f40318065011a152482d87390e8243743c1916b00ba063c0798163125103ce02c808d028603ca0c7c6791769058e35d867d21b2087475088f70d1a058c33882af214a063c30c86c725d6184c48b4163844a058a02ec67d1242089486c821d11ee1a3402e867102c744b4850852d065a4a94306405da14a017430c852b25d64d3c484408d811a21dc0a1888700b223f4033821d11ee317c2fe8872811b023402c415d864e01ac079808d90da023443e878b0a8903ce031806520b61ce43a08783101645ac889892480b3015c46686bb11fa0164193814302ba254c4bf86131106153c33c806300ce01843c786c70f9e1d0422a816307720f0407988fb16f905762a88e0a80b31aec47e805910da2cec00385fd1252247c2f889211f6223da02cc06300ca45ac3c4873f0f0e204447e85fd02ba17c4468805911a9057602b88cd047e23c40a3c00702cd023602b806300ca21b48b5886e80d7015c46640598fe223da02bc05711fa000428588db10ce016439e87e3042a238202cc54d00c6018415a40578556015c47e88e500b2000403188db0a1a238446884990ab21d4c3fb87ed063617c447b405991aa000426f806700c614fc1dd933b11a217ec4784057855a23f402b84a714160684433806300c2064c07b815d0e7a1f8c8e388e080af015c1928ea111b5015e2fe82070cfa000435b86b100c6018402b806b011a01646e084a30cde41142978fcb0c12190c1cb405982d60a6c4178058811b01840328dec80d7100c03582710115015e031806100ca015c6f68fef1ec1015e3888057015a0d3c711816a80af1c440318061011a4fcc02b8e23028e05ac6e08f7728a9023603180611f761cd4251801b028e02346e042078bee0004194829f06ca1adc2f88f5901e2084c0c08c9324fa0dbc16d8979040e228a16dc06300c2437c12781471b810ab615582ad11f90ad607b8162855b219c2a4806300c201940c981610e721e0c9ca88c706160aa444c88c0855706844c242a58d123d92151c4eb221220f44038561052620cc3f4937910a609bc26d827927fe0f7c3e442978c2a4d5c0fa4287869a41ba138d16d072d09ae00b8e0284cb0d34719423fa0b6219a11bca05185e066464b422983ae0792109c29f0ea23d62108c633168107a60e8875483af00bc2d6822302d9074e14f885c83534d440f2418d9eb20b24445416d8c1638d430741578d862d9209ac17513ae064c4dc413394ee268c0cc8ab4825f006401591e4817b09c452a40a9809a10a2043c59b064101fe04d809d012e0a8c243928880b309f432440419172524c0ea8230802b) (ReplayFast.packedGroup 6 0x122c5d482f700a6052a0a1c007011904ce04680070d322e0c5bf86a102bd0236350813302be0234055868302ce02945a886a9107e1e8c3a489c681b319a433680d882670234505869917061a645c781670d3e2ea45ba8133174a166c03941338bf21eec5b240d9a1421b6c85240a580120082046c699038d01f6317807c810b0294046822f1be101f603e865701b202ac2ff889900fe072409980f1000a021459541339ca222641a5924106a501f61c2838b00f903660018020815702ac00180d882331af446240ff860e46b206cc021015502d686f8070815703cc03b80ab1e9a3a9a055c62f058d01f603e86e080df26f407b8b6880d70bdc029800480130024001806b02863a7c1a3918313c618b46f9809b054101ae00485f90006001c03587230c5249ec123822125124ebc6f4406b8bee01ac001814713962d4c5a08bad03320afc5c7406b8006051c2f685f900d64da441f87a3107a201c41990dd00de2d1c5a28b5528360a4a037c06f16ce367c4dd406f8a0201bc7d38d9f16ed01be4e68631138101ae5998b2f136e44fc5984009801201ac98585f700262eb400380030bee004c2f68ba9026217dc0098003000e01bc11b8c2f191a0afc12d8c0280df17dc00985f9015601bc5b240ab802617dc5c7406f8bee17b40098ba909d215842eb88050f7a30ec1dc8cd080d7000c2fb80130bf2001c9ae832d00d601bc0558a21143a2814509847f09d2115a055c007000617dc2fc801326ba0cb4035806f016a17b45d480ab033204c205acc2f188e31344238c3f08fe115a055c007000617dc2fc8013065a01ac03785ed17520ddc0988b8f0f42201c3cc90dd0db213a42c28c9e80df309463b89f718fe2d6c0cc821a80d7044c004c5f700060bdc00385ed0bf23c242fc8007002617dc2f6806b000a06740048bbd000604cc8b4806f1f0e03fc7ce406f81fe422a004c005175207c40048bd317b211fc44f406b8bda169c10085f700060bdc00980051752014e0358a548007001c33f8329053e046400185f70bda17e4037864900a61b3c2ab81970a321d5c06c80aa80a70a7c03786490bf204642fb8003000e043402980ab8c32146484e940502ad014e2d18007000619fc19486cf0aae45fc94a81d70eb2026c04e80ab00a616fc1e38ca318da2f4433a888b05a63d62055c29f00de18ac324406f853e1904a1b85f9000e03ec7ac86410bf2014c00180070cfe03ec44582d3059220ec88f40538bee0ae4037907500a617e408c8007044a447c8b6945c81130bec3e0406f8bee0bec08c80530c0a09f400180f11eb202ac0c086b506dd014e00385f902ce000c08c829f06520dc41168d8904aa17b40c485f70b7e37cc42e876f0dea02d48b6832d0c9202241d2861908563ad41538053148a2c6c5ad940500de2ea463f81f1058101be60f82791731014e30c8bf700a622ac3ad825f050605bc0d083690ab62e62001c5f902e201bc32083650bee001c28d8101000501be0378365000e0e140df82f305a204048114171800e41d49d781771eb241d433f83290d9e01bc6498119252a168c0a19343223e0dbc0b8852b03ba347a0bbc3290cfe001c83a93af075101be2fc867f03a6222c0788365053e4a54003817705e64acc2888101221e3d4407d86490bda01bc92a86050b46088c10a80cb19460a440ee909d076e291488588de842b43ec0058e890a7106fe2fb82fa82ef17dc15c41719946339c6684119913217e433f9111053e04642d1891d0bee3104a124119853e4a22087c177144500f6452887110ea102c52240218b461c8c01e81e30042304c2e04021807a078c44c802128fe1c8c33f927b0e6a00ac8fd9263021e06eca18410f870e0e0c71c84c11d9100f6010803d02262fa4391927b23d206ea01ec02128fe0ed439185a30b82043c9009353087900862d18021007a1702010d47f076a00842fc946e807b1d8c010c1710e46168c01081e3007a17040df873524f500f600385f702e200840f185f90e4617b475c803d25124fa4548403d905e4e6c1154021800e044c31485f705ee1c8c2f68119000a51fc6fd803d175217e49598020807b17dc00386f90e4617b40038113023251fc6fd86290d4e0bdc002908d2136171c01e42078bda03ca0fccac915960a9456341df83b620d433b879310be1af45cc41db82261aac34491cd172100c601884f283ab00c45e24055806201520dac0310e3106c6018871e835f00c48b841a18062464a001d2b3000636a419c80770702496a0acc07702b207440d081af0b5e1b7c2aa86810d4e2d9c562831d21b226ec5a28d8311f207e20d7c6151ab906865ac861116ad05662d787ad1c5e189c0df835503c207941268221048e012442086491e020fcc68a89070cca260419c818502b24ef20c9cf59053e22243a841738432119a0b1c55d0ad22f720a9c1530d6e00020b0c0012461053e285800082232e64088814f0dbe05762fe8b96829f17e45ae4145800e2e5208ac15f172904460888b5d022a17e45ca411596721afc5b6861303f6330438b411193c6044406186df15ea314c003861718de516c5ad41118bf203ce0f0807681730524779408d814a15c41198fd48117298455d8aa71566044447a85610cba1fba03ec6a10d320bec03e4085811607840388ba90d2207c451d8de280fb02141c8406b83e2))))) (q (q (q (ReplayFast.packedGroup 6 0x28e0ed930d107e2e643d18e1d06f60cb42cc8acd0516293203ec9c3172e066403e811503b620fc71d87a30e922e6203ec0a51c762e62034c0a300fa01a45cb81db01562e6435d883717ea270c566813f16d9028e0018b9500d22e5c055807d19822db430981de811b0f042db81b680fb01a45cb815f172a2fd4591800702ce000c56680ab17321aec4e18b6d027e20dc356406980d20174039c05b149901a61ff811100d2270a036c0150d9d01a6000850d0a1e2dec0b3807d170d015665e8a0280770d640a4403980ee278c0f040318576057c5a8803100d603cc15d80770076278c01c815f02622e2c6ce81ed167900ee314800d1082093427d85aa806300c415d815f174d00e615d803102be2e9c3d88ba2806300c419b868b0d560da48d1883f0f460dd4131846d0f0205bc062861f0f2e06c2018c33705761a9c2e1803100720a141b486191ee100e619b868b0ded00c60af868b0d5620fc3d1803126b2271a018c68b0d5620fc3d18a1903221e0200ac67f0d0200c402e8073002a0f3c1c98411081635a200ac01500e600c401c80550cfe1a041e78d6b0ed638a46a1401580e600c402e80150cfe1a046ab83cf00d900c601c867d0d021ed401c8031091641a2018c0390c8235fc0518d7108d202346b3817b002a355c13080c107fe00e46c085f3006202cc2e3803b1a8606d493e80690169023633080a30072122c1ff808d002a034432086dd20d235fc6ab8d711b0211b40608263019a344c26c817901861ba2066c6c90cca0b448fa8533019903463408039091619f40e380b3884635aa051c41d0071023601c8055007219f434087b51ac101ce01c867d0d021ed202ac67d0d02071c2458ca0807300546aa8073218a1b2433f86610cfa199401c8d571ac2163c6bc8d7f1a2646ec17d82d508be25546b386e11a8614cc0bd826105061b5410580a2807300546aa80b307fe01cc364867d0d0214542bb8593007234246838d111a2e0bfc22f8385090a34343ea826100a900e634080150be60ffc324867f14be481490382bb0056437ca03808d046200546798cf9007233da059d0c5002a1924086805d0cfa1a0428b90fc80e7431400a864901a207449338073201219fc5c581090c3202cc309932f0c4e2e32059c68100d602cc4148c8e81671984333832d05e2057a039c0150c9219fc068835501ca07841169267218a186433e8681016635f46ac8d771a8e097c204845d0416118c26b81330b8a048c0398a9e826719fc340806b0d121aa441a880f183e2a843928ab6816705e426c80b281cb11e472140b3802a35bc6a98d410166117c12f820b035d034686280150c92186433f86cb0cfa1a0406880e5011a177493e85e904a204cc348806b01ce3b5c26c820d1aa504ce69b84d91a5d039633e868101ca048c03b8a9f1752166c0398a94824719fc52840e5802a189c32440d1802a1924313867d218a19fc34080d1154a2aa454c806b195621e454540d1802a19f433f85ff218a1924365808d24fa17a412880b5084a03446988d371a4a348c6978d2d1aaa05e422f8eb1234e3632068c67f010102d600a8398816700546aa40a3852e06ba046c08d041a082c690408d802a34941048d3880d3005433f86cb037a01a2036c01508223542034ceed03c1005600a80a100d2009400b806d004e1a044b080a3011a0e3c46e8117020633c40918cee811b005c036802700d22584051867f1e9a01c405940158d9219fc33086670d9619f4340813302020344072838f070e023400a82eb1b5202d408b40d181a23b440d141338d02040433e948f0a2a071c68e812719fd039605780ad0cc2199c1c78387299a0bac04640cd8cfe19f4141815f0da9030e3dc81b0816719fc33e81e101c90236364867f0d9619f434081010166005203ec0f70c99017603e85f116c602340618a4500ba051c2e18b4500fa000414f8d8924fa095a02eca4500fa17dc21b8b6106e2051c8658b5b019a01742b0814b027a1b3419388f905ce2d5a066cb5b09be01f42fb8b610b360dc402e8561027a142c19c865116b1017603e85f7086e2d841b8868d028e432c0998b1b00ba23e44a08f4080bb01f433e90d90b320abc1348d0f06b244b40669001137601740b3413380fa17dc21b8b6106e2051c0a182bb03e20cdc09982c116620a9c68782990365052e03e867d0ac215a409e890716b9030e03e85f716c2166c865807d0bee2d840e880c3128233720a3c07d0bee432c0618b61148a021c562414388b601f2099c59b06760aa434681f10afa0b043bd877f0dda207426985ce820f1adc7f0408d80fa17dc5ea403380663fb203ec08d16ca01f40468b650cee076c41b80c3020e1bc44a08b60820f27d45b2815916c102360468009158902365b2822d014a001c5b389f50c9e217a03ec15f16c101ae72e80678cd21a84046813300ce01ac06c815f0156001c5a88b2717162cf427288211b9901ae046800701e6019e099808d001a1a8434f86990d062ea46538b7500d601f40a1806716ea2e94309800d172e1af4595872503b2205c154875d1682261c142805314aa1a4410740678d321a7c5d48b8f174a041c0338b6480d71a64350869f028e01ac5d241478d3202345ba8b8f0d3e2ea409986a1020e051c5b2406b9752438c0354067891619841949075053e1b6c0338394828f) (ReplayFast.packedGroup 6 0xec2f6801f0be6030a01dc03b055e1a8c05d877d025e38ba05dc0bb0bda1eb43138e2f018e057a05dc03b05620abc2d480bb0f5a08ac2f9882f28a902ee01d80cd034e02ea0afc07706aa091c1f98648817717b431380bb10aa01da05dc03b0bda1a8c066801f02be0b2c3d680bb1c5e189c15982b10c924b542f985e30922033c02e825910c205d46cd8be082bf38bc31385a90bd604be2f9833e819b38bc313829f0be641d496a80fb031900ee103803b0b521a8c08480cd076602ec717806d00ee059409784a4819b1eb4063c1570177093403b403b8bda02ec06381670bda007c01d8561171500ee03585ed0075031e2f681db0b521a8c0848493017601ac505801f15c2033441e8807106a1f842e18e2f0a5e44b41d5862702ce15fc23d90752712031c65a8c9d088e12a2063c83d100e16042bf80c710661fa486e801f0d0a41048af826f131e187c13d87fd03aa1372066c8350fea007c03486d50f3a148a05dc5a90d46042424981db106a1fd400f8f0f00d24db4717862f08561b5429140b985f60f5a037c5f9019900ee00f8ba6807300e452b80a5007500e601d800900de00e42bb8a8f1322266430b885e80df473441a80390d7619dc2e98a228077007c528403982ce085c00fc6770072057c0ed8837007601bc24d801e80df01bc0af401f803e01a2037c07703b620d440780390c2601bc01d40719de6154c667817d017101be0e885b907720ef402e8f3303fa197c0b3406391f601a201cc03b0072018c0378071064e057c42080bb186230ac6168e8f0b3102ee05d8071807600e40378063168e0d94599806902be076c41a87f516ee2dac4de8cc1095901be03180ab168d018e0318b770226057a031d1cd107e1e8c03188a91379018e599803b0072057c2cc832d23460da430c8c0f05f2018c03492dd273d018e1578ddb09de018a01dc15f007601dc0e88b6903fa076c41a86770c2606c201dc1db106a203c03b81d100d606bc5bb81db106a01bc03b81d1101e01c40d78b47106643743c2803b1666072c0d985b5091605ca01dc0390b5e0c9c1578599225a055c01d407183b620d4407807703a201bc03881af168e01dc0e881db106a203c03881af00d62ddc03b81d103b620d44078071035e00e441f81a1055e05d40ca89bc8343076c41f87a302ce2ccc6cf89bc80e3076c41a807703a206d2037c07100720ca40378b690c2606dc0ab81a0836f076c41a81d100de06d65b481fd0cbe2df2037c1d103b620d40da805d036e0f042f98b730b3601bc2d98b6a836f203c2da85b90b36184c2f98b72836b00e419481db106a1f84407807103a201b429d82190b6a06d432c82c4836b203c2dc861316d106ce0ed883f0f4647ac9a592c480730d8c01c40558a6201a201fc1bb00d100e60af81db00aa20d401c86bf0cbe00fa01cc03902be076c41f87a300aa15dc14b89a915c64524196930b02be076c02a8577052e00e457189a90332152441e880715d2453457241198036007448740c58cee1e4c42f944c80ab059c0af81db106a203c41b807703a207f401f86130b720f0402a89d526822b2202ac6130cee06d201fc15f00ee07440fe81db106a203c2d7841523922b1c5b993410d46330440089d4807300fc14b803902ce151c2a489ac807316bc01f815f052e07d4062861303b620f4403803900aa2c048898af8818b00fc0fa8613052e2bea01fc5af007206cc01f849b0b5e01dc9a980c5056e497201fc069007e057c0ed88350cee269c20a8118807f06cc0af81db106a185440785af00ee07442dc83b9007e031466081de807f155428483cb007e1cba0dac3b9077a232c02e922f00d106ce0fc861502be01dc0e881db106a07f433b81b193aa1e4a0d7c61305c9068603593d103bd06762878000832f0744038911517490646271805c827304342c4813920e9062635886b7015a191c2f8816b12f105ee84390810a423da20bcc5f7079d05de4c5842900b905c6124806c802300442cb40fd801a01a200ac01501f9038600a80e082df0054238416d802a17820b5c01507dd059600a890a82bb005416f4159802a177a0abc015120d026600a809882a30054250414b802a347a0a4c01505b9051e00a874c828b00546854143802a09ca09fc01507e904f600a8fba826700540b54131802a338a091c0151139045600a916281bb005406e4111802a440a086c01521e1042600a867481cb08e408b849f099103469508f4c819b03340688013070203342f6801301a200248b38ea90d4e001c02e851105f63d5a068c0cd0d4e017406880210bda168c00991671d520394469882b240207047d1816c81cb16fc8b388fb01ca0bec4b840e58c820fcc88f40d1801203360af80c3964e030c01840c58936154c03b81e7065d030e02e815f164e030c1a080ab02be2e9c8e688350fc20054194890700d2057c18e8b7110a22dfa061c01501562e9c8e6883321ba20d43f0878511e6059c28089c706820ca414f816500d20d943678b7f16e240141dd87df02a220c40e18b3c818325c402e40b58bfa02ce02d805c814700540e1889c80e70ef449e805c80d301cc0a2806880e7028c039811103f61aec660842d16d9028e039815d00b901f600a90d880d301a403985fd00b901a60348b4d02ce2e5c4e1819900fa2ce40518115164602945cc8db51209)) (q (ReplayFast.packedGroup 6 0x2ac35d80a50cbe01aa05cd2cb015501ae0358e7a814b02e405240bda3da00ea05cc1ad0c260024009407f80fe004a054c00b014b01dc30b81ac811315840d7406b90ae0cb419a92eb025e16640794053835a153c03740218cae014c035862f004217fa029c11300d6014c317800d0bf217f40db81e103ae06c400981d505ee166c6948cdc80eb01740f081a7204e038c73f4071877a0172029c11303c6014a035ce5d0d42036402940679f3a1adc7dc40658bfa383a030c7711d91016e08881a880a7195c0d680a50c5e075c00992f90c26016c0ea800b00a600ec079812f026e1afc70a405b8026184c31781d70b3600340b3812f0a8e1952029c1b1001b195c0d6800d0cae016c0338f1f0c52014c0c1906b0b56002c1a5813c80bf224c02e405b8cae001c49e863c80a700340348541000e004c314805b0c5e397402981d70cd2019c284860910820174215806123a9016e0358e5d108200340898629030601a42a08007002619a434f82c30c12075c21590f305fa016c284805d089a11eca2a8971074e0a3c31d830d0231016e2aa80fe80a7003431481831cba19a403382c30c1215548d68171286100e601c83271d4200e44f1822500a60d6c157805f064e0d5c1ac800b26c9014e11287ad03ae002c17b894f00a500e6038825b0026278c03f807500b6002c11287ad03ae01c412d832704a20a149618a0b065a019400992c3141607ac01c407193c601c2041c47f00b901c6112805b001201d4009807f00e101d635d80aa80e31eb40eb801303a2166c50581bf0ea90196876819480732df45a492330071014e029800480b7089402d8065064e01f4003825100e2437c6564071864e067a032c05b044a13fa02dc32702ae01a4420800700b6002c03280af06b2061c0c282f700e201d40bd886317e23b2203ac1bf002501c61938157000e10f41aa837e80cb01c41938c9300160192038c007064e0d7c038929d18c101c678f884100cd016e0c0805b0016369a032c32702ae001c15090df06fd016e02d800b00e242e4032928880e3016c0c0800b0356032c4f0406580b60604005915880b7002c02d848f1a9d016e005818100b64a24710405b864e01f4086828c8017002c022c05d00b600ea001c365008a0c74038889900d2000c0328012808b0ca4420800b06520a7c00180450c9217fc2ed806d00ba0bec90f84bb12e1011614f804501a602e2022c29f00160ae402280750112048a03ad0b522da1242022c00b000618f2005c04500ea088406b814b015e08942f983290006004c14f8151111603c4005817f0106192466c82fb0c0a3a2429c80bc810702a4651832900da011403a822101ae054444580f102fe04e4112902f029617cc0eb8003053e336417d8e890b9214ec320842705ae020c0da81c7032e3aaa0a8c075008a088406b80af252a0ca40a881928153052c054415184ca0bea0a5d2951d4d035e94a83e4817b01a4032c679015606b4037812f00ca06ba054c0030be60ca4036853b03a201d40eb82250107004c0dd859b19ba01fe30981ac80eb1194022c07f008a0a7c19482550106084c0e9825100da4a5400181c31dda0d5411490df22da16b40a5852b0bc9011604e809b00fe0894022836f05710116001829f065201b494a85f324fa12343248603044602f40a88ca31092000c14f832900da4a5404d848d0be601fc11186490c0649f405e815101ae328c86f8911009a062c1aa86050c32027c0228365036a39540d64045809a075c0348045022e0ff403a80a9031a031426f829482a30ca4065808307ae0e5416982c90212054482e8556817b0a7c324832900da4a542aa8275036a040406b824f01790736129805c80e3048c00188bb1de60d1410f888b00e2443c0be81cc8027004c5d240538026014a02bc01300ad02f600980bc83b3004c10841d780262ea20eac0130d2107260098a3a8383004c31241bf802644520dec01321ad06ee0098c18836f004c58841b5802636a20d9c01326e506c6009935c835f004c5c741ad80262dd20d0c013191906560098c2e831b004c64b4175802628120b2c0131439057e00989b2826f004c5a9412f80262d02079c013165503460098b82819b004c58740c780262c52062c013193d030e0098cca8177004c66f40ab80262eb2051c013160d01de0098ad480df004c4e5403b8026295201cc013141900c624d8068803f0abc0844013803e01bc5c5801f00de004c0188039138e4d545d381db107a201c03b80690146154403e801f00de004c01889c700722e9c03b806903b620f440393550146055c1948b5100761a9c59e8a7f0365028e00f81670ac24de44a584eb229a186419686971b3901de0ed88350fea007c2a18569234614941968137060100e60898031803e00e40378b27174e02ac0184039807201be0048012807301dc0688013007600e400f8ba3164e00c475780a31679004e0798013014a00ec0039369107a201c0d685f900ba14040378ad7158e4c642eb406f80de00ec2fc805d014a001c9b4883d100e20cc3f48835035a4d5c05d80c310be185c5b98b690a7a3ef2061c007035a17e402e8501014a00ec9b4883d100e030c03482a30aba175c5b540c38d0a1aec00381ad26a64804199861926f23ef472789c0817714045bb89cd0c2e09b47d381df018a2e1411d8b548077) (q (ReplayFast.packedGroup 6 0xc2f883fa8013000c2fe80030bee000c00b80090d7219ac263869d23a600042aa81a7012500260018017000215540d387570012011488680af0085002600180170eae00240008555034e0c7c25b815b0be20fe40248177275e191c32082390072013e0a8810a808b005c00184c7000215540d380450087025437f4017800600042aa81a70982005c021804f0dfd011e2f880028087000c26084b5002e1acc06e85b1001200047078edf0aaa069c05c85f10092010c4aa91bb022e46049d780468093155409f814324ca5002021c0030002069c37f401780063b7c0008555034e1ae434e920d0125002600b8043093a19bc05c8049001205da024c003096e17c41134017896a005c00180010aaa069c26080530dfd010e26184c7002e010c02685c90d9a191c14e4043800600ec26380430d3605dc0fb83f8808700ec0bb804302b20572021c4c7002e19c402c403b8bfa000a00bc0030bfa000c723801d002e131c02185f107f1005e00185f11c8e005c8b4803b000600042aa81a709821bfa021c04b0092010c0bb8647050100ee001803b0026013403780191c8e483408b80b9275e1a740bb801500ad01be0298177275e0252029c00307a63b7c906869d01120b3435c404d8bee000a01dc0030bee000c2f8803a808f000c11a8047009a052c03780e100a6260c4cf403b802600ec001801b0cde19ac00081a700b21bfc04c80451c1e132a037c00300022d2c0b3938f10ea42b42ae8a1480af000c00081a700ae059c9c789e900ce04347e0405781c2014c0b34045896a4ebc0bb403b800619ac0098001034e058435c803b00fa1e3425b82d10dfd00ee001866b002600040d386b9006200840b08a810d7a127c339866f019614dc01d86ff05aa026404d93af02ee40bc0a2803d138203840298a011432011450d40538ab23b0201dc003000212e4024804302ee383441793af06d608e47444039800600040d3884e802721041938013000615540a786570a1617c42fb85751c1e3b7c3358673150205140b080471b863834744940f1a9e1642009c0030a1646b43ab81770cde00c4004c0c3229d001e06c85691d7d000e01c8003026e004c0038021015600ec0378009017200c41ae8053000602940d781ad02ce015c041807102723e1c676406f8bf2004a01dc03b002600842fc8007017601bc03b86170146057c03980cc80ef00840098007017606840c6817500e71a3c08980d7100a1fb42f6809103ad01be01080c70c2e031201dc1af00ee014c01d8111035a008400980070176004c00381d70bf2439413380d91aea3824038807a807717b4009c07f0076044400986790d76014c3c98803022201bc0b39113035d01163098044807700e402980130cf203f403781ad00e601dc043803a80e3020c0e64037a10a01748464003806e17cc0d680d10026002400180a900e2054a068c5ed006d01160388c9a806f00dc2fc8044812303649634037806e002400181b6806f002400181d50042075c009859b0246014c66e40098202002404881b51416029428a81c71cb634040e08037037902460c5800914164b0c01080a5020d002606892c3035a00840044087810e046404841219dde0484732414d821a259474a406183c201844aa87471b620532087c979021d061603c80f302f5060e07f8fb6830301e40b9c10d02e3423c7b58521211105965c685691ea5055e079810d20fd01060208e9280f701ec0b2415380a60084009815302471af40dd80b90245049679081252125054e0ea910682a34e3c858414b90ea038c3d740bda1060174845408981ba1d5a004c0090a96029407e86f10fc61e3c4098007002602f409b800b03aa0222083c0ab02ce06bc0e3863680f3052c848406b9e4603fc78e404180ba3a52005c00b00f201ac0058007036a000402081e1117206d41e78173020d01e60ce81b4801724f40a7807900160df400381d503c2378c05981c880f324f40a78277029e002c17d86a300f20d820a6cfe3021a3f9a0a5d0950a423dba09cc06f00ae0664672412f806202e426240c388de236205dc1b3017615640614119885638bc0eb41138ac2035ca334073835a001c0098073037d03f635d86bd01fa02aa05ec039035a02f403b805300de008400380ab00261aec0c7876d051200ea05ec0bd0d76044601080aa817b00e403b806f02ce0664052912f0f3602f202ec40500b90436204805c81ff102c02e40f3881e0172078c41100b9038e209805c81c313c402e40d987ce017206bc4e900b9032e28e814c80d314cc03440b98aa601a2046c55100d10226309808c80d7054c00540658bee019202fc94f04fe038201cc021001301ac30c800900723892004c05f02ce00242a381ac801302ac00492f9001604dc097805f02ce02e419a80a501123d0202fc12f00124be405586bb0016029402988450f0604dc3c9885703961e3c4098013035a017c0eb884b00ba24f40df90ea80bf06b405280ab0d76002497c80530f1e204c00985f300bd01ae005813700124be405580cb00d6059c06b812f066a1aec052805300de211473d81d91b45035e004801301561aec0528327043a01f442081d70a760dfc0df859b03d1032e065816700d701ac0d640cb8172002c09b800925f202ac0528157064e014c09783351cf501ae2a380b9001604dc00492f90026) (ReplayFast.packedGroup 6 0x3640268489091e078401b8035079e383c2c8806504020cf4529405f80aa023c32380830cd6011c6ec8085009a078401b83dd00bd005e02a808f0c8e020c33580471bb202148468061002e01340f0805f80be292a00bc08f008e3764847908d010619ac0428017099e02342b48f1d0b1647d4034408f808e014401d808e80ab021401d804700aa034404780511bb200dc02686470c82020c0118f010cd6122401a83cf1c1e01f40d4809512f2048202ac055010a00ec023820512fa339c01b4055810a01540f94061806e038c049403780c200da00bc01700d7020c05a809e802f005c02ac0b50105005e0688bab01a2295c02a806b0162034452b804d0076005c04180bb040242f4707806108c101ae0358203010b02ec041406b81a2295c02ac00503e2034404180bb1659014e00280a70b8e25da011c02301a201340238083011e19ac05d80511bb20184784882f008a4ebc7078edf000a02440048e47023a0794638805300aa01ac4bc82bd01fe295c0b1908e80bf01ec068897924fa017c0f9808500a62b7419b8b088047011c01d809f0046190404e409f8076191c04ec08f00a1008e01d808f00a2376401b8083017602740688f09105e01149d78023001222cc04880f914c10276a1090bd08c102362b4808d0b21023e04e810d011e038c846409d81c603cc842409387ba0142032c00917dd018607f80f120fd009e176813b055e03f2008c011005e006c02683d300c100460328027013e00bc02383f7024a0084026801121aa05dc32080bd064e024c041809d01960b3c066409d809a435404f802f008e0fdc092802702ee190400880bd064e027403280cf00520332067c125004e027c017804707ee013486a81770c82008400880bd0126020c015801b020a0c9c0f0809d0622033c4ae80e70405033e01380bd013e00bc02383f7009a43540bb8327024a190401080110126019408a80cd83c21dcc01c40bd805e009c00d82d9013e00bc02383f7009a43540bb80cf00ca006c01386230042032c05d8083059e092a049c0bb017a032c3b9811e80cb027c017804707ee03540bb804d1c1d009e04980650042033405d8083003600ac0818125004e039e16a86fe804f006c017802718da02ec04d802b1185019600d806500c1024e092809b005604740494011891e00440bb409380b2024a001c0e3021a000a06ec0e701ba36c46eb80e8824b00bc04f910d009a034c7078176824715640b341218216014a03ac1831f8101be023806e80cf035c551400380ce000a032c0650005000600080748233062400141138002370a07ac00101e904460008d4e821f000409a40b7800202da085c00114b104263938002820f05a400140fd80024fc207dc0011b5903b64b6800281cb00042af40df80024f4a06ec0010eed036e000899481af00044f440d1a1f2000a066c001281d032e00093da818f00048d940c580020caa061c50f000502f6359800281771a7400140b58d36000a055c50d000502a60008a72814b00045a440a3800226e204ac00106cd0246000836c811700040d140898002290a043c6b70005020e35c800280ff142c001407b80022d2a03cc001034d01de4f38a4680e7000c00082b300561a740ff82ed28064fda028c00300e6071409280510a160402028c00100a2069c7d040738002000c0288fa102fe2554902811714be3a64076812b212601cc28581a680e7000c34e82b3021201447d0803b0a2616240348079067e02f42dd83d480a300ec09681271df2424c74c805101820cfc4aa823900f202bc01f92ed221901c601d81b880bb000c26f86b700ce01747cd406f801245a41d740618012091202cc00105e9015e05a80028017023ca3e8e9301e63a62003cfe10772001c079947d1fcd001e7f1805d1fc1000600185fd0006000435b8003000e040400085130016015c74980b3000e514202bc003000e0404000851300160f3c2f780b314a645a452580d91d2901260868e94800f000c00086b7000e012402b81ee8093012402bc0030002001c25d92fc8093011c00180070002015c23d84bb0962053c26f80210bee07843588647264a01641cb832d00be04f44bc808520ca012202cc0030002001c25d932500ae12fc258814f1ea2034c0d2816b026605fc087405780ae000c00380010a1a17c48b485f7097e018452f814d0389015e00185f1000e023c00088990d3a143425f84b1029e17dc0308f5102d6015c3388edf0dd5015e00181e10d3a042409887d1240e016401f40078006001c03185f100021adc286805701820cfc1fd83f9015e00b4815818480af000c0a780010a1a140c001805700021adc003864711d24a2c0728ec880af000c00086b70be251f40108647072e1c744a78056800f0084001814f0002001c887850d0be207dc1fc86b701f60302003c003000214342f881f707f2056c35b80c1000e474c10080578006000435b80050be2053c26f85f70c8e19047ac81e1072e25e41968f7d00ae1fec06f85c700cd001e00180010d6e14342f881f707f2030425e815b029e036c2fb86471eb2078414388e903fe03948d5897917f200fc0b28a5114963df40038ee080b304846fb80e70aba42c2021c04302f5015e5c68ab309da022a029d07901fe03c4839916920e101265188a3d08ae28d2022c1790005010e02e8170802f)))) (q (q (ReplayFast.packedGroup 5 0x74004800d003e02ec339816f004e034c011808b0142004c062806c804f007400485910045007e00f80ed02cd008e0b3801f803a007c004938f004600c40978e4725f600fa011c1b90aba3f0c059819b0111007e2bb807880030b54000401d810e000200dc2d10001006605d800c801f0134007401781da01e2007c4b9001215d2001c00300e9003602c8000800f3e0c0788f80800b000404381768003008400280170002030c0848007001a003c0808040801b000400b80c3009a00140848007079e0062003c001002e030c02383fb07f2198c00381490019006600b8001018603042c6812700b9003e0008005002e030c0848044800f001400080170186011c05d83fb000e0572006c0050176003400f80af01ea003a000c0470001003e04c813a801b05b4002400b80f6035c3794007855e001405880f5020d000601d8001275e001c000800b002e16bc3b880c71d923b7c08b400b802e0004a3e8513000e16bc0058955007e010c237800d022e08e41cf400d802e0004a3e800b12aa144c01f804301365172005c0050176002c0a382af002e0004a3e8513000e16bc00680b900c601a402d80792356017408c80da801b002c00280010c8e190400b947d017620bc0b5802700ba2fe40b2812300a6019a005c00b000a19bc0a0816c8017001400086410176006c01582b10dd649f42f34001800a005c28980bb0002002c015802f05620fe437580c1096205aa000c0070b5e02c41fd862d13da0002005c051000a02ec0ff800d05da041c15780f500160fec0ab400d800a07fc00680170a26001c2d78955001e00b4075807307f244b4000400f92aa045c057803f07f603046388180801b005c2898051003200741fc80c10016255408b803f02e602bc064400b802e001c2d78771000a02ec0138ec8800f013401d8071000e02cc05440079746001c00580b31549002e2b0800a800f001c7d2819b001702cc5584007a21e0fec059908f01b22a92002c03b000a005c00380df23ea011c026802123a61c7408d920d1c0a026c00c80eb21be1904323897914ae00cc0058957235e0372003c005008e001c002801700a201340ab8a5f000605542c980b301b5002e0858e91024e3e62003c3f907f600b4057811c800b011c00b800d001601e4055804d001e056c0fb84bf109208041fc805d000e001410480da801f002c03c8ec8801b00ec0058513002d002e023800b002e01fc080800d001e3c6406581108017005c03f810101860034011800b001a005c03f80230202030c02480510b1a3b22011cc39017e0cdc05180f70149005e01d806b004601540478647008e3764042801700be) (ReplayFast.packedGroup 3 0x9400f815b002a19bc24f84b9004f4894323800f003a0024026804700fa190402781410071005600c801d001200542614025803a002407d4023803e056c007800d055e0064056835905e2011c0ff401f803a007c011817d12aa1bfa011c00f001a007c1ac80ad055e0064011804702fe00a41784023803a0024265800f001a0abc00f835912ae15ac4a68023015e03bc05b80250002044c01e804d1b62097409480da804b003c0068359015a0abc00c82f1008e00a200fc01d0012131424f8117003d008e00e8025012e028408b826b003f022c37f4013803a00246e2400f804200ec00e80090026130c00784c48027)) (q (ReplayFast.packedGroup 2 0x1e00e80030002026c0048019098a19bc04c86fe800700740374001801e00341578019003e056c00080470222022c072817f1815000600f800f001a0abc00e80090006006c00081cf12aa44641f4832312ae012c05b800519a2190401c80e1001602040034003801a007401180250052043c00140298046) (q (ReplayFast.packedGroup 1 0x1aec5258191092a01da000c03b0006000400280d3002d001600e80030002004404d8009000e004c11c800b000a130c337849f004d002e00384b90029) (ReplayFast.packedGroup 0 0x4010804d0076015c5248a5114ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33565 : (runProg 6 (evenMask 217) (s33565,get4 s33565 0) p33565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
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
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h4 h12 h26 h28 h30 h64 h76 h78 h84 h90 h102 h107 h111 h116 h117 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33565 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,Z7572,(R u1 Z4 1)⟩,⟨(R Z967 u84 84),(R (R Z5005 u78 78) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1819,(R Z5532 u102 102),Z1819,Z1819⟩,⟨(R u117 Z2757 117),(R (R Z6998 u28 28) u111 111),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z270,(R Z4092 u78 78),(R Z7742 u28 28),Z270⟩,⟨(R u71 Z1174 71),(R Z5130 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2052,(R Z5709 u102 102),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7103,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z4310 u26 26) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1447,(R Z5267 u102 102),Z1447,Z1447⟩,⟨Z2259,Z6155,Z2259,Z2259⟩,⟨Z3352,Z7221,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z739 71),Z4652,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1635,(R (R Z5377 u26 26) u90 90),Z1635,Z1635⟩,⟨(R Z2477 u64 64),Z6698,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3579,Z7403,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3821,Z7607,(R u65 Z26 65)⟩,⟨(R u117 Z1053 117),(R Z5056 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1855,Z5590,Z1855,Z1855⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7043 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4154 u84 84) u107 107),Z7776,(R u71 Z324 71)⟩,⟨(R u120 Z1224 120),(R Z5156 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2126 121),(R Z5754 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3057 121),Z7139,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z4379 u102 102),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨(R Z1498 u125 125),(R (R (R Z5318 u26 26) u90 90) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2310,Z6350,Z2310,Z2310⟩,⟨Z3413,(R Z7252 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z804,(R (R Z4916 u78 78) u84 84),Z804,Z804⟩,⟨(R u1 Z1669 1),(R (R Z5402 u26 26) u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2535 121),(R Z6898 u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3618,(R Z7448 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,Z7662,(R u1 Z42 1)⟩,⟨(R Z1100 u30 30),(R (R (R Z5074 u26 26) u84 84) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1928,(R Z5624 u107 107),Z1928,Z1928⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7061,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4255 u26 26) u90 90),(R Z7827 u111 111),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z1363 u28 28),(R (R Z5194 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2180,(R Z5797 u107 107),Z2180,Z2180⟩,⟨(R u62 Z3181 62),(R Z7167 u111 111),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z625,Z4484,Z625,Z625⟩,⟨Z1578,(R (R Z5338 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u62 Z2356 62),Z6422,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3458,Z7282,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4943 u26 26) u78 78) u90 90) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,(R Z5432 u102 102),Z1729,Z1729⟩,⟨(R Z2611 u118 118),(R Z6922 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3658,Z7479,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3911 u26 26) u90 90),Z7708,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5097 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z5667,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2949 121),Z7083,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1385,Z5221,Z1385,Z1385⟩,⟨Z2243,Z5868,Z2243,Z2243⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7196,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z676 u30 30),Z4564,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1597,(R (R Z5357 u26 26) u90 90),Z1597,Z1597⟩,⟨Z2407,(R Z6554 u28 28),Z2407,Z2407⟩,⟨Z3521,(R Z7333 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4978 u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1768,(R Z5480 u107 107),Z1768,Z1768⟩,⟨(R u116 Z2648 116),Z6942,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3708,(R Z7523 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3763,Z7583,(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R Z5013 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),Z5546,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7019 u111 111),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4100 u78 78),(R Z7748 u28 28),(R Z296 u102 102)⟩,⟨Z1187,(R (R Z5138 u84 84) u102 102),Z1187,Z1187⟩,⟨(R u120 Z2064 120),(R (R Z5717 u102 102) u107 107),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3021 57),Z7121,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z493,(R Z4327 u102 102),Z493,Z493⟩,⟨(R Z1471 u30 30),(R Z5284 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2279,(R Z6194 u28 28),Z2279,Z2279⟩,⟨Z3372,Z7227,Z3372,Z3372⟩⟩,⟨⟨(R Z754 u111 111),Z4691,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1643,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1643,Z1643⟩,⟨Z2493,Z6886,Z2493,Z2493⟩,⟨Z3595,(R Z7413 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R Z7615 u111 111),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R Z5060 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1866 u68 68),(R Z5598 u102 102),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7047,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4172 u84 84),(R Z7784 u111 111),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R (R Z5163 u84 84) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2157,Z5767,Z2157,Z2157⟩,⟨(R (R Z3092 u52 52) u64 64),Z7147,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z559 12),Z4399,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u126 Z1541 126),(R (R Z5322 u26 26) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2320,(R Z6363 u28 28),Z2320,Z2320⟩,⟨Z3430,Z7258,Z3430,Z3430⟩⟩,⟨⟨(R Z808 u78 78),(R Z4923 u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1694 65),(R (R Z5410 u26 26) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6903,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3633,Z7455,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R Z7675 u111 111),(R u65 Z69 65)⟩,⟨Z1104,(R (R (R Z5078 u26 26) u84 84) u90 90),Z1104,Z1104⟩,⟨Z1937,Z5637,Z1937,Z1937⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7065 u111 111),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4260 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1368,(R (R Z5198 u26 26) u90 90),Z1368,Z1368⟩,⟨Z2187,(R Z5810 u107 107),Z2187,Z2187⟩,⟨(R u126 Z3205 126),Z7180,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z647 u78 78),Z4494,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1582,(R (R Z5342 u26 26) u90 90),Z1582,Z1582⟩,⟨(R u62 Z2364 62),(R Z6455 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3489,Z7294,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4947 u26 26) u78 78) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1752,Z5436,Z1752,Z1752⟩,⟨Z2633,Z6926,Z2633,Z2633⟩,⟨Z3668,Z7494,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4060 u26 26) u78 78) u90 90),(R Z7715 u111 111),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5108 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),(R Z5675 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z7087,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4286 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,Z5234,Z1389,Z1389⟩,⟨Z2247,Z6057,Z2247,Z2247⟩,⟨Z3319,Z7202,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),(R Z4596 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1602,(R (R (R Z5363 u26 26) u90 90) u102 102),Z1602,Z1602⟩,⟨Z2413,Z6602,Z2413,Z2413⟩,⟨Z3528,(R Z7354 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4982 u78 78) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1777,Z5502,Z1777,Z1777⟩,⟨Z2658,Z6965,Z2658,Z2658⟩,⟨Z3716,(R Z7527 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R Z7590 u28 28),(R u1 Z17 1)⟩,⟨Z1023,(R (R Z5022 u78 78) u107 107),Z1023,Z1023⟩,⟨(R u4 Z1833 4),Z5565,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7027,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z7754 u28 28),(R u7 Z315 7)⟩,⟨(R Z1205 u56 56),(R (R Z5142 u84 84) u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2078 u102 102),(R Z5725 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3031 57),(R Z7128 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4336 u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1481,Z5301,Z1481,Z1481⟩,⟨(R Z2289 u107 107),Z6214,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3378,Z7241,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z4904 u78 78) u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1654 u128 128),(R (R (R Z5389 u26 26) u90 90) u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6890,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3610,(R Z7420 u111 111),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,Z7623,(R u65 Z34 65)⟩,⟨Z1079,(R (R Z5064 u84 84) u107 107),Z1079,Z1079⟩,⟨(R Z1894 u53 53),(R Z5607 u102 102),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 Z2858 120),Z7052,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4192 u26 26) u90 90),Z7799,(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),(R Z5172 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2164,Z5773,Z2164,Z2164⟩,⟨(R u116 Z3105 116),Z7153,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z599,(R Z4434 u107 107),Z599,Z599⟩,⟨Z1555,(R (R Z5328 u26 26) u90 90),Z1555,Z1555⟩,⟨(R (R Z2342 u111 111) u125 125),Z6382,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3445,Z7266,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z814 1),(R Z4932 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),(R Z5420 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2581 u52 52),Z6909,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3644,Z7464,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3879,(R Z7690 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u118 118),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1947,(R (R Z5654 u102 102) u107 107),Z1947,Z1947⟩,⟨(R u57 Z2941 57),Z7073,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4267 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1373,(R (R Z5202 u26 26) u90 90),Z1373,Z1373⟩,⟨Z2198,Z5821,Z2198,Z2198⟩,⟨Z3211,Z7188,Z3211,Z3211⟩⟩,⟨⟨Z653,(R Z4524 u102 102),Z653,Z653⟩,⟨Z1586,(R (R Z5346 u26 26) u90 90),Z1586,Z1586⟩,⟨(R u126 Z2377 126),Z6502,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3500,Z7300,Z3500,Z3500⟩⟩,⟨⟨Z864,(R Z4953 u78 78),Z864,Z864⟩,⟨(R Z1760 u102 102),Z5446,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2638 u52 52),Z6932,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3677,(R Z7502 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z247,(R Z4074 u78 78),(R Z7733 u28 28),Z247⟩,⟨(R u71 Z1158 71),(R Z5120 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),Z5682,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),Z7091,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4291 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,Z5248,Z1393,Z1393⟩,⟨(R u12 Z2251 12),Z6110,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3325,Z7206,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z716 7),(R Z4614 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R (R (R Z5367 u26 26) u90 90) u102 102),Z1606,Z1606⟩,⟨Z2425,Z6638,Z2425,Z2425⟩,⟨Z3546,(R Z7358 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z926,(R (R Z4993 u78 78) u107 107),Z926,Z926⟩,⟨(R Z1791 u3 3),Z5511,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6982 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3724,(R Z7536 u111 111),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R (R Z7594 u28 28) u111 111),(R u65 Z21 65)⟩,⟨(R Z1046 u53 53),(R Z5036 u78 78),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u116 Z1847 116),Z5586,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2825,Z7039,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z319 71),(R Z4136 u84 84),(R (R Z7763 u28 28) u111 111),(R u71 Z319 71)⟩,⟨(R u120 Z1212 120),(R (R Z5148 u84 84) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2095 57),(R Z5738 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3045 121),(R Z7132 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4348,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1490,(R (R Z5314 u26 26) u90 90),Z1490,Z1490⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6310 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3385,(R Z7248 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z774,(R (R (R Z4910 u78 78) u84 84) u102 102),Z774,Z774⟩,⟨(R Z1658 u128 128),(R (R Z5396 u26 26) u90 90),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2507,Z6894,Z2507,Z2507⟩,⟨Z3614,(R Z7444 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3861,(R Z7646 u28 28),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1092,(R Z5068 u84 84),Z1092,Z1092⟩,⟨(R u117 Z1911 117),Z5616,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2863 117),Z7057,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z336 7),Z4224,(R Z7812 u111 111),(R u7 Z336 7)⟩,⟨(R Z1282 u90 90),(R Z5185 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2171,(R Z5790 u107 107),Z2171,Z2171⟩,⟨(R Z3120 u128 128),Z7158,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z615,Z4467,Z615,Z615⟩,⟨Z1563,(R (R Z5332 u26 26) u90 90),Z1563,Z1563⟩,⟨(R (R Z2347 u111 111) u125 125),Z6406,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3451,Z7274,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4939 u26 26) u78 78) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,Z5424,Z1712,Z1712⟩,⟨(R Z2586 u52 52),Z6913,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3651,Z7470,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),Z3883,(R Z7696 u28 28),(R u12 (R u4 Z159 4) 12)⟩,⟨(R Z1128 u118 118),(R Z5088 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1977,(R Z5661 u102 102),Z1977,Z1977⟩,⟨(R u57 Z2945 57),Z7077,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z387,(R (R Z4274 u26 26) u90 90),Z387,Z387⟩,⟨Z1377,Z5208,Z1377,Z1377⟩,⟨Z2207,Z5842,Z2207,Z2207⟩,⟨(R Z3234 u64 64),(R Z7192 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z663,(R Z4552 u102 102),Z663,Z663⟩,⟨Z1591,(R (R Z5353 u26 26) u90 90),Z1591,Z1591⟩,⟨Z2402,(R Z6522 u111 111),Z2402,Z2402⟩,⟨Z3506,(R Z7310 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z887,(R Z4964 u78 78),Z887,Z887⟩,⟨(R Z1764 u102 102),(R Z5462 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u116 Z2644 116),Z6938,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3691,Z7516,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z266,(R (R Z4080 u78 78) u102 102),(R Z7737 u28 28),Z266⟩,⟨(R u71 Z1167 71),(R Z5126 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),Z5696,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u12 Z455 12),(R (R Z4296 u26 26) u90 90),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5259 u102 102) u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u12 Z2255 12),Z6126,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3337,Z7216,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z723 7),Z4624,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5373 u26 26) u90 90) u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2459,Z6674,Z2459,Z2459⟩,⟨Z3572,Z7398,Z3572,Z3572⟩⟩,⟨⟨(R Z942 u3 3),(R Z5001 u78 78),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R Z1815 u107 107),Z5519,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6994 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3750,Z7557,Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,(R Z7578 u28 28),(R u1 Z6 1)⟩,⟨(R Z968 u84 84),(R (R Z5006 u78 78) u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1820,(R Z5540 u102 102),Z1820,Z1820⟩,⟨(R u117 Z2758 117),Z7003,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z285,(R Z4095 u78 78),(R Z7743 u28 28),Z285⟩,⟨(R u71 Z1175 71),(R Z5132 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2053 u56 56),(R Z5710 u102 102),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3018,Z7107,Z3018,Z3018⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4311 u26 26) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1461,(R Z5278 u107 107),Z1461,Z1461⟩,⟨(R u12 Z2260 12),Z6173,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3353,Z7222,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z742 71),Z4654,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1637,(R (R Z5380 u26 26) u90 90),Z1637,Z1637⟩,⟨(R Z2479 u64 64),Z6699,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3589,Z7407,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3822,Z7608,(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u116 Z1856 116),Z5591,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2850 u56 56),Z7044,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4155 u84 84) u107 107),Z7778,(R u71 Z325 71)⟩,⟨(R u120 Z1228 120),(R (R Z5158 u84 84) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2128 121),(R Z5759 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),(R Z7142 u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z4380 u102 102),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨(R Z1499 u125 125),(R (R Z5319 u26 26) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2316,Z6354,Z2316,Z2316⟩,⟨Z3425,(R Z7253 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z4919 u78 78) u84 84),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u1 Z1672 1),(R (R Z5403 u26 26) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6900,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3619,(R Z7449 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z7667,(R u65 Z66 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5075 u26 26) u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1931,Z5631,Z1931,Z1931⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7062,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4256 u26 26) u90 90),Z7829,(R u7 (R u4 Z341 4) 7)⟩,⟨(R Z1364 u28 28),(R (R Z5195 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2183,(R Z5800 u107 107),Z2183,Z2183⟩,⟨(R u62 Z3182 62),Z7173,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z641,Z4486,Z641,Z641⟩,⟨Z1579,(R (R Z5339 u26 26) u90 90),Z1579,Z1579⟩,⟨(R u62 Z2358 62),Z6434,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3469,Z7283,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4944 u26 26) u78 78) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1734,Z5433,Z1734,Z1734⟩,⟨Z2613,Z6923,Z2613,Z2613⟩,⟨Z3661,(R Z7483 u111 111),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4056 u78 78),Z7712,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5101 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z5670,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),Z7084,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4280 u26 26) u90 90) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,Z5222,Z1386,Z1386⟩,⟨Z2244,Z6030,Z2244,Z2244⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7197,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z677 u30 30),Z4568,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1598,(R (R Z5358 u26 26) u90 90),Z1598,Z1598⟩,⟨Z2408,(R (R Z6559 u28 28) u111 111),Z2408,Z2408⟩,⟨Z3522,Z7337,Z3522,Z3522⟩⟩,⟨⟨(R Z913 u84 84),(R Z4979 u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1770,Z5487,Z1770,Z1770⟩,⟨(R u116 Z2649 116),(R Z6949 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3710,(R Z7524 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3764,Z7584,(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R Z5014 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),Z5550,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7022,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4114 u78 78),(R Z7749 u28 28),(R (R Z297 u78 78) u102 102)⟩,⟨Z1193,(R (R (R Z5139 u84 84) u102 102) u107 107),Z1193,Z1193⟩,⟨(R u120 Z2073 120),(R (R Z5718 u102 102) u107 107),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3022 57),Z7122,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4328 u102 102),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1472 u30 30),Z5290,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2280,(R Z6195 u28 28),Z2280,Z2280⟩,⟨Z3373,Z7232,Z3373,Z3373⟩⟩,⟨⟨Z758,Z4692,Z758,Z758⟩,⟨Z1644,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1644,Z1644⟩,⟨Z2495,Z6887,Z2495,Z2495⟩,⟨Z3596,Z7416,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,Z7618,(R u65 Z31 65)⟩,⟨Z1070,(R Z5061 u84 84),Z1070,Z1070⟩,⟨Z1871,(R (R Z5599 u102 102) u107 107),Z1871,Z1871⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7048,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4182 u84 84),Z7787,(R u71 Z329 71)⟩,⟨(R u57 Z1253 57),(R Z5165 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2159,Z5768,Z2159,Z2159⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7148,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),Z4400,(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5325 u26 26) u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2326,Z6366,Z2326,Z2326⟩,⟨Z3439,Z7259,Z3439,Z3439⟩⟩,⟨⟨(R Z809 u76 76),(R Z4925 u78 78),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1695 65),(R (R Z5411 u26 26) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6904,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3635,Z7457,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,Z7677,(R u65 Z70 65)⟩,⟨Z1105,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z1105,Z1105⟩,⟨Z1940,Z5642,Z1940,Z1940⟩,⟨(R u57 Z2938 57),Z7068,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4262 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1369,(R (R (R Z5199 u26 26) u90 90) u107 107),Z1369,Z1369⟩,⟨Z2188,(R Z5816 u107 107),Z2188,Z2188⟩,⟨(R u126 Z3206 126),Z7182,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z649 u78 78),Z4510,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1583,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1583,Z1583⟩,⟨(R u62 Z2365 62),Z6469,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3491,(R Z7297 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4950 u26 26) u78 78) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1753,Z5441,Z1753,Z1753⟩,⟨(R Z2634 u52 52),Z6927,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3670,Z7495,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4064 u78 78),Z7719,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5114 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R Z5678 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z7088,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4287 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,Z5241,Z1390,Z1390⟩,⟨Z2248,(R Z6063 u28 28),Z2248,Z2248⟩,⟨Z3321,Z7203,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),(R Z4599 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1603,(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),Z1603,Z1603⟩,⟨Z2415,Z6614,Z2415,Z2415⟩,⟨Z3531,(R Z7355 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z917,(R Z4986 u78 78),Z917,Z917⟩,⟨(R Z1787 u3 3),Z5508,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2665,Z6967,Z2665,Z2665⟩,⟨Z3718,(R (R Z7528 u28 28) u111 111),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3780,(R Z7591 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨Z1025,(R (R Z5027 u78 78) u107 107),Z1025,Z1025⟩,⟨(R u4 Z1836 4),Z5566,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u62 Z2789 62),(R Z7031 u111 111),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z7759 u28 28),(R u7 Z316 7)⟩,⟨(R Z1206 u56 56),(R (R Z5143 u84 84) u102 102),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2083,(R Z5730 u102 102),Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z7129 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z519 u3 3),Z4340,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1484,Z5302,Z1484,Z1484⟩,⟨(R (R Z2290 u76 76) u107 107),Z6218,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3380,Z7242,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z771 12),(R (R (R (R Z4905 u26 26) u78 78) u84 84) u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1655 u128 128),(R (R Z5390 u26 26) u90 90),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z6891 u28 28),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3611,Z7428,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z35,Z3858,(R Z7627 u111 111),Z35⟩,⟨Z1082,(R Z5065 u84 84),Z1082,Z1082⟩,⟨(R Z1895 u53 53),(R Z5608 u107 107),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u120 Z2859 120),Z7054,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4200,(R Z7800 u111 111),(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),(R Z5173 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2166,Z5777,Z2166,Z2166⟩,⟨(R u116 Z3106 116),Z7154,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z603,(R Z4435 u107 107),Z603,Z603⟩,⟨Z1556,(R (R (R Z5329 u26 26) u90 90) u102 102),Z1556,Z1556⟩,⟨(R (R Z2344 u111 111) u125 125),Z6383,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3446,Z7267,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z817 1),(R Z4935 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z5421,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2582 u52 52),Z6910,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3645,(R Z7465 u111 111),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,(R Z7691 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1125 u118 118),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1948,(R Z5655 u102 102),Z1948,Z1948⟩,⟨(R u57 Z2942 57),Z7074,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4268 u26 26) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1374,(R (R Z5203 u26 26) u90 90),Z1374,Z1374⟩,⟨Z2200,Z5827,Z2200,Z2200⟩,⟨Z3231,Z7189,Z3231,Z3231⟩⟩,⟨⟨Z654,(R Z4527 u102 102),Z654,Z654⟩,⟨Z1588,(R (R Z5350 u26 26) u90 90),Z1588,Z1588⟩,⟨(R u126 Z2380 126),Z6506,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3501,Z7301,Z3501,Z3501⟩⟩,⟨⟨Z871,(R (R Z4955 u78 78) u102 102),Z871,Z871⟩,⟨(R Z1761 u102 102),Z5452,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2640 116),Z6933,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3679,Z7506,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z261,(R Z4075 u78 78),(R Z7734 u28 28),Z261⟩,⟨(R u71 Z1161 71),(R Z5121 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),Z5685,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),(R Z7092 u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R (R Z4292 u26 26) u90 90),Z440,Z440⟩,⟨Z1427,(R Z5249 u107 107),Z1427,Z1427⟩,⟨(R u12 Z2252 12),Z6114,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3326,Z7208,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z719 7),(R Z4618 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,(R (R (R Z5368 u26 26) u90 90) u102 102),Z1614,Z1614⟩,⟨Z2426,Z6639,Z2426,Z2426⟩,⟨Z3547,(R (R Z7359 u28 28) u111 111),Z3547,Z3547⟩⟩,⟨⟨(R Z938 u3 3),(R Z4994 u78 78),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1797,(R Z5512 u107 107),Z1797,Z1797⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6986,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3733,Z7547,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R Z7596 u28 28),(R u65 Z22 65)⟩,⟨(R Z1047 u53 53),(R Z5037 u78 78),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1849,(R Z5587 u102 102),Z1849,Z1849⟩,⟨Z2842,Z7040,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z320 71),(R Z4142 u84 84),(R Z7765 u28 28),(R u71 Z320 71)⟩,⟨(R u120 Z1217 120),(R Z5151 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2115 121),(R Z5741 u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),(R Z7133 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4362,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1495 u125 125),(R (R Z5315 u26 26) u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2294 u76 76),(R Z6311 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3386,(R Z7249 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z4911 u78 78) u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1659,(R (R Z5397 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6895,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,(R Z7445 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3862,(R (R Z7649 u28 28) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1095,(R Z5071 u84 84),Z1095,Z1095⟩,⟨(R u117 Z1914 117),(R Z5618 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2865 117),(R Z7058 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z337 7),Z4228,Z7814,(R u7 Z337 7)⟩,⟨Z1341,(R Z5186 u84 84),Z1341,Z1341⟩,⟨Z2173,(R Z5791 u107 107),Z2173,Z2173⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7160 u111 111),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z620,(R Z4472 u102 102),Z620,Z620⟩,⟨Z1566,(R (R Z5333 u26 26) u90 90),Z1566,Z1566⟩,⟨Z2348,(R Z6410 u28 28),Z2348,Z2348⟩,⟨Z3452,(R Z7275 u111 111),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4940 u26 26) u78 78) u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1723,Z5425,Z1723,Z1723⟩,⟨(R u116 Z2589 116),Z6918,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3653,(R Z7471 u111 111),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z3885,Z7699,(R u12 (R u4 Z161 4) 12)⟩,⟨Z1129,(R Z5089 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1981 7),(R Z5662 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),Z7078,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4275 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1379,Z5209,Z1379,Z1379⟩,⟨Z2210,Z5845,Z2210,Z2210⟩,⟨Z3255,Z7193,Z3255,Z3255⟩⟩,⟨⟨Z665,(R Z4555 u107 107),Z665,Z665⟩,⟨Z1592,(R (R (R Z5354 u26 26) u90 90) u107 107),Z1592,Z1592⟩,⟨Z2403,(R Z6535 u28 28),Z2403,Z2403⟩,⟨Z3512,Z7314,Z3512,Z3512⟩⟩,⟨⟨Z897,(R Z4965 u78 78),Z897,Z897⟩,⟨Z1765,Z5472,Z1765,Z1765⟩,⟨(R u116 Z2645 116),Z6939,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3694,Z7518,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z267,(R Z4084 u78 78),(R (R Z7738 u28 28) u111 111),Z267⟩,⟨(R u71 Z1169 71),(R (R Z5127 u84 84) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,Z5700,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7100,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z465 u26 26),(R (R Z4306 u26 26) u90 90),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5261 u102 102),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2256,(R Z6130 u28 28),Z2256,Z2256⟩,⟨Z3339,(R Z7217 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z725 7),Z4647,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5374 u26 26) u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2463,Z6675,Z2463,Z2463⟩,⟨Z3574,Z7400,Z3574,Z3574⟩⟩,⟨⟨(R Z943 u3 3),(R (R Z5002 u78 78) u102 102),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z1816 u107 107),Z5522,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u116 Z2706 116),(R Z6995 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3754,(R Z7561 u111 111),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,Z7581,(R u1 Z7 1)⟩,⟨Z969,(R (R Z5010 u78 78) u102 102),Z969,Z969⟩,⟨(R u4 Z1822 4),(R Z5542 u107 107),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2761 117),Z7011,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4096 u78 78),(R Z7744 u28 28),(R Z294 u78 78)⟩,⟨Z1182,(R Z5136 u84 84),Z1182,Z1182⟩,⟨(R Z2055 u56 56),(R Z5715 u102 102),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3019 57),Z7112,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4316,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1469 u30 30),(R Z5279 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u12 Z2261 12),Z6175,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3357,Z7223,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z745 71),Z4667,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1638,(R (R Z5381 u26 26) u90 90),Z1638,Z1638⟩,⟨(R Z2480 u64 64),Z6884,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3591,(R Z7408 u111 111),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,Z7613,(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R Z5058 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u116 Z1858 116),Z5596,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2851 u53 53),Z7045,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4162 u84 84),Z7782,(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),(R (R Z5159 u84 84) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2131 u107 107),(R Z5760 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3069 u107 107),Z7145,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R Z4387 u107 107),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨(R u126 Z1530 126),(R (R Z5320 u26 26) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2318,Z6358,Z2318,Z2318⟩,⟨Z3427,(R (R Z7254 u28 28) u111 111),Z3427,Z3427⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z4920 u78 78) u84 84),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u65 Z1689 65),(R (R Z5406 u26 26) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z6901,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R (R Z7450 u28 28) u111 111),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,Z7673,(R u65 Z67 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5076 u26 26) u84 84) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1933,Z5632,Z1933,Z1933⟩,⟨(R u120 Z2914 120),Z7063,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4258 u26 26) u90 90),(R Z7843 u111 111),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),(R (R Z5196 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2185,(R Z5805 u107 107),Z2185,Z2185⟩,⟨(R u62 Z3191 62),Z7175,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z644,Z4488,Z644,Z644⟩,⟨Z1580,(R (R Z5340 u26 26) u90 90),Z1580,Z1580⟩,⟨(R u62 Z2360 62),Z6435,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3470,(R Z7287 u111 111),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4945 u26 26) u78 78) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,(R Z5434 u107 107),Z1735,Z1735⟩,⟨Z2629,Z6924,Z2629,Z2629⟩,⟨Z3663,Z7485,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4058 u26 26) u78 78) u90 90),Z7713,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5102 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z5671,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),(R Z7085 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4283 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1387,(R Z5226 u107 107),Z1387,Z1387⟩,⟨Z2245,Z6041,Z2245,Z2245⟩,⟨Z3317,Z7198,Z3317,Z3317⟩⟩,⟨⟨(R Z678 u30 30),(R Z4592 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1600,(R (R Z5361 u26 26) u90 90),Z1600,Z1600⟩,⟨Z2411,Z6578,Z2411,Z2411⟩,⟨Z3524,Z7347,Z3524,Z3524⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4980 u78 78) u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1771,Z5492,Z1771,Z1771⟩,⟨Z2651,Z6951,Z2651,Z2651⟩,⟨Z3712,(R Z7525 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,(R Z7588 u28 28),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R Z5019 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1829,(R Z5553 u107 107),Z1829,Z1829⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7023,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4120 u78 78),(R Z7750 u28 28),(R (R Z298 u78 78) u102 102)⟩,⟨Z1199,(R (R Z5140 u84 84) u102 102),Z1199,Z1199⟩,⟨(R u120 Z2075 120),(R (R Z5723 u102 102) u107 107),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3029 57),Z7124,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z499 12),Z4332,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1475,Z5292,Z1475,Z1475⟩,⟨Z2282,Z6198,Z2282,Z2282⟩,⟨Z3375,Z7234,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z759 12),Z4702,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1646,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1646,Z1646⟩,⟨Z2498,Z6888,Z2498,Z2498⟩,⟨Z3608,Z7417,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,Z7619,(R u65 Z32 65)⟩,⟨Z1076,(R (R Z5062 u84 84) u102 102),Z1076,Z1076⟩,⟨Z1873,(R Z5601 u102 102),Z1873,Z1873⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7049,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4190 u26 26) u90 90),(R Z7791 u111 111),(R u71 Z330 71)⟩,⟨(R u57 Z1254 57),(R Z5170 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2161,Z5769,Z2161,Z2161⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7149 u111 111),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),Z4404,(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨Z1553,(R (R Z5326 u26 26) u90 90),Z1553,Z1553⟩,⟨Z2330,Z6370,Z2330,Z2330⟩,⟨Z3441,Z7261,Z3441,Z3441⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4926 u78 78) u102 102),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u65 Z1698 65),(R (R Z5417 u26 26) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6905,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3641,Z7461,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R Z7688 u28 28),(R u65 Z71 65)⟩,⟨Z1107,(R (R (R Z5080 u26 26) u84 84) u90 90),Z1107,Z1107⟩,⟨Z1945,Z5652,Z1945,Z1945⟩,⟨(R u57 Z2939 57),Z7069,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4263 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1370,(R (R Z5200 u26 26) u90 90),Z1370,Z1370⟩,⟨Z2194,Z5817,Z2194,Z2194⟩,⟨(R u126 Z3209 126),Z7183,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4516 u102 102),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1584,(R (R Z5344 u26 26) u90 90),Z1584,Z1584⟩,⟨(R u62 Z2367 62),Z6470,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3495,Z7298,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4951 u26 26) u78 78) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,(R Z5443 u102 102),Z1758,Z1758⟩,⟨(R Z2635 u52 52),Z6928,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3672,Z7497,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4067 u78 78),Z7723,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5115 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R Z5679 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z7089,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4288 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,Z5246,Z1391,Z1391⟩,⟨(R u12 Z2249 12),Z6081,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3322,Z7204,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z713 7),(R Z4600 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1604,(R (R (R Z5365 u26 26) u90 90) u102 102),Z1604,Z1604⟩,⟨Z2418,Z6615,Z2418,Z2418⟩,⟨Z3534,(R Z7356 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z919,(R Z4990 u78 78),Z919,Z919⟩,⟨(R Z1788 u3 3),Z5509,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6972 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3719,(R Z7530 u28 28),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R Z7592 u28 28),(R u65 Z19 65)⟩,⟨Z1028,(R (R Z5028 u78 78) u107 107),Z1028,Z1028⟩,⟨(R Z1839 u52 52),Z5571,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u62 Z2790 62),Z7037,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4130 u84 84),(R (R Z7760 u28 28) u111 111),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1207 u56 56),(R (R Z5146 u84 84) u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2086 57),(R Z5732 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),(R Z7130 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4342,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1485,Z5312,Z1485,Z1485⟩,⟨(R (R Z2291 u76 76) u107 107),Z6219,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3382,Z7244,Z3382,Z3382⟩⟩,⟨⟨Z772,(R (R Z4908 u78 78) u84 84),Z772,Z772⟩,⟨(R Z1656 u128 128),(R (R Z5391 u26 26) u90 90),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6892,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3612,Z7438,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3859,(R Z7633 u28 28),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1086,(R Z5066 u84 84),Z1086,Z1086⟩,⟨(R Z1897 u53 53),Z5610,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 Z2860 120),Z7055,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z334,Z4216,Z7808,Z334⟩,⟨(R u121 Z1279 121),(R Z5176 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2167,Z5778,Z2167,Z2167⟩,⟨Z3107,(R Z7155 u111 111),Z3107,Z3107⟩⟩,⟨⟨Z605,Z4462,Z605,Z605⟩,⟨Z1557,(R (R Z5330 u26 26) u90 90),Z1557,Z1557⟩,⟨(R (R Z2345 u111 111) u125 125),Z6386,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3447,Z7268,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4937 u26 26) u78 78) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),(R Z5422 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2584 u52 52),Z6911,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3647,Z7468,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),Z3881,(R Z7693 u28 28),(R u12 (R u4 Z156 4) 12)⟩,⟨(R Z1126 u118 118),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1949,(R Z5656 u102 102),Z1949,Z1949⟩,⟨(R u57 Z2943 57),Z7075,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4271 u26 26) u90 90) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1375,(R (R Z5206 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2204,Z5831,Z2204,Z2204⟩,⟨(R Z3232 u64 64),Z7190,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z656,(R Z4528 u102 102),Z656,Z656⟩,⟨Z1589,(R (R Z5351 u26 26) u90 90),Z1589,Z1589⟩,⟨(R u126 Z2386 126),Z6514,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3503,Z7302,Z3503,Z3503⟩⟩,⟨⟨Z877,(R Z4956 u78 78),Z877,Z877⟩,⟨Z1762,Z5453,Z1762,Z1762⟩,⟨(R u116 Z2642 116),(R Z6936 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3689,(R Z7512 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z263,(R Z4076 u78 78),(R Z7735 u28 28),Z263⟩,⟨(R u71 Z1163 71),(R Z5122 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z5686,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7094,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 Z444 12),(R (R Z4294 u26 26) u90 90),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5250,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2253,Z6115,Z2253,Z2253⟩,⟨Z3328,Z7211,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z720 7),(R Z4619 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5371 u26 26) u90 90) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2427,(R Z6641 u111 111),Z2427,Z2427⟩,⟨Z3550,Z7364,Z3550,Z3550⟩⟩,⟨⟨(R Z940 u3 3),(R Z4995 u78 78),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z1813 u107 107),Z5514,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u116 Z2700 116),(R Z6992 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3735,Z7548,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,Z7599,(R u65 Z23 65)⟩,⟨(R Z1049 u53 53),(R Z5040 u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u116 Z1850 116),Z5588,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2843,Z7041,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z321 71),(R Z4144 u84 84),Z7769,(R u71 Z321 71)⟩,⟨Z1222,(R Z5152 u84 84),Z1222,Z1222⟩,⟨(R u121 Z2117 121),(R Z5742 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),(R (R Z7134 u28 28) u111 111),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4366,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1496 u125 125),(R (R (R Z5316 u26 26) u90 90) u102 102),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2295,Z6334,Z2295,Z2295⟩,⟨Z3388,(R Z7250 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z782,(R (R (R Z4912 u78 78) u84 84) u107 107),Z782,Z782⟩,⟨(R u1 Z1663 1),(R (R Z5398 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2521 57),Z6896,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3616,(R Z7446 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,Z7654,(R u1 Z40 1)⟩,⟨(R Z1097 u30 30),(R Z5072 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1919 u102 102),(R Z5619 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2866 117),Z7059,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z338 7),Z4231,Z7823,(R u7 Z338 7)⟩,⟨Z1358,(R Z5192 u84 84),Z1358,Z1358⟩,⟨Z2175,(R Z5794 u107 107),Z2175,Z2175⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7163,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z621,(R Z4478 u107 107),Z621,Z621⟩,⟨Z1574,(R (R Z5334 u26 26) u90 90),Z1574,Z1574⟩,⟨(R u62 Z2351 62),(R Z6411 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3454,Z7278,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4941 u26 26) u78 78) u90 90) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,Z5429,Z1724,Z1724⟩,⟨(R u116 Z2590 116),Z6919,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3654,Z7474,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3886,Z7705,(R u4 (R Z164 u3 3) 4)⟩,⟨(R u7 Z1132 7),(R (R Z5091 u84 84) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),(R Z5663 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),(R Z7079 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4276 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1381,(R Z5213 u107 107),Z1381,Z1381⟩,⟨Z2212,Z5846,Z2212,Z2212⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7194,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z674,(R Z4556 u107 107),Z674,Z674⟩,⟨Z1594,(R (R Z5355 u26 26) u90 90),Z1594,Z1594⟩,⟨Z2404,(R Z6543 u28 28),Z2404,Z2404⟩,⟨Z3515,(R Z7322 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z909,(R Z4966 u78 78),Z909,Z909⟩,⟨Z1766,(R Z5474 u107 107),Z1766,Z1766⟩,⟨(R u116 Z2646 116),Z6940,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3696,(R Z7519 u111 111),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4087 u78 78) u107 107),(R Z7740 u28 28),Z268⟩,⟨(R u71 Z1171 71),(R Z5128 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2031,Z5701,Z2031,Z2031⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7101,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z4307 u26 26) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5263 u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u12 Z2257 12),(R Z6131 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3341,Z7219,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z733 71),Z4648,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1633,(R (R Z5375 u26 26) u90 90),Z1633,Z1633⟩,⟨Z2472,(R Z6678 u111 111),Z2472,Z2472⟩,⟨Z3575,(R Z7401 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5003 u78 78) u102 102) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1817 u107 107),Z5524,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6996 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3756,(R Z7565 u111 111),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3762,Z7582,(R u1 Z12 1)⟩,⟨Z971,(R (R Z5011 u78 78) u102 102),Z971,Z971⟩,⟨Z1823,Z5544,Z1823,Z1823⟩,⟨(R u117 Z2764 117),Z7018,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4099 u78 78),(R (R Z7745 u28 28) u111 111),(R (R Z295 u78 78) u102 102)⟩,⟨Z1183,(R Z5137 u84 84),Z1183,Z1183⟩,⟨(R u120 Z2062 120),(R Z5716 u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3020 57),(R Z7118 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z4322,(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R Z1470 u30 30),(R Z5283 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u12 Z2262 12),Z6190,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3359,(R Z7224 u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z748 71),Z4672,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1640,Z1640⟩,⟨Z2491,Z6885,Z2491,Z2491⟩,⟨Z3593,Z7412,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,Z7614,(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R Z5059 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u116 Z1861 116),Z5597,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7046,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4170 u84 84),Z7783,(R u71 Z327 71)⟩,⟨Z1235,(R (R Z5160 u84 84) u107 107),Z1235,Z1235⟩,⟨Z2136,Z5766,Z2136,Z2136⟩,⟨Z3071,Z7146,Z3071,Z3071⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),Z4391,(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨(R u126 Z1535 126),(R (R Z5321 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2319,(R Z6362 u28 28),Z2319,Z2319⟩,⟨Z3428,(R Z7256 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R (R Z4921 u26 26) u78 78) u90 90),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u65 Z1692 65),(R (R Z5407 u26 26) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z6902,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,(R Z7452 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,Z7674,(R u65 Z68 65)⟩,⟨Z1103,(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),Z1103,Z1103⟩,⟨Z1936,Z5636,Z1936,Z1936⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7064,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4259 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1366 u28 28),(R (R (R Z5197 u26 26) u90 90) u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2186,(R Z5806 u107 107),Z2186,Z2186⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7178 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z646 u78 78),Z4492,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1581,(R (R (R Z5341 u26 26) u90 90) u102 102),Z1581,Z1581⟩,⟨(R u62 Z2362 62),(R Z6438 u111 111),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3471,Z7293,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4946 u26 26) u78 78) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1746,Z5435,Z1746,Z1746⟩,⟨Z2632,Z6925,Z2632,Z2632⟩,⟨Z3665,(R Z7491 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4059 u26 26) u78 78) u90 90),Z7714,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5105 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R Z5673 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),Z7086,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4284 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,Z5233,Z1388,Z1388⟩,⟨(R u12 Z2246 12),Z6043,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3318,(R Z7199 u111 111),Z3318,Z3318⟩⟩,⟨⟨Z705,(R Z4594 u107 107),Z705,Z705⟩,⟨Z1601,(R (R Z5362 u26 26) u90 90),Z1601,Z1601⟩,⟨Z2412,Z6586,Z2412,Z2412⟩,⟨Z3525,(R Z7353 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R Z915 u90 90),(R Z4981 u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1773,Z5493,Z1773,Z1773⟩,⟨Z2656,(R Z6961 u28 28),Z2656,Z2656⟩,⟨Z3713,(R Z7526 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,(R Z7589 u28 28),(R u1 Z16 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5020 u78 78),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u4 Z1831 4),(R Z5558 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7024 u111 111),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R Z7751 u28 28) u111 111),(R u7 Z306 7)⟩,⟨Z1203,(R (R Z5141 u84 84) u102 102),Z1203,Z1203⟩,⟨(R u120 Z2076 120),(R (R Z5724 u102 102) u107 107),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3030 57),(R Z7125 u111 111),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4334 u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1476,Z5296,Z1476,Z1476⟩,⟨Z2285,Z6202,Z2285,Z2285⟩,⟨Z3376,(R Z7235 u111 111),Z3376,Z3376⟩⟩,⟨⟨Z761,Z4730,Z761,Z761⟩,⟨Z1649,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1649,Z1649⟩,⟨(R (R Z2501 u111 111) u128 128),Z6889,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3609,Z7419,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R Z7620 u111 111),(R u65 Z33 65)⟩,⟨Z1077,(R Z5063 u84 84),Z1077,Z1077⟩,⟨Z1893,(R Z5606 u102 102),Z1893,Z1893⟩,⟨(R u120 Z2856 120),(R Z7050 u111 111),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4191 u26 26) u90 90),Z7798,(R u71 Z331 71)⟩,⟨(R u121 Z1274 121),(R Z5171 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2162,Z5772,Z2162,Z2162⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7152,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4419,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1554,(R (R Z5327 u26 26) u90 90),Z1554,Z1554⟩,⟨Z2339,Z6374,Z2339,Z2339⟩,⟨Z3443,Z7265,Z3443,Z3443⟩⟩,⟨⟨Z811,(R Z4931 u78 78),Z811,Z811⟩,⟨(R u65 Z1700 65),Z5419,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z6906,Z2560,Z2560⟩,⟨Z3642,Z7463,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3878,(R Z7689 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R (R (R Z5081 u26 26) u84 84) u90 90),Z1108,Z1108⟩,⟨Z1946,(R Z5653 u102 102),Z1946,Z1946⟩,⟨(R u57 Z2940 57),(R Z7072 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4266 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1372,(R (R Z5201 u26 26) u90 90),Z1372,Z1372⟩,⟨Z2196,Z5818,Z2196,Z2196⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7184,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z651,(R (R Z4520 u102 102) u107 107),Z651,Z651⟩,⟨Z1585,(R (R Z5345 u26 26) u90 90),Z1585,Z1585⟩,⟨(R u62 Z2368 62),Z6471,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3498,Z7299,Z3498,Z3498⟩⟩,⟨⟨Z859,(R Z4952 u78 78),Z859,Z859⟩,⟨(R Z1759 u102 102),Z5444,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2637 u52 52),Z6931,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3675,(R Z7498 u111 111),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4071 u78 78),(R Z7727 u111 111),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5117 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),Z5680,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),Z7090,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4290 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,(R Z5247 u102 102),Z1392,Z1392⟩,⟨Z2250,Z6102,Z2250,Z2250⟩,⟨Z3323,(R Z7205 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z714 7),(R Z4602 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1605,(R (R (R Z5366 u26 26) u90 90) u102 102),Z1605,Z1605⟩,⟨Z2423,Z6634,Z2423,Z2423⟩,⟨Z3545,(R Z7357 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z922,(R (R Z4991 u78 78) u102 102),Z922,Z922⟩,⟨(R Z1790 u3 3),(R Z5510 u102 102),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u116 Z2694 116),Z6976,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3722,Z7533,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,(R Z7593 u28 28),(R u65 Z20 65)⟩,⟨Z1044,(R Z5034 u78 78),Z1044,Z1044⟩,⟨Z1846,Z5576,Z1846,Z1846⟩,⟨(R u62 Z2792 62),Z7038,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4131 u84 84),(R Z7762 u28 28),(R u71 Z318 71)⟩,⟨(R Z1208 u56 56),(R (R Z5147 u84 84) u102 102),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u57 Z2089 57),(R Z5736 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z7131 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4347,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1487,(R (R Z5313 u26 26) u90 90),Z1487,Z1487⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6222 u111 111),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3384,(R Z7245 u111 111),Z3384,Z3384⟩⟩,⟨⟨Z773,(R (R Z4909 u78 78) u84 84),Z773,Z773⟩,⟨(R Z1657 u128 128),(R (R Z5395 u26 26) u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2506 u128 128),Z6893,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3613,Z7440,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3860,Z7637,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,(R Z5067 u84 84),Z1088,Z1088⟩,⟨(R u117 Z1909 117),Z5612,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2862 117),Z7056,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4220 u107 107),(R Z7809 u111 111),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u121 Z1280 121),(R Z5182 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2169,Z5782,Z2169,Z2169⟩,⟨(R u116 Z3117 116),Z7157,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z609,Z4466,Z609,Z609⟩,⟨Z1560,(R (R (R Z5331 u26 26) u90 90) u107 107),Z1560,Z1560⟩,⟨(R Z2346 u125 125),(R Z6390 u111 111),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3449,Z7273,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4938 u26 26) u78 78) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1706,Z5423,Z1706,Z1706⟩,⟨Z2585,Z6912,Z2585,Z2585⟩,⟨Z3649,Z7469,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z3882,(R (R Z7694 u28 28) u111 111),(R u12 (R u4 Z158 4) 12)⟩,⟨(R Z1127 u118 118),(R (R (R Z5087 u26 26) u84 84) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1950,(R Z5658 u102 102),Z1950,Z1950⟩,⟨(R u57 Z2944 57),Z7076,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z386 u68 68),(R (R (R Z4272 u26 26) u90 90) u102 102),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1376,(R (R Z5207 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2206,Z5837,Z2206,Z2206⟩,⟨(R Z3233 u64 64),Z7191,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z657,(R Z4532 u102 102),Z657,Z657⟩,⟨Z1590,(R (R (R Z5352 u26 26) u90 90) u102 102),Z1590,Z1590⟩,⟨(R (R Z2396 u78 78) u102 102),Z6518,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3505,Z7303,Z3505,Z3505⟩⟩,⟨⟨(R Z885 u26 26),(R Z4959 u78 78),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1763 u102 102),(R Z5454 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2643 116),Z6937,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3690,Z7515,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z264,(R (R Z4079 u78 78) u102 102),(R Z7736 u28 28),Z264⟩,⟨(R u71 Z1165 71),(R Z5125 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z5691,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7096,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4295 u26 26) u90 90),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5256,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2254,Z6118,Z2254,Z2254⟩,⟨Z3333,(R Z7212 u111 111),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z722 7),(R Z4620 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5372 u26 26) u90 90) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z6642 u111 111),Z2454,Z2454⟩,⟨Z3551,Z7372,Z3551,Z3551⟩⟩,⟨⟨(R Z941 u3 3),(R Z5000 u78 78),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1814,Z5515,Z1814,Z1814⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6993 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3737,(R Z7549 u111 111),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3818,Z7605,(R u65 Z25 65)⟩,⟨Z1051,(R Z5049 u78 78),Z1051,Z1051⟩,⟨(R u116 Z1852 116),(R Z5589 u107 107),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7042,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4146 u84 84) u102 102),Z7772,(R u71 Z322 71)⟩,⟨(R u120 Z1223 120),(R Z5155 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2119 121),(R Z5752 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3055 121),Z7138,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4375,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1497 u125 125),(R (R Z5317 u26 26) u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2299,Z6335,Z2299,Z2299⟩,⟨Z3390,(R Z7251 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z794,(R (R Z4914 u78 78) u84 84),Z794,Z794⟩,⟨(R u1 Z1666 1),(R (R Z5401 u26 26) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2522 57),Z6897,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3617,(R Z7447 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,Z7661,(R u1 Z41 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1925,(R Z5623 u107 107),Z1925,Z1925⟩,⟨Z2868,Z7060,Z2868,Z2868⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4254 u26 26) u90 90),(R Z7824 u111 111),(R u7 (R u4 Z339 4) 7)⟩,⟨(R Z1362 u28 28),(R (R Z5193 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2177,(R Z5796 u107 107),Z2177,Z2177⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7164 u111 111),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z623,(R Z4480 u107 107),Z623,Z623⟩,⟨Z1577,(R (R Z5335 u26 26) u90 90),Z1577,Z1577⟩,⟨(R u62 Z2354 62),Z6419,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3456,(R Z7280 u111 111),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4942 u26 26) u78 78) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1726,Z5431,Z1726,Z1726⟩,⟨(R u116 Z2602 116),Z6920,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3656,(R Z7476 u111 111),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z194,(R Z3903 u84 84),Z7707,Z194⟩,⟨(R u7 Z1135 7),(R Z5094 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),Z5665,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2948 57),Z7082,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,Z5220,Z1384,Z1384⟩,⟨Z2242,Z5852,Z2242,Z2242⟩,⟨(R (R Z3259 u125 125) u128 128),Z7195,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z675 u30 30),Z4560,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1595,(R (R Z5356 u26 26) u90 90),Z1595,Z1595⟩,⟨Z2406,(R Z6551 u28 28),Z2406,Z2406⟩,⟨Z3519,Z7326,Z3519,Z3519⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4973 u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1767,(R Z5475 u107 107),Z1767,Z1767⟩,⟨(R u116 Z2647 116),Z6941,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3707,(R Z7522 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4088 u78 78) u107 107),(R Z7741 u28 28),Z269⟩,⟨(R u71 Z1172 71),(R (R Z5129 u84 84) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2041,Z5707,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7102,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4308 u26 26) u90 90),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5266 u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2258 12),Z6154,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3351,Z7220,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z736 71),Z4651,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1634,(R (R Z5376 u26 26) u90 90),Z1634,Z1634⟩,⟨(R Z2475 u64 64),(R Z6690 u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3577,Z7402,Z3577,Z3577⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5004 u78 78) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1818,Z5531,Z1818,Z1818⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6997 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3757,(R Z7568 u28 28),Z3757,Z3757⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33565 ok33565)
