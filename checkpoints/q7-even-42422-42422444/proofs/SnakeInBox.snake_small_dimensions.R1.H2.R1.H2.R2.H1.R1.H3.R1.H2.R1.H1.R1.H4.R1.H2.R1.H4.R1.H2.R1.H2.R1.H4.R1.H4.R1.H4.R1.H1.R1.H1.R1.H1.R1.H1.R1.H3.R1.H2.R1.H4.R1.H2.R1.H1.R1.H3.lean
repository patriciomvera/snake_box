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
private def s31675 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837755296490422283) (lf 57349) (lf 57349)) (node (lf 100067236438178) (lf 8043735284817523802176) (lf 100067236438178) (lf 100067236438178)) (node (lf 7315529803) (lf 828750302298767380) (lf 7315529803) (lf 7315529803)) (lf 811091)) (node (node (lf 647179) (lf 119852807815179) (lf 647179) (lf 647179)) (node (lf 11745452199) (lf 126458467762266) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834291348) (lf 828750302701420570) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 14093884496544902529086)) (node (node (lf 100066162565266) (lf 954848888547246108) (lf 100066162565266) (lf 100066162565266)) (node (lf 1531963) (lf 134705745166440) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 7453277329477995986980) (lf 69825498701915) (lf 69825498701915)) (lf 3227943)) (node (node (lf 10805829787) (lf 14630469684) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 6493992581253686394892) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777095) (lf 7674728336952530599984) (lf 131407277777095) (lf 131407277777095)) (lf 3473749))) (node (node (node (lf 1335443) (lf 954857684640038923) (lf 1335443) (lf 1335443)) (node (lf 10994466657705893576714) (lf 14227767368) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6376005711) (lf 855785094202769428) (lf 6376005711) (lf 6376005711)) (lf 958549)) (node (node (lf 2214731789) (lf 704519) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 101164466003980) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769429) (lf 8191120065332397817882) (lf 66526963769429) (lf 66526963769429)) (lf 3227907)) (node (node (lf 50031738724379) (lf 1144000075715493916) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559227) (lf 1103509466014089296) (lf 12953559227) (lf 12953559227)) (node (lf 1144037465621479582) (lf 8560172045895129923620) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3375413)) (node (node (lf 10625756967207516225552) (lf 105565330604086) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13624729795) (lf 7305676342096147333132) (lf 13624729795) (lf 13624729795)) (node (lf 7047274569) (lf 1071964475802632260) (lf 7047274569) (lf 7047274569)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 425991) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 16643981384) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 8560226080294565445652) (lf 16040714439) (lf 16040714439)) (lf 16712130791)) (node (node (lf 1204243) (lf 16643981319) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703204) (lf 134702523662358) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610379350219) (lf 7969741125347505913888) (lf 122610379350219) (lf 122610379350219)) (lf 3162383)) (node (node (lf 1286173) (lf 102266124582956) (lf 1286173) (lf 1286173)) (node (lf 96114251522628260181950494) (lf 7674512144379207122956) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025212065) (lf 855785095410728998) (lf 123710025212065) (lf 123710025212065)) (lf 3309887)) (node (node (lf 1335331) (lf 139650191573046) (lf 1335331) (lf 1335331)) (node (lf 116561454579844) (lf 7305766414088694906892) (lf 116561454579844) (lf 116561454579844)) (node (lf 69826438291503) (lf 7305793463174249873470) (lf 69826438291503) (lf 69826438291503)) (lf 3482023))) (node (node (node (lf 1663115) (lf 954865381221548043) (lf 1663115) (lf 1663115)) (node (lf 846773498580074636) (lf 136353669906516) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916739) (lf 7969786155846221561878) (lf 14295916739) (lf 14295916739)) (lf 1121531563521802424)) (node (node (lf 10182981046450943836164) (lf 8264961085922410414108) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 1103496268921569316) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 8560181050895361425440) (lf 6510321749) (lf 6510321749)) (lf 3195163)) (node (node (lf 6936696433977169445004) (lf 136350985551916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 140200551833759) (lf 7010456379322219577356) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007363) (lf 8560172046994641551398) (lf 15504007363) (lf 15504007363)) (lf 3408201)) (node (node (lf 1351717) (lf 981886979388653626) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 8560262104693537964044) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773452463) (lf 8781541999571487998020) (lf 140203773452463) (lf 140203773452463)) (lf 3375485)))) (node (node (node (node (lf 286731) (lf 85767678558219) (lf 286731) (lf 286731)) (node (lf 1035927981531652258) (lf 981890277923536960) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7315529797) (lf 7674566191972782178324) (lf 7315529797) (lf 7315529797)) (lf 2023669)) (node (node (lf 1187979) (lf 1138760) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 136354475212896) (lf 16040452263) (lf 16040452263)) (node (lf 47834326425623) (lf 7453205266386399789082) (lf 47834326425623) (lf 47834326425623)) (lf 140204310388927)) (node (node (lf 14563942551) (lf 1035913683047874588) (lf 14563942551) (lf 14563942551)) (node (lf 11585104751532957843482) (lf 1103496271069052996) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 105784551419033653416149022) (lf 882806693040783396) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162411)) (node (node (lf 10671579287) (lf 16643981364) (lf 10671579287) (lf 10671579287)) (node (lf 869299194305118368) (lf 7969732107153134878732) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 131407143526567) (lf 7969930285327948841008) (lf 131407143526567) (lf 131407143526567)) (lf 3424599))) (node (node (node (lf 1089541) (lf 11543085063) (lf 1089541) (lf 1089541)) (node (lf 12550791339) (lf 704584) (lf 12550791339) (lf 12550791339)) (node (lf 7449731147) (lf 1044936278552674324) (lf 7449731147) (lf 7449731147)) (lf 2023543)) (node (node (lf 5436088337) (lf 139646433148939) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 999876090942701580) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930389) (lf 7453340374375221149722) (lf 136904298930389) (lf 136904298930389)) (lf 3293443)) (node (node (lf 102815008792731) (lf 9371927859933582409756) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953559197) (lf 5534689831825006821388) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 8560181053094384680996) (lf 1843297) (lf 1843297)) (lf 3506485)) (node (node (lf 15100813471) (lf 954863182332723254) (lf 15100813471) (lf 15100813471)) (node (lf 15235375299) (lf 8781415867995595816972) (lf 15235375299) (lf 15235375299)) (node (lf 16040878283) (lf 1044943977549987910) (lf 16040878283) (lf 16040878283)) (lf 3440993))) (node (node (node (lf 319495) (lf 139646432870411) (lf 319495) (lf 319495)) (node (lf 11068532857727317475340) (lf 1008922871206690900) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6510223433) (lf 7010456384819777716246) (lf 6510223433) (lf 6510223433)) (lf 16577781943)) (node (node (lf 5570224147) (lf 17046683659) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 1103503964563554326) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 882806692772347936) (lf 122610245066907) (lf 122610245066907)) (lf 3293455)) (node (node (lf 18143888187405) (lf 8265006130714777223212) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117051) (lf 8781316788803793485836) (lf 140200686117051) (lf 140200686117051)) (node (lf 123709890961617) (lf 936849888703545382) (lf 123709890961617) (lf 123709890961617)) (lf 3440961)) (node (node (lf 2886000675) (lf 105565599039546) (lf 2886000675) (lf 2886000675)) (node (lf 47834058006599) (lf 8191237151226128269324) (lf 47834058006599) (lf 47834058006599)) (node (lf 2089199) (lf 7674737351848366751806) (lf 2089199) (lf 2089199)) (lf 3506547))) (node (node (node (lf 95118293082253) (lf 12482723851) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 14630469718) (lf 4228259887) (lf 4228259887)) (node (lf 981901281160872082) (lf 999900282413105174) (lf 981901281160872082) (lf 981901281160872082)) (lf 1007675)) (node (node (lf 10537312389) (lf 837755297430192156) (lf 10537312389) (lf 10537312389)) (node (lf 135801968320663) (lf 134702523793446) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820701) (lf 828753601907441700) (lf 6241820701) (lf 6241820701)) (lf 3326235)) (node (node (lf 8117414155484147122316) (lf 12482723892) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9371810785588751483038) (lf 7674539165976971395084) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 57731273482279) (lf 8560262118987189125158) (lf 57731273482279) (lf 57731273482279)) (lf 3342667)) (node (node (lf 29140078338053) (lf 119859250413626) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933703852101) (lf 5903633724897170210836) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638077617) (lf 8191327254005001420868) (lf 15638077617) (lf 15638077617)) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469212171) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832165) (lf 119859653066816) (lf 7046832165) (lf 7046832165)) (node (lf 12249124504285802479684) (lf 7305649324896429572116) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 2023651)) (node (node (lf 1302667) (lf 981901276328181844) (lf 1302667) (lf 1302667)) (node (lf 4362477613) (lf 139653412798566) (lf 4362477613) (lf 4362477613)) (node (lf 1777753) (lf 6272640667264605274138) (lf 1777753) (lf 1777753)) (lf 140204243271870)) (node (node (lf 1777813) (lf 8265096193911231774748) (lf 1777813) (lf 1777813)) (node (lf 105015911276715) (lf 1103496271203270726) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202833862875) (lf 999900283352629284) (lf 140202833862875) (lf 140202833862875)) (lf 3309867)) (node (node (lf 14966579351) (lf 837769592020877366) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 7010510422517748121612) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 999903583229689918) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277145))) (node (node (node (lf 4630683653) (lf 1144008871808172043) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 1008926169741606984) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 7453367392674450538516) (lf 14027448523) (lf 14027448523)) (lf 8121147447)) (node (node (lf 11879456909) (lf 1117012562409111563) (lf 11879456909) (lf 11879456909)) (node (lf 3959840803) (lf 134702523645972) (lf 3959840803) (lf 3959840803)) (node (lf 136354476007636) (lf 7010501426313609642016) (lf 136354476007636) (lf 136354476007636)) (lf 3514795)) (node (node (lf 120409073885339) (lf 9371954881531346681884) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244535) (lf 6124985642184786214924) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287299617) (lf 8191327236412815376420) (lf 53332287299617) (lf 53332287299617)) (lf 3424567)) (node (node (lf 106113677893777) (lf 12214517814) (lf 106113677893777) (lf 106113677893777)) (node (lf 5704818755) (lf 7969786150348663422988) (lf 5704818755) (lf 5704818755)) (node (lf 15973761226) (lf 972891881070067792) (lf 15973761226) (lf 15973761226)) (lf 3309923))) (node (node (node (lf 1138699) (lf 100061329932299) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 1144030862041071700) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206673) (lf 8560009908611962896406) (lf 15101206673) (lf 15101206673)) (lf 1693419988264583256)) (node (node (lf 12013756563) (lf 85766739230748) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 1103490771094913056) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253867162) (lf 7674701306558673305632) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227925)) (node (node (lf 10478164980977407000588) (lf 11543314476) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200686117039) (lf 7674521151578461880332) (lf 140200686117039) (lf 140200686117039)) (node (lf 1013431976714698912) (lf 1071957877524906022) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3547567)) (node (node (lf 12013838499) (lf 1008908577555415098) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 8191246158425383026700) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911055) (lf 8781541996272953114686) (lf 16040911055) (lf 16040911055)) (lf 3408249))) (node (node (node (lf 774698310208405636) (lf 954868679756480523) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468971) (lf 1035951066443415638) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632852) (lf 8191210135125922136086) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1711434936395595868)) (node (node (lf 954848892909928580) (lf 102265050841116) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 1103509463195516966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853149) (lf 7969741127546529169444) (lf 14832853149) (lf 14832853149)) (lf 3490077)) (node (node (lf 2214846487) (lf 589876) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 6051252709085342334988) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808365639) (lf 999900283755282474) (lf 61029808365639) (lf 61029808365639)) (lf 3178833)) (node (node (lf 94569074278532) (lf 139650460008506) (lf 94569074278532) (lf 94569074278532)) (node (lf 99135754527527676485877828) (lf 828747003763834900) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 130857454665904) (lf 8191327255104513048646) (lf 130857454665904) (lf 130857454665904)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 94561490010123) (lf 1597573) (lf 1597573)) (node (lf 162734700625956) (lf 139650862661696) (lf 162734700625956) (lf 162734700625956)) (node (lf 12249124504285802430476) (lf 7305658332095684329492) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 1859763)) (node (node (lf 1695903) (lf 1144030862041055243) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 1103464381473275916) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348809) (lf 7010528444612839030810) (lf 53332287348809) (lf 53332287348809)) (lf 3162371)) (node (node (lf 14564139169) (lf 981870486714236956) (lf 14564139169) (lf 14564139169)) (node (lf 855787295844221082) (lf 1103509465343000646) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202699612367) (lf 7969849213937586257956) (lf 140202699612367) (lf 140202699612367)) (lf 3440941)) (node (node (lf 53328528777233) (lf 864791188845625398) (lf 53328528777233) (lf 53328528777233)) (node (lf 13356277955) (lf 8191102043237306908684) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 936856486981271620) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490139))) (node (node (node (lf 1613957) (lf 4832264203) (lf 1613957) (lf 1613957)) (node (lf 59926403964965) (lf 1035951066443415624) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893198023) (lf 7969885233938512265236) (lf 13893198023) (lf 13893198023)) (lf 7986798679)) (node (node (lf 1712273) (lf 1117015860944044043) (lf 1712273) (lf 1712273)) (node (lf 12282388627) (lf 972858891627593748) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961242) (lf 7969732118148251156512) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195149)) (node (node (lf 8043492070650799079562) (lf 9371981903129110954012) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823350956063) (lf 7010429357724455305228) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738332016672) (lf 828759099599880230) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3440955)) (node (node (lf 15100813457) (lf 9150566945342316298294) (lf 15100813457) (lf 15100813457)) (node (lf 14228693186) (lf 909828289194442764) (lf 14228693186) (lf 14228693186)) (node (lf 130857051963562) (lf 999917876880851032) (lf 130857051963562) (lf 130857051963562)) (lf 3457383))) (node (node (node (lf 614411) (lf 1116992771199516683) (lf 614411) (lf 614411)) (node (lf 846773498580123812) (lf 9371927890719907987540) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6107603027) (lf 7969732112650693017622) (lf 6107603027) (lf 6107603027)) (lf 136905775325369)) (node (node (lf 29139004465171) (lf 6863008536317934354460) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957927) (lf 747687706351681572) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321755) (lf 8560172043696106668064) (lf 6510321755) (lf 6510321755)) (lf 3277079)) (node (node (lf 103914386186381) (lf 11543429164) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200551866551) (lf 5903651734897633214476) (lf 140200551866551) (lf 140200551866551)) (node (lf 6913024067) (lf 8781505954281794551846) (lf 6913024067) (lf 6913024067)) (lf 3227975)) (node (node (lf 15235080355) (lf 8265096210403906191418) (lf 15235080355) (lf 15235080355)) (node (lf 15436726471) (lf 8191264172823892541452) (lf 15436726471) (lf 15436726471)) (node (lf 16040911055) (lf 8781695118660283990078) (lf 16040911055) (lf 16040911055)) (lf 3506553))) (node (node (node (lf 385041) (lf 12885426183) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 16643981398) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406084) (lf 7969885235038023893014) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16376365244)) (node (node (lf 10256777044239291965446) (lf 864776896133988380) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136902151184567) (lf 134703463465030) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008927827197329564) (lf 828755800930730020) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3244321)) (node (node (lf 4228112411) (lf 1144030862041055284) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 7305631306099873546252) (lf 175926222913568) (lf 175926222913568)) (node (lf 108203214755541699262988326) (lf 891813893100847152) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342673)) (node (node (lf 3691372583) (lf 1008911876090298432) (lf 3691372583) (lf 3691372583)) (node (lf 14698537163) (lf 7674539170375017906196) (lf 14698537163) (lf 14698537163)) (node (lf 974931) (lf 8560289168072744091736) (lf 974931) (lf 974931)) (lf 3539327))))) (node (node (node (node (node (lf 155653) (lf 864776894657298443) (lf 155653) (lf 155653)) (node (lf 126455515504802) (lf 116561118134336) (lf 126455515504802) (lf 126455515504802)) (node (lf 5436432397) (lf 7010483405318030360596) (lf 5436432397) (lf 5436432397)) (lf 811059)) (node (node (lf 647199) (lf 123151745351691) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 136354072559706) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 7010483408616565243930) (lf 52232775721031) (lf 52232775721031)) (lf 14093884496544902398014)) (node (node (lf 1237141) (lf 981870486714122268) (lf 1237141) (lf 1237141)) (node (lf 34638576050203) (lf 1103500668712976446) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701911) (lf 7674638258362913259556) (lf 69825498701911) (lf 69825498701911)) (lf 3260711)) (node (node (lf 10805829783) (lf 1117012562409111604) (lf 10805829783) (lf 10805829783)) (node (lf 106115557171377) (lf 828752500785184780) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777063) (lf 7969876242132420296752) (lf 131407277777063) (lf 131407277777063)) (lf 3490133))) (node (node (node (lf 1597587) (lf 94563771711499) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 1117009263874179144) (lf 11745468587) (lf 11745468587)) (node (lf 7449747535) (lf 882806691967041556) (lf 7449747535) (lf 7449747535)) (lf 958517)) (node (node (lf 3288473613) (lf 704523) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 1103490769752735756) (lf 12953460881) (lf 12953460881)) (node (lf 66526426865737) (lf 8781415875692177211418) (lf 66526426865737) (lf 66526426865737)) (lf 3252619)) (node (node (lf 85231410240267290920763402) (lf 8265123215508996046876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107373) (lf 999917872787210328) (lf 12685107373) (lf 12685107373)) (node (lf 9371954918371161129118) (lf 7674737337554715590692) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391797)) (node (node (lf 106113677910173) (lf 8486367065097252634678) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161600707) (lf 7453250294686092181516) (lf 14161600707) (lf 14161600707)) (node (lf 8121032777) (lf 936857586492899398) (lf 8121032777) (lf 8121032777)) (lf 3342687))) (node (node (node (lf 13221666949) (lf 425995) (lf 13221666949) (lf 13221666949)) (node (lf 11068262641749675245580) (lf 17046683720) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040845519) (lf 8560262109091584475156) (lf 16040845519) (lf 16040845519)) (lf 16712130743)) (node (node (lf 1543675923) (lf 16643981323) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461703188) (lf 1103490770423824406) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610379350171) (lf 828755800662294560) (lf 122610379350171) (lf 122610379350171)) (lf 3211535)) (node (node (lf 18143888236565) (lf 864785691287486508) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405495) (lf 7969660049559096819724) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025179345) (lf 882806693175001126) (lf 123710025179345) (lf 123710025179345)) (lf 3350935)) (node (node (lf 2617548835) (lf 9371981917422762115126) (lf 2617548835) (lf 2617548835)) (node (lf 14228693124) (lf 7453340366678639755276) (lf 14228693124) (lf 14228693124)) (node (lf 1648378493358686254) (lf 7674728344649111994430) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3359091))) (node (node (node (lf 1155085) (lf 102260353220619) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 139652204838996) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 855785094336987158) (lf 14295916691) (lf 14295916691)) (lf 1121530463204868280)) (node (node (lf 10537312403) (lf 100066027552796) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841255) (lf 1103500666968145956) (lf 105015642841255) (lf 105015642841255)) (node (lf 794717) (lf 7969930276531855818784) (lf 794717) (lf 794717)) (lf 3244315)) (node (node (lf 8117288054694580748428) (lf 139649520484396) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7084410014100092207262) (lf 7231817308207136849932) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1859779) (lf 7969885243834116915238) (lf 1859779) (lf 1859779)) (lf 3424585)) (node (node (lf 3557072931) (lf 12482953274) (lf 3557072931) (lf 3557072931)) (node (lf 48933703852103) (lf 8781650055176219508748) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040927441) (lf 7969930296323065118788) (lf 16040927441) (lf 16040927441)) (lf 3391869)))) (node (node (node (node (lf 548875) (lf 981870486713761803) (lf 548875) (lf 548875)) (node (lf 3288653861) (lf 1008911876090413120) (lf 3288653861) (lf 3288653861)) (node (lf 5436383245) (lf 7969714097152671875092) (lf 5436383245) (lf 5436383245)) (lf 2007267)) (node (node (lf 1302673) (lf 139646433034251) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 139653010145376) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 7969714100451206758426) (lf 52232641372183) (lf 52232641372183)) (lf 140204310257855)) (node (node (lf 1515671) (lf 1144000075715379228) (lf 1515671) (lf 1515671)) (node (lf 11585104749883086422042) (lf 1103500669115629636) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105785658228184424395685918) (lf 891813892295540772) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195179)) (node (node (lf 12819095707) (lf 17046683700) (lf 12819095707) (lf 12819095707)) (node (lf 869299194305052832) (lf 8560027917512914272268) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 135805726941351) (lf 882809992917844030) (lf 135805726941351) (lf 135805726941351)) (lf 3490135))) (node (node (node (lf 1409392645) (lf 11543085067) (lf 1409392645) (lf 1409392645)) (node (lf 12550758563) (lf 126450683002952) (lf 12550758563) (lf 12550758563)) (node (lf 6375989319) (lf 1071957876316946452) (lf 6375989319) (lf 6375989319)) (lf 8523817079)) (node (node (lf 5436219409) (lf 1008926169741606923) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 1103509461450686476) (lf 3959857203) (lf 3959857203)) (node (lf 15101272277) (lf 8560145018799807512602) (lf 15101272277) (lf 15101272277)) (lf 3318163)) (node (node (lf 120407194837147) (lf 123155772080156) (lf 120407194837147) (lf 120407194837147)) (node (lf 12684992669) (lf 5682263784414951669772) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018385) (lf 8560199067492894195748) (lf 53332690018385) (lf 53332690018385)) (lf 3522869)) (node (node (lf 123708011454623) (lf 116560447045686) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 828759097855049740) (lf 1613893) (lf 1613893)) (node (lf 16040878251) (lf 1071965575314260038) (lf 16040878251) (lf 16040878251)) (lf 3490145))) (node (node (node (lf 581639) (lf 837769590141796363) (lf 581639) (lf 581639)) (node (lf 11068532859376786243596) (lf 14227783764) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6510223377) (lf 7010483406417541988374) (lf 6510223377) (lf 6510223377)) (lf 2039929)) (node (node (lf 10403094675) (lf 1144050653250650123) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 972862190162477082) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 891813892027105312) (lf 122610245001371) (lf 122610245001371)) (lf 3326223)) (node (node (lf 51129505521685) (lf 105564659515436) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691372719) (lf 6272568601973985820684) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709622460577) (lf 972878685722574886) (lf 123709622460577) (lf 123709622460577)) (lf 3473729)) (node (node (lf 3422871587) (lf 8486367067296275890234) (lf 3422871587) (lf 3422871587)) (node (lf 56630687899719) (lf 8560172032700990390284) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958095) (lf 7969885257028256448574) (lf 1958095) (lf 1958095)) (lf 3539315))) (node (node (node (lf 95118293049477) (lf 12483387450) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 1035947767908483158) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 1044936278686892054) (lf 1744981) (lf 1744981)) (lf 1007725)) (node (node (lf 14295474325) (lf 7822257242551085383708) (lf 14295474325) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 101166210834470) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761885) (lf 7231871364596804927524) (lf 761885) (lf 761885)) (lf 3375389)) (node (node (lf 8117414157133615890572) (lf 12885426228) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9371810785588483047582) (lf 7969687071156861091852) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 61029942616135) (lf 828759099868315690) (lf 61029942616135) (lf 61029942616135)) (lf 3391821)) (node (node (lf 94569074278532) (lf 123157785346106) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874309) (lf 7674521155976508391444) (lf 57729796874309) (lf 57729796874309)) (node (lf 15973810384) (lf 8560262135479863541828) (lf 15973810384) (lf 15973810384)) (lf 3506557)))) (node (node (node (node (lf 1138821) (lf 10470121500) (lf 1138821) (lf 1138821)) (node (lf 1333122667527847972) (lf 123158187999296) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 12249052440094292082700) (lf 8560027921910960783380) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 2023635)) (node (node (lf 1433739) (lf 14227767307) (lf 1433739) (lf 1433739)) (node (lf 4362477585) (lf 139654620758136) (lf 4362477585) (lf 4362477585)) (node (lf 53332287348821) (lf 828753601236353050) (lf 53332287348821) (lf 53332287348821)) (lf 140204243140798)) (node (node (lf 14564139157) (lf 116558702215196) (lf 14564139157) (lf 14564139157)) (node (lf 105015911276699) (lf 1103500669249847366) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195679) (lf 1044936279626416164) (lf 123710025195679) (lf 123710025195679)) (lf 3326251)) (node (node (lf 14966841503) (lf 102266795671606) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 7453232280287582666764) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 1044939579503476798) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359067))) (node (node (node (lf 1155205) (lf 100059182432267) (lf 1155205) (lf 1155205)) (node (lf 26941055131661) (lf 14630469704) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 7674728321559367811092) (lf 14027448519) (lf 14027448519)) (lf 8523800679)) (node (node (lf 14026940557) (lf 1144034160575987723) (lf 14026940557) (lf 14026940557)) (node (lf 3959840787) (lf 1103490770289606676) (lf 3959840787) (lf 3959840787)) (node (lf 1794139) (lf 7231862355198526914592) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 120409073901723) (lf 126454307012636) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956091) (lf 6272559594774731063308) (lf 69823350956091) (lf 69823350956091)) (node (lf 12986944728738600517712) (lf 8560262117887677497380) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522871)) (node (node (lf 123705863938193) (lf 1144014369366655030) (lf 123705863938193) (lf 123705863938193)) (node (lf 5704851525) (lf 855785093665898508) (lf 5704851525) (lf 5704851525)) (node (lf 15973761194) (lf 999913478834339920) (lf 15973761194) (lf 15973761194)) (lf 3342691))) (node (node (node (lf 106507) (lf 981884780365135883) (lf 106507) (lf 106507)) (node (lf 103915460059301) (lf 8265123246295321624660) (lf 103915460059301) (lf 103915460059301)) (node (lf 123159329751184) (lf 828752501456273430) (lf 123159329751184) (lf 123159329751184)) (lf 1693419988130267224)) (node (node (lf 14161240211) (lf 85767678754844) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 1103500666699710496) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253801626) (lf 7305793446681575456800) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162391)) (node (node (lf 10478164982626875768844) (lf 954857684774584364) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 140200686117023) (lf 7969669056758351577100) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976446263456) (lf 7305766428382346068006) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195205)) (node (node (lf 15235063971) (lf 12482838586) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 8560181039900245147660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114718415) (lf 7969930293024530235454) (lf 17114718415) (lf 17114718415)) (lf 3424633))) (node (node (node (lf 774704907278172292) (lf 105558888153099) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228243495) (lf 1117015860944044118) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726246480931749908) (lf 7305793441184017317910) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2007261)) (node (node (lf 47832446984211) (lf 9371783744745506291740) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651826838) (lf 1103512761730449446) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 8191102056431446442020) (lf 15101305045) (lf 15101305045)) (lf 3522845)) (node (node (lf 4228128799) (lf 116554004594740) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 828750301761896460) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808365607) (lf 1044936280029069354) (lf 61029808365607) (lf 61029808365607)) (lf 3211601)) (node (node (lf 11544076420) (lf 9371981919621785370682) (lf 11544076420) (lf 11544076420)) (node (lf 12101532535098593321030) (lf 7010456383720266088468) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 15570960560) (lf 8560262136579375169606) (lf 15570960560) (lf 15570960560)) (lf 3408255)))) (node (node (node (node (lf 1204363) (lf 819749693805658123) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 9371981922920320254016) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 7969741118750436147220) (lf 1695823) (lf 1695823)) (lf 1728691)) (node (node (lf 1695919) (lf 119852807929867) (lf 1695919) (lf 1695919)) (node (lf 12953460911) (lf 720652914447876108) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769431) (lf 7305676349792728727578) (lf 66526963769431) (lf 66526963769431)) (lf 3187075)) (node (node (lf 1777849) (lf 1008892084881113116) (lf 1777849) (lf 1777849)) (node (lf 855787295844155546) (lf 1103512763877933126) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 140202699612319) (lf 7305793448880598712356) (lf 140202699612319) (lf 140202699612319)) (lf 3457325)) (node (node (lf 53330676293661) (lf 7822284278442500816950) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624713411) (lf 8560036924712169029644) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 972885284000301124) (lf 1908841) (lf 1908841)) (lf 3539291))) (node (node (node (lf 10000375941) (lf 116553870114827) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 1117015860944044104) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 7674755343157132083220) (lf 14966972619) (lf 14966972619)) (lf 7986798647)) (node (node (lf 11879587985) (lf 1144037459110920203) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 1103509461987557396) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357895706) (lf 828753601639006240) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244301)) (node (node (lf 8043618172539944263818) (lf 11543150636) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 69823216705591) (lf 7231790286609372577804) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944727638820388896) (lf 7231916401692590342182) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3473723)) (node (node (lf 15101075617) (lf 123157516910646) (lf 15101075617) (lf 15101075617)) (node (lf 116561454579844) (lf 936849886958714892) (lf 116561454579844) (lf 116561454579844)) (node (lf 892973) (lf 1044953873154637912) (lf 892973) (lf 892973)) (lf 3285391))) (node (node (node (lf 1155211) (lf 1144014369366392843) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 123159530176596) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 828753600967917590) (lf 6107619411) (lf 6107619411)) (lf 136904835801273)) (node (node (lf 46732801122323) (lf 7084369465202851627036) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091751) (lf 1103478676735262756) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241869909) (lf 7674737335355692335136) (lf 6241869909) (lf 6241869909)) (lf 3293463)) (node (node (lf 121506572230797) (lf 119858310889516) (lf 121506572230797) (lf 121506572230797)) (node (lf 140200551866543) (lf 6125012663782550487052) (lf 140200551866543) (lf 140200551866543)) (node (lf 6913024035) (lf 7305793449980110340134) (lf 6913024035) (lf 6913024035)) (lf 3260743)) (node (node (lf 12013887651) (lf 116560715481146) (lf 12013887651) (lf 12013887651)) (node (lf 126457663250626) (lf 8560199054298754662412) (lf 126457663250626) (lf 126457663250626)) (node (lf 17114718415) (lf 7674737355146901635140) (lf 17114718415) (lf 17114718415)) (lf 3539321))) (node (node (node (lf 647185) (lf 12885426187) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 17046683734) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406036) (lf 7969930271034297679894) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2089087)) (node (node (lf 84023517546408279781031942) (lf 105563585773596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622839) (lf 134704134553680) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 828759099465662500) (lf 1826911) (lf 1826911)) (lf 3277089)) (node (node (lf 6375596059) (lf 119852807929908) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421881) (lf 7674566187574735667212) (lf 106115691421881) (lf 106115691421881)) (node (lf 108203214782563847118569510) (lf 936849889374634032) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3375445)) (node (node (lf 6912663591) (lf 12885491776) (lf 6912663591) (lf 6912663591)) (node (lf 14698504387) (lf 7969687075554907602964) (lf 14698504387) (lf 14698504387)) (lf 974899) (lf 774704900767711243))))) (node (node (node (node (node (lf 548869) (lf 85766739034123) (lf 548869) (lf 548869)) (node (lf 126456052375714) (lf 9150539929242110165056) (lf 126456052375714) (lf 126456052375714)) (node (lf 7315480645) (lf 7231844334202947633172) (lf 7315480645) (lf 7315480645)) (lf 679987)) (node (node (lf 647215) (lf 589831) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 139652607492186) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 7231844337501482516506) (lf 52232775720983) (lf 52232775720983)) (lf 14093884496544365527102)) (node (node (lf 1319063) (lf 1008892084880998428) (lf 1319063) (lf 1319063)) (node (lf 11585104751532957909034) (lf 1103490773510832196) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909938767) (lf 7969786163542802956324) (lf 52232909938767) (lf 52232909938767)) (lf 3309863)) (node (node (lf 12819112095) (lf 15033172020) (lf 12819112095) (lf 12819112095)) (node (lf 106115557105825) (lf 7010501415318493364236) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805324288199) (lf 7969885249331675054128) (lf 135805324288199) (lf 135805324288199)) (lf 3539285))) (node (node (node (lf 1597603) (lf 981879282806915083) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 1144030862041055304) (lf 11611234467) (lf 11611234467)) (node (lf 5302214727) (lf 936849887495585812) (lf 5302214727) (lf 5302214727)) (lf 2040053)) (node (node (lf 5435957261) (lf 1138774) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 1103496267310956556) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769417) (lf 909828290133966874) (lf 66526963769417) (lf 66526963769417)) (lf 3260675)) (node (node (lf 85232590831888008332066826) (lf 119857237147676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685107357) (lf 1103509466550960216) (lf 12685107357) (lf 12685107357)) (node (lf 1144037465621381278) (lf 7969885242734605287460) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3424565)) (node (node (lf 123705863954589) (lf 12214403126) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235342531) (lf 8191120057635816423436) (lf 15235342531) (lf 15235342531)) (node (lf 16712016103) (lf 972886383511928902) (lf 16712016103) (lf 16712016103)) (lf 3375457))) (node (node (node (lf 13221798021) (lf 1138740) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786292772) (lf 1144040757645852744) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1712209) (lf 5903651740395191353366) (lf 1712209) (lf 1712209)) (lf 17114783975)) (node (node (lf 1812111379) (lf 16644137080) (lf 1812111379) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 1103496267982045206) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 121510733373595) (lf 7969786161343779700768) (lf 121510733373595) (lf 121510733373595)) (lf 3244303)) (node (node (lf 18143888236557) (lf 7822284272944942678060) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405487) (lf 8191020978444014092300) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025179297) (lf 891813892429758502) (lf 123710025179297) (lf 123710025179297)) (lf 3375425)) (node (node (lf 2885984291) (lf 864793387868880954) (lf 2885984291) (lf 2885984291)) (node (lf 43435608825923) (lf 8191210129628363997196) (lf 43435608825923) (lf 43435608825923)) (node (lf 13503584176538181550126) (lf 7969876249829001691198) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3391859))) (node (node (node (lf 3020136461) (lf 981886979388424203) (lf 3020136461) (lf 3020136461)) (node (lf 3288719403) (lf 9371981933915436531796) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 891813891356016662) (lf 14698569923) (lf 14698569923)) (lf 1040507)) (node (node (lf 14295408787) (lf 9371765730346996776988) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322663) (lf 1103509463061299236) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321693) (lf 8191291205416773091360) (lf 6510321693) (lf 6510321693)) (lf 3277083)) (node (node (lf 8117414157133615939732) (lf 100061329932340) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9371810785588751548590) (lf 7305604284502109274124) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1859747) (lf 8560181054193896308774) (lf 1859747) (lf 1859747)) (lf 3457353)) (node (node (lf 3557138469) (lf 1144016568389910586) (lf 3557138469) (lf 3557138469)) (node (lf 57729796874311) (lf 8781695091172493295628) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927409) (lf 8191291225207982391364) (lf 16040927409) (lf 16040927409)) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 1008892084880637963) (lf 286739) (lf 286739)) (node (lf 7046750245) (lf 12885606464) (lf 7046750245) (lf 7046750245)) (node (lf 7315529741) (lf 828752501322055700) (lf 7315529741) (lf 7315529741)) (lf 2007251)) (node (node (lf 1433745) (lf 116554004594699) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 9371981940512506298464) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 7010501423015074758682) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140203773386943)) (node (node (lf 1777815) (lf 954848888681562140) (lf 1777815) (lf 1777815)) (node (lf 105016045559979) (lf 972885279906660420) (lf 105016045559979) (lf 105016045559979)) (node (lf 105785658223678075989245982) (lf 936849888569327652) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244331)) (node (node (lf 14966579355) (lf 837769591081353270) (lf 14966579355) (lf 14966579355)) (node (lf 869299194036617376) (lf 6272640659568023879692) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407143297191) (lf 891817192172601406) (lf 131407143297191) (lf 131407143297191)) (lf 3178841))) (node (node (node (lf 2483134469) (lf 11543863340) (lf 2483134469) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 136347495612488) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 8560145015501272629268) (lf 7449731143) (lf 7449731143)) (lf 8121147495)) (node (node (lf 1187981) (lf 14630469643) (lf 1187981) (lf 1187981)) (node (lf 3557187603) (lf 1103464382010146836) (lf 3557187603) (lf 3557187603)) (node (lf 16711885013) (lf 7969885237237047148570) (lf 16711885013) (lf 16711885013)) (lf 3326211)) (node (node (lf 102814874558611) (lf 8486511165991677591580) (lf 102814874558611) (lf 102814874558611)) (node (lf 864795044787617948) (lf 5903624713299868942348) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690018337) (lf 7969930278730879074340) (lf 53332690018337) (lf 53332690018337)) (lf 3359031)) (node (node (lf 12953329821) (lf 9371900852629469298742) (lf 12953329821) (lf 12953329821)) (node (lf 4899512387) (lf 7305703363693911605260) (lf 4899512387) (lf 4899512387)) (node (lf 16040681643) (lf 936859785516154954) (lf 16040681643) (lf 16040681643)) (lf 3514795))) (node (node (node (lf 1187973) (lf 864791188308672523) (lf 1187973) (lf 1187973)) (node (lf 97318390292645) (lf 1035944469373567060) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502259728) (lf 7674566193072293806102) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 13872496543863466164312)) (node (node (lf 10403111059) (lf 774704903586414620) (lf 10403111059) (lf 10403111059)) (node (lf 11437260579116744491030) (lf 1103472079396962336) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 120410684874907) (lf 936849888300892192) (lf 120410684874907) (lf 120410684874907)) (lf 3178773)) (node (node (lf 10478164982626875818004) (lf 954857684640268332) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691372703) (lf 7010438364923710062604) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013431976714764496) (lf 999900283486847014) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3506497)) (node (node (lf 11208532131) (lf 954865381221662778) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 7453376395475658784780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958063) (lf 8191246185913173721150) (lf 1958063) (lf 1958063)) (lf 3252619))) (node (node (node (lf 6346382602072256233604) (lf 1116994970222805003) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1144034160575987798) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 7305766419586253045782) (lf 48933972254741) (lf 48933972254741)) (lf 1007709)) (node (node (lf 14295408773) (lf 8043618171436002656284) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 1103490771497566246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 7305658340891777351716) (lf 15101305051) (lf 15101305051)) (lf 3391773)) (node (node (lf 1302559) (lf 116553870278708) (lf 1302559) (lf 1302559)) (node (lf 9371806279240076607646) (lf 8191048000041778364428) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 61029942616103) (lf 909828291207708714) (lf 61029942616103) (lf 61029942616103)) (lf 3457357)) (node (node (lf 11544076450) (lf 126456320278586) (lf 11544076450) (lf 11544076450)) (node (lf 57730333745221) (lf 7969669061156398088212) (lf 57730333745221) (lf 57730333745221)) (node (lf 15973810352) (lf 7969930297422576746566) (lf 15973810352) (lf 15973810352)) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 1116978477548142603) (lf 1204357) (lf 1204357)) (node (lf 162734700544036) (lf 126456722931776) (lf 162734700544036) (lf 162734700544036)) (node (lf 12249124504285802479628) (lf 828753600833699860) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 2023603)) (node (node (lf 1695883) (lf 14228217940) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 134704670924888) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106603593) (lf 7010510430214329516058) (lf 48934106603593) (lf 48934106603593)) (lf 140203706269886)) (node (node (lf 1515681) (lf 8486457122796149047324) (lf 1515681) (lf 1515681)) (node (lf 105015911211163) (lf 972886379418288198) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862863) (lf 1071957877390688292) (lf 140202833862863) (lf 140202833862863)) (lf 3375405)) (node (node (lf 1318945) (lf 8486340043499488362550) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 7674593209172499939340) (lf 5033730115) (lf 5033730115)) (node (lf 9076843046387410583718) (lf 891820490707484740) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391835))) (node (node (node (lf 1220741) (lf 102258474123275) (lf 1220741) (lf 1220741)) (node (lf 59926672416811) (lf 1144034160575987784) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966989007) (lf 7969876226739257507860) (lf 14966989007) (lf 14966989007)) (lf 8523800663)) (node (node (lf 1319057) (lf 15033171975) (lf 1319057) (lf 1319057)) (node (lf 12550856883) (lf 1103496267847827476) (lf 12550856883) (lf 12550856883)) (node (lf 52232909840411) (lf 7305649331493499338784) (lf 52232909840411) (lf 52232909840411)) (lf 3383707)) (node (node (lf 120409073868947) (lf 136349911810076) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956087) (lf 6493920523659648335884) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738600517664) (lf 8560289139485441769508) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3359035)) (node (node (lf 123708011454621) (lf 8265123229802647207990) (lf 123708011454621) (lf 123708011454621)) (node (lf 5704818693) (lf 882806691430170636) (lf 5704818693) (lf 5704818693)) (node (lf 15973564586) (lf 1044949475108126800) (lf 15973564586) (lf 15973564586)) (lf 3359079))) (node (node (node (lf 221195) (lf 1008906378532012043) (lf 221195) (lf 221195)) (node (lf 103915728511141) (lf 119860995244116) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 7305649325995941199894) (lf 1728595) (lf 1728595)) (lf 136905775456473)) (node (node (lf 7748434236364146507923) (lf 981870486713958428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503480342) (lf 1103503965234642976) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 990912328639266970) (lf 7969876233336327274528) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211543)) (node (node (lf 88521223397517) (lf 116559775957036) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911309487) (lf 8191029985643268849676) (lf 105015911309487) (lf 105015911309487)) (node (lf 1013430876934635680) (lf 7969849215037097885734) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3162439)) (node (node (lf 11476983971) (lf 1144016568389795898) (lf 11476983971) (lf 11476983971)) (node (lf 13826056386) (lf 8781541968785162420236) (lf 13826056386) (lf 13826056386)) (node (lf 17114718383) (lf 8191327250706466537534) (lf 17114718383) (lf 17114718383)) (lf 3449251))) (node (node (node (lf 139275) (lf 981890277923356683) (lf 139275) (lf 139275)) (node (lf 7449468967) (lf 1144037459110920278) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400518164) (lf 7674728322658879438870) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2007229)) (node (node (lf 10256632915856606773254) (lf 864776895194464284) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 1103500667370799146) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 8560036937906308562980) (lf 15101304989) (lf 15101304989)) (lf 3178785)) (node (node (lf 6375612447) (lf 14227767348) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 7010483400919983849484) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808136231) (lf 855785096081817648) (lf 61029808136231) (lf 61029808136231)) (lf 3244369)) (node (node (lf 1368103) (lf 105558888218688) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 7231817312605183361044) (lf 1663051) (lf 1663051)) (node (lf 1007735) (lf 8191327260602071187536) (lf 1007735) (lf 1007735)) (lf 3441023)))) (node (node (node (node (lf 1335435) (lf 837764092583575563) (lf 1335435) (lf 1335435)) (node (lf 32438747504683) (lf 116554004594760) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465227) (lf 7305703368091958116372) (lf 5436465227) (lf 5436465227)) (lf 1108019663920054450)) (node (node (lf 927837191354318986) (lf 119856096297046) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 106114751766673) (lf 1103472078054785036) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882121) (lf 7453250302382673575962) (lf 66526426882121) (lf 66526426882121)) (lf 3195139)) (node (node (lf 972878685320429716) (lf 10469687324) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 846779546229620890) (lf 972888578441543754) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1144037465621479630) (lf 7674728330355460833316) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3506477)) (node (node (lf 10625612834976808796176) (lf 864791189785149494) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161584323) (lf 828755799320117260) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755017) (lf 999906881764573252) (lf 66527500755017) (lf 66527500755017)) (lf 3211615))) (node (node (node (lf 11074117765) (lf 5771788299) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416805) (lf 1144037459110920264) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714443) (lf 7969930269934786052116) (lf 16040714443) (lf 16040714443)) (lf 7986667575)) (node (node (lf 14027071633) (lf 15435874315) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 1103469879702585366) (lf 12550824083) (lf 12550824083)) (node (lf 104576584816600607743361050) (lf 7010510433512864399392) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260685)) (node (node (lf 8043618171440365453450) (lf 7822239236948668891180) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823216672799) (lf 7305577262904345001996) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025212121) (lf 7305703377987562766374) (lf 123710025212121) (lf 123710025212121)) (lf 3506491)) (node (node (lf 123708011454609) (lf 126456051843126) (lf 123708011454609) (lf 123708011454609)) (node (lf 13222035588) (lf 972878683977744396) (lf 13222035588) (lf 13222035588)) (node (lf 1957999) (lf 1044957171689521246) (lf 1957999) (lf 1957999)) (lf 3309935))) (node (node (node (lf 1269899) (lf 864793387331960843) (lf 1269899) (lf 1269899)) (node (lf 846773498580123788) (lf 9150593983432754987092) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5839151171) (lf 7010510428015306260502) (lf 5839151171) (lf 5839151171)) (lf 1121531563521933528)) (node (node (lf 46732801187861) (lf 7822239228152575868956) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 134702523777060) (lf 105015777091735) (lf 105015777091735)) (node (lf 761947) (lf 7969885240535582031904) (lf 761947) (lf 761947)) (lf 3326231)) (node (node (lf 103914654638221) (lf 123156845821996) (lf 103914654638221) (lf 103914654638221)) (node (lf 140200551866527) (lf 6272586616372495335436) (lf 140200551866527) (lf 140200551866527)) (node (lf 1594330349826490402) (lf 7674728331454972461094) (lf 1594330349826490402) (lf 1594330349826490402)) (lf 3293511)) (node (node (lf 15235113123) (lf 9150539925943575281722) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 8781559983183671934988) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718383) (lf 7969885260326791331908) (lf 17114718383) (lf 17114718383)) (lf 3187075))) (node (node (node (lf 253963) (lf 12886040640) (lf 253963) (lf 253963)) (node (lf 12819243183) (lf 1144040757645852758) (lf 12819243183) (lf 12819243183)) (node (lf 9002984002601856041108) (lf 6051252716781923729434) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 69826438225983)) (node (node (lf 12282159251) (lf 8486367050803601473564) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 134704671424600) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034775) (lf 7231916400593078714404) (lf 53332690034775) (lf 53332690034775)) (lf 3326241)) (node (node (lf 4228112407) (lf 704564) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421873) (lf 7969714092754625363980) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608643271) (lf 972878686393663536) (lf 128108608643271) (lf 128108608643271)) (lf 3391829)) (node (node (lf 88859811120685952352403462) (lf 1144019866924679232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982089117834) (lf 6051252713483388846100) (lf 981897982089117834) (lf 981897982089117834)) (lf 1007699) (lf 85765396856843))))) (node (node (node (node (node (lf 155659) (lf 954848888546885643) (lf 155659) (lf 155659)) (node (lf 126456052433063) (lf 9371900858127027437632) (lf 126456052433063) (lf 126456052433063)) (node (lf 5033730061) (lf 7305631310497920057364) (lf 5033730061) (lf 5033730061)) (lf 111830139851395718072385586)) (node (node (lf 81605370723245044590002182) (lf 589835) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 126458870415456) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 7305631313796454940698) (lf 48934106488855) (lf 48934106488855)) (lf 140204310388959)) (node (node (lf 12416458903) (lf 10469572636) (lf 12416458903) (lf 12416458903)) (node (lf 11585104751532957909018) (lf 891820486613844036) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364451415) (lf 855785095276511268) (lf 69825364451415) (lf 69825364451415)) (lf 3457321)) (node (node (lf 14966595743) (lf 15435874356) (lf 14966595743) (lf 14966595743)) (node (lf 869299194305118384) (lf 7305649320498383061004) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108608413863) (lf 8560181059691454447664) (lf 128108608413863) (lf 128108608413863)) (lf 3359063))) (node (node (node (lf 873787397950750852) (lf 1008900880973791243) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12550774955) (lf 123151745466440) (lf 12550774955) (lf 12550774955)) (node (lf 6375989323) (lf 999900282278887444) (lf 6375989323) (lf 6375989323)) (lf 2007253)) (node (node (lf 3288604689) (lf 136347495612427) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 1103500665357533196) (lf 1466419) (lf 1466419)) (node (lf 12691792317210438565960) (lf 7305766421785276301338) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3285391)) (node (node (lf 85232590957989897410068490) (lf 9150566931048665137180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559213) (lf 1071975466825269336) (lf 12953559213) (lf 12953559213)) (node (lf 1144036915530023070) (lf 8191246171619522560036) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3473717)) (node (node (lf 12953329823) (lf 1144014369366540342) (lf 12953329823) (lf 12953329823)) (node (lf 14161633475) (lf 8560054939110678544396) (lf 14161633475) (lf 14161633475)) (node (lf 16644907238) (lf 999907981276201030) (lf 16644907238) (lf 16644907238)) (lf 3408225))) (node (node (node (lf 188423) (lf 136347495333899) (lf 188423) (lf 188423)) (node (lf 11068532859376786292748) (lf 981901273039814740) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436465225) (lf 6272586621870053474326) (lf 5436465225) (lf 5436465225)) (lf 17114783927)) (node (node (lf 1812127763) (lf 17046683655) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461588500) (lf 1103500666028621846) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245066955) (lf 855785095008075808) (lf 122610245066955) (lf 122610245066955)) (lf 3260687)) (node (node (lf 15944730714125) (lf 864785692227010604) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405471) (lf 8559955859918876213260) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025113761) (lf 909828290939273254) (lf 123710025113761) (lf 123710025113761)) (lf 3408193)) (node (node (lf 6644080675) (lf 7822284280641524072506) (lf 6644080675) (lf 6644080675)) (node (lf 47833655337027) (lf 7969876222341210996748) (lf 47833655337027) (lf 47833655337027)) (node (lf 1958119) (lf 8560172060188781084734) (lf 1958119) (lf 1958119)) (lf 3424627))) (node (node (node (lf 80999653353768227677749252) (lf 981886982677020730) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 1008926169741606998) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 936849887629803542) (lf 14698569875) (lf 14698569875)) (lf 1007707)) (node (node (lf 117108525670547) (lf 7084387479601361141788) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322647) (lf 101166210785318) (lf 135802505322647) (lf 135802505322647)) (node (lf 761941) (lf 8560262115688654241824) (lf 761941) (lf 761941)) (lf 3293467)) (node (node (lf 8117414157133615939724) (lf 12214255668) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9371810785588751548574) (lf 7453178237092054122508) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1892455) (lf 8191327237512327004198) (lf 1892455) (lf 1892455)) (lf 3195211)) (node (node (lf 3557072901) (lf 8265123232001670463546) (lf 3557072901) (lf 3557072901)) (node (lf 57730333745223) (lf 5682272796012252938260) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040730801) (lf 8560226106682844512324) (lf 16040730801) (lf 16040730801)) (lf 3441021)))) (node (node (node (node (lf 548883) (lf 10469212167) (lf 548883) (lf 548883)) (node (lf 7046832167) (lf 1144019866924793920) (lf 7046832167) (lf 7046832167)) (node (lf 7315431437) (lf 7010501419716539875348) (lf 7315431437) (lf 7315431437)) (lf 2007219)) (node (node (lf 1695889) (lf 981901273039798283) (lf 1695889) (lf 1695889)) (node (lf 4362477615) (lf 136354877866086) (lf 4362477615) (lf 4362477615)) (node (lf 103367511432038939215151126) (lf 7969732114849716273178) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204243271902)) (node (node (lf 1515669) (lf 8043735265026314502172) (lf 1515669) (lf 1515669)) (node (lf 103916399583387) (lf 1103509465208782916) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025195727) (lf 972878685588357156) (lf 123710025195727) (lf 123710025195727)) (lf 3260715)) (node (node (lf 12819095703) (lf 7822257256844736544822) (lf 12819095703) (lf 12819095703)) (node (lf 869298094524989600) (lf 828753600296828940) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 9076870068535266394310) (lf 936853188446388286) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227993))) (node (node (node (lf 2483200005) (lf 1116987273641295883) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 139646433149000) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 7305793440084505690132) (lf 7449862223) (lf 7449862223)) (lf 8121147479)) (node (node (lf 10805715085) (lf 14630871130) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 1103472078591655956) (lf 3959873587) (lf 3959873587)) (node (lf 16711950553) (lf 828752502127362080) (lf 16711950553) (lf 16711950553)) (lf 3449251)) (node (node (lf 120407060603027) (lf 9150593952646429409308) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 6051198665889813790732) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 8191291207615796346916) (lf 53332689952801) (lf 53332689952801)) (lf 3408183)) (node (node (lf 15100813469) (lf 981884780365398070) (lf 15100813469) (lf 15100813469)) (node (lf 46734143692867) (lf 7674638245168773726220) (lf 46734143692867) (lf 46734143692867)) (node (lf 15235375275) (lf 1044946176573243466) (lf 15235375275) (lf 15235375275)) (lf 3539297))) (node (node (node (lf 1179780) (lf 954863182198259723) (lf 1179780) (lf 1179780)) (node (lf 103915728511147) (lf 1117009263874195540) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101206735) (lf 7969714098252183502870) (lf 15101206735) (lf 15101206735)) (lf 1693419988264583272)) (node (node (lf 14161207443) (lf 94568469331996) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 134702523744288) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253867210) (lf 1044936279357980704) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195157)) (node (node (lf 10478164982626875817996) (lf 94563771940908) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 140200686117047) (lf 7453160222693544607756) (lf 140200686117047) (lf 140200686117047)) (node (lf 1013431976714764448) (lf 1044936279760633894) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522881)) (node (node (lf 11476967587) (lf 102260353335354) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 7969885229540465754124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114718439) (lf 8560181067388035842110) (lf 17114718439) (lf 17114718439)) (lf 3375481))) (node (node (node (lf 702640716170477700) (lf 1144016568389681163) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4228243499) (lf 15033172054) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632900) (lf 7969849206241004863510) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 893021)) (node (node (lf 117108525670533) (lf 8264979100320919928860) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 972868787232243750) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853205) (lf 7674593222366639472676) (lf 14832853205) (lf 14832853205)) (lf 3440925)) (node (node (lf 2214846491) (lf 5771952180) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 8781343810401557757964) (lf 1581121) (lf 1581121)) (node (lf 57731273252903) (lf 936849888971980842) (lf 57731273252903) (lf 57731273252903)) (lf 3490125)) (node (node (lf 11074289796) (lf 136351925076026) (lf 11074289796) (lf 11074289796)) (node (lf 57730333810761) (lf 6125012668180596998164) (lf 57730333810761) (lf 57730333810761)) (node (lf 15973613744) (lf 8560226107782356140102) (lf 15973613744) (lf 15973613744)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 1144000075715018763) (lf 1335429) (lf 1335429)) (node (lf 162734700625958) (lf 136352327729216) (lf 162734700625958) (lf 162734700625958)) (node (lf 12249124504285399777292) (lf 7010510426915794632724) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 1859795)) (node (node (lf 1433759) (lf 1117009263874179083) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 1103463281961631756) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882133) (lf 828755800259641370) (lf 66526426882133) (lf 66526426882133)) (lf 1148553160883421374)) (node (node (lf 1777825) (lf 9150539909450900865052) (lf 1777825) (lf 1777825)) (node (lf 855787295844221098) (lf 1103503967784779846) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 140202833862815) (lf 7231979450987862016036) (lf 140202833862815) (lf 140202833862815)) (lf 3391789)) (node (node (lf 35736342732817) (lf 9150422830154240180278) (lf 35736342732817) (lf 35736342732817)) (node (lf 5033746499) (lf 7969741114352389636108) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266164902) (lf 909834889216999492) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440987))) (node (node (node (lf 1351813) (lf 105557411659787) (lf 1351813) (lf 1351813)) (node (lf 24741897609229) (lf 15033172040) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 7674737328758622568468) (lf 16040730831) (lf 16040730831)) (lf 8523800631)) (node (node (lf 1450129) (lf 15033171979) (lf 1450129) (lf 1450129)) (node (lf 12282388643) (lf 1103500665894404116) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357961290) (lf 7674584212968361459744) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3178765)) (node (node (lf 6862900449933387776138) (lf 139648446742556) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823350956079) (lf 828743704692031500) (lf 69823350956079) (lf 69823350956079)) (node (lf 12986944728738600452128) (lf 828755801064947750) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3391803)) (node (node (lf 12953329809) (lf 119858981978166) (lf 12953329809) (lf 12953329809)) (node (lf 11953868501719538221060) (lf 891813890684928012) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15168258218) (lf 1071971072872398928) (lf 15168258218) (lf 15168258218)) (lf 3424615))) (node (node (node (lf 352267) (lf 12214255627) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 9150566961834990714964) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 7674584207470803320854) (lf 5839167571) (lf 5839167571)) (lf 136905775456441)) (node (node (lf 1220629) (lf 10469408796) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 1103509462792863776) (lf 105015777091763) (lf 105015777091763)) (node (lf 1810525) (lf 8191237162221244547104) (lf 1810525) (lf 1810525)) (lf 3227927)) (node (node (lf 103914386186389) (lf 981879282807259180) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015911309471) (lf 8781325796003048243212) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 8560145025396877279270) (lf 1859683) (lf 1859683)) (lf 3211591)) (node (node (lf 12013854883) (lf 8043735281518988918842) (lf 12013854883) (lf 12013854883)) (node (lf 15436669122) (lf 7674755338759085572108) (lf 15436669122) (lf 15436669122)) (node (lf 17114718439) (lf 8560262132181328658494) (lf 17114718439) (lf 17114718439)) (lf 3473785))) (node (node (node (lf 253969) (lf 1008911876090232843) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 15435874390) (lf 7449600047) (lf 7449600047)) (node (lf 121510330785989) (lf 7674737329858134196246) (lf 121510330785989) (lf 121510330785989)) (lf 1810621)) (node (node (lf 10256777031044682629126) (lf 7822284264148849655836) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953526455) (lf 134703329247300) (lf 12953526455) (lf 12953526455)) (node (lf 14832803997) (lf 8781397866791225835556) (lf 14832803997) (lf 14832803997)) (lf 3211553)) (node (node (lf 2080595991) (lf 1117009263874179124) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 7231844329804901122060) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 108203214782563847118798886) (lf 882806693846089776) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293521)) (node (node (lf 3691307043) (lf 981890277923422272) (lf 3691307043) (lf 3691307043)) (node (lf 12175256455500754599946) (lf 7305604288900155785236) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974947) (lf 8560262142076933308496) (lf 974947) (lf 974947)) (lf 3506559)))) (node (node (node (node (lf 1597579) (lf 864785690750451723) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 1008922871206674504) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 7674638249566820237332) (lf 5436465223) (lf 5436465223)) (lf 991349)) (node (node (lf 1187857) (lf 123151745466379) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 134702523580428) (lf 12953460909) (lf 12953460909)) (node (lf 53332287332425) (lf 7674611231267590848538) (lf 53332287332425) (lf 53332287332425)) (lf 3219847)) (node (node (lf 1269787) (lf 1035913683047989276) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 1103500669920936016) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1008928926708908190) (lf 7969876235535350530084) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309873)) (node (node (lf 10625756950164884652048) (lf 8265006136212335362102) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235326147) (lf 7010528436916257636364) (lf 15235326147) (lf 15235326147)) (node (lf 8121032807) (lf 1044942878038360132) (lf 8121032807) (lf 8121032807)) (lf 3277151))) (node (node (node (lf 13221601413) (lf 119852807651339) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416781) (lf 15435874376) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972615) (lf 8191291198819703324692) (lf 14966972615) (lf 14966972615)) (lf 17114800375)) (node (node (lf 14027202705) (lf 15436177510) (lf 14027202705) (lf 14027202705)) (node (lf 837769598262853778) (lf 1103472078725873686) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825607806998102042) (lf 7674593220167616217120) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326221)) (node (node (lf 8043618172539877081226) (lf 100067101294636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96111964126363120197550110) (lf 7453151215494289850380) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025212113) (lf 7969786164642314584102) (lf 123710025212113) (lf 123710025212113)) (lf 3522875)) (node (node (lf 8265006124671624773776) (lf 136351656640566) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 116561454579844) (lf 1044936278015803404) (lf 116561454579844) (lf 116561454579844)) (node (lf 69826438291535) (lf 1071984267011932264) (lf 69826438291535) (lf 69826438291535)) (lf 3342703))) (node (node (node (lf 1400971) (lf 102259413696523) (lf 1400971) (lf 1400971)) (node (lf 846771849111306380) (lf 126458065109076) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698586323) (lf 7305703369191469744150) (lf 14698586323) (lf 14698586323)) (lf 1121531563521933496)) (node (node (lf 46732801122309) (lf 819740899860201500) (lf 46732801122309) (lf 46732801122309)) (node (lf 101717107859607) (lf 1103489671851704356) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869853) (lf 8191246169420499304480) (lf 6241869853) (lf 6241869853)) (lf 3162395)) (node (node (lf 121506840682637) (lf 126455380754476) (lf 121506840682637) (lf 121506840682637)) (node (lf 140200551833775) (lf 828747003226963980) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892579) (lf 7969876236634862157862) (lf 1892579) (lf 1892579)) (lf 3342663)) (node (node (lf 8338730055520019054755) (lf 9371900854828492554298) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 7969930265536739541004) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203773452495) (lf 8560181070686570725444) (lf 140203773452495) (lf 140203773452495)) (lf 3219847))) (node (node (node (lf 385035) (lf 1144019866924613643) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 123159932829786) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 6272613645666841002010) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884496544902529118)) (node (node (lf 12282224791) (lf 9371810766343270563868) (lf 12282224791) (lf 12282224791)) (node (lf 136352328261814) (lf 134705074077790) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034767) (lf 7305703376888051138596) (lf 53332690034767) (lf 53332690034767)) (lf 3211559)) (node (node (lf 6375596055) (lf 126450683002932) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 6125057699778824273932) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608643239) (lf 1044936280431722544) (lf 128108608643239) (lf 128108608643239)) (lf 3424597)) (node (node (lf 127005875298467) (lf 954868679890862144) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436432453) (lf 6125039689778361270292) (lf 5436432453) (lf 5436432453)) (lf 1007667) (lf 819740897712504843))))))
set_option maxRecDepth 524288 in
private def p31675 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d7601b8e2a9e3f02e47684f0d80aa03140a181228e37158c013470b8e4e1b5e3e0871a82c70c9c12c416182c619dc0b046c3806602b4027450582f21414787819c8a0b05e402482cb1e3d021e386870b0f9a1f7c36b86c301ee14140434edf8b921a52372cf0d0dc91d063d087408ed319dc1c346df8e861da2360c7dd0dbd1a6e05380591dbe14c434d86c09eb7030c07a4f5980ba06347a44f578196009a7aac02507813d4e0e681ee9ea303f406a4f4f8116023c2934f4d886a17ba363c6c7010d3b7e20e8ede9e9702fc219809c9e9302fc473c4350139236646c833511cd3d1e0d6838e9e8b0dc40ce4f4380ae3b827a0c6e10ead3cfe78781a09e7b0e5c1fb4f3b817e3ce23b3c7570fbe1d9a79cc05f04f2027279bc2a101391aae04386ab01ed3cd613d809c9e67110c2934f3181660982365c6cb010d3cbe198819c9c5314bc7144f2d8d82021a3e2c7e50f8a181a795c29f07153ca6297844c9d77021c75d81a09d871c7c371469d8022021c761869c8e231e84388475f8e861d7a793c1cf03d53c9636180869d8b0c0c0438ec5024538a6043844d1c521b02791c27f0bd53c8605882a49d9307347644f1f818e03d210fc303043d3c7626c845b09fa12e278dc4fd15153c660c58f1784fa0da277ec61f1df93c5614883789e270ccc1b94f118fe61cde3f287369e1f1c7c37c4f0d8f761c3a785c18b050e0da2784c7d30e913c1e13d82009e0b193c781c6710fa21f943f14f018e4e1c1e3e087068d631ac43c14eff8f5214d277ec62b0c9d3bee3f987958fca1e5277cc6310c9e0b3c10783729d1716f42f647359d161cd23e9c7d50fa51b2636480868efb1f943be4ef78c460aac1614ef586e63a3e74787348d0718d428186829de70aac1604ef183160db2777c2af06760c1a3f7c7f10fde3a82776c61f05560c1c39a87f10f9e193a775c43701393ba622185229dcf02b476a470380921b1c38180870b7e07f2772c221010e3b0c38547098fba1c22771c1c90aea07f2380c7cd0e013b8602380870d5603ea76fc0ab010d3b763f887349db7188c1608e9f0c9d01c602d80708d731f7c35c4e198c0e19c470c87c28d6b1ad43414ed98fbe1c2a76bc1b5071d3b5602d803300d91b1636280868eb31f343ac4ed3872e122c1e94ed1806e013a767c0611d9b10c404e4ecb8d56021a353c6a7010d1c7e3e686d68d571b5c3e686c48d4f1a9c3634295810e1b2414a86ab0e3d1b4e3ee86d28d3f011c34f4ec9850e0b6c10046d98f761b92353c6a70db203d2037c05b00dd3b1e0bb80f48dc31f7c37047558fba1d52762c6e11d871f7c3614ec187020da234dc69b1d7f1bd40cf4ebb9d761bd209dc05d02751a8e04582a48d3f031c04386c10d861b1434d869f0d461bd437086d7033e049427e80f69d7b1b643dd87028e0b1bdc367c7df0d9d07ce355870483db07b400b81f2827f0174066813e9d771f743604eb9811602341b64eb787320f5a75ac019004a07aa759c0391c4d3ac634086b58fde1ad43f0c7e10ce13abe02e813e9c1b18ac7064367887e15321b2c367012e0d92756c09906d11cce2e786908d671acc3994e779cee1cd20ebc1d703b21872755c63f1d5312b4753c62505fa1982358c6b10fb139ce2718e729d4b189c33c4ea382420532750c62b1cf5398e73187349d3f1f44391c7e50e451abe3e986af0e920dca74ec28d06e53a6e05e81be9d3318e41e5848c9d2f11142f74e9583260da404d85249d0319c429b8e810fc53a4e321862505f21982730c6251cc13a4671b80269d1f1ad43a24e8d8c6e1a0a745c6b50e8a0dd2744c37505a23a1e3a2872d8fe21cb2742c5331d071df4740c7e50f4d39fe0cd83749cfb03ac0b24e7b8cca1a0a392c72506ea1abc3a44e798fde39de3f887209ceb0b0c71cc6711c721c92328c61f0ca139ce22485329ce30aa40fd82ce8f8f1f1c3034e6f8dde1dfe3ea877e8f271e4c3f886ea9cdb18fc3484e6b8f321eb439e4e698ef6399e3f887929ccb1e4c731c7f10f9d39862d2865c9cbf02ec1524e5d836a155272dc6af0e620b4272cc4b90c0e1e5c3ea87c69caf12343bd87878fe21e1a72ac6ef1ca71f543924e518716393e151829b0139393619486789c970a0c1164e498c9a391e29987a98fa61f543d44e458c6e0cd41674e438c42125422b846e9c83005401183ba83a307440e7831c9c7f0d2418c4e258742389271ec32306390016045808f0a3d000e1938678800300140018001083e0f8c24383cd01ee38ee3ad85858f761b622bec57d0b0a187271cc7d50fcd38de0e881d30c3938d621c83d49c6718fc28e4e318bd617cc13f8443013938be0c3851e8cc718943314e2d8c4a18fc3304e2b816e013a714c7dd0ee13896030843907f914fe29f86788a4301841cd8e248a3b148404c851c9c4f02e40274e2588620ff2711c43307a9388633883730fc61f943a34e1f865619e270ec4b71c3719c43c98e198fe21f8270bc1d50459385633384dd0b76384e1228e118ce21c6c3e087e89c1f136425c4e0d8c9e1a04705c7cf1c131fc43f74e0781a604e2702c61f0b4612943294e038c3e18c43284e0188c2118c0134dff8cd20abc19883049bfb075414082089bf7136433384fd08b612da505c499089237ea4fcca0b093612744fc4a0b93ea1294505464d8c3e19326fdc3cb07e1) (ReplayFast.packedGroup 6 0x13a826c43920993b2e0b88ecb01f141d60c5831505060d8a839c32f04360c5a838ce530e9141be1a182b5062d41b619d8e0320d7382c73d506984fa0db2832d065071d419e1ff85329fa70cbc7e9504b837613cc82550659f061552831c457092611c282ec45720b9418628186830a6a417e3d587f6a0bb124c34184710efe1fd282dc4af09ea153a82cc4f30cf1415e2798478a0ab032c09b505385060daa828c45f08f1413e254903ea09b0e841ed504b8aaa153c1c78f8307110f0e3128e1e87730ee400c83c2a09301141e150478f061f8a822c1950a9d410e280904189b214d281fc4ef08be11ea81ec507097d40ee22f847ea0730ccc18450378a06126c29a503585520cd416850338e72394c77b5031844e38f2817c497203611c2816c3250cf140ae3078678a05306d41c45027865e0c6280fc4f1203d409637887e2a0471df428190218f4e14ca80fc13109a1407628084baa0371e0c80cc7d90ca1405e3bf8470a02b181418550138c561942808c28306d1403e3e886509faf13947eb500d88be133a79bc2991e6d402e7e785eea0130c8c33c4fcd89b63f32803c5d50ba602740d284510aa140162ea809ca007172434750019e120dd20d2c1b3034a02727ffc4ab0a993ff6075847a9ff703740a84ff9892e3f6a7fbc32f06e93fd676e86ea9fe7089c2d94ff1822605927f7c6ef0de61f4c7f6c6710bea19427f5c7e105563b741854fe99e0619327f3c227062d3f961a48fde9fc70a7c2f74fe1865e3f7e2e486909fbb0aac1854fdb9e0619427ecc68b06313f5e02a80531fab066c0a74fd3832a0e227e8c7d30ca13f3e21a845101393f3622c84bc9de30a0c18a8ef09f97016c057809c9f9300540f54f7b833a3dec0334fc7807e01ba1a0c30306813f160c380bd11cd3f0e023848b084e38ec07d4fc18056011c0508fbf0f8e1b4c35b4fbf8292019a7dec55f0b613eee27a816a9f732f742ba8bcc9f6f00540374fb58992381a7d9c56b0b853ec60338f7b033d3ebe05b8fad8072013a7d5c1370276034c2674fa9807e01c238dc5650e353e9e259851e9f4b10d42924fa389ee19e27d0c6470d1d0e961d283a30c393b1602b826f1d893e7e75e80f49f3b1ee43cb84b69f37116425b4f99870619e27cbce8706e53e5601d80709f27176c3474ebf8da63afa7c8c5c90b693e261b4836b064a3e227c7c09b08a53e360c983629f170dac7c4c2b506393e1e195825e9f0b0d1c04e4f8384fa064c7a44f818abe16da7bfc39307993df62e5809c9ef71ae437b4f7989ce19c27bbc43f07b13dd621f83d49ee70aac1824bdb979a15bc5ed4f7185821c8c3a383729edf14c40cf4f6d81ee1a962c286a49ed710cc2294f69804a0ef27b3c6250cf13d9624580fa9ec71d4475f4f6188da03827afc0f71d860492794cf2906c53d6e18083629e7b00f403741f19c6e07c2796c7b10e413ca6145868e82bb00cc037406d82ba01b2777c68d05160daa776c0af00e13b8e21a84529da702cc2294e8d8f161eca707c0b300e10efe1cc83be9c1b00ec03947f18ce21d3c1ba439d873e0e7430e47ed82ba057c33c47eb859e1fa639687208fcf1f8c3f2c7ab0a6514161b885048edf02f422942f38ede1f8a175c2eb0c2a0bca043c17f010d1a7e0bd869e8d6b199435a47df8c623bb2381c2750e05087e02b821e8fbb108479447d580b23cf23e6c04b1dc5109e2138ed28f97199470647c782e23d6a3e0c6691ddd1efe3328e8c897f199c25f44bb8cce12ea25bc667096d048e02a81228443015c110412580aa0492093c055024d0f3e02583ce80cf014c03343cd80960f321e9c04b07a50f4602583d083fb01240fe40fb808e03ea07bc04701ed03e602380f881eb011c07a42c58c460b12161c62305850b1e31182c688eb188423a44738c4211ca238c62108e10b0631182c087ef01641fb464f8c3e193a33fc6650cfd0c163348304897b199c25e44b98cce12e23dec6671c1d0c2e334830a861319a418443078cd20c1a329c61f0ca511be310846e8d03199434046858cca1a123dcc7d50f8d1ede3ea87b68f131f543c447638faa1d8a398c7d50e611eb63f287ca8ed71f943b547178fca1c5a376c7e50dd91a863e686a08f1f1f343c746d18f9a1b423a8c7dd1e591a663ee86988e9f1d443a7473f8ea21cfa395c7510e551bce3a886f28f571eb43d547998f5a1e623c5c7ad0f151e0e3d687828edf1eb43b746f18f5a1bc23dac7c10f711db63e0876c8ecb1f043b247b18fe21ec23a1c7f10f6915763a1855c8f471d0c3df47a18e861e8a3bcc7430ef11ab63d086ac8f771e843de479f8f761e7a3c8c7bb0f211bee3dd86fa8ea71f7c3a946718fda19c23f1c7eb0ce11f2e3f186708f931fa433847c38fce19c2303c7cb0c0d1ece3e486068f631f0c303455d8f661572356c7b10ab9004635680108d531aa400846a58d4a0042350c6a100211a6634c8010867f0c0c0bc826f067d3b1e06380471d8d3c360b78f0c9de7188c7794f1d8cce3c72341c6650d05392e02f8e4a87fb01841fe407380b601ca116c05f0459385e02f8e168cbb189432e447b8c4e11ea036c05b00d91206313848088fb189c23e44798c4e11e223fc62708fd197e312865e8cc318943304e0780ba381a09cc05d027104de02e8136827b017409e4e618c82398271ac3a11c69)) (q (ReplayFast.packedGroup 6 0x5e476247df8cd21f7a033c0a700cd44362cf910c9f8705fc7e1434184de0d027d9c42d1f6544fe0bd913ea0b706bc82d50a5885a42920dfc187037d427e13e909e9d87031c7614fbf80563efa81ec45b2079407626c901c843f09bc10f47dd81521f723eac4250fa91f3613887cc884f012c21347cb8c3e1f2a8dec18d237946860c691a0a3db0cd43df4eef83263bba831c4e120c542a605990a88f8f011c3e34e3f864238fa8a0c18d228147ae2dd882c9f6b06347da4e178502385a8f4c05500ae3f728f3c44323cb0a1404e51e381d611fa8f0c615062d477e3e9864ea23f06d488f51dd839a08028edc2b505d9476631a867ea3af184c32e51d5869e450a8e9c27b040d4746010801503dd01b6057806ca39f073410251cd8c360bc229cc1950a7146660598ed4a273110c0c9868d0a45322e0e4913896fb46645be8c8aa39713cc23d40bb817e02ec2a951c992e2288406e8906a283034c8a0415d815a05728e3c45f09a147160c690549d47137c75151c386da0dac190831ca38316048a451bf81a613347574fa186d23e841b151bd8876132c29151bb919e079446b51b989ea387a174c5930b1e0ba408051b7844e09628dac1ad06520e228d9c27b0405104e2718412a3630aa470c40678292019a8d7c4db08b211ba8d6c77d0f4e14ea8d5c67f1c1619428d4c3352305469e3578652a34b150c7d351a3849e0a928d0c4cb0271467e0b880a70d553dee0a480a11ef546462e2837f2321467671d83d2a33715247cc51998292050c5b5519782fe465624580f6a32714842d840678476019a80cc62f091a1e2c80c51918cf60daa8c7d03f0775463636886e2a3171cac16351898c5e19428c3c64f1d3e0b0a8c2c21b1bfd460e3f78efca30318fc32e517fa16e43ba8bec131056a0c628bdc4db21ad43c68788ef6a2f317ec16151778fa21c8c8774c878eb61d642c286c5000e03da10ac7270e0e08522cbc723058d164e2cb86110b252de68bb8c87028e2de28bbc14902862d928bac62b0cfd45ce1998ea09bd305dc6f451718fa21c8c160516f8efa1e9c2708534a2b70c948ad516d864e0a7c1c7516b89b21ad28b4c64305f2197a8b3c45708dd3dc61548f70a2cb07f475e80faa2c7190c32f5161866a1efc8afc37322bb1d3c3fc515b89e204c40b251598692455e190838aa2ab13c433c4e8d8c723a3474c5153898a0ff2744c17702f23a228a8c3230631453e278816aa29b0e4c1ef83cca297247424d892aa29311041ed45b98abe16e28a3c55f0b1d45161cd83fca287191c348514189923aba89fc4b5024d44f60bb80c701f544ee023817f0d910ea61d4861ca27309b40fe5137819e04027afc177018e050c7af471384421c4c3d185c2a1d743ac2e15135a002194a899c32b02ce3eec898c0cb1d5d44be2af85fb0bf23ef42d983f5043612dc7358304a0df0c84837512d8406007404e4e5989be199c15781211cb144ae25c91298f26053a893c3210cf144962e786450d1d448e316864ca24311841de50dd8bf217ec86e511f89ea154288ec647069e1a4a88dc62b0c994176270905ca2333e540b251178b76019488ac7c90eda1062889c33506e94446255903ea21f00fc0394f8180c2017c7c050e78c46439a886c1fb1a9d442e2568660a2130eac23e50df80b6017486f4d739ae62efc1198d7ea20f0cbc399c6450e65441611d8b9ca10f421c29a510380c2017c30885b6a20312bc33050ff83760e3a3d9c7b30f0611ba87ec4e71fb543ee19490f98c4e3e8a87bc51f0d2930062de868097e330045f88145166d438e27690e2a1eb173c2da50f3858643c639587db0ca143be15482c2a1c30ca402d805d21c143b62768678a1d71eec36450e98112004c02750e79c723bca872c7d10e463bca871c06100ba144426950e189ea06d40b350d788b211c25f4c06100ba13bc86b4be797ce2ca40a28be8a1bf06b40b050dd88e2436e16190d98e561e1286bc45f09a907ae009801d03d5435619390d380b6004c02f801d03de097a868c25f219f004c00e81eea1930b44863864ea16b19a43d64bf380c2017c7c84b7596ea2fca601c63121912dd685a8c03028e2dd2866c7370e5d396e72d87f497e72fcc64150cba18e0b4285bc72b216d43261688651218f1acc3ed50c5855639d2861c501097143060d68388a17f016c02e84f5035e059a80bd0170f8542f6823846ea17719dc1c750b98b9217ba85bc7db0c9d2fce5f9814916c142d60a1814516712df60a38b7ca1670a040ea8202a16309ec85542418c461c8c3d68241058d076e0ed81dd0c3942be6fd849b09fa1e543d38534a15b015c13286c8a157073410150a99c1e0cac03750a78092070c34c50a58aea0f426f4c0c70d55335e6f4852b0a62335a6f4cde90a5e3352851c0b104a201c2850c6330d01427e05d909d830a027284dc0bb030e027284cc44107b1425e13c824d039e08b284ac18504fa0e041b15093977e00ac61447ef8fde1f3a848d085013a017418e508f88060ffc59d508d9e06380a845cefb09710b561fe85b8859b0b342fd82d4a11309f41b150878f561f8a7b0c0311ec1421602f82830139150606180c7165506fe2a0815f037d420e0688eae8d57011c3554ec382ee048c76180f6a10301140f7507f808a009a83ec42d0ad60f3a83dc09b011e41e61019077802e) (ReplayFast.packedGroup 6 0x3d5600b8f54a43b174c28f4a5389c613745294a1f89c6287a7edcfed0e560b042ff85fb1fb5430e22c90c294e70aa431882ce94770a441b94a2380ba4d2250eca3b145a28745114a5d89c24872527c4db244d29269a283169477292495b8a3a9493292452e849d143d28ee51d849514e5288e527849914454d4631586310c5a270a9a7c61f0f594d3621d843d25612596318862f12c9489626c8533244a12ea9a5c43b0a493c0e30f8f02a6930c6418d805f26894d1e02e805f06354d1615d82bd004d4d0e32886310c5e267273ac6231ce94d061a483889fdb1f6c7f6533f8136147a99ec317267716ac30e533981c21c140cf533786921a4a986c4f726194cd624d84a5145d4cce27e90211bf547de8fb84b8a66306c41c552d781d64b5a92ec4550c0a4972997c62f093a4a22996c2a70581457e8af8680a657079416051d98a0e4762994c50722e94c9e2ca8591264b11041ea5323a4b20cd48af525da4ba11fa990c1e11db54c36256930ca63f0ad41ac8318a63b0ad41ac8316a637079495553198c624a22969c66725a54c5e3d693158e8e0de2989c19b26234c1c0a9516f892645ba987c7890f2d483690685f50bfe43ca986c0eb09014c2e06b9309895a40fa983c6230dde1bcc72986710bfe0b0a900c4e524014c1622d84b6a60714049375301866a1a0a97fca8309b22a2297ec0b10bdd478e27b91e2a04f1854813520d8c3e4832846c61f211a270297dc61f1fb54be626e8a7e94db18ac3178a6c94fb18b43178a7c9fd3187c7f44ddb87de0fb41f38ddaa5ef186418b52f59dfe1942979c4ef08be11e481f839b00860ef2978c0d721dd4bbe0328fd4a41b4a243e185fb24194bb671a8592a5d7127453752e9856a0d5418b492f89d6138c49752e789224b9c87752e589c64b92973c0d7207d4b96275892aa5c7138c54552e189d6235a022c4ef08be0114020847ea04f14043cb87f5203a3a8408f9026a5bf0a4471052dd8c4a0ad4321861c8d5f1abc32752db856a0c7a7b8c3351ee14b663dd875ca5af06b40b552d584021662967c72b259d386e3108e1aa5a7116485e500f85521f1480752d18a0e29ba967c5fb05814b3627e8a7aa597066c91b52c9894226ea963c6090c16163a7c5c1391f160c6a86dd0db08e93c1e00b8f06a58b140c33f523d892a115c91e52c3832a3fda960c2a90c761ec295fc1fb079634f295ec32f1d394aee50e8a5a9e473c8c2f9522b8f561e2c3c1863508ae140c91552b9a422418a95bc4970946289a95ac4cd0c3942f631090bca2e345c4701523f9ca61dfc91f82c4a567128c70152b18c7e1a3a957c4450b7a17ba2f8c59b051a17c2956c0b705494aae15482c0a553115c23843a9874e0ea28c5d18b0ce14a9e1908f66a54b125c2508a6ea547019420b52a1817e0a9274bc28d1d2d1836192813109a2183433c529f86420ad41a18318a53b06ec2a7529b89424a6606e92409223139c27584e312214a461549290a52f066c3f85295866a1fc2949c4a1248343749205237866a48da1bbc6f30e9e066c1918e3d062e047c1978fd506ee018c146825c9d3f3a7c326459781ba43742cb529183c20b0290fc431243d4a3e394872b0f0619c42fe847298570374615528d86b24a2e3238692a45f169491752898c463f6a8b7c50322de418a843c503210d3e2e09c8f8aa3c34784349528788b2115c5345285856a0d5c18b52838c5618cc5475171855245c2940c28b0bdd49fe7379062a4fb3bdc16182a9132549ee0908906a4f3093c2f745978b2e194293bc6350a0e1ad293ac0e51ea149ce04c836aa4e314d43d4864c9eaf018423c847b07363d5a937c50314d149b639c8fd18c563f42935c3271ecd49a630f8988a4cf0cc461352658336498e19a8c26a3e318bc8f852618506497e0c58368a0431e54810525d81ae0b0a92dc2a90589496631b83350d01495e05e8166a4ab3cdc2f750c58cd2188c862525386663bf47318f72a4a339ac7e6524f9dee3a7c77e524d9c363f32925c6450b31483e90787f49e5b0aa479690eea49339e4340524782860dd2922c2ef248706240668138a48319448fcc7d10e461df48fc523f8c0a11c291ed0d908e148ee6fd8e6920c548e68b88652a46f1c9487752078cca481a8bcc7ad0f861f4472991790c9d48d60cd8152a46703741635047a08e11ca918c35705dd48be320858ea45b069c17e8388943b126c2528a1c8b2f165c3e8522b88de12341ee8532a45318fc7c9522788b23f34734846e9ccb3994326521388ae484a912ce670f49488e00c81eea443182433c521f887a17ba817c457205d48762508474a4370a741304e779fba39dc77952198fde194290bc5030a69485619989eea35b124c06e819b235a418a909c0dd205f18bc8175177a2ee380a908c78518571cac8774c27a002380a610cc21185619f4613520f8fa63bf2906ce53058525de30f862112ed482e0c0809ca413394c87752078f5a1f4477e4ecb808e3b2a902c6650f5a1f4488d520381ba11d486c82c6a403066c0a651ff9496126451051fd8c7e1a4a516c49f0942124c51651fb9e221a028fcc47123ef18141614feb8cd23faa8fac6650c563f6a781cf030ca547ce17f8afca3e3126c7ed512b89be44aa899c4f52265445e2759116a0db18dc8364fef8c3e3fba7d8c0a11f6147be0c881009d8b))) (q (q (ReplayFast.packedGroup 6 0x184c098901f064a3f62a4ac5b304363f72a49c13129230c9418c4ffd89ee3ff2a47c737290d523629984451fc5522e0908f1ca9130374877548785560c1aa42c2af059d520e1949154a90313dc726547f8e6e0c1297ac4e109424bd2a3ed25927a239123d8c66905561ec2a3dc2af06620b3aa3cc5c928ef0a7c2f654758fa251ce3be91669fcf0c8c7f35471898216c2a37cff3044e4bdaa36c1931dde449c1b653bf8b1a4f7a033c02b00cd42be26c90ae868305e41a0539d89e24efa8dbc323236d06fe05781be9f7f02847df531589e24e72828c4ef20a149a63119268a203190c17d9100a363188c8d84ef98c3e3be2353c0470d4d3a260b78e88810f011c043469f80aa1a7a643c047190d3a460b89404848300dc748423f8cd608fc1209314a0bf14cc82f8e7a852f0a7414b809ca8d713743e1545389da514aa34c63f0d1e0a2c8fe45e18c8a17843485467824212e2a32c45128a94e6e9cd8732a8c7037477b535b89ce4d6aa30c5170aa1517e05e8eea9cab395477b545d8956472a800d0010c9d40162e99004a50309f4940545b8a2a3e4aa2cc38728af09fc84d545586a60d4404e529d89564a72a29c5110aa14d061909340a237066c27285348fdf1fbc88d54518a021efaa27d06f068609341c5521b80d2486aa26c5b31c2e1662a25c05d00c213529b5c4e126d503f607e82f09f13184c30a80d494470c9402e805f0122024c7c48a22a89302b4038544789ba139c50052d389b64b4aa22c58b0c39510e19481b51f75510622c8472a87f13ec2a74a1f89ce287aa1ec4e323e150ee22f84631d5d50e60c08eaea86f06140b05349804e04b49a44f5181c63d42a1ac5030fcd50ce07581af0956153c0b0914108f5492619992491de550c62e6940f0bdd50be2e685b2a85b13ec255854ea8570aaca095429864a3e12a13c5bb09ce4b7a0f3c1e71de54fde0f293f6a84b08c41b95353832a4d4a999c4d92665508e2e385b2a84308c47b9541f8b761f0aa0ec21b1ee5506e02e805f06394d561998a3aa20b502c2f742f3889213849aa84110bfa0bca6b5cd6b220a33e2a0ccd8b1b3a19f46d049d980c22762a0bc523237a50560c98318a8270ccc183539d825e4e72a08c52509a5502e04d940aa81f09e413f85b2a12f425c2d9540d84f208b29b7c08b26dd1a8e04b86a2a817023c15253d9811a026c9ec540983163aba7e4c0211f9127661cd8026939b27344e884a313b1273625089cca40b187c902540781ee001c3a85405818603daa01c29f04c150061d383fc8e4b1c9416053ff82b619e24bbc62312ed4ff61438202a06b18dc81a53fb891637a29fcc33306e94fde51d90711de54fd695587e920694fce09584d0a19718ac8659012a7e319249f0861ca7df0ccc4c64e7783ca39da747ca3b1d1e0c22109c1e50425273625289cc940b079477949dd940a0ccc4ee53ed85e2033c30e53eb811a022c1b453e98b6e173411653e789561552835c62b22360cbc83553e1856e4f829f2c03f1c1d4f8e7b98e630ca51a161558684a7c30ae401353df8512080a9b8c62b26e146ae31591aaa7bb138c224853aa7b70ccc73d8f1106114f6622985eea7af04440b053d58c360bb28fdc33323f60c227f5c6231fd52646199833513214f4e1998304938f0afc1ce499b938e0cec4cd468586660c147888684a7a31cc43fa53cf89ea3d9a9e6c2b905d94f2e6d78bbf080636d29b2c64326c94f268728efca7034e0492c53c79ece13c41fe53c583f639129e1c65b1b314f060348166a267069404e806922654e7623384d094fb193c77e8a7ca1fb187c24b90fca41f0cd49ce4f8589ea19e24a9d20f22e91c2638486f4868b0d147c2494f89ea000a4a6c94d0946125c4a7494d92a612744a653bf826213521b5c08d01160daa9dec27d06d54eee19a8372a773116422b8a08a76f12bc32e53b5895e39829b6d36d0fc1422e31a850708b6422c33f4ea7895e3a9a52bc4dd09ce295a9d9c35b0baa1a429d8c5150d294ebe27d900789ea401c34753a989ce296a98cc2a927524c628f8c61f23e14eb6727838ea75312449d4847aa7570cbc60153a981ae39d29d3c6050971486631592189fa31a0c7e887f4a74b0fd425b53a38d0629e29d0c2a90c6e1ee29cfc7170e8d4e76270850121863bec3df539b8b9e44942f693999f0617aa913ce67244d403e318900ea6871f449a153978c82169432f5395a1b211ca9c9d36d0e414c3e22d930f09714e46197938ca71f1b1c3cf8508a71b18d422d8507211639ea9c5d1fd26f2147a9c4c11f02c94e1e17e90c0a70b19042d29364a70747b49c0ce7925554dfe1428e6ca6fb41c4161537b83f615da9bcce6d088647f2987d30f091d4dde21d851ea6eb13ec7fb91fca6e711244fd53718ca2382c340536f8132114a8fac6450d21408630f91f48eaf136481084b68d9f1b3c3ab536d9cce12e29b5c49f2046390a9b4c3b30892127c742ce85235d4d9e7768169807e05a29b2c2fb0cbd4d2e9a584d4a0a70c748298318a6c718cc5154ff182323fc29b0c29122c14d7e0478524a6bb1eb43f9867ea6b70ecc7215359855239d27fcc62f1ff14d5e27d869294a7139c5295355893e0ecc224846f08221e063b68780a6a7047c0b0501b89460ecc80d91aea56f0ecc8d74e479c8e1942913c4590f793bb60b28eed02d1) (ReplayFast.packedGroup 6 0x559e319867f0fe618cc33f87f70fca1df43198a21145226943109167066a102435a556185f60baa797cfaf0be53b1e2f98faf2ac1048e06386bb0d6e1af438f86c10df63b1c7978122aac317cc2f585c71eee5584ab3811b2ad236d41ee8d9eaad30f841f28d98aacf02dc02780392ace0f9c1f083e51bc5559eab38de707be37daab3c3dd07c637aaab2c4a90a495586ab08def0be602dcab28fad1bbd55961f48df3023636a2ab0c5f31f5e559408d9560aacb376c6ee956387d637b2ab0cd9507d6368aa73c4c129cd51665f99458aabf1d3c78950fd8c5e43f2aaac457092e11c273ac06100be017418d831f0cee186c26a4e6381ba39d25fdce031cc637fa5becb7d17f5219e333866910cd504694b86192aa94c5e30f93169f0f016c02f8f869123139c26e8890990b32148f64095812a0244030805d28214a5e190941a9cd739ac25e45b980c2017c2dc4ca78c2a18642c7441980ca106264ac4e5252d31f6653856f19292dc65b88c7d028e2ff2aaec45b0971556e15a941a97ef0ad471e4b7996f22fdaaacc6d9024d555e29284ed09a94b6e02f805d06b24b6aaaac06100be16da0a2c145033d554e3ac83ceaaa3017c02e954f86420c6a213c4271e8244faaa6c6450b9e451aaa5c215058949e62e49279294555260128023057d279e191825104fa0c740c5809c91df23bc4f384e511d923be26f84d911dd0ab61138323236e097c058806e81b30ab406c82c2aa8f13943d6410982120bbaaa2c4cb1c5d550e0f79541844a09720e5c1c303960b02a9fc631216e4aaaa9ec1e512b954ee2e49142aa7305248dd5537806e07bc0e781ed0cea1b0c7ae825caa6b1d543c655338c4a189c50e553182624a7aa97c1b50a9d54b6113906eaa5705f4a02542f8c1650baa94c6730352064c2a755278c624002a90c4512a41549651b8a2d14410efe01c83beaa47548c3128a79094628a2a91c627149554860dc8554962f121c2428b16aa1f157c2d9537b8c764deaa2cc5c90bd6543c2f64f01a992474c2f64d4f9a9e31ac1658d9284273c04109534186924de48fe8e6d06424d023a1c2a90c7607ec99585770e861c829a0d4592681547e2af85d70b65547603482609ceb13a473a551b866219a471055198c4e3e8e1958fa2a7874f0c6f142e38c3a16640eb82e29ed3005c7b442e3850e0b8c10055178bae4752a2bc44328ad431e19d86310b3e52148638efcaa2b110c21d8fbca82b0634a0a55138c8a175c2c8548583f6521293ac025003a005c1928a48826b117c15a813524e9069e0d3834f22860e340db9004aa23189c2778678aa1f4ac47c18e6caa1b14048ba4e498c5e13f4724550b8956120299cc0c302e24ce24eec33506660dbc4ee9101131d542627684f50271541e33b825ca89300cca245505808611e272bd16708ae395aa7ac33b055e0c1295ad2b50639508e113831b062e186406891a10b6d32062af94229437286c64094f4aa0700ec707550189ee11faa7fc5c71f794f5633a867302c9286e0a494f49397184c9ea49a39436272c19d89a2a9fb18ec0fd947aa9f710cc1ec4ef59bfe0cc477a54f9a9f2344c6bf820b1a9d53e6a7c8211041a34e2a7cccfb041e33a2a7bd4550d2532168ae9112980f188427487ac96ef12a432e4b6396c6051c0a18b7696c72d8c0a48c8497ef2fdc59e4bef97de2cc2602ce2317ff00640274bfb96862fec0a28c0a97eb2fd40a28c0497ef301c0a28bf697df2fbc0a28bfea9eb2dcc0a18b5ea9e70f7c23689009903051c6404d2b83ca2622670c96703ca24fa5c5cd2b1715336666c8ce707be3382695cd21080e34aa170c20704060b840eb54f1818e03daa77c39b077953b60638124a9d70ca40b354e983b608b2a73c43b228907560ea85830405539628480c129c712cc09c439f873e0ef2a70c1db1c953a962798ea4a9bf0df433c4c4982e63122a6ed2f309a94f9e27993e69e7f005479f54db855e0c1aa6cc18d026d535e02b805516b93cfe01183bc938f009401189c681eb05c479f80f4982f3acc2aa4c0f982e303c1068c2c996300dc0f74c8d86564f3a481c90b120a14044814b8599623464646816f018a3d8436886f9033e02843618b849edf02a47b754d583aa0a0410054d3950e297c2508a8ea9a302fc02752d9a5b2170aa67c42f084614caa61c04700920b4a352c2d32986011c352445d8e3e1a8422e9404a99b13b428884d0a997298c2558a8aa9930a2410354c781ba13a4920504189fa4102358c6b12311403e311900e9fa3126c7e854c589f64582a61c2cf05a605f407b54c188760ff23cec509024a1b843ce521fa43e172c2d841a7834e0d341c654bf89be1eb2a5ec61f09d6481a795c3271e553f5615784e51faa0cc43758edd060d52ee73584b8a8eb125ca3a9012a7eb18dc9fa54b98aea15b46d44e5b8c6e396c3df4ecd8302017405e8ecca96f060409b4ec1830a3b02a5ac17f090a5012a59c42b229952c620f8487229952be05c88e78326239aa56c0c502de04920eec22d03ba16c2a55c0cd23413d960bf8f64a95302e42a18ee2a94f02cc218806f00320ff2a52c5c90bd9523ea478746a94717242d951c789de471a3b0c77d0ec152862788f66a93f3bdca4ed0d920c54d5e1979356a937157c7f9529389c24a4aa4cc627224d39e673c8ef6a92f45749fc4fd98c2a)) (q (ReplayFast.packedGroup 6 0x1b0c0b582570bd20fbc5644257853e189400082c905fe2ac411786c3153e06543398afb04ae2b040868ac5140d095e7df86bd0df6052401586250c4e05c47d88f6f0a5212c450340018002165433a825729aa1b0c12f42578002095c08d859105d20654304860f05420a64177804f002e080c3b981932a2a28d23b9c6730c4a283a2cac0371ea51646086825685d31dcc2f485e70002182c30482a10532163c83c42578002065412b859505d2047401a94d085d31644a9985e70bd2277c3058299053e281c07f90e9146a3d2c174907a8b2b0654339855504ae1652485c5c70bd50b7e71a85b084af000430586090cea242c087825716222ada12bc10f0c4a0a7c00082ff05b60b7c0ca822f13222b1c55a8b030f8e094412b86d515ea2b8c76c81c504de08824c8c60b0c1219d4584890b8bd2179c3b9858f0d8627723b9ce230032534235cc441277e163401283da80030654000810d0b22042c2cad53315f9164633985550a9e113c0c88a34800308bc36180010b22046c5608fc10222046c558459182362a7a000c5910d86277c14f822f121616540008aa50d722a8c5618fc115651ae60548b050eea1dcc38f86b9153226360b8848701f10006313810f006a03c40a08a9f15822be457d81710a6200047d8490b8c12183c5038ab5021e0bc22cac5e907de179c30485910c1e0a6414f89f5146a02442ca82f5295e26444d995228b2b1824305859512162632582c41f0a620f8c22645918c121b0c582860b0542043c08d8b130bd2179c2198591009e2c5e00c83da962708bc55a8b11832a2c263398ac58aaa54ca55acaa7158e3f0455b4aa5954a2ad47e08ac4960b0a841178a9f15823f045588af3806a013a576c0c30d4d2b2631391c8955b010c0784a99955a3efc54c490b921628fa51ac67505423cdc79c805b21a1283e31385510961281e31291f293eb1894313844f1439277e00a82a1009d26ce2438483159126465618b13162e548a485c90b0ada15bc58d490b95e615ac57648f7892e28a21f7c2a107de264447b8fad161123de14f83ef1322242c4d9860b0c12183c33a85e70b1e23dc5878b0507ce2c2c08d86c3021a0bc44eed0b32162097a4d9c62505fe2bdc7598afa933b0ee4587499187de182c304860f0cea0a7c4c88b21131a179ca9b86c31216163c12f8b1921660f7c592811b021a0bc24c8c625053e0f844c882ff12162be24c8c3ed07c20fbc30586090c1e19d44858b111626179c08d95370d8604342c782f12166097a4c6c62505fe2c02485c3ef0542013c00c80391216388c584490b87de0a84027801912160fb46028b1f02362bea485ce2316410fbe1f783eb07d223f6592811b16010fbe31383b9161e0fbc585811b15ed23de31383b891d71aac643800f0799237671e818b062d23460d4854e82475164312898d024614fc5224685831a130c09d4123931a048c32e94590a862912282c0d1026d048e4c6843528b218448818a4518fa11447e78513024616dc5ff83fc82472634a2c8a450a86198c3088c7d08a2048c1c191a282472ddc2f685ad0c8619046fe9103131a5164522861118fa3f3c0c681930322150c331854708a214a47bb8a3505fa1b0c7598ed1024614143428b7916ea2dc44688b8b07ce27ea342c1610d0a23744688cb3196a53cc5fe48d186e2234246ecc0f170a345a468cd0119fa101c5c04685971623d42d088fc8a0b31645be8d05197234646788c8f014e1412091c98d28b2291422885430cc6440c3088c7d1f9e06445bb8547009e00a4759818d0d86058476882fd0bda16f432186411bfa086c289819302da14a47bb8677146a13ec312899111a22df48dd822f20121a1409188dd1f62339c1f08cd491bb2f1c1f08be0824736146e58c79195a33745e780a70246019a468c1610cee26748dd822f20121a14468890b08da0fb446e88eb11ee0cc46e7490b9bbe08346ad48d1a9e60f9c66c8fb117951a1648588e911a21a1447a499d82c22de45b183df239126460b086770c4a192c6078991201246ec5f38bef059633824c8c1610a520cb411789df136627d44ce89dd092a26424cec1611336268c24a88f9133a07ec5f749f593ca511c4fa49e5866a4fba4d9c9b3135a125452149df96862df47d88c0a935b26b44ef8331140d26ce4f289b30662283a5bbc98d28b229142a1810f0cc528d64c6945916ee3b1c51a4b77886a19745bb936f2ac93b1e4c69459148a12a44c686130cee3acc23c4cab8b76092263ed40f0b9a17b2522c43526de149251ac6250cf254442798e32931b48b433182fd0c4a51b433c84d70be63c8c2f585c7245a198c32e861305c2190c31486151d8e3ddc2e585bd051a13eca2c8eef2abe13b49e78527031a50544fa898d148a269c4ea890b146a0cc40908c7d195527d64fe89f5138a23d44fb81212115557ea36922d0cba190c31486151d8e17ac2e585bd0be60a3427d94590a4a5054aaf546d8bd6172c79185f3245a1974881909b0cc6190c31486150c263b1c2de828d09f65164312867707061554a368e330a4a063426a85ad063e557e4fd8a43131b19fc4c6955f0ff126364c69161138948b62578ec70bd6171c2e585bd09f651642928193095a48b29b1c63526c548b62489459143e290c9b28a3f146e18cc33f87f30efa559c4fd922d0652288451491c920c5) (q (ReplayFast.packedGroup 6 0x2cfc2208b3d072e110c5a2826d166609cc59c808501820c0418a8b2b096a44fc37486df07ed2fc613a85db16912c0e13a8b49001a10dc5814bcb97e209b45984b718d124cea589c68f0c2216c2559c275091615d45e54aa38aea0f3a4c6c3cf0eb21dd43ee469b8882003413f8b11002638aa210c485009201640ba84210a623b2400682670d361b2c6f486ab02821e84a728b2a8f3f09fc7754541958a15043cf8b35168e02e468b479f886a02e40068b4721d2060e79a81831661150605c8435001a150459a90e91e6a2c4c59845419d663c7c05c843507d62cf40068b3b07260f7c2a08b3f00c2027459b81d5154a2cb40538b2f02162ca40b884870e0210b45a4828915651c0664383cc8a830fac59e8b3b07be07545528b2d014e01642128b3702162ca40b8848711d510761d0839919590fae7ba83a107322cec12b8aa31ee907ce006826304d6063e5888b34830708341078b2f1eba2cd207cc1f319150036006898d1682022c59b811b16863eb41f48b3a801b26345a0800d07d61072006c98d168205b40c18b2d001a2ce40c7818b03262ca42a08b4515862d0c24280f70f3e1b72006c98d16823b247188ed903062cb407c8b31009205b4139800d165206445b88b44801b03e45988049131a2d047648ed902da09cc3628701059607f400686a69db30fac59e809900b22cfc1d083d48f3f1de43ee4183931a2d0476480f9166205b40c18181030a1e7c5944ec981522bd2718c56707d62cf44c68b4101320f6c82683991637423c59f43eb87d62ca40868b1a99b30f747bf4b1b931a2d041f58b2903062cb40c88b450a5e2d0c2a983e30906289a3cfcb391656150413982cb19b10fae5628af5131a2d0405483eb0f3d263607c8b3101163b245a3820d16351e7e07c8b31131a1e7c7184ec981f22cc478f8b2f041638a2763c11b168538c61658b389a3316b459f4cf1814e2bd65528b2c8f3f05b40c7818b03262ca42a09195168907fe5638b3881f32bd407c80970402005c045804e81f31e7c2b3808b03fe160c2c38b49167a10b40458fad16760b245528b2d1a322d0407c8b3919e2029c714c5e916693466216839301520f7467883cf16721d6c0c581930b0a15047b28b4483ff07fc5a385c5166a345e1088b1a8f3f022c04b90788a17120ca59850b0f3e1d6a67eccfd1669340624583d099fb17a45a04cf182da09dc2168cc309162d140c68b2b0a82336602a86a69987321c76580571967002c59983d30ace42ca656cb3b167e0ffc5a04c8f8592080261dc4c705a9303e2c6914897fb063c0804bf184ca09c459a8b49017e10dc79a45c5816e09ec10182db009d0fae58287790db90b6e5528b2d016e09ec5a390e900722cec59b82db05b22ce42e28b4107d60bdc08d82a5168627ec9cd8531148628dc199855313a638c419194148b8b2d1c01c8b3b02362d0c1f68b39016e43a417b82a513f6179c9cd8b49148619f41998b4513a63d648a840f9850e02e45528b2d02e243a4759804f295e2cec00b8b450726080c2458567233a03e22a3c56717e22d041408b3300ae09ec59a82891692011c13190ad0ea21eec37a85c50136025c33d867d168a14942948547165a0dc40d04bf185022ccc02b827b166a0a245a4804704c602ac21190ea97df05f402382cb17ce1b147708701001a07f25f3c007001245925e7c26304f609f45988b3903920b2c5e5c1fd1d7a44f25c5c21116692e1629481a09703080c012808f07b52dde1bf8eee96e310847144b1f83261a342d695570a4d2c6e7688b2e962702e47688b2f0416083459a85e9168d1dc63ba87710e3e501a588c0b701392c26a5584cb1f760c9409f426f80ae09bc3624b0384ce09b459a8f3b1665107620e8ab516792bfe1d08e22873b0e7483f4ae195fe2b8459a4aff9f5e423a570cae102e22bd654c8b2895c307540258059083a02a43a88771158602a45828b4283ab098c132826704d62ccc59881d516912b7e1f18ac495ab0f54047804e889b02ac2264ad187c6045c5a14ac99e0e013a389c2710e252b1e16d8b36954b045459b477784162cbc3bb8f1f16811dde13a8575085a02ac59b811b022a2d0c5968b05154a1dda562cb431587046c59b4ac18bc62d1a55ec20f168d2ad671a8b3e9567082c598475d84d602ac20f804b07ca083c1088b3716622cbc08a8ec9165a2ce40b9875d20fa002c36587a31f651d76135875d0f763eca552c7bb0b852a8e00c8e269533042c59b4a358aea0e4c21683d2943740cca434a0f947641c49954a0788f63ff482a49f5813a40147a68f9293e714bc66149df94362fc24eed215142d270e501833313b5268e4d189f30662270a4d9c9c114320cc44f849959322268419d89c893230cd4199899291bb268c19a833313291dce70189c08d7b2b8456f840b1539164619188dc87df13c49f942e9a11e30ca12bc2571876101c5a0425788160ffc59f40018002189414f82e905fe2b3c12b8117140d095e14f862505d20bfc0008acf020a2b04a918487090a2be457f818704ad0ba600086090c1e0ba408a811b02162b4c55e89912a46121c24282f515a22b540c9825685d3000456782e9022e2bf2174c001159e548c0828001159e18243078ac105de121c242818515f22bfc12bc43f146900061508af3053e0004164862505fe065433986751562) (ReplayFast.packedGroup 6 0x34454c8b2900f203040108a97154a2cb40b882e516920b9c06a820905921a9a172c0cf1656034c56a8b3d0046005400d8021152e080410193f10afe2d1c2e2875d16690b8621d954485ab10ec137c4cb07f907fe0428b45003600345a0843505a903d600d800d013e3b2404e8435168102160108085166203d41438c8f010a2cc407a828715322ca40bf8ad5167a122c0678b2b01a6034403c80c100422a5c7b286dd0ebe07fc770805700b2002c5998b3f07a6159c10485af05ca18720ffc02104dd03d60428b3100422ce407a81ff19e22cd413d826f8b12159c10141ff967207fc56a8b3d01822a6459480f51eca1b743af871f010a2cc40bf848b019e2cac068804700f20084770826f00162ccc1e982810ace03541048b4905de191c33e88a883ff2b5459e80c115322ca407a8f650dba1d7c38f8085166205fc245804700f207fc770826f196507fe0678b2b01a62a5c6788b3504f60b842b3858881eb02145988b03166a33c41648a99165205fc01082050a8e0802042ca991652021416583411671021607a8b3515aa2cf40428b490aea07fc54c8b2902fe122c03c80c10b122f9c770434181ea2cd456a8b3d019e2cac54c8b2900f2030400a82c9166e0dfc83a8b3300ae0d0404f804e868305fc24586aa83ff2b5459e8a991652030413c827d16662ce41658b1f1ec9021607a8b3515322ca40bf8ad5167a122c03c80c104fe02140ff40f595322ca40bf8ad5167a122c03c80c119e203d45a481ff81aa1aaa07acad50eee2cf206ac05700b2346459940cf819e109c5a480d516622a64594817700aa2b5459e80790182006c006827f010a03d404e80bf1682107c59b93fb0d4e2d1416482cb16ee2ce207ac42716922a64594817700aa2b5459e804700f2106c21e8443086e1b2c59f8b4516821d7c07a40cf884e2d2454c8b2902ee015456a8b3d008e01e459a8cf10b0a1b2c3af80cf087a110c21b8b3f168a2d0407ac39709162b7c1e640cf966a33c454c8b2902ee01e402a80470b0a1b2c3d080d51662033c59b82cb16720b240ff84271692047c01180150036003407a8b4506f60d0456a8b3d15322ca42458177004619ec28684b3096a0ff459f437b95aa2cf454c8b29001a047c2138b49166a07fc06782c901aa2cc41658b39166e03d45a2848b19e205dc03c8055008e161436587a11e4a1b84060837b0cf6143425a8d1886f700341b685ad06021ba207ac01b004600543468eef06da0dec9a280f50639161654c8b2901aa2cc406782cb16720b2459a81ff084e2d2408f8ad5167a008c00a801b001a10ac2128b45167e1a342d6834186da4d148e140cf966a07fc678834115aa2cf400d800d019d07fe6788427169203545988a99165205dc56a8b3d0182003404d828b050a2ce459982cb060607fc1a08127085612cc5a285dd0a4d109e06a8b3115aa2cf4563842701362b5459e80d5166215d454c8b2902ee0304006827904fa2ccc59c81c9179e0c0c1658ab3090e1f342c28b4516861bfc76486e116824694093442795aa2cf406a8b310aea2a6459480c1003600343888741013e3b246788589013a2d0459a82cb086a10c459c8b37168a2cfc1bf8f5b084d1d0656a8b3d01aa2cc43a08ac78eee2cd23a0ca99165203545988585166e0b2c59c8ad5167a10b40bb807900aa011c36487bb0e2215d400691908b0b2b542c28b3c8e232b5459e842d01aa2cc42ba8a99165205dc02a807901820b24353858995aa2cf454c8b290182006c006809f1d9202745a0843508622d147e18b3e81ab008406a858919e246cc59a458981aa1624010821f0681162656a8b3d0036003420d842d083e2d245a0828905ab02e404e40d5804203541438ac70401035606a8b4705aa3b246788cfc85ab2ce406a8b470afe160c16a8ad5167a2d242c2c42d06832a64594805502ee030403c86a685ab2b5459e8b49085a2a64594817700aa011c03c80c1004600841648b03166a33c410094d51e4a026c59986e10606049c25982d481ab2ce408f8ad5167a2a6400d800d0b3603541448341019f106c20f80cf01390d0654c8ad5023e166c06a8289010a16242b38b2902ee015459e804700f203040118015003600840068a970d921b2c36387410ebe16143888f65168a110c04e80cf07ca0f3c1cb8b3f068219ec293846727e208021a0c3410b5a2cca06acf89194e163c30b80d495ab008c00a8ad497972a64594801b001a3e0c05f8b391e6a0b2c5984b1f9d7a322a581c27b0e230084647433f9dc2087e164820483ff1b9c3a0871103920b2c10f8291067d063e006820f031d021600d800d013e3b2404e8437168101e6131802100f2021410040cf81722d02042cb03169207fc59e8079010a030400d800d152e0b2415c8b1f0ace160c2eb85d905ce2d1c06784671652149c5a28f651f861b7459f875f0b5a340459983e517962d0258fc07904c600841014b0380f2098c010820104ee2c7c59c41ff80f22c0c0ff8079004609dc6078b48963f2b1c03c4b0380f2098c01082008dd344fc59f42e78b12511207ac68d163e119c29340799662099c59a800d0036098c5888b3116062d041368b3304ce2cd41398b3904ea2d2403c82630182003454b8443168a2fc4374836d1d820da416482b9165a0dbc1bf85ab0a5e4fb417380f516511ba613a8b49087a))))) (q (q (q (ReplayFast.packedGroup 6 0x191428a85df0d1d17761c4838728ae1a422e8cea10fe61cdc3ca93a7060d04f609b813d031a133a119c063046635aa1d2c3a507a917361438f8c815f02bc76a45c589d2480a2c5c2f7218116262e491d480f7129c3c6878f0eaa1be41e6808300f6067a2c3c42b0a5a120c1e69535094d161679486928aff0cc419d89fc8a8f10c41fe454587fe10143f345419ede1c147b0450d82ce00ec0b244b5864e5442226c3a507ad109e2dd895a884b16dc21e91448843191431f85a6883b16949cd43eb89423fa218ac31522810f4e28e81930e650f46113832304bd0e7e3118e2081ff03fc15a9230873b171ca4d4397853e17ca1bdc5cd1ef90bb63178a6706f613cc3138a6d05da18bc31889af0c521a441a78a0906be0cbc3478517113a18b453585fb12f6283c4ab86790abe3f3c93c437b8c5e291c4bd8a6d05da18bc31889af0c521a441a78a0906b20d7c197868f0a2e145444e85fb141e0e5c4ab80dd06f50e5e53682ed0c5e18c44d786290d220d3c504835f065e1a3c28b889d0bf60b0c391874706e60a34805437ba26624621a0c32b02c90bb61768a6c867f13cc2aa42ed8c5e18b42e78a6a85cf0c841c442e58cee0e22170c18d26ed0b6e309861b05dd0b66194902885130a7c1c34281873e16c2137d45b2a42027210fc2430e160b02107ce3926350826a6a8e250b25080616884850f7d07fea7a87c104421b9409241f3835a3caa0ebc335147507560c98524831f089c2db4183864a43e207dc6190c220bb207cc28b2139035605380f881a30ca41c540cf831650da042c08d040101de0eb8202801b003487480cf1692034403b8085166a09fc2e8809c810b01dc0678b4901aa2d1c874800d010a2d0421b8182810b01dc068856701f62cf40678b4901aa2d1c874800d083e0f940f98289013a10f40428b3f0eea0e5caa9407781a2033c5a480d5168e43a403b8a97011a02dc05c8b351682063c598858b04222cbc59b803723ba073416c802705ce0e741d38b1a831f03545a3808f011a43a40c740d181aa2d1c87481d516620344046808f031d034607d8b3d01aa2d1c0ea8b310ade033c5a490e9154a2cb400681f3166a01e413f80d11682027459f841f07ca110c1cb898d168907ce59880d5157907560678b4905124f7c8558017165e013c06a8b47016e2e2a07dc0fb019e42645a440fb81aa2d1c0678b490d362cd42c680fa8307027414480fb841e2cc2067c0d5168e033c2b58b3d0ada2cc42b380fb011a2e0207dc0d5168e033c2b3856b167a15b4598804f20f62c5a07cc26b0d89033e0678b4101aa2d1c07c8b3d1d662cec1f08ac3168615045a284831451033e56280fb117a03e459e80d5168e0f94764842d009643a45528b2d160a1dd43bc8759079e0f441cb8483090e2cfc5a28b29019e10ec0f986ca81f703e459e80d50b7a164c06a8b470eba2cd405b804f05b62b2207cc5bd01f210cc06a85ea81f303545a380f9166a083c1088b310b2a2cba07cc0d5168e43a400680b70305035606a80fb169203e459e841d238103e607c8b3503aa2a6459480d516822a945968ec9158a030620f817107c6121c060800b11d503ee07c8b3503aa03545a08ec9154a2cb454c8b2902e2011c21180fb167a2b0c5a18b05090e1dc2060c3e3018103ee07d8b3703fe2cc455a80f9166a03545a08a9916522a9459684211d8d07fe2c3907b07b103e687481ff169203e459b41ff81aa2d045528b2d001a1a6c0688b3d15c22cfa07cd0e91f5e2cec54c8b2902362d0c07c8487090a2cf407dc3eb168903e606a8b4116860fa45528b2d0a62108c7648a99165205c4513855307d62cf457083930e022cfc21d81f281ab38a406a80f58172301206ac1d519e2166c5608b4915322ca45528b2d0a822d142178171167a389c24580170072321c59d8a3507262cc41e98567043e330a068c43d04fe2c42067cb2d001a05d40b78b45165610ec58484cb0a3d03060b884870e0102165528b2d083e110c5a28adf0a5e113203cc0bf0f3d01de0118ad5167a033c5958077083610ac2128b4504de2cfa03bcaf500ee03445a480d5010a2d1407a81ff15322ca403c80c102e21aaa068c085168a01dc07a81ff15322ca403c80c10036003407c8b3501a22cb40b88b1108762cfc02c86aa81a301dc0428b45019e2cac07c8b351eb22d040ff80d1166201e456a8b3d0aea2b4496c90a481f32b5459e80d10eee2cc203bc1ff01a22cc456a8b3d15322ca403c807704122d242ba8bef167209f45634077813607fc0688b31010a2d1456a8b3d15322ca406080771d9233c45a08b35179609fc13c80fb16922ccc36d857501f108260ff80d116622a64594807901820a2c1428b39166605f41658f4283ff2a645948b3715aa2cf42438ec681a303440ff827b166a33c454c8b29050e2ce40be854683ff02145a280d105022ccc02b807904f62cd46788a991652011c1438b3902fa1b2c36f82090ea21bd404d800d03fe2cb41b8817d170a147a104c0cf16562b5459e84b309961f5459f41ff81a20a04599805700f209ec59a8cf115322ca40238287167205f436586df013602145a280cf16562b5459e81ff090e2d0c2a282e11c5e2cfc25987d483ff034413d8b3519e22a645948287167205f41408b3300ae01e40608021067d03460ff8085168a03d40678b2b01a6) (ReplayFast.packedGroup 6 0x141c4984bbd9b362ef42058db0a0bb0174905505592e20ecc4ba504b89da13cc23440a5814a2eec0558baa814b028c0528d7a9bef2efc0a48cce9be7388c2f54de5950614045444cd799ae37926f5c2311705331e1f0956298c737ac6f983dd1bed23d647a812113ed2ece6638c631f822eca668c17102fa33425b3c05300b22d9a814c4c708765002812ca8914f2298482e8a92a02f04849c64dd59c0211fa6e6cdcd091612146e54dcd9b9a121c6ea5011828a11f2500c45b14010ede2368031076d402e233900aa01b06bc27a8340a01711940134ffd8d22149a14ac3710529317e023804b18bd3fee349854f017a15327fcc2fb0c86442a7f6c18f087a3fca641c03d03dd312e22885ee989307241368220988b159411285b282f305e40bb817102fa320a0bccc4502de05e46254c45989231127edc3231f87089c12e48f38c4613a406e918a91b7017c8f3450583160c4c28248d991b2236c4794fb3a5a22a2a7cbc5630aca05127c4d0e50c993dfe1a48321062d382e7018e0b24b13df6684820d1a8531460ba817f18a10216042804e9edf17bc34780b91dc53d9627589069ebf038c0b043c180720f027adc61b28953d3677185ee9e971a44a2b86929e8705840b584f128112e8602b805317413cee90084e520491a168a091c50d0a11ea636c483090a31b2721c5bb12c11d86a8a851e87e31254721876107e13a3624c845b09fa3a3279ac32b12693ca62808b389e4b18cc2808e7a8ebb1d741ba49578242255ca31852d244e1c82791d0d922f53c5e1988f9729f93c262e492b09e0f34ec86694fc9e0b1cdc3ca83070c0a1ef209dc18d02751cd619887351a75362602780b70172362277fc631230d3be630f917893ab27944ea4eeb8c5a167c3274ee58666396a6becd0f1afa082c6a54ee1a91e0dd276cc5010ba13b262e4919324f13b1e19882af0e5e1d1c3e88ef889ff0cc41578e03184e300c3e887db02ea030c74887370e9e1c7c6ff94db06e61be402b826502863d7c053919f09fe067a760c43d07f93af633b87470fe60dd471791729d0f0cc415782c30e421cac391872d0fb61d1c77c4e7980b6096a72ed28106d110ce145836886cf19dc21983669cb70dd47848efc9cab080c859827b04b534f619183271e2e34f26f4c21b1bd138e610d8c80820f041c2a74957824203744ab4e3182424e4c77b48e591ca1be2597d4bb29b5174609084df0ba123fe16d82871651236646d88d891cb1c7c59748db91ca23fc19d88da829b137c0a686ef0dd6394c73391f69c5f0654a1f4e298cd20cc43f84e11a2e63c44a154de9851a096a69ed01104b534ee19894da91cb0ccc19888e49a33066c9fc478d8c321e3268bd26d285534064c288d7033625aa4fec9fd2025255e72a89568dff0cc415786ff23d933f690486ee99e3037496542d785ae0d9266cce7922e526ce0a193f8858b43641624995932a26ca206c90712e229045998a3682a7054c206853697af1014204840f17ad04f609e84d4891b116c283848c99870cec3414cb386761efa0a2c0e501da009a07cc16f028902f605e80f895a3125456840c181520302582c0a9160932b631a92c4994f0c8ca114c8f86524cc2645c32924352cee3328b3a990f13a47fd4ac189e62b0258fc60b163d303e20f8cd8959302dc5644c058abe544a0b1c29f02c52fc624194b29447050ca56401f803e288a5f7c4ef20192f3e02994d6827f062409f4bcb81663f1a5c5c66525290bce31082f2970b18847fc47b38c421eca5c0c43b282d2dde19293489693188c7ed4b478c3e3fb25a2c621251d165e2748596968713a48d64b418956412a59fc4f528652cf6193944e9677188c9d04b3989c24da2511c01314452cde1939402966b136c8614b3389d24a6a306c4f10c192cc62d885b7088247920e7c1ed03de073ca8342e189960b820a2c0a102892cbe0bb94f08d93011c0be86c8965b00fca774b2b83164212594c61323992c7e308861908992c6e14382068b9b44942e687328a8b1f8c96987990a8a12da58bc50320bd2c4639882ce9613140c56344c98c36184c99b84c91c7d2c0e31d948495eb3bfc8c44ae185fa45b256fc50120bd2b5608f84d495a31384915458b8652162a563c19b190914e67f18f2b088a14e2562c603059d2b0e31a83331e26457473d4ac1895211ea55ec4f50652419416c4ab589563ff2559c4df02424db2552c4f51cb92a6622c90d709722a5e06b938894db187c9034a6b89ea54ba523c4a3256d28d6197928a944f0cc4a6d8143184d03e621b80f8941313cc94e49fd9e124fe24d7d0510756445a4c6c5a103f635920f8c04503e125ee28892b085130c9c144495781ba13a40a645db813a14642ed8b1291d714647c9489d80ca13ac708824a8fcf175c7de47d5864a52823e6c62114411e7e02b8ee48f1f152c3b741df8456077a3c6c2ef05e20a1c03b43039a6e0c0c6a0477789f6471a3bac50728cd1dc622d8401081212dc73491668ebf188480b45dd8bba1a4a3aece87059d1d0631887118c3e3c12385c3490bba4cda382c7b726f51c0669e83df1a7517de2ab85f7180216ca37fce5b0fe61fe439187370e9e3bdc9fc8f5f28251ba687290128dcb126c8c446df8322149236ec3330d051b6e27b816b02c20c94a1d469baa8607b22fdc71b0b6d160e2c194c88bbf)) (q (ReplayFast.packedGroup 6 0xfac2e4897b146e25c48e4949ea1e710341f5863f11d643cc874832905fa06b48da8353275943ce1f589d3081a13c44fd863f0c4a19e47ef897106560cbc85ec2ab141e25427d5c0dd293d3d4e3c1955496170a0c7ef440d881a28822edcf53089e2c2a206c40d13a60fac5f985db161628747d5502fa3324bf476a502b9c6a16627d5cbf30bb616240938a41146e28a44d2862f055e3eac4a885bb28793eae5f985c9064e0a7c7f1947726de114c059859b23260974326832f043651fc3e84b0b97e6144476f94651ea512c619484f10b922fcc33c86090c1623ac7ef868f0b62515426582a303624f5486694eb2a0617ba206c4b1161610322edc09b011e02642ed4f9d8b923b7c34786130c22191c268907529453e4e2e48edf0d1e0cbc3238c2713492c2e7c183ea9547290451491c9205d1f968f88a2889630fac27883b913a61f347c18a1f143a12c42e48a4113f628dc514862f154616ec4a8832b0cf246243048b0b0fb21a3c20487e49f0717242889195235a3b7c3098647294641d4a664f7f9f56134a7a9c1bb28a53d0685e85f925f53cc61fa94fe9d0712845a44a2d945a28da732c55f2899394619893f69c9338d4a264b278c5e28a2591d45b1f9e4952586c28303ba1d9ca7043eb94420fac3e68b0c963b02c40b34b0d9626139c51f8a330b924ac458a821b161a18e45144b0d8b924ac427d863f1fbe0cbc4e98459024e2c7458683050aae1cf42d8879927492c761558970962b3e447bf94a29627449439981930b9e19142af94ff19025454712876707fa4214925944d05c600641508f530cea3cc42f74ab9a94a2ae42f54b0d8f723e7439c83f5060a28be10d8f9087d70fac5174aef8abe53fca8a8e2515de0ff2578c5a729490fae51985c90b120fac322855f224a53fc39994c11c4a0d44577c02525a90fae5208a3f0b3e17245208589134a18c45108aef09ba049c5788a3707d616ec4a88fe3088a39245144af1947e16244d28a210b922bbc52085a71e0252942f581fb221a2bc48cd8d68945f28bc5194411888a1042565c5c90bd652945f98b130b623e0c3088fde945f274c3e68a2113f6290422c84dd0b922bbc5658a3f224a53fc3998a2f09f60fd4197859b096e44bc7324acb89ba18b4551859f15952bbe47b8a409597172422c84dd22461f4439b877d0f2a46bc20284b709f61a3c3088647294646144d24aa38b92222409387ad0fa22a8c2cd94a50bd60a3455c951b13492ae632391431f061a3a551c8f70c992a562cd939a945f553471287e68ecf184ca0090291f2519b6193838e88530c8c8154127824e199452143f7844e4bdc0c74395892e28ba0a2c66d0cd639fc3a78b46824f049c31f814523220e542e49195146e28842498a28872b45f4093863f028a464472885c90faa465495884fb12e228dc510890713f619b42fe80dd1d05049e0a291a5143a049c06b8a410bfe17d48798970824f46940a2919122fa199c54a86770772049c26184c10962287498f8b1d161a0e542e494ff1f222c9c7bb8dfd08522c5457783f70ece2a8a093d1a5028a287454a917d251a44940a291910772469433486670b921a3c58984b10c2241342628ab9161a2c8c59394a3162a2b2c2178dfd072603140bd8aef15463d040934a95a34a051450e91a5028a12c455c8a950cf205148be8325239146968c891a5235b13b428886170c22133c2d49194a34b46448be830d89da14442e48695294646541869220828b464422f84ef028a11fc8d283bd2322117c277814508fe46941cd85c9050146968c88145207e12b4520919108be13bc0a2847f007e45f402283d1207e1244336866b12a225c40f28b48a1c739fc88d90d7865e435a7abc63f095a13bc22f8be90c4e3e5c979861d238213525f7c4ef08be144425594cd21c62fbc7ab8611234905168d6919117d23e5c277845f22fa051426a830f0b6d05168be919117d23e5c0a251c186263f7a8d6d511232105161fd8145234b08aca5150e38a22438c7fd9194a347175ca4d51958a221a3a741c4711d06446a2edc3f90bb546463338a329eff158ca604e51a2fa0d247ef9191232a145428b917d0692554419086151efe08a404e81bd1ca146568c8917d232a185430886871c7e467617085b0a32b3f948be51939c9e17241c5876f0bdd46468be83491dbd462e24d89cea2fb19a44e94a078a2253344688a069ebf04b47af5179a87205aa8b2c4df26d938763338e1c8ebf115c3af515d83c21ba276bc3291dad1f9627d87e4a2a313ec535513f81ba4ae289eccaf1a2214bc68651338cce1c4281dc4ef2075445e192917c9bb30cbca494dd189660ff26accdd91ab215bc6e8510b866250946ff50a982ca42a40b050eb86560962872c21b294543661978fe69b9b199ca354c719b9a31c2868c49b15e93bfe1548efe8d63125c35884e921a1435e27d8ede9a2b19043304ce99a1633a42ba8d14a1a3125c8b34c6f9b9a31ba866c1b12781430e30d900b02d308ac18e4043808605a2815d02b2061381e22f8e068e170c841a493470e154306a2a85dca15b2a3c2d08a40a14b16c42db828529d142761fa8dfaa08f42cc8ed4d0599f6196c6824b45968a0b0c2ff8605208d423e2de9380a0ff13dc240507d8c8e41e23f4c7e905a541e61ac8fdea0cb38d4a7f505faa7a2612498c9231236) (ReplayFast.packedGroup 6 0x10344d28a4313a6288447b90c7110e221419d82af0c62187c093901321961f443e7872d059e28a427381f708ae51d407987c5076a0ec435686a884cb069c2bf8a4304ca28dc37fcfd11451099620682648d3f27447e889ce84cb26940d3857f0282290c4e9869f144227ec51682648d3f274c4d286ff148509961578e0320da382c4fe8c030fa21f6c21787370e9e53d4a098f1304ca1a7a37fc4f5144227ec4b881af0dfe345c248854f09f63364708938322c2035c08f823d201a254268bc6311c06345c8b890f10fa21f6c08f80d70e6e1d3c806910b12a11bfe0938ec71f26124424b854f09f61bfa763c61f09b61eb47634f938c62049c27392fa9487069c5214e198676382476e87bf09f63864a6d4f578a0245aa7a6cc850e6a38de27d8e19823e471a6eac50119092826277845f141212ac34294dc9b5b410c51b469f814e1a7a5f7d4d525d92af60da80d093cb139c53649d5836a438455e8a6a933345448c14585a4f628ca2bfc5850afe26624d3c1af0d863eea2bfc5850afe27122c2c9d5066227944d343eba0563ef20d3c3eb034e3aac2c24a1f84ba38dc6414585834e0fac50f8585095a3d5c81f4a1f834e161450f81a707d612b42c2863f09e62fcc3f247619e7e37522c2c1a707d63fe43b083eb034e18fc6d68bef0b0936b60d387611b5916162c285c91fbe0d8c046827d1e9936b631f85c91fbe36b49584b0d8b922c347ef476187d613cc3b08627081a0cb433c4bef8a3647f40c591c6954718fc2e48fdf2562064c2e48bf31fbe2c541418b228ec30faca8c81a7111227ec4e98907083a28fc3b08a37033625c45148aa31ff22692551c63905560cc40fd875c8ec30faca8c8907034e12a47fc8aa2863317247ef8edf0c2a18448ce8318834f29043b083eb034e38647248183120a0c845f783492aa2187c09389510f86394c4b891951cb34c6c4d24e4986423a9270cc76107d612d45198761034e0d24795819507d6189c89384d706423a9451b897b14512bc62e486450abe3924a7f44218b4e393ca5241a7834e2bd41f58761096a0a7c5898af0834f274c444861f0ec20fac0938971084228dc70c890709ca1f847338e591466117c0d384ef263226920d3c647223a0bdc475851b1c9e069a72cd48b1451386687d83ea8843274c444861f0ec20fac2798a290c5e386448381bb141212ac27d85170a2a14442aa919b146611447e789a508b640148c98e590d22155c2108c7c9c3310341f547618ec2290259fc4f30956517430987e5967e38623b0c7610fca2fbc1918af49d931ccc2d34bef87d63a942dd8e3d12a11f965f7876107d6049c51b81830fca241a751c4f720592fbe1f586270ec213cc804888917de12ac5198a07120e137c5938b3f0b3e28fc3228e19a76609ba59fc51711a1281e1928b3e8ec3281c4fd43d3a24a0f4c3b0497b893625ea503c9711c32281c57ac5bb12a1281e33783eb2a32281c4838a37033628a424d8af509f63e4a503c3eb2a32241c33789d309e612ac5148a071466048422d8ec901ae3bdc39087291cce1bc425c8e2f1d453b261f584ab0c4e13cc33c945d0902185c7644e19824e38647f5895113a60aac1f5840d146e28a437287d10e464caa7f5c3eb024e546470cc9071c3228dc3f2c4e50fc938664e982ab0c3e0fac09384ab1452281c3178a3309be048422d8feb1c32086c2ab94a2a36b167c51f4af5946e2bd451451a58b9217aa894d12909792c365868b14a3370d3c8ea82f700f20e328cac64705ee17725f7d11101da2fba593c127164e1c42597d03f14652a8e1f58a0709e6274c4448a29134a28cc551845b0662137c09084fb165d3fee700847a9e973fec3474a0789e6117c503490589d624126d6c193267e0d8a482c4e312091a5e32285d70d2d365e0948296976b07944b8438187023d2a1ffcdad1b2e100c1ff8bb49b2f365c2058bb89b5b2eec6d684071b31464e8749454a2f3502475784618a2e1a4a021c4f7207e11ec240846308c20ef4021803f22f14646a0480d0a30b3abca754b3f81d613dc0d784ab02d615549f2907e938f271c1de4aa38c7e3fec958404380860ef251cd3e105e128ae51c849b14550e96aa483a4881b13dc59f8ab501d612ac0d7907f0aaa153c01f914121510fae20683eb0692554455182fd26812a8e5518a20a1ef0a8c8c2500f8bce1a52647c3492aa20344647900f03463f648028690a01f0d24aa880d1191e068c802900f21ee184490f51859c9e40149d8500f8692403c99b517d9f6a04e415e933c881b1034510512f81623b52206c40d13f5287e31f93b30b922fcc71e8fdf25620d74897440d881a2a8c31f8a1f07d625c40938e3d1fbe254419785bb05220e7a897c51f011e502c4fa4a998b92089c54c4e3d8b923fcc11386190c223e4471e82e10d1d403e90e86909547103450f8a1d07d6049c5208a371452115c4b88aa323e20c942dd8951044e4c74a5189a50aae403a891c3ff1c8d10361f5840d224618fc4838971095e440473089a5145228fc15494890c7a07ec390872d1fc20b3a891c62528512a6658a868e881b1034520888907d60c9427a84e7035e28a424b89712482462406b87d122b605947c2877d0f2a28cc0948609275e2a62886c511251943ce38d8ff292f713f457a440d920e13a455143eb944228a420690f313a6))) (q (q (ReplayFast.packedGroup 6 0xa97cd2f90ada15bc6d552f99a8a15ac6a852f788162efa978c01907ad4bbe2d985b500c21c6a0dec1bd200902f686a80bc9d77028475d52ed94f22a0c2838a92a5b33ddc84c92b0a5af36ac6a8856f1b7d0fc61d983f0a5ab280c24b8a0ca5a713ac478507f81d641fa409cbe91026137c4574fe98c5e126c7f449b3a85626cc77b47a9894a4f743d48e04a5a3128ca6352c989ce26aa962d2c913554b0e3348740a58307ec5404f8789c61c42538cf871e6e547404e496f94fe137c495496d92da128c24e897292db25bc24b896c922b129424e8a709203243448a83cb120147ce3618faf04c10e568f98394a5770cc469d81432a4d4ade32292a58a0a18724ffd3b913fd4486192840ca0ff06bc27a832b02d601ac55a84ab224241fa866d1d3040e53249ec4f418b76139c1d98f40a15b50f44c247b18c461ec20cbc64b032d0c368d6830c98770c9c8664be7a0da42b2246c63509192d9e03f8be6874f10ec1d345058c2a14121fbc32307ed117602a8b66840318d410040c981921172212c4250b650dde27283768ee313743b849e780b6279a3cec17b0f390bce1d982f284670a341194be780fa2f9a1d3c3a71875142e215850aa53b046ca7c529b8c464b02873c66921cd4a5627292ee94934d1c524528f9b3e36a41ee8db4a1230ecc9ad91af14d1294627192f88a0b186c28294cc84db09b424e84a314a1280626c84e512490d6e1ae835b212127fe50089fe819706d427a9443019653aa940c0eb09ee0d0293dc4eb126d49e6192816a8257022c0954ab388b6141c55951f789d647da936c11f029d499606e9554a4ab18bc31889b096e733345b9840b199145469819150a48b26142508974a46318c431689bca45b3bcc9558992a457186ca0a49a39e6e09342c848dd91ba268a913c4e709ba295290ec4e713b5486e95292baa32b192c8ca521589ce298a846d0212119238627588e0a427139c275891291c3138c470520b89d623ea904c4eb11c5323e14f8c8ea387470c12c50db89d2037486d5207868a0e2a815d02b207d480e3f08e0923da0cd429687f08a0b144428246939e9e1542282c5050d2545f60c6917ca3ef13744924f41a3ee3d02900c7210e5a39128fbc5fd08dd3d4ea3180dd1ea61ca28f9c49d0946292a8f8c811101e3d8a8f3d1b5127d4796391931aa3bb06dc9d651db812e4cfa80cc45b203109be1af864709e61184255826e8bab00f4020816a86bf0d7c2ea91429c9b13d47264fff89e6110c7ff51cd865a3a928e2c19b27b910ce0c584329d374dbc74d51c39e7a09721bfc32f06fe3a2c9b851c186f617aa546c4fd151902f6a3b8397017a0a22230c64706c211828dad0130fb61d3c3e8873706661ba4a108f12a35713cc31380eb035e12ac206907f0aaa0c9480493e502d53b662de8ed89573172455c4a2d945a445a8cdc59f150146562cf94d2a327167c50a518b94ee2a1c8318a5ea2d70ca496b42db85b601da8a8cfb314fd453e27193a8a28f167c548412b83460ca4278812b20894466012822ca1e3068c1c445618ac241b62d191b483bb07742da5069823a00d4713506588a61dbc05f838c867f12ac0dd833ea08b4464a75502b88be13bc09e80cb09a9403630b84ce9fd724dc03289629f7b0ca48a745238116023c2914f9381164d7a7a6c62708be1872782d4730fe53b6614685ec9d8f0d7c04e4df386aa0d5c04e439987324c922b0c5c70ac1320e12c8c8304b9163e28189588ac337cc324859b0ac241942c74df38b3619246f991469c6300043514e0b802a01ac7a14d178a9217aa66cd50508f5301e31584d90a02391a0f8c45f03e128c62839172945b4b0c8ad4a25a23a110c8ea497b89b225ea504c2b50686491494f489d8b7622724fec4df1c610b9e1a182e693f313a490940fd857203f24fbcef320e23c4a4e8c359222d273e1a7919483e3189c0f849c5869a0272162c45701ba0b1423849038a06126c8d548f7833623d628190d091d30c8ca374885823e4e32356c2a926411a7e06b95008d0b4c6c4a845d189ba28ca2c2c28d277515fe0cb8a4084cb0ceca28850102423c143f942358fe238bc35a419784ca269452182350afe17440cb85850676124451b8ed9146625c470c903f0e424bc22c2d18b13a1065e2e88265032e2694521823513a60cec5048a3309be1614519938d1451174613289068aff404c3e887cf0e6e274c19d94db1c32161211ac39514862694132890720261f443918a21291225c20cbc265034e15fc0cb89a51486174411a869f13f2241c51b819b110908d68099219046a1f443e787db0e6e38643a794db120604844fb8d19146117464d281a70afe1ab44e989fb092213cc4838885032a153c27d86850ba228cc22f94dc910b1cd47a685848d5b404c90c87d10f9e13ec39b88851c32536c47a921909f613cc356488589e62714356d263095641121dac4ab09e6153a0cbc197072b23dc510426d872a289211ac9c511d249944e8419784ca269431881a70afe290c80987d10f9e1cdc39689d3055e1f04a7a90cb29860b3c0bb81c904da404c3ed874f24324dc421787d1024e288448389fb180e498c1b98235032e1e7a16cc32909ea06d476b82d922da41a40c9818b223e53ac2868e0e84cb099487d83b52a4a0ed44d28a4313a6404c3e78e090d5328dc6618a28876b) (ReplayFast.packedGroup 6 0x460c1979490812b0174269864b06f6149c2a1809506fd150e8a793471e050dfe19481ad071e169c0d6811b06fd149e02e914f06f629b204ac4f1012a04aa1bfcdbb021e51247de437b80ba134c9ae837b035a0dfa1bdd35123d64d74269812b14a619343e88723084e0dec289d05f14b226ea1bdc409180d04ae151812b2906393c1bd860b28990dfe194864b01a20e3c2d3837e89a724442699147232a3d3c81044d3a6a242344888f4f240a298c089c93721ba262a065d449021e510a02ec113065242fc0dd805d09a612445528a6b08a2113c822818d1886032c7ca89a689a7192c08985a717ce134c19484f51d15134e1948aa514d62c9429f4113a426044c3258be718c6511a089c64b00ba484c0dd83b917ce169c26992c51e02144c04c83d90a4e2aac2a481128a4f192c5f38af5164d144e2d38f010a4e113c289929c8a4f06ec2a185510a4e110c2f545439a2e172c2f98513a1d2393a269cbe70b4e4b145f0405d80ba0e5432584ed0b4e2f9c1948e8b065213b4592867880bb192c1dc85a7258a0e5432585a717ce06ec5f0805d1eee143c289854309a6065c555c11b251d134e27684d31eb64a5a269c3210376046c9d6405d837613b42a8844f00ba025c1038113a53a044c6898b0119c2537c0868d4e8227044c7cc8ae515562b5ca9c8aba80bb01747278f012539017602e806109a5310e1908e4f240d2f866dd8ce71a662f848dd8149021e310a9fdc01704094b1689791990be54236962864f0fa21c8c922931b27f6257252cd2ab1309294e52993510c9a1f443be945714b24232a2bc64d0fa21df44cd91af084d3d3e4cd85bb12ba24ec59988ce81773d3c05d5453864a4c72a27c00511b5281e503840ca4870cbc14691a6835306a42aa50478c8e0c8c1ac9047263938be8b98e2f27f11d9e3b385b09d5b026c7564f4786520bdc7a3478d8c2e1e328c2d06f253e42cc8c2516b85ee0a2253ad44922d528f699a8a75147945ae27b916aa08b06d427a83292089461692182ea8d2713cc3494fcb830e3f2a745c1111d15032e0da84f50196461287fc2f721fd29d624e8a74a89b0fe42d845dd869e191c2ee544b89c629b28fcc5bb14d9437606e90dd23f21932a23ca6d04d94e5606e9395291151160fd81e500ca2dfa74fc6311d3e4c6a470c64f0fa21c8c98d932b11c217fc38850f7a16e4c6a807c34906420c620ded0f728c2145c80741ab835606f2951c781254529662fe846f14b110961138424a87f19dc130543b855a00fc1e84905824e24147814d75831a0272683cd071a82082c6ba41a9835206e41bd500b83ca54fa187d39313b2402c18784d4a86f3eb405a811ca3bf17d48ef543389d64a8a389cefd0f9e18ac33287130e22505c0fb94258b7624fa0fbc33b03ed508e9ae927b13e24b0c4e04713a3ee4b4c9098e19241107de77e87cf0e5a1f4439b87cb230610bc31590c7055e53d416781f70b761c4aa0bc5bb1281505627684d0a827166c5f74cc7851a331a104c5c719020824a7f540d8bda31f4950890aa80f399471294fea4af01a492b54038766395a9fdc4a112a94ec61b08ec6a75301cc76a801527514e262e493891f214e7e2d385eca6f7158c2e4937b1f21305e08a8c1687d71724322855f07d50916122939f14751a2e345868d16452a6611393b115314fce2c88138a7e31dc429945e186a21782864c631055e43229f4c08d05320a0c8e147e78c8a175c9f487e6a56f117c8d692b6a7d34e24001490fa7d2243422d890ea7df17247ef8edf0c2251c29f6c21b17f54fa622c8457123147760cd8734a18317741a988eb23ba43029ecca89126a066c50b41d9840a53540ec94a2a7ab17247c885b10c222c2a4c6c3cb13193806700945c94030484783496f940225ba9d7c5d72a1e44948fa8223275d17362e68c0496172c2c7c653c18c6a18cc53b49ad935a29029dfc9dd15253e362e48f8d1fbd4ee64e489eb033623c25faca7914c2418c544447f8c2e158c1de847e96c72d8c5fa800ca6bf2b2c586935f27631844a5153af8a2e0d8a9d4c08b026d4e9e2d985b50ac60ff201dc2ad00760f427c6cf8d0d1d4e9634394c10b614e861bd85b298c7318c57a5393804e0fec2fd538989821a3a9bdd4c107fa1a5404c8fa0a6db18bc3168a76a6972fa49a5536992b6233ca458958a6bf1724a5285eb281a00942a34b0d8b922c343474c03855e0cc4601502ba5e640aa9aec5bb12c54d2e38d8f4ca6934bec81093478cce2a1299fcdc107ce3712939d09929f617aa8a4c3e11b1537be8269149004a37ba6edc9ad0766376a1b3c36707b13ac66eb83e11b95119609884f108ca0fec26a4d53813649ca2b5c56d0ad6354a745d449022e05aa6f7c563267d2c4631b868116221fd26f3c66526b9376e2ce8a5e94b319943338a58998f3a2c7584c639c86128c4cd43e587ca376c6f78de707c6377a1f2cc63198e378c1f28ddc9bdf0fa41ef8dee935b0ecc530499b8b7625524c7c9ad13360ccc19a898ea2930f6c8a4904d0136077299fd3e90b610a064ec93e9050104f601184ef07f604f299ec6670cd227a278dcf1b15094cee9a584d0a66319a44f84c3198ce363c1658d4885d30094a06425784ae0ba46184f439e860e2a992c4f707712fbe2e394ff17de3202732c5c71cc94c862e383ea817b02f48b652fd89e6)) (q (ReplayFast.packedGroup 6 0x29c99c4a258c2e13424fac09705064e824f3c5bb12b9279601c903a934f16ec467499981ba259677c85f50bfe461a0efc56503bd04f622f813c874f185c1d342358cca08d2470c66524051ef62e38aee8d27188c796458f8cce4592210c3331d79032602380c880870cac021437f89be44a21a9c6671d1908fe337823e85d313a47a942c58656382a0dac4e9058904ae31a8b16819702c44f3405d80ba1444065864b02560a7c86a8c8b06fe0d4c1a8900513ea51dc32285a6825701742e4812a835742b44be412b8256017428880cb0c960e1425881ab06922c4c2d341ab89620ca41bf86911dbe0c6430893a505d22c52095c05d0a22032c87084f50652192c0d5812b0cf206d4578860906a6516c21045118b360e1656594a50b920a7c14d82a30bd63b3c1a986911dbe18543048f590a3638fc9af434fa1d2166c9cd8be6837b089c65391e08197032c02e8b37037a0d3c88e8a2506be3f2c79541bd80ba032c0b18b370b92192c0d594d51fc651dc0598f6b037a169a1bec64b0b4d06f62af924a835743540de85d30b9e06ac795945508a2169c1cb41bda1aa0a7c7f194771896113ca2a8ec8836b2bc47ef8edf0c1214442d3935e819701742c481b500ba403c972837d019618c449f8ce1132616ec87340cba5ca0df406592e50e2223840de40cba5ca0df4a0b80cb0c9e0aac3e887d7230e1c8c3ca876501ae2bc4995895f12ba25649b4903b0756282c0d3437d9276259c4b485bb258506f63348940836b0174325858917e61724817812b036a2bc42c784f31d4a4e7c1c2837d0379163e57892130706484c2fc81d90b1d17e647189ab1ea626c22c7d2130b1e233c489891d092e3a7a2c7c58f1ea62554a228a5e8b1f2564a228a76870723c44ed89e3092e4372065d4170c9e0aac3e887232656032a0dac64b00ba04ac2e4902f1276235c03281b50c4e3a941c192b716250e0e2c489670b9207644c3939f03f60e0c5c741b580ba16244b2897d25c225d424b864d0fa21df4aaa935b239104ae2e48bf306923b7c8fa85150a2e108202ec12b00ba192c2cd94770333171c5f3412b833204ac02e81b515164b8c14f8163166e46dc10d806313e2163c49b90fb14c61284329837f0fa20cbc39b8f728b1f2ccc53184b5150a04847ee87390e7a1f4c37887990ca6193c0a785f90a5a1ef20dac05d053e2cdc2c7815c83331a4c02e8163036a066414f81ad1e8e3cac197828306da1f2c2de936f0bdd00ee11382ad287600ec00a8019207620b430c93f3206120b60c78fed07f906d60da805c8b1f0c9c87f858e825704ac4c5471385ee0b9a349c05d053e46da1fbc22707ee553c474843d1b2d163e4a784f5064e3b5c55e91b704b20a0c778836d1fe254a21bdd50d255e301a0ccc163053e0c9c0cc8abd065e0a0c1a6918314e213ec227911e867b16f447442d38c4e4bf2095c05d0256166c2cf94770b8e261a095c05d025606d414f8f46836b057459b412b836a261402e89670256512a0dac05d12ce04ac0da862709e6449ca5e840d11ad06d602e8967025627944ba419989ea06d419381631e5645b41978ef11fe22662095c1f7053e46dc4b4405d80ba04ac9ae898b12c607940cc8a751316298c27382f715ba39347418a8a833304ac4b1898b03ca4d7493d819915164cd45a4419980ba04ac93d81991fd6258c4c581e505a60bdc5c142d3a21e46640578e0d1daa40ec3494199926e262c2b08a6304da4372095c05d033204ac2c7812b0c92158477e87d10e4618ac332833d0b761c4497091f726560a9c2af8f4c82570b4c416864905ee06b47a382e70256501a169c5611dfa1f643d582d30c9225441bd862729fe13cc893844b9c6a3992169c8cf09d61584225893b0c96255463190dc833301740cc82d30b1f43ec2c742d380ba06642c786270ac23bf43e887230c56199430f85bb05a61c4427992e1140a449c969458f8ac23bf43e88723067a16ec53692272a62487450284e712e9144e1a1858a8333192c2d3819886f72574252858f1ce506664a8895f0ac2256493983cb05ee36a202ec05d282601741bd89a70e263bf43e887230c5619940cc85bb1f0e144a0ccc19912ba3bf43e983210c4e19e42af94ff0b8e320427783f51c4a53544ad90270b31269e389837b229e47e477e87d912ba25544a88ad112b10dee1bd87139316149e4e0900b12c50dee293837a889752f4467437b88960dea124ce390491112e77e87d10e4616ec53684e725924c6c4ba437b889624fc4aa84e714da18ac32581f7282e318c57a837b0766515a225cefd0fa21c8c065833da42647e2065c9551276233ca44893e80bb192c5f3935100ba262c4e090f712c50176065805d033329d438940cb80ba032c0cc949885a74b943d64199a6a2135c27b84ef14da109c2dd8a6d1dfa1f643d587cf0e5a38243e887950e46233c4ae893f12be24ec4158f250a0254340fd917f0552036413b833d0b7e0b4c4d3849b0d5606642258536934f301c8218401028640722a1c4a51ce5032e02e8e4900ba12ac06585432845244693e898a8aa33acc08784808197032c4ea454380ba149e2798627224e10343894095927e431c4a0405d80ba02548a3919520261f44391859f12be261c98d89bc812b01749a8908d0129134e7e9904286ff06b4068437b82621834a4184fb0c1e) (q (ReplayFast.packedGroup 6 0x24ac187c91d0dba23c2108c8fb141a25ac50989c90c5e126c32687d10fb21df43ca87ab24ca522c5018a1109de0c3c50c8f9d09f60842187c5030423150c4fd41f7819607dc2878aef0196158477e87cf1c121f443ca81f70cde16ec28791eb12b212e475284ab026a109c22d8507265212dc2de83f50b62185c7cb91ca826b12ac279845f026a414466c8f69061d07de06581f7042216ec2b0866f00ba1ac48e68775157a262c53d82ab0c5e461c32780d70fa24444a2e87370f2a2a1422a8617024212f418583f5043616da3bacabd126d1ac62b0866f09722af40894211a82e2af44f841f78c56032c2b0864f0fb61d3c3e78e090cde16ec0fb821109e61ac42558e2e8d63278c358850713d212ac81546b190d618ac32787d10f2a19bc4a985bd095640ac4f4845b096e0fd42d886171f2e51722fcc7cf1c121f4439b88d7123a23c4a158a3122e6047c3bb8924842318ac06585610c9e1f6c3a787cf1c1219bc2dd81f70a520e0c1998ee522e63c4c3e58175014e09ac21791f10b0a25f44ba90550d6107de2b0805d11f628344a5896b157a143c50c89c9055618bc8c3864f05d2035c3e88a030f2a4444a2e8a1108aa1dd20cbc49b24cd032e0cb805d0b7619bc06581f7042200ec4d3893b12ba2564673819b12f64344213850589f613bc7ce421180ba49542fc859b21d208442828a270ca238345298aab194e1b94545939b1dd62a1a555c9b10dca26ea529c97d0dca2612513c7d10fb21f6c39187370f561d3c513890b155643bc6218331248e34ea485c7db0e9e1f643d58a528a0b495433d89910a0a1944248890b1c160aa47068ca71cb61c843a290ef2226035c0a1903f22a2384272dce090e5a0802653cca714dd38364f5849b13c5382e4be8fd11309242e4d88fd1137514164c8867b0f9e1f6c2828e090e9e39ec88991511c324ee2108c8d71256452c471891d11e21b948b883310fb61d3c10883728bf3017492a864f0f9e1f643ed872d0f561d3c2fc890b144e495432787db0e9e1f643d587d10e6e294c77f8aab2576310e4f5891113c52aae4ca8e7f1515294e4be898b145f24444c24a27936226ec4e089118936438a485c9911cb634042c293b88bf3495446b88e311e254fc198947b04161aba0fbc0cb032e16ec27981f7007624ec49f8959095617e42cd8af50b3a12744af917729fe242c06b92f30a4212022fcd1eb1dfe035c8888b3f084e4d7428391a883ef38340fb45858fa21f6c39187370e9e26ca156c7cf0fb638243a786811db20dca0fbc05d24aa07dc337864f0fa21cdc3ca85850bf2017492a864f0fa21cdc39184f3055a124451383311bfe34eca93821b032a050c2a7891120562c52513c9e3093a290a156d2550c9e1f4439b8723055a3e0c2e48a2f1a76289c0908eff130128be39192550cd6187c4b489e913c649f4154845b01ae1f14a2e85570ecd17e64b389b11382264c7c182ab136e116c09084bd06160fd4517458589e6264472d9183032a50b2282c7db0e9e1f4439b872312ce26cc4c941f78a5211ac46b88e3134e310c01d864f2a7e3bfc47887db005e0cc4864874f2a4e294c1b940cb80ba065c92a85bb0972032c90d8c630ca21f443e787d90fb638243d5874f03ee531c6458a4b14b64c048718a6283ef486c92a866b0c3e24ac471891d12264c041548457126e1f142e48e3d0aae23c49f685b2819719bc2dd81970972382c0658e470b36495432585f903ee14141a7826c8a0b192c32887d10e461cdc1a782ad93e2289c48841f78bf249544c883950ca24dc43ed85bd0bda1d3c2c240cb8972017433781f702262aac73282ad0a0a032a732d2550c9e1f6c3a787cf0e5a1f4439b85f907060cc469d947b06ea050c77f8e4983f6261a089ca6304da044a0fbc4b903ee391e1918be083ef19bc2fc81f707070e0c4b445f992ce17e44c94e0ba4aa24744898c430c9e1f443be935b120d12e64d3899b127627e44ac419780ba49542dd88fb141a26844a58e0b0076272425c8a130dca1f443e787d90f2a38243d5948b1986284450c84ef1f3a13ec2a18196897312e4706c5a3032d12e64b589c90cde193c77f87d101ae1e54a2e911108aa284409084b90fbe13ec1978edf1329382e02e88fb14064b54337929912d5365e33293309a9f1d044b2866701ae345e81f8a8491c3187c49588e3126e23848104ce792ba4d7449f819b25962b1c93180d70a02124481f8426998f3bfc9048964933329b453189991315329e0cd82a90c620cc43ae820d0e49322e4d58b331375318e4c2897512ce3404922863125ea309c93184fb065e3b7c4c54c438b46241a5f0d1b7055a000487642ad81960ab430c801910592d2601d89c8964f118432390050d1e450c28a8ec6964b187c3a3874923be1eb2591cbe90c8e15841af85c91fbe23ac19783611e6e02742f780b304b640ac10d849127c52c5e337862f09361abc74b8e469577191c55d450f856a032e1e882ad20623f9c8db80cb002a062c09c95091fda143c1fc900c95df41f49ae4abd8c8e11842e48bf315792b967f392bd236d2b5e313845f235a4a9255ec35f16461a3a55dc6272a222c32555d1a3275d0fae64094d507d52a9610d93d294eb18c430f87ad0e8e0cd466393ba94d7035ca2e4a59a6f6528a34bc4fb065e1a5a208c5c9159617ac1fa841094a7) (ReplayFast.packedGroup 6 0x4bea8785b70bb2500202fc05f1cf1038e00a812f01c63bb2282c59b17de2f9a168c6130c2e0b4220cc0e9004d0fde1fb8fda882314bc82f4383804a488a1a7cef7152e521a186c13109e2407c28690c2828b05145bb42e983da0172168cb0b294508460908b3483ef2e6c2ba8bd28373373c2ba8d568357547ca6a8c04828b08ac52441358a06246208cc6310d5a032a089c2272385032e02e813501964b9408c81450ac206e4317864f0fb21eac38886690cce2c9408981f70356244453f41ab80ba04d497281190ac2032c0a281ab14da2c940dc862f0c9e1f643d587110cd2044c0fb89f910d6259406b903f0922438c065813525ca04642b081b90c5e1c4433481130c8e41e44f541f78c8e41e4478411380ba04d406592e5023205142b081b90c5e1c443338a6d022624dc1a78a848373032c02e813525ca04640a28561123a2c945378e7f065e29b4a9d8a7a835715844be89851a0218bc24d8fe924e2481433484fb13164a344b441458ac22834509849b1fd248143348a1920fa272208cc13525ca06e408c81ab03ee0844332866714fe2494542819b0936051486b90d08423495497280cb0c3e1f0c3e48b850e2250f497d8e530eda166c52d89bb092243bc15480d704222a2c2e48411097244220fbc1ab023206e492a813525ca032c0fb866505a227e4174830d069e0e0c24e81268707166c906918901ae1f4481d876b075610421a7c66525ca032c6cb8a8b0076066c24d896321a23fbc71b9294861b032c09a92e5037206ac92a811903ee199416889f905d217fc334864f198e1f443ec80d70e461eac81f82c10922290c8e289eb0076417a174d21b1916298c52d8b471c061d3c3ec87ab21c50b46065813525ca49540dc8119035607dc8a588e311c245c433488f11c7a46ea0fbc61f0f862e14a1e92fb1ca6296c97389ba8357046402e81b9026a4b9406581ab18c6261468086650cce43444c58505130104660dc813525ca032c30f8a6f123a26c44be8b330336292c5c58a7b03ee166c08c8a690cce4c5c14694a48233247497280cb09de117c98c866913c600ec4ac80652622035c81f903b221e2a6c08c8aa083ef247492a8a6f13622ccc525819b25ca032c3a0864f198e199c3ec80d714d21eac81f849127ba24120dcc05d026a4b9406588fb141a25ac509943d09361b9459986670cd248343e88a031422272406b876b007640ec4a583ab26e6106209ac2d10372484c8fb813524f6191c56b4135837213ac0fb82d10ac22474317864f242617e4313881323ee04d487641b985a2158429480cb14da0ba40dc862f0e22199c334830d12ca27e406b834f070622bc1378a548707191c2b0910d15ae0e0a1a7ca6d1332532c68b430d93162604886896883731584536861f14f622944be864712ca2c9c06b80dd149612ac88881b909e6472c2408f4b14d2155422a83ab09f6199c2c78445028e4452174c56114da247449b862f0e22199c3348925221a23c20efc2bb03bd0b46168830d00ba0ba435889f909d64954065834f0ece166c87487751f064e6c521859d265e199c54047758a52532c5318a43228e1274a7f92f326911d9e02e85290e82331c33380d70ece2fcc7c18a55167e4cf23b3c9992996353a1a7d2550c9627047c189b70cce0d3c38846b189d6495402e80cb14f626c41548f830b9229a425c866725124d64731849101ae472c525430d85d20b44275805d24aa032c4be898b1f06260433392fb093a25c2174c2d109d607dc065866505d20c34997850f94da166c3328a7513490c363328a6d0b3629d44d842e98cca29b42cd8a7512cd0b4602e81f711ae238c48e82d123ee0ba47c1927a85d347dc90982a9066a444406b917721de396c39042d191c60aa448e92550a52032c108893705a223c4174850f126d0ba63a08667061a2492168c2a90c3e19a48738331073e43f43d69359005e1fc4053872f26720b42108c61f0cca408419a8e5b0fc107de02e896b03ee158402e8a0d0c5e23ec90580cb297a0ba450c864715ae44cc50841f780ba23ec4b5920b019626840fb8a190422252c28782e925862d22287c64b069d12e630b876684230174065920b03ee2864506864b045e0844287859b134225ac47d920b10fa3e0c25c939b140627fc4fd8ddb2729143e02e80cb2416283447d896b13420aa431782e90e22461c33380d72222284225cc4f310fa17242558b3f0fca03b40728f970c264bbc2d8905704562762174ca0325aa4372108c8fb12d6272419682e91d4a280a0fbca0d204212744fd40cb819616ec02e81f7042212e428782b50ac22bbc01d91b71fce486c921450f929638f450c44b980ba158415a84b91dfa1f6c3a78ae50cde269c4ae88f712b112e6506894b14263f9c24d850320d5084606581f700ba19bc2b082110972143c35887750eee18bc4fc864f0fa21f643ed87370f561d3c43588f51216191c02e835f16463f7c52c832f2839242e317864f0fb21eac545819b09364f7452148f5988627c2435c1132436438c52d477793c629ec53786471666066c7ef8a4b065e2c8c770812114d11dd602e866f019615840fb821109723d3c1968abb26b91ac62b0892b123a24dc32385c91fbe1a3c19784fb162d143e46b890b14a512e677e87cf1c1212e42878585277227ac47a89e28a1f25a41998e0a8973)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1840aa9315197605d403d826300665124013822f044607046228d3704421c2413f407b8a5a2bcc60a839107360e846a18d4508da0f7c241807a85ab2ba42018083171e01c46a684311a962bcc60a94a7228a38941fe81551a8635141c88cbb08da0f7c2c3407180c2132c0c682d5294e008c00c856302b23abc0388ff30a7e401477440839a962bcc60a840300c600ac0418cbb01420524285842d1a9a0c0c64984cb031a14847678d4308da0edc62d93390a520b821dbc4cb295604fc19282291f762c548de4303810632ec2858d4d15e630540a4842d1a96152c0c880d50da20c0a06ac6f901a9020e04183a11c4610b2041caf30106350c10e842c810735146a5810518b60f7c2058d4507262bcc60a819515ce2bac243878f081e453404194050daa1d4c1db440f88da1d6c3c884a709c6103c740478fa96a38ec5f8450b95e630546a580a102ea0524296842d033e087437c8d430eb22fc428546f789e60ee2370c39b231e3892362c3e30a9338d46a2442d9a920f34731414781f21e3c65d40f99a8a10c42018ae901f252a42298d4d028e2e3c01980712372057207ccd45032a324c2188af3080652a42298d4d0a9203e45c78033215201ba181caf3182a050c0628d4b1ec21b1206ac4031d9e10c45798c150dc63c3406a8d391e7209f418140d595e63054062816f0dc6049425984031d9e09fc6a880d5051738946a240d582de0154025842d01a909fe13f828b1a7206246a0454b832a2bcc248811c8a172bfc6a24189814e3d120a3c4310a52100c0a38cbb0a96060482e8263031205fc0828c5a8313352c029843100c22bcc0c480a31a7201e484f8d511a8219f428586c59a8608761cd8521207e0f020c4c4830856012c362938f0eb212cc5f885211a85051e029842b00962bcc60a840302ea02840a48f63033e098c37c8ecf0e3e062462d848b280903e65798c150056014c215804b0a5203140bd81470f3a352c2a58cbb014203e47d88f630dee08bc13186e1024a3c342598301043a151c88c8d368f3b2bcc60a80c50856120c3ce84b30a42350c367cbf10d9e3d82472c0c3232d1bd6241848b1c5e352a369c8e501f10f362018fac851f2ba433c41a18dea0a3c0d0400f8eaa1b4c1e6800f01ed39a6154920121dd2bce2018af29ccb101c5c74403817235240568b8f0806398a582c7791609398e2058d429c6f052475f8e90880702e46a480ad08062e3a717c10d18b5100e01c840329de351a122c325056a04c488b831d065e086c1224e13826210a2708c5612305236e84288db1ff91a4e22c80dd0d253836279950a9c0744e45c085b49bb7186418c831129450e7e31186690ce21cfc87381e1073e3dcc146821b21d52d163108b449ba30a7c193839728ee10dc1a280b31f852b7e26c8ade9aaf169c1c24d4f8c6e0cec7ab4d2b8b76188c3e14c6f8c4642d2585cb0b18dd23d63e489688b1737440924513813246e4229438b89661472099c51320de08a494f8321068604cc2d6838b05464174389438b8bde3b341c545138a2604cc1a183f911e904ce1a1858b064241bc11582b529fe28241a1813305ee03ea099d06f056a08a494b929f0b62172c6a781331a5602726a7c34311eb0bdc47a4d2b836e1c4a68bcd2b12c1339e7fa8c8699b3064c8424cc7a8421aba653c671259e1c42084c64305f2042474946dd8dba28a23dfc50314510b3e31b82cf27a21efa645c29103ca3dc23f4c2a903f61fa498d4c7183f6084e98d8291042531b6a4b86dc98c7078402e4c438b9239b22fdc1fb04264c6a0e9c33b160507461908227053e058c7ed8c8323a20e0c01e81d303a217ec7f69152905b0e0c4164c05a0e6384a5e9c55f29fe38d49174b9b8c4625c25c5c0b51f5926ce3a7872b0e7e26ca5c2c323044e3e2a5becf1f1eba17ba5bcc96b03ca252a5bbc5a517dd2c8e4aa81e512e90fde591915114f506f6191834907ee06f2552c603154a17da5b1c7f90db90e961d283d4969303ac89081af1f752d1e075950a966b3da48404b25811a022c1b145818b024262189c31321052c8e8a88f1a830f06140c391fc962f358c1058d24961731b4638424585220912577c0051dc52b5ea6a91d304b52b461d483fc9577475c23e4aab811a3e3a550cb1b299239b254dc42f085a369a54bcf7721321a3a53ac3d71b49294e2b087ca949353ec1ec909922092276148889c94732a4c9df901713dd28c6281891c94574ff49ef8e6c944f2d8c5be83df16f1282685993fd062d04d6280813493cb0f2ca0149a789d249924ccc5bb09d24d6c1d992a2898f131c28f421181ba0844734917a92f712642dd84491025259656887f6923319949a34915806e043451c490b948614045194905926e262c06e8a628b1f18843118974839b07342c748f7844e3f9c1bb832f0ff21a0a3dcc2ab0c6a1394332812108b6422ca4585bd0f2e1e6c3dc873f0aae525247ad1850c922822470c32b2941177619385dc85b7190c31282db05d52296332908690d703bc4f2463986520d3487842e7892a18e2084c2b50686042417348138cca50d23f2cf0519591f2615a8fe68c73115c31c87b28eef11249b5444f889e3ffc2f746ad89de1ab23bac4ad1d251d9e15a83591fcd1ac6323907916191ab622f933a8bf3050c78e444b889653fa2ecc9151455163e9ef90b10bdd) (ReplayFast.packedGroup 6 0x74c4e98889022627ec1cf8a410ba30744953439f822627ec0e989d311120a7c1918227073e0aec641439f873a192c7f385a71ba1044e4b881d313a6044c4d28a43066a0aa41ce8a3f278a1cc41cf87491d390e7e1138323236e320c0f0908f1889044e16c811313f50b660e9813313a5044e16c81d313a60ad452090d902250b6616c8a3f03a6274c15a83230c4a0e7c51b942921da2f841139031250a15fe8e88138873f074c4e983231ece0ad41138fe720620cbc1cf87f90e9e0ddc1b98907051a056c7ed439f9486428479285bd146613142da42d983a60e744e941d392e2049c31185d10afe18940e982d9134a0e7c4fd82f91d261d6c2488ef30e52394c3d586a915ea1f0a354ca43053e45b4a418ed7032a36b4519439f8afe0b644d2864303a61744521833327ee2544195839f294228cc6469519146e288448582fb270a1984514936309221dc456f42d985b21c8477981e10d521d544fd42d98d5227ec52182c903a615fc18081a71c1228a46618a3705fa0b62354c1d30afe1aa452182c903a60c043f987f90e461cdc3a7922d1bfe3c4c0f0910b0dc11aa652191ed09f6416c35441d38afe290c48381d313f626cc3fc86dd0e12269236eca4322021b7451b47099486074c4fd890713661fe42bf91ed09f61d4c39a92370242035c38491c88ea706540cd8a37095e153c73084ed147e280451941d38afe1d4c77987210e5a0aac0e98e9309221dd44838a21036a28a20e9c57f148626940e98b77147d1d4e3a981e10de91d6e0f0875583ca254437ac6c3166d15fe1808a43148215fc2b093c903c2032c5218a41060215fc2b093c903c21bd402e89fa8ea72ed44a846f59486290431583010afe158432787db0e9e1f4439b93c903c20ccc9298f13198e1b8610d828d0de917461808a430dc227ec19985d1148215fc31585610c9e4f2492986af0b0a078410d828d0462241c37ad0eb12a1174652186e113f60ccc85e8f65065652842e846e189ae1b841938f670dc20c045218a410afe18ac2b0864f27921bd43e881e10e6e50740b146e18602290c4a886e109ae189433c83291ec91c262568b2e8dff1efc56346fd84163912089c56114860c8c3e585bd2a5a27ec37e8a3702263e143058ff282270c8c52187cb0b7a18ac32787db0e9e0dcc1468c4b02251bf637f8a428deb290c19d89a512e2158463193c88dc329042bf856103ca4f2236ad477072e10dc86a8aab26de1dbc79585c91ba20db2367cf8913d5177617c85dc8d9b048473590388d8b0d8479b46c18b8e157c2d2940c8c1f183c2f642ff85fe09fa35ac33b2719183ea0792a08c1b037452d45db83c2032a2e9cc250cb630f215fcf4d1e7e3da415f458b9d5212b417e94370c2611f20fbc1f717c9152e2ed8f828a9340148794541a13a16c229ec5c717a5142e2e990050a3653da253c0dd1689120e2458e36885b0ecc51442e785520b9a207c3b30b89100e1e5849528050fbe95085ea879b145c1af8fce877718cc8af43b789d6507a1d0d40b243d0e6e4b181e513150e4668b8adc86b746ec82f819b16f10c0e27490dc85ab04c42789009263e3f64307800111d61834a49835b1dde495c2f742958c6a140c22b84930cca1884843875f10261f8c6f386b502e602a43c5842304ee2bb4247428f92ca4c02145d3a71aa623a213fc1fb00c10876a0586a31e71083e2838a10833f03744954191809e005401a816f97fa04720aecf0119e9051e1998a5281f3188c10740d589e2384a066c291066a457a041c41d154101ee27a80ca80e30184a5c92d680c30f340308d4280df03848c68a2280c301846a386c31cc9018671a806f171e020c65d842d01f20182037c083197601c46a480a900f610ec037407b8a9201ec0308ae902ba512419580cd0a7a19e2066d449045e05740a0803300e2352420f804b00f6020c65d80a915e630541708c9306820154062816f09e2147c0c98d411d8a34dc2d690a31aa234e413b829480f7020c65d80711a9202a4037cd4d02ea14bc037807b033d01be2a4806f1a861be43ac8d4d0dea303a041c11700c101be0378b8f085a01c60308e350862051a037c03f080601bc7d4839b2a320eea030caf301062e3c01980cd00c21b846a1406185aa050406683a10872018464980711a9a05ec5798c15018a352c7b086cd0d82162a066c083171e00cc201806f00e235346a58d4509062bcc60a8061192603140a086cf1a8608746a486c5145101c60418b8f2892020c5c7803300e2350c0418b8f080601bc0a080d51976057c06640d595e630546a58061192603147b086d102de15046a480d50322152a066c32b051d01c60418b8f08062ba47d494e71c3e3f1a030c083171e100c13f8d4d00c205047db91a080c301c46a48d4b04fe353421d84cb228a350c5798c1500c2316c0618f610d9a1d54a58828a80c3020c5c7803304fe3534265813f019a06340308403289243cc8028f3284ff01c46a48083171e352c295827f05aa055465d81750152067c37e87790d8a1f7216ac08302ba2e3a13fc08300f62e3a038c083171e01c403dc14102b901c616a84cd15d2100c0418b8f00e201ec1f7815c80f70b542628af3207e100c0418b8f1a963054767807b00de46645e58f3d002a350c065813708da245c1918f6680f70b54574840301062e3c0388d4d1a96)) (q (ReplayFast.packedGroup 6 0x18321a6c05300ae2e72057c0af225e259476a4073a9060154029805700e62e749d48c9680e7520c70b8073012e0d344e594e880e7385c02a805300e64f3407d89cb026e53a45af9199286101ce02a805329c2392c2338017026e01cc5af415380da054c32d811722d90b6602a805311720b6442384c910da47a439d873d0eda1bc4258881509ca321c0a8889701ae40ec385862709de000c417470b875601643b844c986420d2426488a70e162054098939d1fb20c6c2d686908e17211c02a80532a22225c06e927f190d0b6602886250c7e0b64a4187fd0ff620642ee8833138a1c2c41a49c589ca01540298057055e0c2c39e86f1029e065457047fb8c4a520c3fe863f00b23aa441e883b133220e216cc7fb138a275427289d513ea274c31f8ea900aa014c43080dd190e39bc16c49f58c7e1c2a4eac63f13a62004385c2fd0e15274e8f482ab0e72394c99547fb8c7e1894028948313a627543fd49d39d56139402a805313ea05444e986ee93eb18fc02880dd1042275617e83272181274e3bf8e5300da124402890ef05861814238884f0bba208216cc63f05fa1c2c42f886105b2218a45cc05500a622e44c289c5101a274c413832709d6544452d80dd190e227c44186ef0efe0b624e9c985138a2034036849103ca3aac02a8053229e296c06e8c87247e1bba4e2c6252905269643a887f0a9621da4bfc5030a8510a6214903a92e312940d349659d720e321a5c34b1389255e11281ee92a313ac9ac492d89ee189c25a829f224e24b249cca1f04b124b6a1c9190844b00942b28225102524264df8a8915062a4c6a789ee902716cc76085b68ed335e46c683711995183614285ee8ba32ac433c415f82be42ea2c5c48100723fea144cb55090e2f420e7c9310a06204a0ddc1e52a7a2504a4f8954830b349468f83dd1a5905be485897c80db0bf403640bb84c200dc0e7406d80da25f40c2866300da06ec33086111a2a3a4c05d89850a0605bc4b3811303f60f2c24c8d631eee359a0c2c06d1c5a262a0b7c5831bfa16ca036c66112a238b47499103030a07b408980bb03763a4c0b7905f19c20794036849912b105be33180bb037605bc2cd8d151c5a3a4c14482a903f6552a144c113136227044dd83cb0a0612646928f771a610616193828922da17440c293e906d90e1e194938685b3125495441bb9a2a3a4c4de81bb05b202ec0b786611a2a38b45438a771522140c1c38db91c664144908918a870f29dc54382e58932044a16ccd1505b2257c0dd82d903da345405d8a8703ca044c687849914ed0b6619382d8837734544c3416f837634544c382e503763454716816f12a2162a0b7c2e502de34540dd8a5e82df02ec172816f0376345406e895112121ddc1c3458b9272037453243878c1a24b20b7c1bb01ae34541c3816f14990e1e68a81bb12fe03744a8891e85cb035c0b742d99f5e2e2c1c741bb9a2a198c74981bb0b0637f4102801700424bba0ddc27f0b15064658d91d3070d01b668a8e9303f6018458d8207040a474c0468017071a1da41c38fad1c4e49ac0368bbc817738b474981bb05b213b417290bb017606424a8ce93065206b49c3838f016e06422c5ce9312ce035c4a8816f8cc2184c23e8f3f08f619dc2c5810502dd254674989ab1d2626c44a88e930226037447189d50eee26ea4a8ce2d1d2627021c4c96701ba238a0b7ce9302de0e22494ca7b13c60ccc506491794f228e4541490b83ca2562443c113094a221a483c64706464c7c1ac931d251a0634a2786909113127453d4887a5d6044a409c4fd1251135622f903b165a13523f5d005013a1a4413e85ee8fbb14bc63447cd85524e0c19a916104160b3a3dfcef313d51e7615487eb21dd17e62fc90408dab1584327421192ae08420a9d1690da904f60f68d0a81db13943c287830efa1bcc3f187a702a5039607680e5027a4f849a54429864a13dc098842926cd1e467d6848108fa19dc91546938cce1a4a3c6cf2321dd033631b80cc831305cc0c4478ba39e2b5a3bbc3b30eed1aa630886a88ef30ae47a84093812627d23bac32b24ad1dc62dd94328edf152c8bc475f8a962a8a3adc4db1f351d5626d94408ea705dca76471189ee2d1a189c18b062504ee8be813a8e13014c75d46ff89463d02345c5170d151b861948f428dbb199c559455182361542354c60b0f191a161958a708a1f13a49ca439f81ba116409089fd26ae286a16cc4af220215542a78e2720d200548f7423d89ca08ec11e9312852b178c577868e83a701141de41278c3e329a089c1130a1e074c3e68127052a1cac57a8670852b25c414a89a502261a1214ac29505b227ea14ac39f0226290c28781d31442221c57a86a9146e0a5451446a9873e2694521850f03a61f34089812715ea1eb43e886a922022902354c5611df90e7e287811315ea0e7a287c1d309ce28821cfca43066a044c4a881d30f9a049c96f41d394860e7c4fd86a9134a0cd431b811303a6241c7b2850f14821b7437f8a368dbb2bd427984a9173608d2287c1d31eca044c57a8a43073e27ec354850e83a7074c0c189d28d531aa47fc8a408d5315845218efd0fa618ac30f811312a2189c0e989d3024e2bd41db87111b9a241c2718a33064a43b451b439f83a6274c1908ea5022625444b88af51736049c51b84e30ce21cac16c8e588227) (ReplayFast.packedGroup 6 0x189402c805300ae2e8c22e800923fa39b48a085ab2149002631f805300b2015c5d1845d0c4a5384141818b062a17247d040078c4a0164029805705aa2384258842d00462e8c22e800723fa4ac4a04831301a62dc2003c09905aa008c22e805300b2015c5d184b1000e2f0c9f58b2a800f0164011805305aa001c5ee88e1096210b42218bd8800f0b540298059004612c422e84331786238409f8b4f085a2f6418d848b179a426402980590012001c03e807f0ace16345c982cb1f3e07f204cc8e109620b54011842d2452014c02c809b08ba04fc5a78bd924be2f0c04c844105122f3204cc05900a62f642218bdc804710b425888e105aa18940298023013602649a6843d08720da412e82d7027e420c8df85af0c3a190c32084c9117a37f42b6834c804710b425888e105aa18940118bcf04ba0f3c31f91fd06262b421e7cbcf00a6015c2198b9f00ae014c5e7813f16962e947128ba10513122c18d425d85aa2f3c21684b106564ac41448f1904b90a2602982d500ae2ea421692b1174a12c44708443173d008e21684b111c20b5402985ad2562008c321864106ca22f48268dfd05ae0d3409f828885af10b495884b111c20b5402a805316da2dbc2218b60804716b401142898ada1322011c42d256212c447082d5065618940298e25228a0ff4568802305ae04fca0484c9063615b45548b5517a22f241448489081a0f3c43b440d80b2138c20687a50a660f7423388b308123872233d0f908ce22022b6c31b00a6110c5ea848b16ad13260298bc517822d34245889f1152140444d42d7885a4ac425888e105aa01540298b6d16de110c5b082d716bd110e33e831b117613f4459442d91c20b5402a805300ae10b40c6819308ba2d742d68e6d0a3910b647084b105aa4ddc719862508ba3abc84191410042187428f805300b2026c221843f0abe10b445e44b185aa014c02c84b100ae089c5d144b1844e238416a8bcf0252134c258831309924d346a944d380a6015c17d8b9c899318945688fdb0c8618fc9de44b187a223a42d4882c885b3ee41018b9287f307dc42443cf91760ccc4f5431b90e622a4199886285ab238416a805500b221a4456884323d21cf4a8c87991f9a224a16ac2d5079d0af68188227057a0c6c1ae854885ab0cac16a8a98879f0f3c1959519294210b446488b710f640c415a83f8885b0caca50951900aa0164216886f116622647e6879b0e7e12368f48848885b0caca509519085a22b4233c05500b240743cd873f08ce11d642e91e9106d119e02a8059203a1e6c39f805720722184794885e885b015402c805710ee22ac4f58a5b24a240e2209c507113d103602a80571dba103443a88b320722192206cedd1cce015402c8057203a12f480a886e87f3015442b8893241e22b21e7c15b07850b6664682d8869b2e645f1857517a10b660058843279e0c94880840d20b613ec16c89d310d10b6602a805900ae207c4108823103a206c8f4863d0e7a4f6c3cc88311f9a152c41241f3903618dc9ed415390ba212c9b0886e8017002c4618081895e01b203ace1b1f9901ce7e68793190d002e028805500b2014c03988b702a622c416c88971f9a1e5c3cd8e530de60d34436832100160d244e7884710b2321c40a931b03e620ba005c073116e054c46588a7116e01cc0a983f900b2015445882d9112e3f343ca87a70f361bcc3cb87890efe116426c836f00ea002c040807d00a6124c84586352476459c9129041091a4c3c1ee8847190e067437c87590e3e0f3c3e3857116750d3602c805500e622dc0a988b105b2225c7e6879b0e7e0d321fcc073116e054c45884fd114d0d368f4884685b301cc45b81531162015402c805321f6205416c837f08b6229a16cc8b700e6054c4588059032a0b646fd88a685b301cc45b815305b2232c42387970f36394c39f91e910da0d24389885926363cac41742d980e622dc0a988471162015402c901d0a021e5c3cd87991ca61cfc3fb91e910da04cc42c863728a219fc19785bd11d24c6c417429b8f02104a0fbd03323d1054e036805105fa12b40a9883f1136220444781f7268221948f487390efe4d6a0fbc06d095a223c440889b0eee22ca0a9c06d095a124402a80591086054c446842d149d054e02882fd00da12b4057879b0e7e47a4434934106421e543d3914f092201540a9889909a64e320a9c4fd08b6014417e806d095a02bc3cd873f23d221a49a083210de61e5c3c4914f092201540298c87272e22f474c880511164e449c340af80aa01647e68dfb111901ce02a805305b2230c312806d00e62614256889f1106296ca41880d190e39bc9ad407380e6189405792a72906054c40b88090eee20120a9c4f109de201a057c3212a2202bc44984e500da124402a805301ba321c377877f08ea418c21640af909220ec41e8777107101ce312948302a601cc8b4829b272e197c05788bd1bde184463e8207069a0fe445e805500a6015c0fb846716b62e3477885ad20ca17aa14dd1690c4a520c036805500a6015c32c8bef1e0222f46f792c5069a07dc2338b5b171a133414d41f7917a0d340298057174e16b40fb446780a615b42b78bd50b5a2e821a6c05900a62f6c5c9407382a61894036865b0caa520c02a805300e602bc1a6829b16be119c30b8ef1099a52dc2d885e507190a6ea74829b1556))) (q (q (ReplayFast.packedGroup 6 0x76c426884f1fae0374377877f20c621420adc159000e2004191951102b508b680481dba63e130c946415b800e026440b854b101a01640298807101220149ad83b308920a6a0acc1530132230c0ad815903b622ec82780d707f1076e2a58985261607da0acc15b00aa014c0ed854b130a056452d41db81320154029889903b61cf437881fd990e21220edc0990919056e04c815b1186015402980571fae3f543758edd23d20c2419781db107621240f9cfd70de61ebc8fe84fb107a124c88d41db91863fe4419415b8966230c003800b00aa014c4d2880309ca20dc8f4873d0de2321c0a8930b10e1056667391e8813302640abc00b10f5026604c88c300aa015c0a98fd70dd6382476e903910d21894804839d117a18cc0aa8619056a3fcc2de925910ad055611390311fce13141978c010b69054e0038810827f001c191813f02a6200403f88090e7e2d8a0a9c8c30016015402b8fd70dd61bcc7048edd0f5e40e443185030d064c0488d815b09263fe4430413f9186001c005805500a6200c41b885d10e647a439e873f0de21fe46438683198621c47fc815a8133230c3128007001601540298099100621dc276900910ba20dc8f4873d0de2321c438904f01ae034e27581508133230c04c8323116e026e2768f66813321a402a805720721cf43788843000e204402a8053190e230c00388b7112612bc815407f800e002c02a8057100240e4401407589e64f9c2558e0d28ba2f2c290854f1f6a1172011cf351d49002626e84bc800f230c005805905b2001c0048099004622ac41285bb0306223c179888080470024011800700aa0164333807f09b2060c03a862301a6206c04d884e80eb199c02a8059103220ec2dd807481a70024003802300fe13640c1866701a620842dd80f881a7188c03f84d90cce015402c8fcd0f321f8c2dd882a80ff015402c882710aa26140c1807f14b5026e2dd924c80fb0aa4507403d866a015402c901d1df65142011c0990012189432182b5007a01f404d80230752034a011c05900a6008c17d8bb880470024011832502b1008e02a80590046026c3128009056a190c1d4807d013200f4069c5af08d24b7204dc009007a001c02a805900a60054096809b0c2e0bec6528b5f0b5a383c09f409b825a1de203ec07d001100f6004800701320bec15a8325063a514c321862500b2014c02b8d6d173a0ea45c081551ae200f467c854703b6209c0f28984807b015c0298b9d007a383c0ed88bb082622aa04cc7d5001101fe7e687971ca64c6a03ec32509ee3d9a004c00900fe0bec02a805900a62ee403e8ca480470bec652400980fe002402a805900a60d9404c802310de212c19a809a8047002403f809906ca189402a805900a6034c42d83311952008c5e140d3801201fc04c836500aa01640298333013732a403e8bc28133015442e887f10ee21343e0873f0ff2330c439407f80aa026427d809b00fe034c42e884d0f823c4465940d3800e026427d809b00fe034c004815300aa015c9ed863710ad034e02a805703e6207203fc009013213ec00380d300fe07f2069c007103e217402a8057045901fe04d800700fe385c00480990876034c3a381571475034e02a80570e6e40e4434409b800e01fc70b8009013210ec43f883110de026c0698157865e1b7cab040d380aa015c747409b90de20c443f805510b60cc4a6d87370e8e28ea03fc009000e055c003805500ae01fc40f822d10b901fe0048099237a015402b809b00fe0d944258335193101fe02a805700fd026e27d805500ae4f6c19986330c6e18d464c836503260da41438c9719220b745b38c468133015c06980990136014c03e8ba484bb0bec6b8422d9cee20da0fec05500ae207c40e883127b618d4411409981a6026464088bc83b727cc6b7415b909a0ccc4254157906221bc02a80571cee212204cc56701a6026c0048007209a055c04c815b115201f45d083cb1115056e02a80570a0618cc43191fb10e505660ad8f6682af034c04d80090ace413403e805300ae2e842ba8b8d02ae3c2c5cf415789a619f443f886f0662216a069c0d3086202e422940d38b5e026c00385ad0c4a50c42f585ef045a008401283a10d46397c9e391bf02ae076c32186550cae040408e409b813616b404d800700aa014c2d780d316da07f409f40d38136001c70b80d302b209e495041598bda0154029815903fa2d6412e8b6b0a5a22da12ec05500a6196c5af41fd88623b4a0acc0070c4a015402986c10fda22f48268b5b16de15d45b240d3813616bc003805500a6034c5b4813f8bde50c479040d3813616bc00388b700aa014c29785ef28623c8472f8b588137015402b8ca1013604fc64f862501a622da09fc431274e16cc2788a2481a72f3c02a80570a5e1fb463f409b80aa015c650843d0b7a2f3c00480070c4a015402b87ed18fe02642978ed3193d026602a805710ee22ec4f591fb0c661b0445e40099e1218fc0048fde80ff0bec64b40098012001c03f80990d1a015c02a8ca30b66015402b855f0aca22f48268c9b0aea4ff46484099a69a18fc31285ad1cda064c26394e080ff002431f80070c4a01fc2d692b11cda0c54a70407f801201f417091fd28d2062c26983628013001c31280090046310c003805500b2015c64e82830b92077203ec625004705649ff40098c7e) (ReplayFast.packedGroup 6 0x3eb46cf80e71b6a05440a9c3df02250546a548dba829f3eb46cf86c3177e039c6da8431080e36ba09fc7590e3e2fc46dd810d11ca31aa073cfad1b3e1b0c97b40d3aa8232c2057c6c302222efc8498f7b1851026606e949f20c6265c615878480ff146428d8e4e80eb4fbc91040598d9e261202bc5192135015654381fb1375014ea4e82c680a310d46ba403d9526152c544400ba50a4ba457291d1170900263108f78800f199444e4005800a001c3e88008800f001c00280098226228c24e9188800f210c39b800b00ae1e543918717000e014c02881e1058e0b0406b8605207600f402a805900122092028c053000a015c3ca8723019613dc92e8075064a014481d813108ca03bc073934502d2009a029c007000a015c31383ab00fe032c3b5805900a620ac2dd84172852138c45b407f8e2e078401e882a800f015c1919511000e001402b87db0e9e1c8c03f81e115ca032c30d82a70c320b0c212869e80ff1c8c3ca82c10c0a01d602a8059001222b2039c32f2a75015e3b58717000a187c02c805300ae224c2738073105616ec12384150f5a0a34222866521722322039c8431126016402a87951f9a1cdc3768053190e22b400580d5102100f602980571955001e01e8005000e18c442b4007800e00143278eeb0b362fbc45e403d800a001c2b0803d0c5e228a01ec64f0009001e43d87d10e6e001c0f08723007a04cc005403d90ae4aac421400b908647a4434400780ba0016005887b000e0014415400780fe0a440398153000e0154029805704861c6438e8e530de23f5c04d81950132321c01e82c710aa213c06b911100e9026e36b874b1e2902660a9829100a6015c121871d0de23f5c36b874b0e2a399c039800700aa01640ca89851066075c424854b107e04fc7e68151013620ea039c07300ff07944214073800a07b44618005000e014c17d8ee7170500f6154805300ae0a440f2821e800b001c02c8099007a01fc0398005101620343fe88091bf61e5c3cd8e530e7e47a440089070ffe4aac0f0803a800b00f4461807300fe026400580af01a622ac43a8fd703361bbc37586f11ca63b743a691e910ca241c42990ef06ea035c19784ad23fa4e2c002879081a7002c43d803d00fe230c45b84df00aa01647eb819b0dd61bc4733874d26ea12ea057c05500b2014c41f8837130a20f40cd845b06fd01ce03f8099000e002c02a805900a601cc41f88370ffa261441d845903360dfa039c15300fe00f404c800b01a6241c05780dd00e607dc43240d382a601fc04c800b01a602be4478a5b10e202bc3c98fd681a701540298c8700e61bbc4298e53291101ce02a805900a601ca03fc099000e01fc09f80d3029e202c26d8806829f137c274888e827f20fc26f87fc81a70144461803d0c7e01fc26b84a91e9613ec04c8625000e034c804880109be2192069c8c3000e002c02a805923d207dc39e80d70f322b0422a84bf101621d40a58735027d01fe461803d0c7e0264312800700a2015402c805300fe13cc25490091e9613ec069879b0976202c41f886523d207dc39e80d70de2053c0ca807481a701fc461862509e6402404c800700160154379873f08ea034c8f48d3b220220ca069c05500a620040a78151032a026a03fc05500b201fc37786eb1ca6399c06988c30132001c405883f111e0374877813fa202214a03fc099000e0154029813f00fe202c41f8c87111d04fe003800b00aa014c4018837190e21c203fc0071022015402c807f01a73f3425e845b111901fe461910111261e6c39f803d013201540298057190e20cc6ff8a99106900f604c800700aa0164029807f1166205c01e88991f9a1e6c37981fc807b00f403f88bb000e205c04c88b309be015402c80531152116c25e837f0f36065437981510137035c03a407f807a22dc04c88ad00fe228c461800b10f6015402c903d0f321fdc283845b09be015c36691ed271a422c19785bd11d24404425407f800e00f440680d30f32026c03f40d38132001c069880a80ff001c3ff800b1006026439e87f700fe496411385bd0515034e02a8059207a202204dd101118500f604c88c3000e002c02a805900ae14a404d8803102e202c09f901d0a0200f43cd87ff0e7e01fc15a82271fce380c12e409b8016026402a805900a6026c459887f03360dfc22d88a88137015402c81571fae1bac733901d115a026604c809b1092026c0ac88c3000e002c2a587fd106a20dc4c283231fae066ca8886f110761d347fb81f281370564005805500a6056c0ed809b10ba0c8ca888871190e037467e409b82b6034c461809b03b60564312800b00aa01647eb819b0dde1bcc3788e530f5e1d3487792ab29120de41ba80d703c20a3419791fd09f6446c248903f10c20c8c8048261098613040df8c8881a7230c04d854b03b6056c02a8053045a1ca43788c8714b64c2c069422d8a9643bca44930b14b5026e0ed815b0132230c005887f045a026c45d422d9fae1bbc72990ef2912035c984889883b702640ed815910de0c8c005887f02b6026c45d8fd72a221bbc44c877f01ba418c454409b82b2026443783230136230a0edc159118618942a581db13d62154191822c83b7230c0ac862503b613bc8048ff91095076e0ad81590016076c42e88611fae0374377877f20c6218a0edc15b1186189400583232012)) (q (ReplayFast.packedGroup 6 0x18240da91b9123a4b544d889e301ba3a1a1a4c2e7052e0264314854b0ca21f443be837c85cf18fc04c854b14ae191430885c90b62413432394a31bfa0d245478297034e26b41dc83cb1ab62c1c6f0857305cd0d46786955c869318fc53c42e7937e0b9c53c42978c7e298404c854b0c7e25dc32386290c120e5432887d10fa61c8c4d5897514aa4aac6e681e1133601ec70f80ca81330a5c04c8059069218a432887d10e46191c501835113564aac0f08a4b0f2a296c30880cb0b92528c2d8821b07ea2fec6fd89db1fb229521a8c9750693026414b914f0c7e25dc1a4837f06a2016422b8647250e26c45378a0d166645c448e8fd906d10dfe32380590c5218444c294a3043626044b3896b0ca22fec3ec87db12d21eac3a78fd921c6235a1a8c63f12ee453c14b80990c8e0d243148351298e19443e887230efa0df41bf8fd906d248b21bfc0cb2522238a1bed091034d0da60f080cb0c8e1844a51821b0c5219443e8860922aa0cac1b481e512810da65fd942518dd0d4632380592686191c02c86090e461df423880dd142223ec2788fd91c3e2de4916434988b2191c02c86290c2219443e887d30efa1e54237847106920da4308835112fa17242a0435188b203741a84369941a13f48918dfa86a3191c30885c90b620fd425e84b71bf613ec4d884ff1d863b7c15493aa869312cc02c89bb14263734a5189e704362a645fd89ea836b184430a81b48133026414ec63f131106d67f386891fe5026631f8977229e0a5c53080991c7a18fc32389bf055229e468b89611c8606d498d89351ca63f646e68a82813318fc3238a79151202644f7829d1a2e390c873429d8c7e24d453c8a890c123cd48aa8a8309fa2a0c59c81a6852f18fc50e41f1852e19142eb85b9070244942f081f0809b35ac0268deb17550a5e1c285a70c7e3f942e491d51cda4ac48748351212a07c67e290b883a7199ca5f41b78186091a068c167226205aa03fd1d100b901d682f831c80b30ba4a3c837d00ea44942f0864500b21ef203ad51706f901660db80d103a612d402c868703e2032a02cc54b110e06dc0e98be900fe0a748ea9255096a01d42a5829720be016214ec59b0bd90a5e068854b25ca06dc8ea92550c9a1f643d581d317d201fc27d8533088a42e20e9c0d1036e13ec03a854b229e032c28881e105d2162492a921b00b249c432681950fb23cac3d5868d291906c60e9903a81a313c419481b70a36146406882e921aa488480294550d2103460db81b1052e034434684f10a96520c30585b105c230ec1744297853a0ba20dbc64b224a355a03ac2e906420d2473a8075266e146c28c8691052e455c0db850a839f2c2c53b81b91ab104d60e78931026a24821b1c11b12290d362f6869127321a3a18ec7bf13090c6e28d928a862b450c36285ee825712640954313866a0aa43a7872b0d660dcc37e92aa801316ec004430da63641c478a41278ac2049a0dcc56b03710516192814485e7237c47c88cd11a6041448f42ed82e609a40c486fb03f90b761f785ec85b303943ed874f0fa21df4391856105d207b4065832513a2007c88b832f05ba253416c893b145a44d406b8195058e0e6c3f784fb06190b760f680cb022603943e8877d0dfe16ec591824514050b664a2894726b6250a16bc0e50fa2158430f87ad14da4d1a16ac4a514b5039607285610daa18bc77e8a7a81cb039483e82d481cb1584329864b143a158432982d717e641f424886d50c5a18a42ec844b07a65464072903e85af15843298efd14790b563258abd17e62c9c57884510b4e469214dc1ed01950a2e1cb945f28ed049e09385f50bfe3b6a002c0051ed90a260028aec850f00147b1427f800a1b22132c0050d49032600280c884bb001434e4247800a467a121c005227508ee00286a6846f00148534233800a3b2a116c0050d55021e002808680230014008421f800a1a62107c0050d9507f600286c683ef001435041f3800a1c0a044c0891f59076e2af9320837f083c50c415f84a2057a0d0c32b09e24554910860b233a1a3a0ceca93126a2a2413289ee831b12b40364187831606348fe415b8c7e061c28b85530cb64eda05dc6c30175055e0ab936f095e145c8c085e32561055e0ad80b902ad056e31f945b095e11448c085e90bc639b48428b7d02b31b0c12d415788a63b8c9144151a912037491e414f841635e209fc0610cb63592082c5a118e1040e0d38a8481cf26dc13f8a808183193c3e887231de623b403389d6815f15fc94f406781ba2ccc16382ed216d01366b58233046e33ea007c067001e02e43618e352795003e6d48067017236d420f80b5199e02dc6bf809f0d8601340578dbb0a620f8c073810318d6121c0608171001e0682073cccf177e30a40828fbf160a1afa057c00500ce013405c8db5083e012c05a8ccf016e35fc04f86c3177e04340888c6b185205c40738dbd020a02bc7e08fbf06de0dc416486b71b261d44777826b1b7d04166bf8bbf045e08ec6b98f271a25039e0b8852f0905019e00286c3177e013c7688fad006a344c6cf8c2901ce36f40a78da9085604fc35d86f9020a36ec086811718d631446678df70186122c05080671f7e06743558d7f045e0dbc13182a4820b0e4c23683df0f1e161c6358105199d053e0278019029e0f52073c04f0032039c7ba8da881cf) (q (ReplayFast.packedGroup 6 0x12416640a3866a192c2b380f5051a028c3e585bd273d03d619a86310d5e028e2b3906c80f3245c49a400181ea01e4087953702260af424880011c4e042c3618029022a05ac56d8a9d04f62afc5578acd014614a40cc8149267105ae33a80f5021e00043618673022a05aca9b82610c4a032c68b40f582260af415d8afb01ea2be41ef8eb315ed03d615d80f515f50aee08982bd07c60fa457c82bb15ed0af603c80b91e3e000433986750d86013c13080350692046c08a82bd15c62a9c16f8ad28693000433a82610ce62bf456e85d1153e045c56782df82d654e215ec11b021e2ada15dc627077d0a961f48112853b0f8c089427baa662b8a0ccc4952a4501e600085ef0b8e00042f986250b4d000603c80010c4a066203cc0010bca000413d86b921d22c6456482bb057a38c403c427b8c16182413d829d264e0064715429d8bca000213dc0010c4a42642d38b190bce0af2000c1130c4a00042d38be7016e3ebc0278b0f00320f5c58c83df11f9000616f860b0c1217a4000827b0b3207b431280b71f5e1b0c027801907aa1af4a0582e91a2d09ee000827b016e2b2415282e905ee0a7216fc60b05be4b1a15ec1130c4e2c841ee899c85770bdc580429d8c4a07b41c84251a6ba1eb20d9c111022e1b0c4ef41a7a0b613ec3e6412d835a45b2034c06900d61f2415a8df320623fb4096871a834b38d4598855f163d05a6199834e80170c8c15a82270015059e0e89126827b04f404c80d114c2059c7538a0282cf04f40688a61095e04f40688a61034e398452f875f12ea25540829101135504f652d81a723fe292c09e89ab01a2298444a80990106107452f8a9703f616841e5813f827e358a09ec0d114c2225404c936505f6169471681a714962a5c1af8a5f079604f4685838321560d8a09ec97501a229849b285a505f6026454b8a5f034e292c1e5813d208e276c1558a5b112a163c7ef85c906c231146d58a2b00c2082c2b98d7906a63cdc4758a54827b2c8c09e40d18c96034404c85c917e6169c1a640d182ce03943ed874f0fb21eac06881a705aa015c02c81a502d2261446b90e312d5069602c80d105aa015c52d8a0321c6244a0b4c0d102ce03943e8872300ae069c16a914f248203740b488cf0ece068647881938bb63bca0b4c0e50fa21df437f416780ae03440b38169135626ec1c4929282d3059c02b80d1034e0b542ed917082cf016402b80d1034e0b544c28d0112ce25d44b58631184e1a5c97a40b38bb648b2058c2bb02d1016e192805b00d201ac15e812d0252152202bc0b100b202642e48fdf0d1e015c7c68283162a016406880b117e602642e4834d0b363f7c02b8f8d05063204918864f0fb21eac3e887230d1e064c84490b9088a50bc27d914f09e2486c70f853300e9015e04c85c90d1e3f7c0c98bf327660c940d084f1026223ac04e805721723f14059816680af13c402b8b1c834302c40d080992766016406880990b921a3c27d8bf3069a166c7ef832f229e187c3de92310366193c3ec87d30f5606942508533088a42e414691a712962844333941e834b187c4f38dcd14fd068606a8a988163026406880b10342172434784fb1fbe0cbc07287db0e9e1f643d5914f00b2069452d8a0306e60a3485c844512e214ca0d0cfdf06c22fcc2e4835f09e223ac0d0809d0eea0c520d2d07d01323f7c197835f01ca1f4439b80d100b2296410d81a5094226147b989ea834b41f405880990b921a3c27d8fdf06c20d7c07287d90f561f4439180d1229e069422284350a661a140f0831c834b41f402c835f14b2069404c85c90d1e3f7c1978bf301ca1f443be856101a2453c85c8315051a094421d91a713fe2f5c23741a58132172434784fb20fa2fcc1a680e50fb21eac068914f0c960a744f584a10a66111418a95150b4d02c604c85c90d1e13ec83e8fdf06c22fcc1af80e50fb21eac3e8877d0ac203448a7861f03ba10ec04e8349034a1eb426586690bea17f44f589db139a49c42388533032a035c2228161016242e21a4c0d120fa02647ef8361065e1724347835f01ca1f643d58561229e266c2e481dd0876016427d851f0996279c25085330a6a11140ca90b9051a3c848d3816101ae27244b5949f14190a76334829c85ab128c16a429d81ca1f448a7934e8367187c32783690fa1069607287d10c3e0d22068c29d013206cc07287d101a20d7c230809928b613d419586852372434c00081a5013a1754034869a8367516c27a854b00b217247ef868f274e145c83a88db03662c946258325163903462a5861f01a2224496d886723d61eb2068c35f08c20264a2d829d09ea152c80381a5013a0f3483e90b90d6202c433a80d086d3266c91387ad0cce29521a4d33d0f590a76065829d03d90b9e2cd8aca801f046c007429d8a9602647ef945b17e6172434785170d162c540469084852f238c4fc89b081331844323829705ce0a7404c81b500b225ac4b3897d12d2125c8728bfa813318442e485b107ea528c10d809905ce0a7402c82970c8e18240d3896d069250a44b5896717f625a21a4c8d712fa266449d429d853a0b9e17382970132152c31f89770c8e1914314867b0692128c24b810314ee199c26d845906d2125c4ac89b10b7646c4154874126b21f842ac855b0ad2037c06d872d04c90da617382970692125c02c80990c8e) (ReplayFast.packedGroup 6 0x260403789b70106014c0c18053010603ac02b84ad008627a4728895a8107040c53f80832606052c3e680828207052c0418057034e014a041c14b00ae014c0818a55010629fc257905b1cc229a427d8a81244e18f42014083950a040c0a582a90106256c0828a0f220e2a02041c05714aa22bc16481570772020c20e83b308924b046ae414b80de26da0a3c06907a1049615483350e4901be037910100ad01be037805700a629fc457895b022629a40928a852a32107409e914f150211241e585a107e1049633d8a7f0226015c53483f70c6a12649c28ff91502453c4f28a5480df0794148822f00a601bc542891913ee27a419282b5084e04640a38a50823307941488623180a3882037c0570c8641f47ef89e9065e4fda02bc00100a62a0c0928a8500ae546403786b1136d01be0928a8517e604640378a95150104660928a8302061674037c00100a604945428a8300ae13dc08c8679064a18c4a8c846b02822604508895b13d20aaca9f83312192461c0f487df2002030c0374125950604944db814b13d205448638a8082a32a0c08c8125029626dc4f482af14220cd4640821b032e0c120a5c0010232014c5418125142226dc19a942914fe3f445344147a356489a092ca8301ca04940a5800100a6051c0928a8301ca1f44332861f2852453c21387ac828f049454180e5028e052e3e8872312b627a45028980828f00047518052824b00040928fa300a5049608c8a11024a0004029832b23722a0c2b08a5514fe27a411284a1044e1f249218c82824b2a0c07287db0e9e1f3c70487d70f6a1f4439b87230ac20b2431580530282052c7728f13028e45cc0538175051a09ac2178125043643ac0f08ef31301052e08c8a10824b0ccc9e983090c060acc15881250dce1b643dd81f303fa170c025857882533bf43ed874f0f9e38243e887372856494c77291731e26051c0bd8271014e10bc3cf41198002014c08c894f05d22a0a08cca8305d204644f488af024f00040b3411993022a0c1748a7f1506016454280532a32295402e84a122b902be000942880cf0c9415a8df3062e524411481290139014e029815100ce2a0c4c09101095e26dc7308a81015e2a1408181050ebe256a057c05300ce2a0c88089b7095e3984540863b03f626041548623124a05440578119066a39a4279875d029608d2057c42700ce2a0c0008053015e054480484f3220212bc0938e610233260449289b714aa2a0406e81fb1cd102be0578a1100ce2a0c4c08053095e04647308a808233014c09389e902322492093c75f150904660299101136e18cc19982ab1e0e07ec73481430eb9019e49281190ac2260409380cb03c2019c52a41279302249402984f30002046407287d10e46032c27581e1024e3bcc213900913d10306000900880a726040a880c1124a29fc0cd8053136e060454283f7158d060615488af0c7e1074540863b03f63f843ae405394fe066c7fc8a5514d20374029949f22de07944f48a85120e256a0a8c0af142103060578a1114fe2a0c060815101ea2a1408c892501ca1f643d584e5033640dc5344151823203943ed874f0fb21eac47688ef0336278424d8911242e2a12060c0c111aa260c0cd811901ca15843ec87db1dca1eac3a78a850206129487140c1855605440f08ef30e461d1c0608ef30e561f6c07281188183249c0cd8d190e4a2a14197833101823f7a0a8c0cb1505046605780a3136d030632389b8815f2604057815115060464099895b01ca1f443918a0513d102be08c80c1253e054454180cb167a060405740c19302054454181ab0196078402c8a850c5604642b082d3018106ae0d58985023205445418059150a15848b5834313d6176c9e441ab82a22a0c02c8a8524de06ac08c8151150601645428e11065e45aa0d5c119026626044ad85290232054454180e50fb21eac3e8873700b22a142b0896f13d2249453482d70556493c9e4849b242e050c11c830a82a3260408c810902a229fc0d58a6913d2527c06e892482a3440408cc98102a226dc08c859b0412466a0a8ca8300da12bc4c08151035629a44db913f124906ae0c68a5482a306348a78113130a248c4da8a5b02a2299a0ccc0010cf1065e19d82af0e721cfc3e987310ff2404c1008a6882d715ec2bc867d158903d607a80ca8147032c0b580a301eb03440f680f51c79028e065816b03c2028c4b592ab1ca623ec30f8a192a7e19941db894b073a464a0b5c0cb03c2028c4b592ab0e561f6c39089c903da05ac50c80d101ea28343728a1282d70abc19d86e91cb62832051c0a301a2032c14d85c917e603d471e816b0b360d34a528611212d05ae05180d10536032c07a8e3d03c254fc4c2897d1a02065c4b440f58b92152c752825504a6113c9d340a381ea028c06581e10ace262c8a3953e81eb028c07a816b0b36032c0cc8c810b8e09342f64199819607840518199126e03d40b5896326ba06ac38c8e532556262a0d5c0650491066607a859b0592028c0d5816ba1d2166c4998a9105ce17241a694a5234a0fd4308828d017e10c4a518a771e72086c77a89ed06ba1a5428d851715022a1c0cd90ae81eb046416480a313160fac4c340a38146166c3258be705922fba051c0a3066a18c432787cb23061f3c3ed872d0e9e0dcc135842f066a444c0ba80a70b861e8c3dd820f0486))))) (q (q (q (ReplayFast.packedGroup 6 0x4e619280af0631021e1d9811280f70ecc4d5401b895e006c1dc801b1c5a13cc60b401ba30218fc00d91010b022a5c73692b10bbe01ec0d5401b9c5a0454716918100da1d7c31f801b1c4e043c05c86c30026005409c81610bc639b495888e7010e4ecc19641398a9618fc0c395090ede49e409c401b8aaa19dc27a85530402152c0ff801b0a2a1d7ca248e2d02b618fc3f5810f016e0824625868d027507fe3af91bb03fe06140894209944e044a100c5551c5a056ca8484f50ebe51240ff8113021e289c8dd8185830a080468e83df1a4508061f183e91a3507fe3af81ec83e70274842937e83d31bdc2aa40018002271a0e8c0011271072e0008e1e8393000428941ab80020e9203bc00100ed069e0009482832f00043f3419180022c320c0c001075105fe000844c82f700048764167800245520b2c0011c9904ee000813a82c700048dc415f8002537a0a8c0012569050e00082e281ef0004a7040f5800253a2073c0010481031e0008f848167000489340038002000a043c0010a7d020e000861c80f7000471a8f75074615f418890f4807f13d42558ab5169206bc3889121217e41fc30b8b2d007e4f940b285b71c02154c115914080df01bc03d8a0d00de01ec4d086310226021c50984a50ca21f3c3c387d70eca1f443ca80a3010603ac0598043085240ec4e483ab1c32286406381431429031e2af8645057d02ce25284fd08b637ec74c83f529fe2852043c06f00f605444d0407b8002020c089807b010e259c06384f3136212748c487d10e46039c8dc90090165039e00089b1093a46243e980e72852259c24e91890fa21c8c670922c81cf24fc2a580430cce187c0b140c7810e01ec04180c71326060c07a40c7822601bc03d80870602031c2cd859d0b9a26f2063c083022601ec0438967018e26ec15584a519c248e2063c9bb094a495432895190fb61d3c3ec87ab1376129487188e2810f01bc08980a30c6205040af80e702ce0cc4443865117f6300c93387d10f9e1f6c02381710e6e1cb43a794db28f60dcc063826703923124053870d0e1e1e7c38f86d90ea603dc04383c92031059e073806f0106028ca8c81831281039e0af863100de028c03d8083022608bc07588870ca21f443eb87370eca060c57893d505a2478c1d58b2d01ce278c4f589ed0287167450540e78662499c9a994da80f7044c0a1807b01ce262c4b1888903ca45c2073c07b02ce05ec44380e706261f6a0bdc3351c15059e03d815f80de054605191ab010501ee0a180830c3e044c4e0893f0cca01ec4d8849d23121f4c0a884f302be058e1db88e282bf00048164151893a46243ec87ab12fe26ea03dc967132601ec8da414380de020c08981430146238c4b389c102a2264c2c2807b2025054605189b100020c8c05189c1093a46243e78e09029641644dd414b8d06240c197833d1329050ea8c808380de020c08940d59476258a041c0830146238c4b392d11355020e068814101aa280c43c89a112d6286425182a901ce45dc3e887cf01b6037c39187370efa1cb40418995139229cc90c9371219609d40e5817f0285020e25180e70fa21df404186ff1295050e0a191af0a0e0ebc00241438dfe07fa06ac14101a203544208967131625d419a84a32566309c90c93710f9e1f6c0ba842f1c121d3c9dd80a704d60a1c980897c81ab034406a8143064a052c07387d10fb61df40a889ab0dfe24fa0a8c77d01a20c4c53186ff12c5052e0008f8505a9050e00080d501a2050c24884a305aa26ac531895513b613d40d7814b084219e20a5c4f50e461cdc9168dff046253142a7414381a2265407387d10f9e1f6c391872d0e9e48b40a189c123ce264a0a1c373041629ca081c42f050d0356068832b01aa265408180e70fa21f6c39187370e9e48b41b981e1051a096410d8f7313260c4c4f841038002040a06ac00101aa040e8dc82d481ab034407387d10fb6020c4d5831314c5020e3be80d50105039e809877280f712744d8406f85d2039c089807b0206032c0f08143094a26ec037953e8287032c0f08059028645c44e041438196078480987d10e46050c2cb92ab137626ac22484b5180e010a0a1c0cb03c245c4471410380f6039c02c81031382044c02c8a8b1c0a1f643d587d10efa1c8c2d184a50c6201fc02e81e127ba3e2492d819513e2035c0a1915b0106298a081c11300f601fc0a182d50205050e0d6892d2501040e000811300f6404c3e78e090fa21df408194830106296a03dc001129e000419380e700b2044c169867921da01ec02181e1029618ac0a1901b1225050e00083270cf201ec0f082d301ce192c089814313561414a9f414b926e298c0a1c4a3081d039e089896701ce168c174805913163bf43e8877d00020c9c876804305a6291c4ba40e7800201644c585a31dfa1f3c70487d10efa1cdc4228985094a039c46b82e9064e0a7c1bd8043096a19e44ba87a9076629740a187c103a225a2081c00106520a7c1bd91550085039e000832921f645544ba8083948e010a037c5a30225014e0ea818b09a1010e029804280af122c6d1405380ae014c194806f05fa4e5c0c880e680df260402b8043021227a402b804300da1244089806f1de61ca43c1808321222952041c00100a65204021406f80ae010c02982f903c207944ad8163166e057c93540439422) (ReplayFast.packedGroup 6 0x11602d8073008a00f41138935004602ac021836f15262a246f293d9158e05344df811f17ed002e01e8023152607fc113805b126a02ac021836f037a0e743a387f3250617dc0058693137d01ce01e8023152607fc055804300b624d426f862301c1016e01e8325004602ac0218a9314f24bb431a805b1cf61fe43a78375032a031c122405b804600f41928a93018e08e201ec02301560dbc54989ef277e0aac53c92ed0c6a2b0c73d828d0fe61fe4391873713663bcc9e9893503c2086c11890eb12c1008e0118a89007a01cc02d89ef2a320922039c023018a285c4c4809913de19a41558073046a03149ec89351512262450b9269192a0dd4022937c80e7008c5449269013227bc33480c527b2138c50b8e430fe238a40394099818a008c9ec8989142e41f44df8e3d061a258201ec03d126a00bc021809914c2008c544900309f62ce4089403d8132298406280231512262450b92690336037401e866b200613ec0768bf4807b29844c480dd018a285c0118a8909c6129c983923508162d0c53c4023804624d401e89890a96010c06c89ef14c2199c54c8e431a2e23ca01ec03d1c86152c02184f3004613743338989018a23141378199137e0cb49ac80d7167d00f6011893509e6152c02180c113de04840628a171312231413785c9137e12e4198803c804705040718023140d038e02d867b04aa27ba06cc98914c202641cf40c58b1226fc06289611312345c0f68a7905524cac390872d0b9218f41f58a8f03b207ec73887e915b233dc1978fdf0c2216c48268ced091215c494d40c5853e03140f89158818b0a7ca5285a7032e2c4a059c02f126a262493480c5125e2a4c33280b314c2037411580ab142e099c72140b389de02ac0598a16818b02ac50b8321152619940178935118a09c4062898901b22d0417b8951137d0316138802f126a298427489ad094e2622055c0c5152604ec05540d9805e061a055c30106de00bc49a88c115124f6449780e3065e0cd419c8337137e0ad453c8989015608f40228e428157140c31a86650966188caa388a51d02379c338874709222874211872b06f240fc06c80ab01ae07f4aac8f3a847b00bc49a823d1fce25820adc7471e29038e017836f27b22a241ba87451c124e8a062c36f152600bc4f793bf14f2031454493d918d9031631a802f126a26244d987f91cf613ec0629415023e00f2062c02f126a26244d987f9055649a4332845508be181c53094630e423b74552403d82b6286c5358a60805f0504062802f007a09ec02d8a92805f00bc058813b142d00be53c80b1142e2624544823904821a0c28189bf0fe60aa464287230e6e065487780d722b627bc01783068163096411f832909e22314544824913de04c423280b1035a038c286802684f709244f7423f8282031203cc0210ec101161b789350cde231406b80dd14c20114544945d095644442798a790c26010c06089ef00f204847a584fb2aba1e6c39f8d3b04de26fa022c93501ba298406b866f0336011439087291cce1eac11f804314f213f46fd84010a6d08fe337903f092214ec031c4490225011649a80dd14c2035c462823f2076018c01d8f3f1ed2089c022939280c7037453080d7207e29e4248819b0cde27bc1558ef318da078454980630f5e14d427d91c7023e47747708a35137d018e4f784ef08be1d3c379873f06ea0de41978331051a26fc031825b0436450c18585ad15a9018e277866f00c649b426a423f926a066c021823f13de048477981e114f2522c27e845b0f3644ac3a7873f00c60de46f48fdc847f24d406e8a6100762a6453c81e115264cb447b423d8cde08fc91a86ef0de2394c3a682c7047a0de2138c4ed0182390a133c8c5024d09661b7816582ca285a12aca930a5200f404c816306020642124ce4309c6262468b90e68487456c0214241951208e453c86830ff21d3c3f987370e4605044c4837306ea065412089ef28563dcc779802f0462010c97f89611e6a090a120ca89047229e434187f90e9e0dd40ca83250482010c122d2ff048729e422d8a890d061fcc3ca8503271a4c1408f824309ee39f2121ca8914f21a0c3fb87ab0fe61df42818a61143a419c2374241847229e4120835715121a0c3fc874f0cf604c451686ad01ae4092120c2b5222e524402192ff110908e6544867b0cca0dbc19793bf066a26fc15a91172922010c97f811f24d229e478e87990fc6390c1b7867b03fe4efa11ac33100e701cc4df422b8f861dfc5fa4209a18a27ba100c45909c215120ffc32f066a1f244df41bd864605043918be11d4a07849198a60835749a44b08d17015e001c49a413b931249a4276813b018225847218d1705223dc400389bf048a24d209dc98906de27bc4ee82ab27ee258409d87470e46058c1618187926a035c06e911114c104ee4c489ef06de27749fb8961055613b49fc819502c624d409d87f914f218d473d84fb0a9e0ed42488a61135a436a0adc0dd143504ee4d9898881c349dc53c40c59e6a059a017c4b313de1c8c77b8a230dc60314779802f09e2035c08f83410da2188c334814101c2139c72187ac80b70c9402d81670085016e02d813b12c1016e46291a300b61d9c0de8a8f0f160bfc4df413b89ba199c2598325131216ec53c845b02720d644df863d0b9202bc0c184b91bb6026404185572361)) (q (ReplayFast.packedGroup 6 0x117c07591e308fe01e47b4828080d30044325806f17e6169c55c4059805e0c9402c90f901a1019ea6a8205163649d202cc02f064a044c2d1806f01ca556c3eb870700b2051c03481e11fb60a3410c405980de0ad4008802f064a019c30885651412016407d810b05e9016602c806f002204cc32585a706aa0b72033c06f0266192c00885a700b216cc11482dc80b300bc192806f0266192c06381ed2ab60ad400885a70226168c2de85cb00ce016419794930a460fdc4a9839b1a69016607287db0e9e294c06a8a18805f028c07287db0e9e1f643d587d10e4600bc14d876701ae016406280cb03c20c7477989c913c6244447840a381ae00bc02c80a3002226844d888e3137a26ec77587d90fb61eac3a7891081af01bc14d8abd005f00bc03740b1814e0bb2017c0b1018a0a6c07281330fa21f6439187950f5600bc16980d70196078477982c7063a12d44f1849b0bf2010a06bc1a1018900be07287d10e4602c409980c50c96035c478802f1de5035e07287d10efa1c8c09980d70326276a06bc9a728c6278a058c0c501b2158406b80b101c224dc531826d060502c607287d10efa031405880e311e2269c4f140e381ca02c43e88723018a3bdca318905023e23ea06bc0d901ca1f4439180c501c6039c06b81931391035e07287d10e46031414d80ed023e16144f584f3019607841c182c701ae066412981b128ba185c409411f81ca1f443918561018a0a6c117880f11e203e677981e3025103b63e78e09061e1f643d5858509ca066c81b89e281cf03140c989f081c7036407287db0536089c15a832301c224dc50c83771d4a2a2a070c0d905361f241978323056a089c07287db0e9e1f3c704801126da294c70885bd188a320c1468373141a06fc0aa819881b3028c062829b13620a5c4d088e3138203644d585850f9e264c704832302963a944dd40d980223bac4de40d38d863d7406940c592fa0a6c06280d911ae4b844c580e50fb21eac070804301c613b4060829b018a235c06c898b01c2010c07287d90f564b84071817b064e25ac00889870c5a192c4b483330b4e0ab2071c9850a06240c7e8849b206e16f419785391a01038607287d10f2a137c2838e112aba0cbc09088f481b30a6c02c80c501ca1f6c3a787d90f56235c4b5897d157a28ba062c0c512ce262c02c80a2818b032c867829b0022261c4b380a3218e049c4b440af923a0374525401180de004415a8649015e112a058ca63140625d4058891281672c8c06e91ba815f004464080e129fe171c7c080e50fae1c1c32485610332076c0fa80b3018a02bc1468216818b0e0c12685470bdd02ce15c861b09e20fec07380ca815f320407086c304c1004600886490166112c0f680af019502ce324855f010653fc814900307ea115407287d10f2a03147a6804314a202ca062c6490abe020ca7f902920061154072914f01b20b6422540118022157c3248083018a04bc070816329fe0664065818123a2412a062c0c519010386129832b019503160b1817b04a6032a008c55f0c92020c22a80e5018a03448a7921b01b2038c07680111c720382076c323031e089c0a840118abe1924041845501ca1f443be87230f9e15842b380ed0c56140c52588a113c625f4238846f03ce1ec406d93c90762071c00840ed81a2365c3be87230ace187c4638a6313e229ec4c5847108de0aac0f3862f01b63bcc1d887c503c600462ae801081c703942af86490106115406280d1229e486c06c87d90f561f443be85610ace53fc26690311b2e32042e3821b01c214cc2228fe31e06038c531840908dd038e3ec87ab0a6a14cc05487cf0f0e382431591751d4209dca6785c312521eec13f848e81c3034407287d10e6e1c8c3258a8b13d6261418e82ab27a600bc50940d98fa21e5402183f71e6212da062c55f0c92020c22a80e50fa21e547a6804314a253fc1e983f501670fdc25b40b18b0a276a055cdd9008502664a58a0512d501ce195816680b7069c0214045899e010a01ec63f0796126454b813e805f078402e800a80471254089400b805e008c0058164804724d44c4802314c203742748045007a0822011c045126a00f44f789890c46008c549805b00861b7453c405b926a016c4b0802f0016285c19f8445095626243118023152619944d7405b805e002c50b833f09e623141938551168101160058a17005e01141698e42808b262449a803d13de008c53080dd008a010c22c92ed13f90116017800b142e05ec1938e42805f2a24017803d04f500be01792ff00862a240118a9314f2140c01e89ef1312188c0058a17008a26fc48486b51986067408f87f7035a4a043d58a61143a4fc2022c023005e010c5448a9314f22624311803d13de011453095190f7224d2022c00b142e0bdc01e89ef1312008c5498211025a24d2017ca791512262401e89ef0016285c0178935008a12d47d58a60808b00bc4978a7900462a244c48623152625844bd8112807b011401e8e42808b008c02280b300850116022893509be008c549803d12c2002c50b8133137e199407c8988808b002c50b8133137e00f44b080b11312390c12c80231526199497f80f8807b002c1338a16801726240058961004602ac021805b126a188c1b7803d27b2390c0e9815a807b002c011803d03562a4a005c03d008a030400584f314c1) (ReplayFast.packedGroup 6 0x53ec01e94c90cc6043c32e861308fa044c1e5898d0b4201ec6ef403d806614f401e803f001e005432e86110c1d00fea7d80b90236013c9fd8070807b003c00a8033000628544de8a91066a0252007c0331d6602e4036811b0226013c7689397002e53ec102800f00c23df410683e11a15005601e8015017a046c036401581723b4400a86c307a1005601e80331d6602e4001804f1da21b0c0098015003200d4711803f0532179c56480511576014a028c59306ca003c08d805125f22372029cac906ca02e43318995022a042c08980531bae371c616846d1b9e164c0e78f490392044ca6c8a271201014e99f83ed1d610146089800f023645246c6403f8bda50fc12d8285086e0274091936f095e234201ec22f0066000c2d285e91c4e3c7c3618011002e004c00a8029006a50fc72a80c1078600f42c594fb132a0d943618113017200fc771936f15563a6c767813702023dfc5ba8b0b0086246c4868f29124100fe29486c31a0e0454085854f29b205e45ba807517223ec465e403d9c4e0054257865b00c201d40d994d9026e025c1b280b926de3b3c09b8f7f036604d446c8d9080671114001864326ca16942f185e91c4e00cc78f86c3002e3fe488082fb002250fc12d82611caa198406083c3092204343549561165234f4756926100a616c40d98043121e04d41fa8757125500ce01a803303da190c16480030b4a178c2f494fb22020bec3308491021a045c354803d012e098c47f8fa5007e01441cd806518420bac1c690b316f201344a083331765019608686a90172024a028cd051a1630346298caf1a2210ac061848b048d00f617d86430cc20434354801704060bc459482b501ea16ca001c051013200f4001835f00ba178c7138e6d2562004ca57405d80ba0dbc01e800306be4ab485c403d813201949bc808f007a013c074807f0ece0bec16281171c59019604c803d07860cac02880d30d8602ec12f85e5054239b466c92b08007026431f8003276600f41928069154201741b7801b03da17245f981392006376c0ef87d50972020c58a856320ea019485c8f211cbe3d7c20c816080cb026431f805100360a5202ec00b007a006c02e832b21a6019464785dd0005019601e805d2a32280c02883c3264a044c00d8a13093e0ecc22481572785017631f806903da01741af907d0b122de40328c43065e172480181dd1bde27244b58ef30e423b747b9821b074e01dc17d8ce880cb01a450a405d80a207b4089863f007a01a400d800300ce0c94807818327660c646ed941b16f2172480183b925b2024450a403d80d2006c02e806b00f2044c04c8aa1007a07b450a8b79142623ec4d0894b089201940fd8cef23322dfa04cc05100d2169a01ec11300ba01ac028859b00d2006c5508099013600f44af8a871266066c186409b99c2238c4dd893f033601942dd82910136092a01ec59b03f604144ae803d12b10266550898512ce261c0fd803d12f902564de895f142a01f44c3409199d2196ca57818480f301ac001801b201d01ae02e835f0c8e172483e85892006077419681990982064202ec07f00d606640488bf3003601e4801805d1fbd024603c900317e6172485c8315049e10ec7c8406b80fe01e45f985c9003602440358f6e8123014403485a700fe006c7fc84f880ff006c71e800280f3191c0da800280eb238c0fd893280e7332c32d8cdc80a301440018bf3157101be1f2811280d70a8432388eb27620c6c79b4051a34a006c71e806b06ba022c04b8091294a179c1a686950c2a014418f8e3f043901ae03593b30c2231f2035d4a5159602fc767400380de000c005863f003601aa037c003001618fc00881908007002c31f88eb0b922fcc8018fdf0a3601bca5185b103e60a0c2609029164a000c07a406f801618fc801851b1fbe51645f988eb0c2e01bc0f980f7164a0a840f8806d0cb619b2037c00b0c7e400c28d8fdf271201bc0af908880df002c31f85c900363dba035cf8d23b6400a034c5cf0c8a1ccc89294ff0abe40a471a814280bb2aaca57401b8036002a008c32701a61bd2005c011001501662ca83628083117c021403f856a020a017c0a704d6040a008c02f007e0cac02c80110c9601a486a829f034e017403f822512ae320c035804104461b840d185a7051501a604a801100de010c03a80790a0201a42b0859f232626f43e6898680d301bc0218075012a01e4034801114fa1f643d5850100e5025601f8163005d01e601f822f00b2004454388b513d6284c4c2859f218e494c9e489bb038a04a203ac03f00de01a4017801115223bac0b187d915161eac1fb80738a86044a037c02f00e600fe01f8069002201bc4c591470a4d01be0378059002201d403c89ed130e0aac19d8a0f05d2285203cc07500de016477590c70fa247944b44075807e01640088967132633844de859f279101be01f806900b200444b1809512bd00fe03480591b2e00fc07287d30c3e01bc4a0921d283d01be03480e50fa200fc02c8d9705d201d4391806f013101d630f921504a101be07287db0e9e1f44391856126aa24ec41480f8807f00bc03780ef01ca00fc0178069022601646cb87d10e46187c03a84e30f5a4d7403c886b008501e63ec87ab0a02150a037c06f005e192c03485610022169c8d5851d110e0fdc0078df880df00bc27b805917d2))) (q (q (ReplayFast.packedGroup 6 0x1b0c08b803718ce30945dd8ccd03de030c0188fbf038202fa02bc00b005a4e5c0e6402d9a1a00b4005800f00ce12bc256810d0d86045c6338ccd06b603941dc816f07fe0b8471a80571b6500b66868067045e00b46bd86c31776096c0868111022e319c6128ccd1f820b24a6a820b00c100b601686c3177500b6005822f1a1a019c016939705420a640868111022e3ebc0278c67184a33346cc80170032030c7df820307ae1adc0308da3072608da033c00b1cc2002c0338663006a01b61eb808f17fd019e6d186c30016003c6d881531b323ebc6bd8e2d014a198479f8fad1716190c046808b011e33340f4836b040e14940808d8f1b66319c6188269085612141194053895a002a00fc4af001500465258011003e00fc0078a5b0cf6280c0cd914f16120b9405190610f4a1ebc197898f1c121d3c65685bd001e280c0cd8f1511d224f200fc01f007d00ee9da800a803f25d4525801f001e002c50187cd0a0e019427d82a9066a12bc2a6854f088a0654889803b0e921d1439887631cb640d4245809c803f26ac008c00b0022440452d4011801e292c1728a030336004488d87af0e9e3c541ba832f003e1f244aa401f801e014a008c503007d003e00582fd0016034400f80c500da124406580110dea020400783ab1d6e39046858aad181a019c02889330b8a297a007c00b0022034400f806d1a12045c00781111a1a303404980711a163ddc89e40818016031404080cb03ca417c4858b23015e4ae40dd8109127d02be06280cb0165004600881ec80e302f406280cb033e296a033c0c5019602ba02dc00f0015007e096800b01ae032c1dc939700060ca41c381ad071e0a8c2f485e500e2007c0848347068a019c02d81a50836002c040838b00da12441b780610176039c02486c3021a09d40638bb718ca01cc6d18da702e214bc38440718016035c0d6806d0caa4e5c070863900b6038c83d80fd00e20392073c1ed1a1233246cc84111b39039636193d681c7002c19481ad071e0a8c1c3806d0696044486f40e180160ca40d6838f070e09f4001806d06da1b0c08880ce81af002c19481ad071e0a8c1c390e900da1b0c088800f019e4702062c00b01ae032c1dc8081130a0bf400180c512e625e403185031b3229146ce40c580160bf49cb800301ae032c0408985229e01b424880c481af032c82a40c592fa261c4c593c10a060312068d3970015032e0c6800a818f0e2c049857501a236ca05dcda11b6e024c6d540438086524201dc63705520cd4092820d0eb900d600585a507b1000600580010cba1904939800b001e3cbc0374001801619dc06380010cc2184c01a80d7077a0e0c8f9400180163fe407080c709ee195c05d803501ae000459a803a8177002c730861b02fe002c23b806909e6000c1c58ff909ee19dc036800f022a02ec14680e301962832071c4fd05ca335c6f880931be9032e0058003071601b40718cd70196066c672809319bd038600584f3130a3fe4034800b00da000c50989bb1f661f3454540c78016038403484f300060e2c27b806d1ff2398452481ed01c6031c0058d271a620a740078d2e81c7140496640e1801601a4279800307163fe473090cd00aa07b482f8fb319e50366730800a81af11e433b80351c5602ea01ac039006a11f206ac1fb1621034e03581ca81a329dc2838a8c819b019406040cb926e238c8b088fa818f2de482f839b19c20d6c6ea40c580a2395a00fd411003d02fe10f86b6817b02040054041808201a423d40a38a060b9488d409d87e6044a04dc3c9022502661e28112812b0eb4089409387ba044a048c4470225020e1f3811280ff1684089407b87da044a03cc49f022501de259846880e312cc75740438262010a035c4f1008501a6277804280cb13b4021405d814238da029c9c3007d00562498014807f04f45314005808e0012014c05d1cb9005627087e4802703748b7400f817211140018eb30066005429e94fb001e178c2f48e271e3e044c36180170026006401a803f00da00a4706930d0902404474d867708a63b8c9b7861b226e381c6a99053144e236458582f28053111401980150a7a53ec00785e30bd23c7c7138017007e081401486c30226014c03280691afa042c08a806b1a0a317c6628d851a7e2ec463081c319c202841e483c703f205c4079825c80d701b44af8291142901a6089849514bd019603683cb00ca2c5c24a8a0305222552032c3cb257e338467f40539496000c01980150a7a003c2f185e9088a3acca7d8f1f1c4e005c01f806d040a044c032806900d607ec029406b80f6338468f40698766357a032c0030066005429e800f0bc617a422294fb1e3e389c00b803f00da0814029895902263acc4d881fb0e020a445bc83b319d5014e31089bd12be2a4450a8665066a509a01fc2050226196c08b84ad095e018401f8a7703f626c201fc061007e33a41e5814e807f453c00189bd150e297c548812b051e0cbc1c68a14801f00cc00a853d001e00f42de803f0006257c50a89bd019a2a4201fc53d006600f4a6485e7017200fc08d8ed129f100fe29e8033007a53242f380b929f60054759865d0cc6184c087847d007e044c2d080531da2361c6b2820b1a51014e331810f0b423b4402981fb1ad20f7c6b0405399c226a46098d2108da34ca028c3cb022500fe75980330a7a) (ReplayFast.packedGroup 6 0xa4a7a948703c6086c11081770b661c342ab80c90f8900b64748ff30646089c01381230c2e186430889a303a100a605282c90cf64aac0f080270196047c0128c5c804f46dc4748ff3044e04ac30c8590800b041c002402582160012011c10f0009008608a8004803b046c00240198166001200bc4930039003e0768004801b001406b91bb045e078407681e311c6203c31b82a9066a1f34006807512661d745888e450b7e17040ba872f0e621cdc3a48373051a029c8db879f27a623c2006c00501ae03b447187cd007628c4495400b824a4e0c9fa93811ee205d4023802e800b000c002801f01a2009c0028053003203a408681170d860444354800b056a03fc07c817f05e20bbc47f907b21664ff489681d50042009405c80b700ee090c12d802d000a014c7aa8b7301ce04d40498d0a80170064002810d0d86045c01380e9001a0424177907b21660adc1ec812723663954046804d1f5a002c016802300c6028a006c103000a04bc229802d004e1b0c00c810d1f5a013c00b93fd00c2012459483d901e6044408b82c9025200a404b816d019e062c0d9800d001e2dcc05480310bca02ec54d8275050e0a243ee40318bde05642d683fe801f0064074800f01ee01344674027800a00640748383219e0162011c7690126008a00ed02322cd00660688019003a00c40468207004d00c600c801d009e005c102802780aa018200ec05b00c600b2006c00d0816308a009c19b0025006600f800580b603640168005006a012c7d7801c800b00b400c800500be011401c8ce1022605bc01893610f9a24ea002ced103d63ad47e48037000a009a02fcd0f053a0a946858eb71a1100c627d850700610176000847a8033036402d802d00be017400c405f8106017c01a40839da200dc00281ee80bf016c2f786c300be50fc0d4405d854a0a7405b8faf009e4bc46ca4039807203940574039820a2a4401c805d011a02bc07490770409017601c8207008b03a4057403980c207ec08280af01d2270201ac1050096016c016801d1f5a3e4c01c80af0c260ee47b48f3f00ba00044ec8044803b0a7415280af01d203bc0828d95006a048c00e405d820a0e2c025805b005a0a7405780e901b23eb475b8b8b01fa369c3b4852b018d012e06c80ef015e03a400c80410bc616042c1802d1b4a024c6cd8fad007200140f78d7c803303bc2f4802d016e3ebc0278d9b0032024c53a404180b617ba015c4fb0a0e01942a740239b1635dc1b88cc8803b0a746ca8441087e3674a0c852b151500160128021003a005c046808b011e027c05a80b9016e02b400180d90be60f6c09c80fd040e0174087810b01060f040a5813d268a012c002802b00460102041c05d021e0004039cf6909010176057861300ba00047b4847880bb036404780b9016a008404581390202047400180fd004a0f6c1e0814b0042005c078813b01fa0242011c2a5053a14c4011404b8036155433b950901f5008e1978021002e008c4c28a5b012203c4025807300ba020c6174091804a007400b814480e7296c025805d183a30641b882cb013901760b9805d01ba54ac5d68f0f0311012e7aa8c72808301045f68b5318f2050c6304041808e010469f8c1b172e04fc6b1404182e609cc165804118720244144404181260ee40a3402b805601cc6628c0b189e330420f826902fa030c165823a80570a9414e83b919a5001605680b9016a027c0e080410096338c6268cbf16f6336c0118cd1018609cc015822d01320012025c0ad016e02e40258b9517be2ebc5a882cb06e2038c03c809c809702e40208017029202540118ded1b12026c02580b08047008c1728a5a812b00ac0a48173016e02e40e08f55029a54ac06180050e3e025437c81891b01053663d8c7702a631d20a5c11f0279051e6f18c351bba360c66a8bc70287012c09fc41f029202c209ec13d1b96374c0498dc4827b04f46e481531b8504f6152829d1b8104ee0878104827303a407680ae826f00b408780408067021c071400f801e4ab2005c033001501ce039800a807b00f40054135801e0d6a099c00f05b904c629e800a825f003c756412d96ee002a095c00f277904a68b1800a824f0b6c0054123801e354a014c00f0051047e00789948227003c5bc4109aac2002a082ce2d0015040e00793ea81fb003c1b540fb801e414a07cd2dd001503d682d800a81e7003c74a40ef8cc6002a076c2fb001503ae32e800a81d3190c00540e58c82002a071c00f14050386007887c81af003c47d40cb801e0d92063c00f14250316007896a817f003c50a40bd801e2682059c65b001502be330800a814b003c4a540a3801e252204ec00f133d02160078a188103003c4e4407b99de474c68140719c92259a020c00b005a01c4620865b0ba601ec0408c3717161b0c7d6810b18120034045808f17d6121c0428001008211ec9f386db08c63e9ca718c3f17f214b43694085877201ea041c0391eaa0212040c07b1d6e002c03885a5188101ee0058c3300e231042e986c302a630dc2d2904d04ad01c6016807b010201c47d78c1e810300b461b8083010101c6016807100f730cc03d8081823630f2038c3990be1019e008891280af003c506403180ca1532016c02d0062023c76840318016015c0308049005a019c2569049070607b46cc83d5045e368c1c9810d0222)) (q (ReplayFast.packedGroup 5 0x4964340800f132226c400092590022004c8ec80cd1375001e001800712c6029403f8023001e24fa003c0010012003c033802500fe0064319801d000e0a4405e80d703f64c6c3a184e901ba1c9c39486010f6a1e0c287847102a615ea003c07f001e009400385fb0179001e0128009001e01fc00c801d03ca188c9c0800711c50066001808518e22702004c00f001200940018963010a27040fd807f042500260158025001200743198623001e338449f92490522264c1dd8325065e006416082a7062e010c10d8e148033007414886330cca1c843918e531c121d1c33f837909f6065400c8d2a80570024013c00f01790026013801d0cca009415481fb28fa029498d872b0011009e000801d004a038c013802985520cd406a4027804a00a40138001133500a60008b22804f0004071801d0c66199492489551356276c1488325056a0eec08c84dd015500960128131130d008e00e81fb0045009603f80c50ace000c4c5801d001e259c0388023866a496458887f50c061c1200fc5011d09005600a80568033000426b914f003e153a000c00100a6008c02e40018002184c02980ea800300640008023004a0224240402580a6000401180730b1500160968025003a19ec2de8987017e22fc01383350f9a00b4065802909f6066453b8503150e007c0028367161500a605f87cd005201ac032806912662a1c6788a5e8053141c53b4027930e02fc645895e804b0074010c12d137900762b3802b00420784007801d003200a433d85bd19c2016c2f78faf004e19ec065814a8043008400e801901050086007801d005216fc2e080190046008401286c300b600c4028802f197231645c480a1046500c66088cb518aa2e1c06180a102e208ea017c5670aea014414e807b026e32dc0db8c56805701b41ec401d803a014c00080eb0c26008c23d401d8b7a159c93983b9003a00f40374029805600a4062402b859200a4015822f066a00bc2cd863326c2075c0fd874912fa1cc43db805102d500be2b385bd1e0204cc2f6827904fa16d482681b8805700a42de802b127617b4146867b059221140168f1712d100ae01485bf0b8216f431981fb00320cd416485670cf6211449d8841188a00b410280cb12d235547838f17055e2c0c7448293059e1d74359820f0a5a06543fc87a1050e048428491ed260200ac4c24029805208bc01780310592159c0f6811303f601fc0ae4031845e0aa42cd8113058207ec10a402f866a01f4014c2a90b8216f40148335278a1cc43a48373051a0102014c2c903f60aa431186330ace19ec33280e1014a3114102802d0102047c581879d0e5e1c8c39b92ab03ce) (q (ReplayFast.packedGroup 4 0x2600380208003000400180848003001c05f8001001e038c002803b006600540634007800e002c004800101c6000c069808509b6058c063803300f2018c00f400b8002002c012800901c6035c27480dd29121c9c39487b50f0600040718003010a00740fd863b00fe0042005c0270013003c0048007004a004c29480170032238c006800a80330074319800f065603d40d784f509f619fc3e687f30e461cdc0b480c11325005e009801b0012001c0b189368027003c00480250ace004c03a88e30552005c0018936802f0074a3e4013801e00940038623002618cc00e80290002034c8a789ab1376140433f8de70fe61e543ad8401080a005c4d840138026000c5454013800200fc0098493000629ea009c001007e453c0078025000e188c00180d3118e2704333878d0552037c06d801900264b34100401983f618ec22c866708de1ecc3bd877d0ab2156c733872d0f4e07dc13294fd0dc6410427e83508027000c2048405266629ea008c5770af61804238815308e500260008011004a037400380030012003c4e0863b03f652243ce8729023e1e0c0098a8b019a021c3aa40138002004400180dd257229ea004c0010022009406e800700121c8ca4482c71dee07840078001028200444c989b10026391c4dd4009803a18cc01280070fe6) (ReplayFast.packedGroup 0 0x1310006001c548800f004a0004002800905524c8c9c0820b28f9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31675 : (runProg 6 (evenMask 217) (s31675,get4 s31675 0) p31675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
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
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h50 h64 h68 h76 h84 h90 h100 h102 h107 h114 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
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
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31675 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4067,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z964 u67 67) u84 84),Z5609,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u38 Z1927 38),(R Z7072 u28 28),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z310 7),(R Z4483 u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1167 71),(R (R Z5823 u50 50) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2188,(R Z7297 u28 28),Z2188,Z2188⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z4992 u100 100),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1447,(R Z6562 u28 28),Z1447,Z1447⟩,⟨Z2404,Z7516,Z2404,Z2404⟩,Z3501⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5391 u50 50) u90 90) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,Z6948,Z1640,Z1640⟩,⟨Z2645,Z7707,Z2645,Z2645⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4215,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1046 u53 53),(R (R (R Z5666 u50 50) u100 100) u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1986 7),(R Z7128 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4597 u50 50) u107 107) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1224 120),(R Z6063 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2254,Z7340,Z2254,Z2254⟩,Z3321⟩,⟨⟨Z609,(R Z5028 u107 107),Z609,Z609⟩,⟨(R u126 Z1530 126),Z6682,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2450 u107 107),Z7544,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3563⟩,⟨⟨(R Z783 u12 12),(R (R Z5437 u50 50) u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1698 65),Z6975,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u20 Z2676 20),(R Z7747 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4289 u50 50) u90 90) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,(R (R (R Z5696 u50 50) u100 100) u114 114),Z1095,Z1095⟩,⟨(R u71 Z2022 71),Z7165,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3046 121)⟩,⟨⟨Z387,(R (R Z4685 u50 50) u114 114),Z387,Z387⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6194 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2323,Z7419,Z2323,Z2323⟩,Z3382⟩,⟨⟨Z652,(R (R Z5229 u50 50) u114 114),Z652,Z652⟩,⟨Z1579,Z6896,Z1579,Z1579⟩,⟨Z2484,(R Z7588 u28 28),Z2484,Z2484⟩,Z3611⟩,⟨⟨Z811,(R (R Z5498 u50 50) u114 114),Z811,Z811⟩,⟨(R (R Z1763 u102 102) u114 114),Z7002,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2843,Z7769,Z2843,Z2843⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4383,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u118 118),(R (R Z5777 u50 50) u114 114),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2117 121),Z7244,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3120 u128 128)⟩,⟨⟨(R Z462 u12 12),Z4959,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1376,Z6382,Z1376,Z1376⟩,⟨(R u62 Z2360 62),Z7472,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3443⟩,⟨⟨Z699,(R (R Z5301 u50 50) u114 114),Z699,Z699⟩,⟨Z1598,Z6923,Z1598,Z1598⟩,⟨(R u121 Z2547 121),Z7610,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3653⟩,⟨⟨Z864,(R Z5551 u107 107),Z864,Z864⟩,⟨Z1821,Z7032,Z1821,Z1821⟩,⟨Z2869,Z7802,Z2869,Z2869⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4087 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z969 u67 67),(R Z5617 u107 107),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u38 Z1936 38),Z7077,(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4492 u50 50) u100 100) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R Z5841 u50 50) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2204,Z7301,Z2204,Z2204⟩,Z3255⟩,⟨⟨(R u76 Z579 76),(R Z4997 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1471 u30 30),Z6610,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2423,(R Z7523 u28 28),Z2423,Z2423⟩,Z3517⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5406 u50 50) u90 90) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1655 u128 128),Z6955,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2652,Z7723,Z2652,Z2652⟩,Z3719⟩⟩,⟨⟨⟨Z35,(R (R Z4229 u50 50) u114 114),Z35,Z35⟩,⟨(R u117 Z1064 117),(R (R (R (R Z5674 u50 50) u100 100) u107 107) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1993 7),(R Z7135 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3018⟩,⟨⟨(R u7 Z343 7),(R Z4619 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),Z6089,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2280,Z7364,Z2280,Z2280⟩,Z3325⟩,⟨⟨Z628,Z5035,Z628,Z628⟩,⟨(R u126 Z1542 126),Z6884,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2454,Z7550,Z2454,Z2454⟩,Z3569⟩,⟨⟨(R u76 Z791 76),(R Z5464 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1704 65),Z6981,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u117 Z2757 117),(R Z7752 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4311 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5754 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u38 Z2041 38),Z7179,(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z402 1),(R (R Z4691 u50 50) u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1341,Z6222,Z1341,Z1341⟩,⟨Z2334,(R Z7445 u28 28),Z2334,Z2334⟩,Z3388⟩,⟨⟨Z663,Z5240,Z663,Z663⟩,⟨Z1583,Z6900,Z1583,Z1583⟩,⟨Z2491,(R Z7592 u28 28),Z2491,Z2491⟩,Z3616⟩,⟨⟨(R u1 Z823 1),(R (R Z5515 u50 50) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1770,Z7013,Z1770,Z1770⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7777,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z3840⟩⟩,⟨⟨⟨Z287,(R (R Z4399 u50 50) u114 114),Z287,Z287⟩,⟨(R u7 Z1137 7),(R (R (R Z5790 u50 50) u107 107) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2131 u107 107),(R Z7254 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u76 Z477 76),(R Z4967 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1387,(R Z6410 u28 28),Z1387,Z1387⟩,⟨(R u62 Z2367 62),(R Z7491 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3449⟩,⟨⟨Z703,(R (R (R Z5334 u50 50) u90 90) u114 114),Z703,Z703⟩,⟨Z1603,Z6927,Z1603,Z1603⟩,⟨Z2617,Z7628,Z2617,Z2617⟩,Z3670⟩,⟨⟨Z881,(R (R Z5560 u50 50) u114 114),Z881,Z881⟩,⟨Z1829,Z7038,Z1829,Z1829⟩,⟨(R u120 Z2923 120),Z7812,(R u120 Z2923 120),(R u120 Z2923 120)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4099 u50 50) u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z983 20),(R (R Z5626 u50 50) u114 114),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u38 Z1945 38),Z7088,(R u38 Z1945 38),(R u38 Z1945 38)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z324 71),Z4560,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z1193 20),(R (R Z5856 u50 50) u114 114),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2242,Z7320,Z2242,Z2242⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z5014,(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1484,Z6634,Z1484,Z1484⟩,⟨Z2430,(R Z7528 u28 28),Z2430,Z2430⟩,Z3524⟩,⟨⟨(R u71 Z749 71),(R Z5422 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,Z6962,Z1659,Z1659⟩,⟨Z2661,(R Z7738 u28 28),Z2661,Z2661⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4251,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R Z5680 u100 100),Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z7146,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z363 71),Z4643,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1253 57),(R Z6130 u28 28),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2289 u100 100) u107 107),Z7402,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3337⟩,⟨⟨Z635,Z5041,Z635,Z635⟩,⟨Z1554,Z6888,Z1554,Z1554⟩,⟨Z2472,Z7561,Z2472,Z2472⟩,Z3575⟩,⟨⟨Z798,(R (R (R Z5475 u50 50) u107 107) u114 114),Z798,Z798⟩,⟨(R u38 Z1717 38),Z6988,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7759 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3773⟩⟩,⟨⟨⟨Z194,(R Z4335 u107 107),Z194,Z194⟩,⟨Z1105,(R Z5760 u107 107),Z1105,Z1105⟩,⟨(R u120 Z2076 120),Z7200,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z4940 u90 90) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),Z6322,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2344 u125 125),Z7456,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3415⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5252 u50 50) u100 100) u114 114),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1588,Z6912,Z1588,Z1588⟩,⟨(R Z2504 u128 128),(R Z7596 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3620⟩,⟨⟨(R u65 Z845 65),(R Z5525 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,Z7019,Z1790,Z1790⟩,⟨(R u120 Z2857 120),Z7781,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3859⟩⟩,⟨⟨⟨(R Z296 u102 102),Z4431,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1145 7),(R Z5797 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2159,Z7262,Z2159,Z2159⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R Z491 u90 90),(R (R Z4973 u50 50) u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1391,Z6442,Z1391,Z1391⟩,⟨(R u126 Z2384 126),Z7497,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3456⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z5357 u50 50) u90 90) u100 100) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z6932,Z1614,Z1614⟩,⟨Z2625,(R Z7649 u28 28),Z2625,Z2625⟩,Z3689⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5576 u50 50) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1839,(R Z7058 u28 28),Z1839,Z1839⟩,⟨(R (R u120 Z2929 120) u128 128),Z7827,(R (R u120 Z2929 120) u128 128),(R (R u120 Z2929 120) u128 128)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4191 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R Z5642 u50 50) u114 114),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R u38 Z1950 38),Z7100,(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z331 71),Z4587,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1212 120),Z6034,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2247,Z7334,Z2247,Z2247⟩,Z3317⟩,⟨⟨(R u76 Z591 76),(R Z5021 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1496 u125 125),Z6646,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2441,Z7535,Z2441,Z2441⟩,Z3530⟩,⟨⟨Z773,(R Z5431 u100 100),Z773,Z773⟩,⟨(R u65 Z1689 65),Z6968,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R Z7743 u28 28),Z2665,Z2665⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4267 u90 90) u100 100),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1083,(R Z5688 u100 100),Z1083,Z1083⟩,⟨(R u71 Z2016 71),Z7154,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4667,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u121 Z1277 121),Z6155,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2318,Z7407,Z2318,Z2318⟩,Z3373⟩,⟨⟨Z647,Z5050,Z647,Z647⟩,⟨Z1563,Z6892,Z1563,Z1563⟩,⟨(R Z2479 u64 64),(R Z7578 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3593⟩,⟨⟨(R u76 Z802 76),Z5486,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z6995 u28 28),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7763 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4363,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u118 118),Z5767,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2089 57),Z7211,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3107⟩,⟨⟨Z446,Z4952,Z446,Z446⟩,⟨Z1369,Z6351,Z1369,Z1369⟩,⟨(R u62 Z2351 62),Z7466,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3427⟩,⟨⟨Z686,(R (R (R Z5279 u50 50) u107 107) u114 114),Z686,Z686⟩,⟨Z1592,Z6917,Z1592,Z1592⟩,⟨(R u57 Z2521 57),Z7604,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3645⟩,⟨⟨(R u65 Z853 65),Z5544,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),Z7024,(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,⟨(R u117 Z2863 117),Z7796,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4445 u50 50) u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5805 u50 50) u107 107) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2183,Z7274,Z2183,Z2183⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R Z518 u12 12),(R Z4982 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1427,(R Z6542 u28 28),Z1427,Z1427⟩,⟨(R Z2396 u102 102),(R Z7502 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3471⟩,⟨⟨(R u7 Z719 7),(R Z5381 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6939,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2637,(R Z7690 u28 28),Z2637,Z2637⟩,Z3696⟩,⟨⟨(R u20 Z922 20),(R Z5591 u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u117 Z1911 117),Z7063,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2940 57),Z7849,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4071,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5611 u50 50) u114 114),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u38 Z1928 38),Z7073,(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z315 7),(R Z4487 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R (R Z5826 u50 50) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,Z7298,Z2194,Z2194⟩,(R Z3234 u64 64)⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z4994 u100 100),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨Z1461,Z6586,Z1461,Z1461⟩,⟨Z2407,Z7517,Z2407,Z2407⟩,Z3503⟩,⟨⟨(R u71 Z736 71),(R Z5395 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1643,(R Z6949 u28 28),Z1643,Z1643⟩,⟨Z2646,Z7708,Z2646,Z2646⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4219 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),(R Z5670 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1987 7),(R Z7129 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4599 u50 50) u107 107) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1228 120),Z6074,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2256,Z7342,Z2256,Z2256⟩,Z3322⟩,⟨⟨Z620,Z5029,Z620,Z620⟩,⟨(R u126 Z1535 126),Z6691,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2451,Z7547,Z2451,Z2451⟩,Z3564⟩,⟨⟨Z787,Z5438,Z787,Z787⟩,⟨(R u65 Z1700 65),Z6976,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u20 Z2686 20),(R Z7749 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4291 u50 50) u90 90) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1097 u30 30),(R (R (R Z5697 u50 50) u100 100) u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2023 71),Z7168,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4687 u50 50) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6206,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2325,(R Z7424 u28 28),Z2325,Z2325⟩,Z3384⟩,⟨⟨Z653,(R Z5235 u100 100),Z653,Z653⟩,⟨Z1580,Z6897,Z1580,Z1580⟩,⟨Z2485,(R Z7589 u28 28),Z2485,Z2485⟩,Z3613⟩,⟨⟨(R u1 Z814 1),Z5502,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),Z7003,(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7771,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3833⟩⟩,⟨⟨⟨Z247,(R Z4387 u107 107),Z247,Z247⟩,⟨Z1129,(R (R Z5778 u50 50) u114 114),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z7248 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3123 u128 128)⟩,⟨⟨(R u76 Z467 76),(R (R Z4960 u50 50) u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1378,Z6386,Z1378,Z1378⟩,⟨(R u62 (R u38 Z2362 38) 62),Z7479,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3445⟩,⟨⟨Z700,(R (R Z5302 u50 50) u114 114),Z700,Z700⟩,⟨Z1600,Z6924,Z1600,Z1600⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7614,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3654⟩,⟨⟨(R u20 Z866 20),(R (R (R Z5553 u50 50) u107 107) u114 114),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1823,Z7035,Z1823,Z1823⟩,⟨(R u120 Z2910 120),Z7808,(R u120 Z2910 120),(R u120 Z2910 120)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4091,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z971 20),(R Z5618 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u38 Z1937 38),Z7078,(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z320 71),(R Z4511 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R (R Z5842 u50 50) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,Z7303,Z2207,Z2207⟩,Z3256⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z5001 u100 100),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R Z1472 u30 30),Z6614,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2426,(R Z7524 u28 28),Z2426,Z2426⟩,Z3519⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5407 u50 50) u90 90) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1656 u128 128),Z6957,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2657,(R Z7733 u28 28),Z2657,Z2657⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4231 u50 50) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1067 117),(R (R Z5675 u100 100) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1995 7),(R Z7136 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z344 7),Z4623,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),Z6094,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2281 76),Z7368,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3326⟩,⟨⟨Z629,(R (R Z5036 u50 50) u114 114),Z629,Z629⟩,⟨(R u126 Z1546 126),Z6885,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2459,Z7555,Z2459,Z2459⟩,Z3570⟩,⟨⟨Z794,(R (R Z5467 u50 50) u114 114),Z794,Z794⟩,⟨Z1712,(R Z6982 u28 28),Z1712,Z1712⟩,⟨(R u117 Z2758 117),(R Z7753 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4315,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z5755 u50 50) u107 107) u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u38 Z2045 38),Z7193,(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z3071⟩,⟨⟨(R u65 Z418 65),Z4731,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z6279,Z1358,Z1358⟩,⟨Z2336,(R Z7446 u28 28),Z2336,Z2336⟩,Z3390⟩,⟨⟨Z665,(R (R Z5241 u50 50) u114 114),Z665,Z665⟩,⟨Z1584,Z6905,Z1584,Z1584⟩,⟨Z2498,(R Z7593 u28 28),Z2498,Z2498⟩,Z3617⟩,⟨⟨(R u1 Z825 1),Z5516,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1773,Z7014,Z1773,Z1773⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7778,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z3841⟩⟩,⟨⟨⟨Z290,(R (R Z4400 u50 50) u114 114),Z290,Z290⟩,⟨(R u7 Z1139 7),(R Z5791 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R Z7255 u28 28),Z2136,Z2136⟩,(R u62 Z3181 62)⟩,⟨⟨(R u76 Z479 76),Z4969,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1388,(R Z6411 u28 28),Z1388,Z1388⟩,⟨(R u62 (R u38 Z2368 38) 62),Z7493,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3451⟩,⟨⟨Z704,(R (R (R Z5346 u50 50) u90 90) u114 114),Z704,Z704⟩,⟨Z1604,Z6928,Z1604,Z1604⟩,⟨Z2619,(R Z7633 u28 28),Z2619,Z2619⟩,Z3672⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5566 u50 50) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1830,Z7048,Z1830,Z1830⟩,⟨(R (R u120 (R Z2925 u118 118) 120) u128 128),Z7813,(R (R u120 (R Z2925 u118 118) 120) u128 128),(R (R u120 (R Z2925 u118 118) 120) u128 128)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4100 u50 50) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5632 u50 50) u114 114),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u38 Z1946 38),Z7093,(R u38 Z1946 38),(R u38 Z1946 38)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z325 71),(R (R Z4567 u50 50) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z1199 20),(R (R Z5862 u50 50) u114 114),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2243,(R Z7322 u28 28),Z2243,Z2243⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u76 Z588 76),(R (R Z5015 u50 50) u114 114),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1485,Z6638,Z1485,Z1485⟩,⟨Z2431,(R Z7529 u28 28),Z2431,Z2431⟩,Z3525⟩,⟨⟨(R u71 Z751 71),(R (R Z5425 u50 50) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),Z6965,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,(R Z7739 u28 28),Z2662,Z2662⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4255 u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1079,(R (R (R Z5681 u50 50) u100 100) u114 114),Z1079,Z1079⟩,⟨(R u71 Z2010 71),Z7147,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z364 71),Z4647,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1254 57),Z6142,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2295,Z7403,Z2295,Z2295⟩,Z3339⟩,⟨⟨Z641,(R (R Z5042 u50 50) u114 114),Z641,Z641⟩,⟨Z1557,Z6889,Z1557,Z1557⟩,⟨(R Z2475 u64 64),Z7562,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3579⟩,⟨⟨Z799,(R Z5480 u107 107),Z799,Z799⟩,⟨(R u38 Z1723 38),(R Z6992 u28 28),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7760 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3774⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4339,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1107,Z5761,Z1107,Z1107⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z7205 u28 28),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z4943 u90 90) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),Z6334,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2345 u125 125),Z7461,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3422⟩,⟨⟨(R Z678 u30 30),(R Z5268 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1589,Z6913,Z1589,Z1589⟩,⟨(R Z2505 u128 128),Z7598,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3633⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5526 u50 50) u100 100) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,Z7020,Z1791,Z1791⟩,⟨(R u120 Z2859 120),Z7787,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3860⟩⟩,⟨⟨⟨(R Z298 u102 102),(R Z4435 u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1146 7),(R Z5800 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2161,Z7265,Z2161,Z2161⟩,(R u126 Z3205 126)⟩,⟨⟨Z509,Z4978,Z509,Z509⟩,⟨Z1392,Z6446,Z1392,Z1392⟩,⟨(R u126 Z2386 126),Z7498,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3458⟩,⟨⟨(R u7 Z713 7),(R (R Z5373 u90 90) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6936 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2626,(R Z7650 u28 28),Z2626,Z2626⟩,Z3690⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z5580,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1843 u4 4),Z7059,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z7828,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4195,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z5646,Z1023,Z1023⟩,⟨Z1977,Z7103,Z1977,Z1977⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z332 71),(R Z4591 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1217 120),Z6043,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2248,Z7336,Z2248,Z2248⟩,Z3318⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R Z5022 u107 107),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨(R Z1497 u125 125),Z6650,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2443,Z7539,Z2443,Z2443⟩,Z3531⟩,⟨⟨Z774,Z5433,Z774,Z774⟩,⟨(R u65 Z1692 65),Z6969,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,(R Z7744 u28 28),Z2666,Z2666⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4275 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R Z5691 u100 100),Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z7158,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z368 71),Z4671,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),Z6162,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2319,(R Z7413 u28 28),Z2319,Z2319⟩,Z3375⟩,⟨⟨Z649,(R (R (R Z5202 u50 50) u90 90) u114 114),Z649,Z649⟩,⟨Z1566,Z6893,Z1566,Z1566⟩,⟨(R Z2480 u64 64),Z7580,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3594⟩,⟨⟨(R u76 Z803 76),(R (R Z5488 u50 50) u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6996 u28 28),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7764 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4367,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z5768 u50 50) u114 114),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2095 57),(R Z7217 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3117⟩,⟨⟨Z450,Z4953,Z450,Z450⟩,⟨Z1372,Z6358,Z1372,Z1372⟩,⟨(R u62 Z2354 62),Z7469,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3428⟩,⟨⟨Z687,(R (R Z5286 u50 50) u114 114),Z687,Z687⟩,⟨Z1594,Z6919,Z1594,Z1594⟩,⟨(R u57 Z2522 57),Z7605,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3647⟩,⟨⟨(R u65 Z854 65),(R (R Z5545 u50 50) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1817 u67 67) u107 107),Z7025,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u117 Z2865 117),Z7798,(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4447 u50 50) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5806 u50 50) u107 107) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2185,Z7283,Z2185,Z2185⟩,Z3211⟩,⟨⟨Z519,(R (R Z4985 u50 50) u114 114),Z519,Z519⟩,⟨(R u76 Z1430 76),(R Z6550 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2401,(R Z7512 u28 28),Z2401,Z2401⟩,Z3472⟩,⟨⟨(R u7 Z720 7),(R (R Z5382 u90 90) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1633,Z6941,Z1633,Z1633⟩,⟨Z2638,(R Z7692 u28 28),Z2638,Z2638⟩,Z3707⟩,⟨⟨(R u20 Z926 20),(R (R (R Z5592 u50 50) u100 100) u114 114),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u117 Z1914 117),Z7064,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2941 57),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4075 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z5615,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u38 Z1930 38),Z7074,(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4489 u50 50) u100 100) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R (R Z5827 u50 50) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,Z7299,Z2196,Z2196⟩,(R Z3235 u64 64)⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R Z4995 u100 100),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R Z1469 u30 30),Z6602,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2412,Z7518,Z2412,Z2412⟩,Z3505⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5397 u50 50) u90 90) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1646,Z6950,Z1646,Z1646⟩,⟨Z2647,Z7714,Z2647,Z2647⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4223,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R Z5671 u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1990 7),(R Z7132 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4600 u50 50) u107 107) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),Z6082,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2259,(R Z7356 u28 28),Z2259,Z2259⟩,Z3323⟩,⟨⟨Z621,(R (R Z5030 u50 50) u114 114),Z621,Z621⟩,⟨(R u126 Z1536 126),Z6694,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2452 u107 107),Z7548,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3566⟩,⟨⟨Z788,(R (R (R Z5448 u50 50) u100 100) u114 114),Z788,Z788⟩,⟨(R u65 Z1701 65),Z6979,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2697 120),(R Z7750 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4292 u50 50) u90 90) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1098 u30 30),(R Z5701 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2030,Z7173,Z2030,Z2030⟩,(R u121 Z3055 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4688 u50 50) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1312 u28 28),Z6214,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2330,Z7440,Z2330,Z2330⟩,Z3385⟩,⟨⟨Z654,Z5237,Z654,Z654⟩,⟨Z1581,Z6898,Z1581,Z1581⟩,⟨Z2487,(R Z7590 u28 28),Z2487,Z2487⟩,Z3614⟩,⟨⟨(R u1 Z817 1),(R Z5509 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1766,Z7006,Z1766,Z1766⟩,⟨(R Z2850 u56 56),Z7772,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3835⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4391,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u7 Z1132 7),Z5782,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R Z7250 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u76 Z470 76),Z4965,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1385,Z6394,Z1385,Z1385⟩,⟨(R u62 Z2364 62),Z7480,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3446⟩,⟨⟨Z701,(R (R Z5318 u90 90) u107 107),Z701,Z701⟩,⟨Z1601,Z6925,Z1601,Z1601⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7616,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3656⟩,⟨⟨(R u20 Z875 20),(R Z5558 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1824,Z7036,Z1824,Z1824⟩,⟨(R u120 Z2911 120),Z7809,(R u120 Z2911 120),(R u120 Z2911 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4095,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z974 20),(R (R (R Z5619 u50 50) u107 107) u114 114),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u38 Z1940 38),(R Z7085 u28 28),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z321 71),(R Z4555 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z5846,Z1182,Z1182⟩,⟨Z2210,Z7311,Z2210,Z2210⟩,Z3257⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z5012 u107 107),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨Z1475,Z6615,Z1475,Z1475⟩,⟨Z2427,(R Z7526 u28 28),Z2427,Z2427⟩,Z3521⟩,⟨⟨(R u71 Z746 71),(R Z5419 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1657 u128 128),Z6959,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2658,(R Z7734 u28 28),Z2658,Z2658⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4232 u50 50) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1070,(R (R Z5678 u100 100) u107 107),Z1070,Z1070⟩,⟨(R u7 Z1996 7),Z7143,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4627 u50 50) u114 114),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u57 Z1245 57),Z6102,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u76 Z2284 76),Z7379,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3327⟩,⟨⟨Z631,Z5037,Z631,Z631⟩,⟨(R Z1547 u90 90),Z6886,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2461,Z7557,Z2461,Z2461⟩,Z3572⟩,⟨⟨(R u76 Z796 76),Z5472,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u38 Z1713 38),Z6985,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u117 Z2761 117),(R Z7754 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z4319,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1103,(R Z5756 u107 107),Z1103,Z1103⟩,⟨(R Z2055 u56 56),Z7197,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4928 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1362 u28 28),Z6294,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2339,(R Z7448 u28 28),Z2339,Z2339⟩,Z3412⟩,⟨⟨(R Z675 u30 30),(R Z5248 u100 100),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1585,Z6908,Z1585,Z1585⟩,⟨(R Z2501 u128 128),(R Z7594 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3618⟩,⟨⟨(R u65 Z840 65),(R Z5522 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,Z7016,Z1787,Z1787⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7779,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z3854⟩⟩,⟨⟨⟨Z294,Z4415,Z294,Z294⟩,⟨(R u7 Z1141 7),(R Z5795 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,Z7258,Z2151,Z2151⟩,(R u62 Z3182 62)⟩,⟨⟨(R u76 Z481 76),Z4971,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1389,Z6422,Z1389,Z1389⟩,⟨(R u126 Z2377 126),Z7494,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3452⟩,⟨⟨Z705,(R (R Z5353 u90 90) u100 100),Z705,Z705⟩,⟨Z1605,Z6929,Z1605,Z1605⟩,⟨Z2620,(R Z7646 u28 28),Z2620,Z2620⟩,Z3675⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5572 u50 50) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1832,Z7049,Z1832,Z1832⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7823,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4115,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R Z5638 u50 50) u114 114),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨(R u38 Z1948 38),(R Z7097 u28 28),(R u38 Z1948 38),(R u38 Z1948 38)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z326 71),(R (R Z4568 u50 50) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1206 u56 56),Z5939,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2244,Z7323,Z2244,Z2244⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u76 (R u68 Z589 68) 76),Z5016,(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨Z1487,Z6639,Z1487,Z1487⟩,⟨Z2435,(R Z7530 u28 28),Z2435,Z2435⟩,Z3527⟩,⟨⟨Z758,Z5426,Z758,Z758⟩,⟨(R u1 Z1666 1),Z6966,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2663,(R Z7741 u28 28),Z2663,Z2663⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4259 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1080,(R Z5686 u100 100),Z1080,Z1080⟩,⟨(R u71 Z2012 71),Z7148,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4649 u50 50) u114 114),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u121 Z1274 121),Z6150,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2310,Z7404,Z2310,Z2310⟩,Z3341⟩,⟨⟨Z644,(R (R Z5045 u50 50) u114 114),Z644,Z644⟩,⟨Z1560,Z6890,Z1560,Z1560⟩,⟨(R Z2477 u64 64),Z7564,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3589⟩,⟨⟨Z800,Z5481,Z800,Z800⟩,⟨(R u38 Z1730 38),(R Z6993 u28 28),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7761 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4343,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1113,(R (R Z5762 u50 50) u114 114),Z1113,Z1113⟩,⟨Z2083,Z7208,Z2083,Z2083⟩,Z3105⟩,⟨⟨Z436,(R Z4944 u90 90),Z436,Z436⟩,⟨(R Z1366 u28 28),Z6338,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2346 u125 125),Z7464,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3424⟩,⟨⟨Z680,(R (R Z5271 u50 50) u114 114),Z680,Z680⟩,⟨Z1590,Z6914,Z1590,Z1590⟩,⟨(R Z2506 u128 128),Z7601,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3642⟩,⟨⟨(R u65 Z849 65),(R Z5531 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),Z7021,(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,⟨(R u120 Z2860 120),Z7791,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4439,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),(R Z5801 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2162,Z7267,Z2162,Z2162⟩,(R u126 Z3206 126)⟩,⟨⟨(R Z514 u12 12),(R Z4979 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1393,Z6478,Z1393,Z1393⟩,⟨(R u126 Z2390 126),Z7499,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3469⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5376 u50 50) u90 90) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6937,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R Z7688 u28 28),Z2632,Z2632⟩,Z3691⟩,⟨⟨Z917,(R (R Z5589 u100 100) u107 107),Z917,Z917⟩,⟨Z1871,Z7060,Z1871,Z1871⟩,⟨(R u57 Z2938 57),Z7843,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4199,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,(R (R Z5663 u100 100) u107 107),Z1025,Z1025⟩,⟨(R u7 Z1981 7),Z7121,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4592 u107 107),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1222,Z6046,Z1222,Z1222⟩,⟨Z2250,Z7337,Z2250,Z2250⟩,Z3319⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5023 u50 50) u107 107) u114 114),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1498 u125 125),Z6659,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2448 u107 107),Z7541,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3533⟩,⟨⟨(R Z779 u12 12),(R Z5434 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1694 65),(R Z6972 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2674,(R Z7745 u28 28),Z2674,Z2674⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4279 u90 90) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1089,(R Z5692 u100 100),Z1089,Z1089⟩,⟨(R u71 Z2019 71),Z7163,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z369 71),(R (R Z4675 u50 50) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1280 121),Z6174,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2320,Z7414,Z2320,Z2320⟩,Z3376⟩,⟨⟨Z650,Z5212,Z650,Z650⟩,⟨Z1572,Z6894,Z1572,Z1572⟩,⟨Z2481,Z7581,Z2481,Z2481⟩,Z3595⟩,⟨⟨Z804,(R (R Z5494 u50 50) u114 114),Z804,Z804⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z6997 u28 28),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2825,(R Z7766 u28 28),Z2825,Z2825⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4371,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u118 118),Z5772,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2097 57),Z7218,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z3118 u128 128)⟩,⟨⟨Z459,Z4956,Z459,Z459⟩,⟨Z1373,(R Z6362 u28 28),Z1373,Z1373⟩,⟨(R u62 (R u38 Z2356 38) 62),Z7470,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3430⟩,⟨⟨Z692,(R (R Z5292 u50 50) u114 114),Z692,Z692⟩,⟨Z1595,Z6920,Z1595,Z1595⟩,⟨(R (R Z2530 u50 50) u53 53),Z7607,(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,Z3649⟩,⟨⟨(R u65 Z856 65),Z5549,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,Z7026,Z1819,Z1819⟩,⟨(R u117 Z2866 117),Z7799,(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z4448 u50 50) u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1163 71),(R Z5810 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2186,Z7293,Z2186,Z2186⟩,Z3231⟩,⟨⟨(R u76 Z522 76),Z4986,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1439 76),(R Z6554 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2402,Z7514,Z2402,Z2402⟩,Z3475⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5384 u50 50) u90 90) u107 107) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1634,Z6942,Z1634,Z1634⟩,⟨Z2642,(R Z7693 u28 28),Z2642,Z2642⟩,Z3708⟩,⟨⟨Z943,(R Z5597 u100 100),Z943,Z943⟩,⟨(R Z1919 u102 102),Z7068,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u57 Z2943 57),(R Z4059 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4083,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z968 u67 67) u84 84),Z5616,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u38 Z1931 38),Z7075,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4491 u50 50) u100 100) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R (R Z5838 u50 50) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,Z7300,Z2198,Z2198⟩,Z3254⟩,⟨⟨(R u76 Z578 76),(R (R (R Z4996 u50 50) u100 100) u114 114),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1470 u30 30),Z6603,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2413,(R Z7522 u28 28),Z2413,Z2413⟩,Z3512⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5403 u50 50) u90 90) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1654 u128 128),Z6952,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2649,Z7716,Z2649,Z2649⟩,Z3716⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4227,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u117 Z1058 117),(R (R Z5673 u100 100) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1992 7),(R Z7134 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z342 7),(R Z4615 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z6086,Z1235,Z1235⟩,⟨(R Z2264 u12 12),Z7363,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3324⟩,⟨⟨Z625,Z5034,Z625,Z625⟩,⟨(R u126 Z1541 126),Z6699,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2453 u107 107),Z7549,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3568⟩,⟨⟨(R u76 Z790 76),(R Z5453 u100 100),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1703 65),Z6980,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),(R Z7751 u28 28),(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4307 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5753 u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u38 Z2031 38),Z7176,(R u38 Z2031 38),(R u38 Z2031 38)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4689 u50 50) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6218,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2332,(R Z7444 u28 28),Z2332,Z2332⟩,Z3386⟩,⟨⟨Z657,(R Z5238 u107 107),Z657,Z657⟩,⟨Z1582,Z6899,Z1582,Z1582⟩,⟨Z2489,(R Z7591 u28 28),Z2489,Z2489⟩,Z3615⟩,⟨⟨(R u1 Z821 1),Z5511,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1767,Z7012,Z1767,Z1767⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7774,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3837⟩⟩,⟨⟨⟨Z268,Z4392,Z268,Z268⟩,⟨(R u7 Z1135 7),(R Z5789 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R Z7252 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z473,Z4966,Z473,Z473⟩,⟨Z1386,(R Z6409 u28 28),Z1386,Z1386⟩,⟨(R u62 (R u38 Z2365 38) 62),Z7484,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3447⟩,⟨⟨Z702,(R (R (R Z5321 u50 50) u90 90) u114 114),Z702,Z702⟩,⟨Z1602,Z6926,Z1602,Z1602⟩,⟨Z2613,Z7627,Z2613,Z2613⟩,Z3663⟩,⟨⟨(R u20 Z878 20),Z5559,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1826,Z7037,Z1826,Z1826⟩,⟨(R u120 Z2914 120),Z7810,(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4097 u50 50) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z977 20),(R Z5624 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u38 Z1943 38),Z7086,(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z322 71),Z4559,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1187 20),(R (R Z5855 u50 50) u114 114),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2212,Z7316,Z2212,Z2212⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u76 (R u68 Z586 68) 76),Z5013,(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨Z1481,Z6622,Z1481,Z1481⟩,⟨Z2429,(R Z7527 u28 28),Z2429,Z2429⟩,Z3522⟩,⟨⟨(R u71 Z748 71),Z5421,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1658 u128 128),(R Z6961 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2660,(R Z7736 u28 28),Z2660,Z2660⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4247,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R (R Z5679 u100 100) u107 107),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z7145,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z362 71),(R (R Z4628 u50 50) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),Z6114,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2287 76),(R Z7401 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3333⟩,⟨⟨Z632,Z5040,Z632,Z632⟩,⟨Z1553,Z6887,Z1553,Z1553⟩,⟨Z2463,Z7558,Z2463,Z2463⟩,Z3574⟩,⟨⟨(R u76 Z797 76),(R Z5473 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1714,Z6987,Z1714,Z1714⟩,⟨(R u117 Z2764 117),(R Z7757 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3764⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),Z4331,(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100)⟩,⟨Z1104,(R Z5759 u107 107),Z1104,Z1104⟩,⟨(R u120 Z2064 120),Z7198,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z4931 u50 50) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),(R Z6310 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2342 u125 125),(R Z7451 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3413⟩,⟨⟨(R Z676 u30 30),(R (R Z5249 u100 100) u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1586,Z6911,Z1586,Z1586⟩,⟨(R Z2503 u128 128),(R Z7595 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3619⟩,⟨⟨(R u65 Z843 65),(R (R Z5523 u100 100) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z7018,Z1788,Z1788⟩,⟨(R u120 Z2856 120),Z7780,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3858⟩⟩,⟨⟨⟨(R Z295 u102 102),Z4419,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1143 7),(R (R (R Z5796 u50 50) u107 107) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2157,Z7261,Z2157,Z2157⟩,(R u62 Z3191 62)⟩,⟨⟨Z484,Z4972,Z484,Z484⟩,⟨Z1390,Z6435,Z1390,Z1390⟩,⟨(R u126 Z2380 126),Z7496,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3454⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z6931,Z1606,Z1606⟩,⟨Z2623,(R Z7647 u28 28),Z2623,Z2623⟩,Z3677⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5575 u50 50) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1835,Z7055,Z1835,Z1835⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7825,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4119,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R Z5641 u50 50) u114 114),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨(R u38 Z1949 38),Z7098,(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z330 71),Z4583,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,Z6030,Z1210,Z1210⟩,⟨Z2245,(R Z7333 u28 28),Z2245,Z2245⟩,(R Z3263 u125 125)⟩,⟨⟨(R u76 (R u68 Z590 68) 76),Z5019,(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R Z1495 u125 125),Z6642,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2437,Z7531,Z2437,Z2437⟩,Z3528⟩,⟨⟨Z772,Z5429,Z772,Z772⟩,⟨(R u1 Z1672 1),Z6967,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2664,(R Z7742 u28 28),Z2664,Z2664⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4263 u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1082,(R (R (R Z5687 u50 50) u100 100) u114 114),Z1082,Z1082⟩,⟨(R u71 Z2013 71),Z7153,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4651 u50 50) u114 114),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u121 Z1276 121),Z6154,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2316,Z7406,Z2316,Z2316⟩,Z3372⟩,⟨⟨Z646,(R (R Z5046 u50 50) u114 114),Z646,Z646⟩,⟨Z1562,(R Z6891 u28 28),Z1562,Z1562⟩,⟨(R Z2478 u64 64),(R Z7568 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3591⟩,⟨⟨(R u76 Z801 76),(R (R Z5482 u50 50) u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1736 u50 50),(R Z6994 u28 28),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7762 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4347 u50 50) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,Z5766,Z1114,Z1114⟩,⟨(R u57 Z2086 57),Z7210,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3106⟩,⟨⟨Z440,(R (R (R Z4946 u50 50) u90 90) u114 114),Z440,Z440⟩,⟨Z1368,Z6342,Z1368,Z1368⟩,⟨Z2348,Z7465,Z2348,Z2348⟩,Z3425⟩,⟨⟨Z684,(R Z5277 u107 107),Z684,Z684⟩,⟨Z1591,Z6916,Z1591,Z1591⟩,⟨Z2507,Z7603,Z2507,Z2507⟩,Z3644⟩,⟨⟨(R u65 Z851 65),Z5543,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),Z7022,(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨(R u117 Z2862 117),Z7792,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4443,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5802 u50 50) u107 107) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2167,Z7273,Z2167,Z2167⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z515 u12 12),Z4981,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u76 Z1426 76),(R Z6538 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2393 126),Z7500,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3470⟩,⟨⟨(R u7 Z716 7),(R Z5380 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6938,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2635,(R Z7689 u28 28),Z2635,Z2635⟩,Z3694⟩,⟨⟨(R u20 Z919 20),(R Z5590 u100 100),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1897 u53 53),Z7061,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2939 57),Z7844,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4203,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R Z5665 u100 100),Z1044,Z1044⟩,⟨(R u7 Z1984 7),Z7123,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z334,(R Z4595 u107 107),Z334,Z334⟩,⟨(R u120 Z1223 120),(R Z6062 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2253,Z7338,Z2253,Z2253⟩,Z3320⟩,⟨⟨Z599,(R Z5024 u107 107),Z599,Z599⟩,⟨(R Z1499 u125 125),Z6674,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2449 u107 107),Z7542,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3550⟩,⟨⟨(R Z780 u12 12),Z5436,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1695 65),Z6973,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u20 Z2675 20),(R Z7746 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4283 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1092,(R (R (R Z5693 u50 50) u100 100) u114 114),Z1092,Z1092⟩,⟨(R u71 Z2021 71),Z7164,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z370 71),(R (R Z4676 u50 50) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1282 u90 90),Z6178,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2321,Z7418,Z2321,Z2321⟩,Z3380⟩,⟨⟨Z651,(R (R Z5216 u50 50) u114 114),Z651,Z651⟩,⟨Z1574,Z6895,Z1574,Z1574⟩,⟨Z2482,Z7584,Z2482,Z2482⟩,Z3596⟩,⟨⟨Z808,(R (R Z5497 u50 50) u114 114),Z808,Z808⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6999 u28 28),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2842,(R Z7768 u28 28),Z2842,Z2842⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4375 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u118 118),(R (R Z5774 u50 50) u114 114),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2115 121),Z7241,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3119 u128 128)⟩,⟨⟨Z460,(R Z4957 u107 107),Z460,Z460⟩,⟨Z1375,Z6370,Z1375,Z1375⟩,⟨(R u62 Z2358 62),Z7471,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3441⟩,⟨⟨Z693,(R (R Z5298 u50 50) u114 114),Z693,Z693⟩,⟨Z1597,(R Z6922 u28 28),Z1597,Z1597⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7608,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3651⟩,⟨⟨Z859,Z5550,Z859,Z859⟩,⟨Z1820,Z7027,Z1820,Z1820⟩,⟨Z2868,Z7801,Z2868,Z2868⟩,Z3868⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4467,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),(R (R Z5817 u50 50) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,Z7295,Z2187,Z2187⟩,(R Z3232 u64 64)⟩,⟨⟨(R u76 Z525 76),Z4990,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6558 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2403,Z7515,Z2403,Z2403⟩,Z3500⟩,⟨⟨(R u7 Z723 7),(R (R Z5385 u90 90) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,Z6946,Z1637,Z1637⟩,⟨Z2643,(R Z7695 u28 28),Z2643,Z2643⟩,Z3710⟩,⟨⟨Z958,(R Z5608 u107 107),Z958,Z958⟩,⟨(R u38 Z1925 38),Z7069,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u57 Z2944 57),Z4063⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31675 ok31675)
