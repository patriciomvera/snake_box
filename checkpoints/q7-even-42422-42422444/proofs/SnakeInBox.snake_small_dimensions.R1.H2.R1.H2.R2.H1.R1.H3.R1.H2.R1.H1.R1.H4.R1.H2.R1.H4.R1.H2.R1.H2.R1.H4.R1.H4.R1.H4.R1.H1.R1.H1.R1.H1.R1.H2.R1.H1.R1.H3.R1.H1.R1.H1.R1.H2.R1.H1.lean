import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s15527 : Store4 := (node (node (node (node (node (lf 548869) (lf 5033730115) (lf 7315693645) (lf 119858981978166)) (node (lf 117108525670533) (lf 120410282221763) (lf 206716307144808) (lf 1130500272888872972)) (node (lf 8338730055520019054755) (lf 12544308438262509879364) (lf 3547567) (lf 1130534359763107882)) (node (lf 4362477585) (lf 17114587355) (lf 100066027552796) (lf 1071984262045827080))) (node (node (lf 11074117765) (lf 125907840311491) (lf 974947) (lf 139651399532616)) (node (lf 86871888846994) (lf 8707854107422429315212) (lf 1941693) (lf 138000520839190)) (node (lf 3288653861) (lf 2040009) (lf 3440987) (lf 1130517868430622782)) (node (lf 855785096552530086) (lf 107598678076773038304280612) (lf 112161729380396) (lf 1044942872669356054))) (node (node (lf 774704907479523460) (lf 1468229558850879559) (lf 2056371) (lf 126458065109076)) (node (lf 1302559) (lf 16040730831) (lf 17249018049) (lf 1130511268944838682)) (node (lf 1400994) (lf 6510321755) (lf 3309935) (lf 792714901499052040)) (node (lf 12953559213) (lf 128108608413863) (lf 123156845821996) (lf 1044936279760633894))) (node (node (lf 663569) (lf 12101532530700077006856) (lf 8523800631) (lf 138000118136840)) (node (lf 6510092317) (lf 8265082710607389065360) (lf 3293455) (lf 1130500274633703462)) (node (lf 8707709976289488486564) (lf 15101304989) (lf 3441021) (lf 936839987327189000)) (node (lf 139650796011678) (lf 128108608659657) (lf 119860995244116) (lf 139650796011678)))) (node (node (node (lf 1335429) (lf 15235326147) (lf 15906480301) (lf 112163071557696)) (node (lf 1252030385236402194) (lf 119860459299010) (lf 2089211) (lf 137998641578004)) (node (lf 125905692565637) (lf 14295802005) (lf 3227975) (lf 1130512369932877872)) (node (lf 11879678096) (lf 1843297) (lf 8265060165114212745244) (lf 8560054939110678544396))) (node (node (lf 13221798021) (lf 125907571875973) (lf 811059) (lf 9150539935839179931724)) (node (lf 119857371898002) (lf 5436465223) (lf 69826975096895) (lf 138001997414422)) (node (lf 7046832167) (lf 52233044189259) (lf 3318163) (lf 1130514570432561222)) (node (lf 1107989974220161190) (lf 130307497435301) (lf 100067101294636) (lf 7674593222366639472676))) (node (node (lf 1216014783430770704) (lf 15503843527) (lf 9224480056518695862450) (lf 9371981937213971415130)) (node (lf 778271) (lf 14966972615) (lf 3219847) (lf 1130534358689366042)) (node (lf 24741897609229) (lf 6510321749) (lf 3252619) (lf 1044916484389896200)) (node (lf 4362592311) (lf 8781695141208057757862) (lf 116560447045686) (lf 8560081977201117233194))) (node (node (lf 14027202705) (lf 128107132035271) (lf 2040055) (lf 138001863180296)) (node (lf 1335331) (lf 1008921229187940496) (lf 3178785) (lf 1130514568285077542)) (node (lf 3288719403) (lf 1826911) (lf 3383707) (lf 107764488110088)) (node (lf 106115691421873) (lf 136355080077512) (lf 123159932829786) (lf 106115691421873)))) (node (node (node (lf 1597603) (lf 1613893) (lf 8523735119) (lf 126456722931776)) (node (lf 172041) (lf 114912724082885) (lf 2105595) (lf 1130507970007253012)) (node (lf 1026915284114751620) (lf 1827015) (lf 3195211) (lf 1130534360165761072)) (node (lf 12282388627) (lf 827491) (lf 8043735265026314502172) (lf 828747003763834900))) (node (node (lf 9887797112474236461060) (lf 8412670172896167502018) (lf 2007251) (lf 8412724216084984234060)) (node (lf 1946329101) (lf 6375989323) (lf 1720444884563509310) (lf 138004279394326)) (node (lf 7046733833) (lf 12765561280206010400794) (lf 3424613) (lf 1130517869235929162)) (node (lf 136352328261814) (lf 9003074083391570215076) (lf 9150485875051465343020) (lf 828759099465662500))) (node (node (lf 13825720464) (lf 57729259987013) (lf 2040053) (lf 16845283336)) (node (lf 4228112407) (lf 1712209) (lf 3514795) (lf 138001058660388)) (node (lf 97318390292645) (lf 6241820701) (lf 3449251) (lf 747687700647411720)) (node (lf 8523341871) (lf 1908841) (lf 1572928) (lf 936857586492899398))) (node (node (lf 12013707411) (lf 1044949476249747652) (lf 17114783927) (lf 138003608223752)) (node (lf 11476967587) (lf 14698586323) (lf 3391789) (lf 1130500274902138922)) (node (lf 3154468903) (lf 12913288357382577569822) (lf 112160655638556) (lf 1044939574134423560)) (node (lf 106115557171377) (lf 7449698347) (lf 1867876) (lf 106115557171377)))) (node (node (node (lf 4630585349) (lf 55531042086981) (lf 17047609574) (lf 125357748158536)) (node (lf 6107144219) (lf 112713566560397) (lf 2105581) (lf 137999044263958)) (node (lf 127005875298467) (lf 1745097) (lf 3424597) (lf 138003608961118)) (node (lf 65425170161703) (lf 15369789603) (lf 119857237147676) (lf 8560036929110215540756))) (node (node (lf 112711552868493) (lf 8412670172896167501956) (lf 2023635) (lf 8265123246295321624660)) (node (lf 990895282651873428) (lf 7449862223) (lf 9445881521099733975230) (lf 1130496975293464602)) (node (lf 368683) (lf 9224371956933029675162) (lf 3359083) (lf 1130534362313244752)) (node (lf 172627486720042) (lf 108203214782563847118798886) (lf 112161729380396) (lf 8560226089090658467876))) (node (node (lf 139273) (lf 57729796874309) (lf 8523817079) (lf 16844505096)) (node (lf 14966841503) (lf 12396644407632502259728) (lf 3162383) (lf 1130517866685792292)) (node (lf 97318390243469) (lf 14832853197) (lf 3219847) (lf 999889283538255880)) (node (lf 140200686117023) (lf 8121032805) (lf 116561923440716) (lf 8560226106682844512324))) (node (node (lf 945853788618653843) (lf 6107537483) (lf 2039929) (lf 1130488178260787212)) (node (lf 12013854883) (lf 1728707) (lf 3440955) (lf 1130514568553513002)) (node (lf 7449468967) (lf 17114603743) (lf 125354795368476) (lf 936857579513495560)) (node (lf 1153027620231151792) (lf 1630362445313294378) (lf 8043645207327418089526) (lf 1153027620231151792))))) (node (node (node (node (lf 548883) (lf 5033746499) (lf 7315693613) (lf 9371927874227233570870)) (node (lf 116558702747794) (lf 981897982156300482) (lf 141303956300009) (lf 1130507969470382092)) (node (lf 1351717) (lf 12544308438262509879316) (lf 3178821) (lf 138001058758704)) (node (lf 11215908654132681342992) (lf 17114587343) (lf 105563585773596) (lf 828743704692031500))) (node (node (lf 13221601413) (lf 125908377182403) (lf 974931) (lf 8043735291414593568844)) (node (lf 981871590655615122) (lf 8707854109071898083468) (lf 1810621) (lf 16845832214)) (node (lf 2617548809) (lf 15101239497) (lf 3539291) (lf 1130525565012131902)) (node (lf 9076653869361651925158) (lf 130307497681093) (lf 116559775957036) (lf 1044949469739221014))) (node (node (lf 918820095555379332) (lf 1468229558850871362) (lf 1859795) (lf 139652204838996)) (node (lf 253979) (lf 13893198023) (lf 17248821441) (lf 1130512368456482842)) (node (lf 1417261) (lf 6241869909) (lf 3482023) (lf 101165002031112)) (node (lf 12953559197) (lf 131407143297191) (lf 126455380754476) (lf 7674728331454972461094))) (node (node (lf 5436219409) (lf 114912455614661) (lf 7986798647) (lf 138000520839176)) (node (lf 532497) (lf 941365585509941392) (lf 3326223) (lf 138001058676774)) (node (lf 8707709976289488486540) (lf 14832804045) (lf 3473789) (lf 999890383049900040)) (node (lf 1581121) (lf 136904835899593) (lf 123159530176596) (lf 1581121)))) (node (node (node (lf 1597573) (lf 13624729795) (lf 130307430383788) (lf 116561118134336)) (node (lf 188437) (lf 119860593516738) (lf 2056411) (lf 1130494775867523092)) (node (lf 94569074278532) (lf 9003002017000365523092) (lf 3293511) (lf 1130514568956166192)) (node (lf 12886352016) (lf 6510338129) (lf 8412634117704157593628) (lf 8560081960708442816524))) (node (node (lf 598025) (lf 125908377247941) (lf 13651122103079349665842) (lf 9371900864724097204300)) (node (lf 1286173) (lf 6376005711) (lf 69826438225983) (lf 138002265882646)) (node (lf 7046750217) (lf 52232909905995) (lf 3514795) (lf 1130517868967493702)) (node (lf 136902151184567) (lf 9003074085041039229124) (lf 8043645201829859950636) (lf 8191102056431446442020))) (node (node (lf 1302673) (lf 1035941177416278210) (lf 991349) (lf 139652607492186)) (node (lf 2080595991) (lf 16040714439) (lf 3252619) (lf 1130494776941264932)) (node (lf 26941055082509) (lf 6510321741) (lf 3375481) (lf 84664140349448)) (node (lf 8523358271) (lf 9076843046387410583718) (lf 123157516910646) (lf 1044936280431722544))) (node (node (lf 1204243) (lf 128107132035269) (lf 16712130743) (lf 138001997414408)) (node (lf 2885984291) (lf 6107603027) (lf 3227943) (lf 1130517866820010022)) (node (lf 3288719399) (lf 69825498701915) (lf 94568469331996) (lf 108863999754248)) (node (lf 106115691389105) (lf 7449976907) (lf 1785946) (lf 106115691389105)))) (node (node (node (lf 106663500726404) (lf 46734412161093) (lf 8523735087) (lf 139650862661696)) (node (lf 1269787) (lf 121510062301387) (lf 2056429) (lf 1130512368053829652)) (node (lf 125355869642884) (lf 2023623) (lf 3178833) (lf 138001998348358)) (node (lf 1499191) (lf 843875) (lf 8265096193911231774748) (lf 6493992585651732906004))) (node (node (lf 9887797121270329483268) (lf 7822338331541218279556) (lf 2007219) (lf 123158993305676)) (node (lf 86322065875085) (lf 7449731147) (lf 140203773386943) (lf 138004682096662)) (node (lf 7046832137) (lf 122610245001371) (lf 3457381) (lf 1130525565817438282)) (node (lf 16644571321) (lf 9003074085041038983332) (lf 7822338316140471222316) (lf 8560081973902582349860))) (node (node (lf 139277) (lf 40136939708425) (lf 2007269) (lf 137999045009434)) (node (lf 6375858207) (lf 53331750395977) (lf 3178765) (lf 1130507971080994852)) (node (lf 97318390292621) (lf 6241755165) (lf 3473785) (lf 792723697592205320)) (node (lf 96114251527134608588390430) (lf 8121032807) (lf 112163608428616) (lf 1044949475108126800))) (node (node (lf 14161191059) (lf 1663051) (lf 2023655) (lf 138004279394312)) (node (lf 12013838499) (lf 14295916739) (lf 3309873) (lf 138001058709546)) (node (lf 4228243499) (lf 15101321435) (lf 116558702215196) (lf 891820483057057800)) (node (lf 141300197695665) (lf 6644391979) (lf 1884262) (lf 141300197695665)))) (node (node (node (lf 2483134469) (lf 97926090784102505085681668) (lf 16040902862) (lf 9150611991234194735176)) (node (lf 6107160603) (lf 114912724033677) (lf 2105565) (lf 137999715434518)) (node (lf 12215181474) (lf 2040021) (lf 3473749) (lf 1130511271360757822)) (node (lf 105015777091763) (lf 15504007363) (lf 8412724189696705167388) (lf 8560081965106489327636))) (node (node (lf 95118293049477) (lf 1630279) (lf 2023603) (lf 119860995244116)) (node (lf 990895282651873420) (lf 14027448523) (lf 17249067257) (lf 1130500273828397082)) (node (lf 385067) (lf 9224371956933029609626) (lf 3391851) (lf 1130534363252768862)) (node (lf 172627486720026) (lf 128108608643271) (lf 8486484153190006341676) (lf 8560289139485441769508))) (node (node (lf 3288473609) (lf 44535120437257) (lf 8121147495) (lf 137999044263944)) (node (lf 532511) (lf 123709085573321) (lf 3211535) (lf 1130525563267301412)) (node (lf 130304007577741) (lf 14832853149) (lf 3375485) (lf 1044925280483049480)) (node (lf 140200551833759) (lf 7047258185) (lf 119860458373196) (lf 8560226107782356140102))) (node (node (lf 1220629) (lf 6107553867) (lf 1693419988264583272) (lf 1130493675819008012)) (node (lf 15235080355) (lf 1728659) (lf 3522875) (lf 1130517867088445482)) (node (lf 7449600047) (lf 15101321375) (lf 1277980) (lf 1044943972181000200)) (node (lf 1153027620096901296) (lf 893029) (lf 105565330604086) (lf 1153027620096901296))))) (node (node (node (node (lf 1161964990027153412) (lf 13624713411) (lf 15906676941) (lf 123157516910646)) (node (lf 116558232961156) (lf 113263389532354) (lf 16712016057) (lf 1130512367516958732)) (node (lf 6778363941) (lf 12544308438262509764628) (lf 3162439) (lf 1130507971886301232)) (node (lf 106114751766673) (lf 17114587295) (lf 7822338307344378200092) (lf 828747003226963980))) (node (node (lf 11074183301) (lf 125907840344261) (lf 974899) (lf 8265096220299510841420)) (node (lf 119857371906203) (lf 1695823) (lf 9445858999802391134396) (lf 138001460477974)) (node (lf 7046750245) (lf 136354475966664) (lf 3162463) (lf 1130531062570352702)) (node (lf 1107986675685277862) (lf 130307766132933) (lf 123156845821996) (lf 6494001601647080685604))) (node (node (lf 918828891648401540) (lf 127007486189767) (lf 1859763) (lf 9371954915616207143002)) (node (lf 253975) (lf 14966972619) (lf 1157564758855778496) (lf 1130514567479771162)) (node (lf 26941055131685) (lf 6241869901) (lf 3359091) (lf 855765297221763080)) (node (lf 12684992669) (lf 9076870068535266394310) (lf 139649520484396) (lf 8560226090190170095654))) (node (node (lf 11879456909) (lf 128106595147973) (lf 17114800375) (lf 16845832200)) (node (lf 794689) (lf 1008921229322190992) (lf 3227927) (lf 1130507971215212582)) (node (lf 8707709974640019669132) (lf 14832803997) (lf 3506557) (lf 1044926379994693640)) (node (lf 4362592305) (lf 136355080093924) (lf 1736788) (lf 4362592305)))) (node (node (node (lf 1335443) (lf 15235375299) (lf 1957999) (lf 119859653066816)) (node (lf 1543675913) (lf 1679437) (lf 893021) (lf 1130496974890811412)) (node (lf 125355869642914) (lf 1827027) (lf 3342663) (lf 1130517867491098672)) (node (lf 450611) (lf 15101321425) (lf 112160655638556) (lf 936830091722407956))) (node (node (lf 1155085) (lf 125907840311429) (lf 2023669) (lf 8265123241897275113548)) (node (lf 1946378261) (lf 7449747535) (lf 1720444884563640414) (lf 138002668584982)) (node (lf 3288637449) (lf 52232909840411) (lf 3375461) (lf 1130525565549002822)) (node (lf 12886417590) (lf 9003074085041039229092) (lf 105564659515436) (lf 8560036937906308562980))) (node (node (lf 1695889) (lf 1646665) (lf 958565) (lf 139653010145376)) (node (lf 4228112411) (lf 16040845519) (lf 3318163) (lf 1130496975964553252)) (node (lf 11068532859376786292772) (lf 6510321693) (lf 3408249) (lf 114354578178056)) (node (lf 69823350956087) (lf 9076870068535266164902) (lf 1490998) (lf 891820490707484740))) (node (node (lf 1812127763) (lf 15638012101) (lf 17114783975) (lf 138002265882632)) (node (lf 2886000675) (lf 5704933395) (lf 3309863) (lf 1130525563401519142)) (node (lf 4228259887) (lf 12913153249393756454942) (lf 8043555121041219354652) (lf 114361557975048)) (node (lf 141300197744825) (lf 7315677259) (lf 125359358771296) (lf 141300197744825)))) (node (node (node (lf 872488965) (lf 55530505183301) (lf 13503584176538181550126) (lf 9150503904843137646664)) (node (lf 1946378259) (lf 130306155323595) (lf 2056413) (lf 1130514567077117972)) (node (lf 6912663591) (lf 135254830104774) (lf 3342673) (lf 138002266783818)) (node (lf 34638307680295) (lf 15504023779) (lf 116558702215196) (lf 8560027921910960783380))) (node (node (lf 95118293082253) (lf 8412634141899923931268) (lf 2056439) (lf 125358016593996)) (node (lf 846763051944411276) (lf 6375989319) (lf 9445881521099734106334) (lf 1130493676758532122)) (node (lf 1333122667527831560) (lf 120410684874907) (lf 3506533) (lf 1130534361910591562)) (node (lf 4228276267) (lf 1892455) (lf 8043699245025388494892) (lf 1044936279626416164))) (node (node (lf 3288473613) (lf 57729796874311) (lf 2007253) (lf 137998104625160)) (node (lf 12819095707) (lf 101553310987325458780586000) (lf 3244301) (lf 1130512369127571492)) (node (lf 95119232770189) (lf 15101305051) (lf 3506553) (lf 101166075904008)) (node (lf 106115691372703) (lf 7047274569) (lf 123158724870216) (lf 1044957171689521246))) (node (node (lf 12013756563) (lf 50032947060803) (lf 16577781943) (lf 138004682096648)) (node (lf 15235063971) (lf 14295916691) (lf 3359035) (lf 1130507971483648042)) (node (lf 7449468971) (lf 123710025195727) (lf 119857237147676) (lf 936856480001851400)) (node (lf 9445602264933595545776) (lf 1630363545496207434) (lf 2031736) (lf 9445602264933595545776)))) (node (node (node (lf 4630618117) (lf 97926681079912863791333380) (lf 17047609550) (lf 126457259802696)) (node (lf 10404368998033204142098) (lf 8707854109071898132676) (lf 2105533) (lf 137999849668630)) (node (lf 15436406946) (lf 1843401) (lf 3490133) (lf 1130512370872401982)) (node (lf 105015777091751) (lf 15504007331) (lf 139648446742556) (lf 114361557975062))) (node (node (lf 112711552835717) (lf 1468216364308684866) (lf 2056419) (lf 123159530176596)) (node (lf 8117414155484147122316) (lf 14027448519) (lf 17249067233) (lf 138001058578458)) (node (lf 1409195) (lf 9224362949183415074970) (lf 3457387) (lf 738671705165299720)) (node (lf 172627486654490) (lf 131407277777095) (lf 119858310889516) (lf 828759099599880230))) (node (node (lf 5435957257) (lf 57729259970569) (lf 8121147447) (lf 137999715434504)) (node (lf 532509) (lf 123709085556881) (lf 3244303) (lf 1130534359360454692)) (node (lf 103915460010125) (lf 15101305045) (lf 3391869) (lf 792724797103849480)) (node (lf 139650863194294) (lf 8121032777) (lf 123158993305676) (lf 139650863194294))) (node (node (lf 5704491029) (lf 12175256455500821782594) (lf 1693419988264583272) (lf 1130494775330652172)) (node (lf 12013887651) (lf 14698569923) (lf 3277119) (lf 1130525563669954602)) (node (lf 1450033) (lf 140202833862815) (lf 139648446742556) (lf 1044949469739221000)) (node (lf 1597507) (lf 893005) (lf 112162400469046) (lf 1597507))))) (node (node (node (node (lf 1204357) (lf 14161584323) (lf 15906676909) (lf 126456051843126)) (node (lf 116558702747780) (lf 119860593524939) (lf 9445854497302812360888) (lf 1130525561656688652)) (node (lf 125905692565667) (lf 121510330785989) (lf 3211591) (lf 1130511270421233712)) (node (lf 12886352044) (lf 9371954918371161129118) (lf 8043699236229295472668) (lf 8560027917512914272268))) (node (node (lf 13221666949) (lf 125908377215173) (lf 811091) (lf 116561923440716)) (node (lf 119857237680274) (lf 5436465227) (lf 2089087) (lf 138001863180310)) (node (lf 3288653833) (lf 1794139) (lf 3277151) (lf 1130534361105285182)) (node (lf 1107989974287311014) (lf 128108474179749) (lf 1409068) (lf 828753601907441700))) (node (node (lf 918828892453707908) (lf 15503794375) (lf 1728691) (lf 126458467762266)) (node (lf 516127) (lf 16040714443) (lf 3195139) (lf 1130517866014703642)) (node (lf 26941055131661) (lf 6241869853) (lf 3391859) (lf 936830091722391560)) (node (lf 1564735) (lf 9076870068535266394278) (lf 112162400469046) (lf 8560289140584953397286))) (node (node (lf 14026940557) (lf 14027399367) (lf 16712130791) (lf 138001460477960)) (node (lf 10625756967207314882576) (lf 1008921229322158224) (lf 3195163) (lf 1130512369261789222)) (node (lf 8707709976289488437388) (lf 14832738461) (lf 3359103) (lf 1044931877552914440)) (node (lf 106115691421881) (lf 136355080093896) (lf 139652204838996) (lf 106115691421881)))) (node (node (node (lf 1597587) (lf 8338874188302428700867) (lf 8523735143) (lf 9371927879724791709760)) (node (lf 188425) (lf 44535388921869) (lf 208914994790492) (lf 1130500273425743892)) (node (lf 125355399856260) (lf 1728711) (lf 3457353) (lf 1130525564072607792)) (node (lf 12282388643) (lf 1153045214564942032) (lf 9371864809538799108124) (lf 1044916484389912596))) (node (node (lf 9887652997286160605188) (lf 125908377182341) (lf 2056437) (lf 119860458373196)) (node (lf 1946378253) (lf 5302214727) (lf 1720444884563640382) (lf 138003608223766)) (node (lf 7046832165) (lf 12765570287955625000986) (lf 3391845) (lf 1130534361642156102)) (node (lf 16644513974) (lf 9003056068993060733092) (lf 9371810775139363586092) (lf 8560054952304818077732))) (node (node (lf 1695903) (lf 44535120453701) (lf 958549) (lf 136354743648356)) (node (lf 6375596059) (lf 8781650092566125297862) (lf 3350935) (lf 1130500274499485732)) (node (lf 11068532857727317475340) (lf 6241820749) (lf 3424633) (lf 127550328324104)) (node (lf 8523341879) (lf 9076870067985174806694) (lf 139650191573046) (lf 936856486981271620))) (node (node (lf 10403094675) (lf 15638077641) (lf 2089207) (lf 138002668584968)) (node (lf 11208532131) (lf 1745107) (lf 3457321) (lf 1130534359494672422)) (node (lf 7449485359) (lf 105785658228184424664121374) (lf 100066027552796) (lf 127555697704968)) (node (lf 141300197744817) (lf 7315480619) (lf 1835104) (lf 141300197744817)))) (node (node (node (lf 2483101701) (lf 55531042054213) (lf 140203773452495) (lf 9150539933640156676168)) (node (lf 50029725442067) (lf 114912724082829) (lf 2056381) (lf 1130534358286712852)) (node (lf 10847144912193109418018) (lf 1843413) (lf 3391829) (lf 138002669437008)) (node (lf 34638307581975) (lf 15369789635) (lf 9371900838335818137628) (lf 6494001592850987663380))) (node (node (lf 112710479126669) (lf 8412670170696942895236) (lf 2023651) (lf 9150611993433217990732)) (node (lf 990878240020267148) (lf 7449731143) (lf 9445881521099734106302) (lf 1130494776270176282)) (node (lf 1400875) (lf 9224371956933029675210) (lf 3457383) (lf 1130525566220091472)) (node (lf 4228210715) (lf 61029808136231) (lf 8412634126500250615852) (lf 7674728330355460833316))) (node (node (lf 5435957261) (lf 44535120453641) (lf 2023543) (lf 137998641561608)) (node (lf 14966579355) (lf 12396576851988690042896) (lf 3326221) (lf 1130514568150859812)) (node (lf 103915728511141) (lf 14832853205) (lf 3187075) (lf 936838887815544840)) (node (lf 140200686117047) (lf 66527500738633) (lf 1638472) (lf 8560181070686570725444))) (node (node (lf 14161240211) (lf 5167996995) (lf 2023607) (lf 137998104707084)) (node (lf 11476983971) (lf 1794259) (lf 3391803) (lf 1130512369530224682)) (node (lf 4228243495) (lf 140202833862875) (lf 123155772080156) (lf 1044942872669356040)) (node (lf 1153027620231151800) (lf 1630363545496207402) (lf 2080894) (lf 1153027620231151800)))) (node (node (node (lf 10000375941) (lf 125907571876035) (lf 139654017630414) (lf 136352864600136)) (node (lf 120407060603027) (lf 8707854109071898132620) (lf 1941725) (lf 138000118136854)) (node (lf 15436529831) (lf 2040033) (lf 3391835) (lf 1130514569895690302)) (node (lf 135802505339063) (lf 107598678076773038304280644) (lf 100067101294636) (lf 1044939574134423574))) (node (node (lf 112711552966797) (lf 12027736546106405347394) (lf 2056403) (lf 9150611997831264501844)) (node (lf 990895282651824268) (lf 14966989007) (lf 17249067201) (lf 1130507970409906202)) (node (lf 11544125602) (lf 1810525) (lf 3285391) (lf 747678904554258440)) (node (lf 172626681348122) (lf 131407277777063) (lf 9371927868729675431980) (lf 8560081975002093977638))) (node (node (lf 401425) (lf 57729796874249) (lf 8523800679) (lf 137999849668616)) (node (lf 794653) (lf 1008921229322191048) (lf 3260687) (lf 1130496976098770982)) (node (lf 130303739076749) (lf 15101305037) (lf 3416479) (lf 101166210138120)) (node (lf 139650863194270) (lf 136904835916005) (lf 1671244) (lf 139650863194270))) (node (node (lf 117108525670547) (lf 120410416455883) (lf 206716307161204) (lf 1130496974353940492)) (node (lf 15235113123) (lf 14698569875) (lf 3350935) (lf 1130531061228175402)) (node (lf 4362477613) (lf 14967070927) (lf 8043600157037493141532) (lf 1044957166320730120)) (node (lf 4765294659) (lf 892973) (lf 116560447045686) (lf 4765294659))))))
set_option maxRecDepth 524288 in
private def p15527 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a7407b869f02e60164060804909be14fc27e881b0d42079409981d30d6212ac33b86b29037035c35782b101aa1a94035869d01ee1a7c0b980590182012426f853f09fa013c24488630182012c25581d303c6062a33bc04f09120efc20f42b580d61a7407b869f009e122c409811b023e1a6c008813105161ac435583bf07e21aca035c0d701aa0304245808f0d4a1abc02c81770562206c15a80490cee136426d80150aae156426984c702461a6c0a8869f01da01ac05380ab027200ba40dc08f024e1a82344c2b9103509de24584890396180a035c04f0916003c035806f0516001434486ab04ee02c401842b5816621aa158c48b05620ad435587ff0d511b3e36788270de1220643f86c882a303c40a8487f836e1c0243ec0f102c521ee27f850c90f3054c09e48779082012243ac6f1036e1c120a8c151027d21ce0ce81f88da303bc36844cb804a132a2a8c44b0aa121c63f3806f017d21be24b84950916001c0128021017e029a27bc55f09ed21b63f3806f011e21ae048868890d3012c0c544d789fe135a020c06502b20102433c2530d8111f623e8865891e15342af855c89df150c2774863883a1aca23fc44b05d60d0c23f41dd891207ac0ee455188b211f228fc55f0a3d153e2a8854e8a2f157c28b486185161c7a415c71f05661c9a059c48b00de02cc05346e3831a073c0dd46658912159e160841c896315a42b384b082fb1ae41f886c4822705f441584c902261b8c09386648feb1fd432d482b905610d4220848903c2044c0d28489083210d421f83c3062a217e2448833859a1072415c11302fa10d4244843f009e036420f882b10652176160805090b705a40b586de8227044c42d819d1091216e089817d1096122442cc56d03c120ae1e183148b7f122420e44cd80de208a265c0ef0215044e0898127109e196401283bd8116195a089c4cd1046132c20681c7091612240938129109e194432c865b0ce6022c32b8485010a044c18486690b620ef420e8555058e0b343fa85be8b63122420c43bd89120f841de85b10cd6107412782c10cdd15b6027841c899b003426644cb82aa030426587e7001a001c266c10b109d132e06280c30d3105560be88171096049c0aa82b3056e21320aac8171096049c02f816f09920554330804909ba132c27584cd0272122c21e843507e219b43ff83cf0ad91336076816f0912050c41483f10cda213441b83b7099a20ac08b4155827a20a40aa884e90af122c37c87ff0ded215607683b7022d214e036808890a31a7c346808d0cc1213e09081270cb92136245866d0ffe19aa425c4c910931a74047865e908f0fc4374470389160acc15b86e90ffe1b9a27ac56909e9015602d80550e0620dc32a48458dd20edc39447f189161adc36283b70ffe1b0a2a2c42b091e1fc42a24821874210ac410852c808300840204843818602bc0248031108313642ab84d2906f0aec41b483f85660adc39444cf8a1a012426784e2907b012411f84dd0a92142241dc4ed0a52142a41cc0e902811b6e1db86da906f122c40f4833892e12442448441086a06940fd81dc8db7080c12146cd801a0502340c48b05660adc2e1c70b0ffe1c222b6c4890b86103c2e244f38ffe1cb2264c817099213cc27244cd899a0ab433744f3905204f424b8495091612240ce81e10236013c06c80d5002203bc05d828b09e61aec34086cf0de21c3c38580af065a05242b644f389e60fc436d86d689e7125c24a80bb091619fc36686b90df21bf40a580af065a15b2264c4c901de1b44272c6a3011e1992044c04909ba132c2728088899b05bc3818183809213840c184cd09e51c0e031805b0cdd1326264882f02360674381482f8d36023c32e46d1833a046a264c497092603dc0b0881709160024006801110461b44025804f01820364020828b015620bc006882302ea20cc26486db106b0fc438546db825a0fc433644c98d9e1ad436d86d700da017c26446d1891207840ce86d10e071c0c09686649067122441981e1033a1a8a419c0110916013c145883187e21aaa417c69f0de21ae437e86f900be05bc03684c98572132207bc0f7028120b624481eb033a0772415c1e303260772264c32d099120a624b849302c6059c413c0f10281132604e84e70992136c024482589160292411c0d50fcd20862b48544903f0a5c143453b8abe14ea40ec0650311043608680090225206e24582b50562206639787ff0e69205e359808f0ce9205602581e0902703bc08d481181de0472407c7e308f5200e00580110215156e2ad848e8fcf122c054455588b21f9a07cc0f901f61122268c1c306ce200a23fc3030a3a11fc2688554896311642584807900e13d2079c0f30025203623084b09017112c23f45198aa21462404c48908ca12da403c5690a9520161b080ba900700dc05d42e98386129216fc2df009a0ba2400c007001e08ca3ffc2c304160a2a3fec489097e14c60e084a481eb123c29885510ac103ce07980f508911fee33882c5051514962ab85248ff30d7c15147f7857e0b9a3fac66d065a19c23f9c367038a12923f8c5690ab51fbe225847d07421fb62a6852f8abe14ba218c43f086210243f5c35f09491fa6039807701711f9e23e87e5895e1f8e2a587e18ad2159a3efc44b08ba11fa179c2f305ea004a3eec18d039206e223dc44b08f5) (q (ReplayFast.packedGroup 6 0x1b2c018c16f02f21b82017c6f1024e1b7a00ac27b002a03dc13386f4802b09ec152806b0912026c04c8031002a00bc43c86f503be07ac379402f91060b3440b82c5054a19fc017867c8063220c1668817058a0a9437c86e9005f05e40174015802a080c147803109aa152428488c084f7016413d48cd857e0b24395427b836e09ea3fcc48b0516081414384931146014403287f891971aa4440c0cd1101232616482cd0e5d231612b8857871a1cc239cc04d03111b5e1c687388c1f0afc166873884f70334441848b04f60b1414580110c1e05041398857056e1044380460f89160b1414580110282122c162828b03fa09cc42b88c50a12152426e8049082213f213dc88310be09ec188860e84f709ec0bd80cd1106012426e85490a121b5c07b86f91186231e18886f6918703dc10188c3118b01ac2458489070e08f412b88b491870afc37d88c184ae08f236bc27b02f6033445b802f0dae220c45ec8bd117f0c4437348bd86221b6e09387088daf05ec06686cb8d961ba4093870a8d971b6c13a86e08cf70e343754275828203c404bc12d0d9500be024888302a221e409e8141028603a401783110e52136c2ac84c709b2155c26986d50d0a005c13a402f8092136c2ac84c709b2155c2698097002e048c374867d040600ba04bc4db0ab2131c26c855709a61b5c33d8203002a00be04b802e916f05ec06688b70dbd09ee441885f0e6a09ec38080f70dde071c21588bb819a220435946dd8e0203dc37781230db90abe1578729054e199439542af855e0aa43328730917305b40bb86e0916f220434f48b5871a1bea440c06d032e022238cc8810e3222c2440c6ed1102132238cc06b09121c640ef48b381860122458c1270e1d1b6e02484dd0a92142436d4275913600bc13a8097812e0012455c147115522be02484d90aae144c26e85490a1222b6245825705ae0a3411e81fd051122ae44b889a91531c740ef81eb0e25229e10280650545228e15d889f80d20142441c48b11061ffc443489b802a00ca38ac1270e2a07ac3854891854e080c446c257047d1c660f587189107023c44f486b876a1062416c51305ad1c9e21a843f05960c52158c497092604f40a0805101e20ac234cc2570481184e0a2811288230b1c2df42b180ce059a060c6f901ee050437480f1012b048c36b406b80b20ac4035804f0916025406086c30ffe0f0c44840c1911a21ac04a80c101b2122c441889b0ffe023c41840c1856203dc060886b009e025440c881702ea1044133c82d0de5030643582b108220254309869901ee030402482670d4720b4351426789be14fc29384db0ab2139c060804f0096122c451809d000622a413342e18e3a229c393426789be14fc29384db0ab2144437a86f710ae1bf4380827d09560a341b7838907161bec13382e09147030424588a31153220c0db871d114f1ffc452c3f10e3d228e37a86fd0e0212ac06f836e9143138c024489f8d5e0cb43554819903205cc0ba871d07861c9a40cc0f70dea1bdc1e184fc8d33206444680d9036e1a6244ec6f7113706dc38e488590ae0acc38046a789fa1a9a40cc819011e1aba40cc48b065a20643ff8867811e1aaa40cc0950cef023c3544613809e122c2df86890e5a19dc34d41d38916206204ac06b056203dc060886b110a025436486b9113a05d40244095812a226c442886b056203dc06081d30c26012444f88888c27226c20882b10182136c2ac84e7013a01b443386a483a7221443580c103a6184c024489f81b21a9e37a81750e4d184e15880f7102e05d430941d39136074c06c869883a7023c44282b1009e122c357832d0d560a2c0e982050d4d03ae14581d3040a1c6a04ac09501d6036444446a3811e1a8a075c0ab113622144358411056203dc06086f50e4e05d405780490d06136c02085590da6131c075437189560dc244dc2b110d603dc44280c109fa012444d889d910a21ac158806b009e122c448828b03a60814360489b836e223244cc4ab07160dba44bc28d050d225614680df05a9224e025818891230ac407b806b111f05f4364488d856203dc30944fd82e613f2445c369111308ec443c435087e0c520e9c4dd0a9214240fe801104a6074c11f488590d60adc40b4883836e1c9a440c82d0e31219e41686a28823104404786a0878712241e14863899e0902430c1fd040a219c11e483f90a61a7a34dc7ff0e6503ae15880f70dea013c245801701d600140fe83f110c1104615880f7082204e4309c08f0d3d104615880f7009e122420e84c909e6124424b81f900d6030434d84890306184c20888810e4d1a6e0f28699811e1a92307c83f0e5e0abc39a454789b20122279c6b102da1bd2215c42b02f205ec372442b8dde05dc39342b589e61cca158c08f0d3a0ac434f814101e2048c34d42b1811e013c2448863011e1a740b8842b0d5e0ac441880c1009e122c3ff828b0d5207f410283b70d4e094c11f85090a92137415a442b811e01ac06c86a50d321a7409381230d421a6c0a881b70d3d09de2af8547085507260e482768bf3122c24485f9039e183a435c04f0b7d206e188871c8dbb1c040a886dc8d6305cc0b487048cef013c24482af05661cb439d83c38786107a035c08f00d513f60bd8700856b0164024406b80d6064c15a41d3876a0472035c0d70d5e0ac406a86a500d6) (ReplayFast.packedGroup 6 0x1c8a04ac2c7059a0b4400080f7002a1254248838f012a012404d838b0e4605cc37e409b89161224322813b03a21bd204ac48910d613742a485091122223404d871e800301ac220843509120a0c00080950e4201a403580510002025439086e5002a122c21e8435057a0b0438e83cf0402205a04ac001002a025415284d70b7e139c188838d89160a94244806b070e0e3439544e789160a94244806b070e0adc36b44d789160aac344873b056e0acc34d867c85570a942df4095819a000404a82ab0b7e10ac02484dd0a92142426b867b117e025400082ab00d616fc215848b09120e1c440838d0d59135e245848900d61b5c1c342ab802a122c21e8435057e0b24166860f119a1bac1e78200812b033400080950b7e10ac02484df0a7e149c286806b0556227c39b42ab819a099e00a837084030edc32340958002025421582010d0a0af437581b70df6054409186d88403033402484df0a7e149c00a843d086a08ec1e786db019a012426e854909d6005424584890a1a0edc32481b7039e12ac37e8839022d02560668001058e0b0416587310dd61cac1018177009213742a485090486000e244886a8003030400186e5000201ac245848904020e1c2df83891036095c33f80948403005416482cd058a1c7440b871f076e080c44882650a0e156428840038006030615282a9055a0a9c2df81d28007000400185bf08560c442df80cd009213742a48509012a232c373409584ae135a001c0cd00020b2416682c50856012426e85490a12000c37382670dd1000e16682c9058a14540db80cd009213742a485090dba22dc1db815111220252000c2d1002a122c0608001013a000c39186e50e3a033c3ff871f0b7e10ac40b804909b6156427385110402099204ec48b05560a9c15a40038002030400a85bf085619f406680490056000c0db848b0ffe136c2ac8511002a122436e827d0d0d000e26d855909ce13642ab8513019a005400186d5013919f624584890e5a1cbc13ec4ab0c950006060801509160a9433e87230e3a033c3ff82cb0e3e10ac40b804909b2136c2ab855909a61444132800104fa0fc437a427d90f204f43418143051e00ca132c3f104fa1bd414788790d05080624587ff0e3e005424a849303fa000c100809d0e3604ac09180ab0e4a1b4c13283a70052010414f82348d0f1ccc37e827d10f20a3c343467d8182005433e82a5019a10ac024850d09be14fc2938717019a0a9444083710d5d1c5e06682a50db71bb41b886ee8dab037c16c46858a2a1b9a33ec0cd054a0b1c16587290dce05dc02484d909b6155c2ac84d30a2219f413e8001036e1bdc43c813d0d0a050c019467d851e1a1443c81b70ded14560db86f70246054436a40c18552095c06085bf085619f439180cf0a2919f606085bf0856095c15480cd0a2b012426e85490a12135a286c1b70db9135e11d823d048207f410188c1108a1cd2060c2570552030439186e5019e135c40b842b076e218a26bc2a9002a1224163871f0406135c435889089af141c28485590a92144426e827d00920a3c0b8868310f21bd2060c2a904760b4406680c108560b3c02484dd0a92142426d855909ce13642ab8513019a095c1548015091608f40fe80030512225404e40c1858e033412b82a904f601240b9817701821b7c1018879027a08f433e81430a1a0a3c26b889a84f713742a48509047a026e10181b70181005602c827b0136122c441848900d600541c3838d06221caa13dc01511061224035809b0a2a16fc40b82ad01ee09ec0f0819301860c4437b86a902ea214a28ac09b110601ac13d84e3117913fe36d86e689c7122422084350507077c0f081eb034909ee04d888304f6206a04dc883091612240358015070e09ec38b809b09c616fc264828289c7026c38b80151106138c40b82b70cf600c445944e38912005420e4283871a1c8204dc7170916220c244806b002a0e1c1c4827b0552095c14180f70b7e205c26486f502ea0b6428a84ff09c6026c02447178916220c244806b002a0e1c45487f90e2e16fc40b88b507e2215a45ac0f70916122445a83868e2f22a4035848b1106122400a83870ff203dc13d82a90b7e205c38b871f0df207840ba81930186214c3554867876a219a454c015110601ac2df8817056e0a0c454867b116714242a484dd116519ee15b823b0916122403583870cf607f410188c1108a231412048c189160a2a454c179113e1baa33dc2b709161224035838704860edc33d4283802a16fc40b82b70916220c244806b070e0e2412b8717050622a44608175116522a600a8883091612240358387071216fc40b82571151230611d848b108a0edc14586df00220502454c2b710cf19fc1204283856e08ec24584d909ba155c2a485130a120b5411e8241051a07f414188448e2f095c00a85bf102e0adc2458883091201ac1c38389040608f433fc5050aae144c16c401584f6220c16482cd002a1c7433f870909921bce09386e68cff01ac244827b11060b24454801584f6220c16682bf002a1c8433f870d09921b2e09386ea8cff01ac244827b11060afc00a872103be07ac38b401591060b1443382a511060b3440b801502ea026c26ac04909ba1524284826784ae080c11e401591060b3413d801504ce03dc26486f484cf220c1668015102e0b14152802f0136))) (q (ReplayFast.packedGroup 6 0xb1406080d181a21acc35580cb87e21a7a060c4fd002a032c06083b701d71acc069c08d0d2d005602e82a5002a0336355808d0d29032e38083b70dbd025602e82a500021b240bd809501ee05f4162802f115d025600086c90d6e032c0be82c50129032e000809d82a2048c35a409580021b2435b83b702f60174152802f009213742a485090d310226244841d059a1c9a036c825015201bc0288065017d0166000806b09161b0c37b86cd015100be06880d30d5d0056267889080030164000806d002a022440b84c9012a049c3814015802a06dc03680890d1200bc245882b102e1c8c3ff82b707190056036802f0002005424b848b088210d424880890d12025440b82b70566221407b8097071a07e43ff81a90e3e07942fc409789160ad204ac6810e210226155806d8002025c04a809d09120254017806b03c2025c06681690ace064c356806d01960222066c097005e199437d80f70d95025607580cd005e030c04b8001012a03dc279804909b2155c269848b02761c8440b83f10e3e20dc15d88ab0d0504ee0db80eb812a03dc37a80c3012e00042798015092e124407581c903f217e2075c0f7032620fa066c02f012e025424480cd036e1c84160841f077e04cc39240cd81ee122437d82c1083e0efc09986fe8183211c3774095812e025404b80c104ea1b7a060c127012f00bc000801500d61c3406680c10e2203ac3848097057a0ac41f886f081d713243708711092e122c21e8435092608ec1db83cf02461b3c09b83f102721c2c2dd883702c503360008705019a0304388817b0092137c29f852701d61c243828711019a005418883710e1d03ae0008705019a0304388817b009213742a48509005e005407580f710e903ae388870d02d60afc33d40c1800200bc332870c805f030401740978916170a017c001012e03ac017809d824e212a017c02f0002025c07584c9102e13fc370809d09161ffc41a40eb812e00bc00a80eb01ee05c40e8813b0591074604b80eb01ee00bc43f817081d703ac0e881270dc90746075802f002a074409d8127117e1bb20e8c097085622ec377417189160b8209dc48b091209f2075c001012e00bc38287090e220c4438780cd02f6012426f853f0a4e099a04bc02f00d6122407581e1012e16fc0ce8282812f000404b813b0b7d03ae01780eb01ee16fc165889c81d7122401780eb083a04ee16586f281d7000404bc709059616fa017c001002a10f421a823b027600bc26480ea805f04ec0178257002a01ac245848902e2026c40b8387012e0e244334171827605c407b86a7005e095c245804909b2155c28981d1102e1bd41f882d7112e1c7a0e8c13b02e203dc353804909b2155c2898015005e095c03581b709161224380864b05b212ac1c483870df905c609d823b002a10f421a80ea82d708ec21a843d079e122c24487050dc21c4438784ab076e192209dc5bf005f000401780f704ca132409d80cd0136205c37a82c5114904ee00a8001005e03dc13284c90d4e095c2458489009213742a48509102e192c2078240805f08ec00a843d086a00bc075c3cf102e025e24584890c96103c3234095824e06dc37240318062205a017c001059a00bc06788b10dd900be000802f026e025442d81710dc102560358489012a077c16384d50e2a1ba2017c001005e0504078813b01d605ac04b40eb800203aa09dc2c7009213742a4850901d616c41da812711221ba2075c6e1013b048c3674095858e000404a86e5024e1c1204ac257000222e413d8048800301ac0008095054a02742df8689102e0acc44f848b09121cdc39887f9070d0276152848b09120aa415682a7013a074c1c383c30ff21ca204ac0c3012a01ac07581d1113e04ea0e8c13b057a19da09dc08f0d5903ae04a800100d6122407581e1032607442df8817027601b44458719116a05d404441d181d6000404a80f704ca205c4458719057e0b1428686fa82770004035809501ee1ab434f88a3106103ae04a800101ee01ac07585bf0d4e012426b81d1000203dc07585bf0d4e04ea075c095000203dc07584e70d4e01241008721057e1c8a100c095000203dc10084db057e0b14307850d87e21cc2273c2cd05821cda075c095000203dc03580eb0d4e04ec26bc6f50e42205c45188a4827701240db813a81d70b0439081b70df5025606180950d46000204ac00101d6025426b881b0e45135e07b82c989b606dc4634095812a00040758819009203dc24582c909ae0b82075c095000203dc035848b091203ac2df86a70092074437a88170e460fc41c387f90e3d074600080f700d6122c24484db070e1fe40db81d089b706dc37e40eb812a000407b848b05921a9c02484d70dea205c1f880eb0e3d135e26f853f0a4e005444c850c859316fc04ac0010d460252141c2cb0e25099621f843504760b3418a409584ca0254066809b05921c7204ac265000203dc04a848b05060b8617086f48507000407b80950d4e012426f853f0a4e099400a850d06e206dc37e82c90ded099613280cd01961a92132c00101ee025435380150092222c26d85590a220a0c3918817058a1c7c10182648507000407b80950d4e012444581b7040303dc37e82c503a313742a4850901ee230c37c413b89be14fc293801506e21b7204ac00101ee0b34165809b012a227204dc0cd019e) (q (ReplayFast.packedGroup 6 0x81411943af8a2e14bc133842704e90eb6178813a875711dc18a43a1845605421cfc51909f10e361cc801286ff146413e437188b2202a1b6c399072e004a19ec2f102e50cee17b817c86530d0c19443398436072219bc86510150cae1c883f886530bac198430b800e042a182c02300850c0e012810e86030d8405f42ed86fe0b8617b817285b3102415042d7809a107216ac2f706aa0dcc0b940778142029403b8172834f09bc0d342d180d20622167c3650949081e1038232859b0af412542c980d2062a0f8c1f109490afe23784bd06f2065211ec4bf035901b606c806c82bf07fc11e415d82be057425241ed83da129215ac24310590ace23781988563144c16a420980ce0a6c02242078412081c22442af897a11bc1bc8198834f12141f341a1834210ec0d3423f907608fa155c05310850a9e00087f4851f122c3fd4283889e0c1213ec44f060509ee225848084eb113c1804267889a0e7a132c44d074107462af81d0848b157c27842438aae151a120c50109f50876295851c8437150c29e42038a8614da100c5430a1d07962a1853283c315a429c41d38aca123a0e8c55d091d07262b1848e836f158424741b588a60eb20d6c489096d066624484b4832b122425c417d89160ce20bdc48b067505de245833c82e7122c19b417188a60eaa0b5c453076505a622983ae82a3114c1d8413b88aa0c2a08bc451090d03b6139801881d7000442640e9800219c2069c0010cdd0346000866a819b000433440cb80021962060c0010cad02de0008654816b000433940b3897a129204ec405094901ae05b84a301690126204816080331394001848903d621a40ef400389ca000433380010cda000c02480f70922125c0fc806b0002198c32c81e5077a000433086630ca2125c2458489092602cc037865502c61f9c0a385ab01ae16bc1f783f3003219c2024c441086a06a42488497000607e40d640038112000c03580010cda027406380f7091612240608665019a032c1da841f023a013c00680a8800702240358441086a06a4000848b0912197c336865902ee031c0cb80030cea0acc1f88661027a054443c81410286197432a800d00a6006c01987e704f2035c30184ab0ce1000e00086650cde0054153804909ba15242758003022e03a407681410cc101ae035808c819b12241df8418813b19d400080f70139032e0008661002a19bc335867302e60a9c1018255107901ae000806b0ccd025602484df0a7e149c1b6406b80d603dc04a40c185960f0a035c08d00d6022204ec3f10cc101ae0358095028203c404dc0970002213c32f40978002198a035c0010cb6000433380010cda01ac2158497092a110421a81a9012a054443c80bb0002122c32f86590cea197432a81970566006c0578053108609e42bf4095800206dc330408d8002196a044c0010ccd01b603482bf00a101ae2df82cb0002199c036866500d604f40a1887902a20abc000866d0002197c337865d0caa05dc00d828f00ae00ce43b803280db01b435f885f005d01b642f809a803312a40da801880d7000402c865a80b700043364059800a00040db8666802b0004030866e800b1984000c06d000a0054035848903c2067400086bc802b01b404b800500d6138a002c001000a1a9435f848b00d60052002c00500b2023407b80170822031c24587ff000201ac21a843f00b60224361405b89161ffc0358435087e022400086bb0d92016c15b804909b213742ab85490a26142404a88611181025600086c9056e1aec02d82bb115a1b1a044c0a9001e0a2c162831480b3022404680f700b2122c03580a900de0334044808d01ee0164245806b015201bc07b8094811b001404b848b00d602a4037809d024e1a74046868a813b1a84046868e812f000435d81270d6d025604a809707e2034a04bc08d0d19025606586b280db01ac436401986560ca42a240178d6213cc3784005800201ac24580050d7e1a9400ac0a900de02343484005811201ac24a848b0926005400280f700ba005c02c82d1050e0a2c4538050800b0054000806b0916001403687ff05161b0c00780a8800b02242158015000201ac245806d04e60a1c145828d0022003c0fe82050fce1b0436486b70fe2006412982b704861414283850b0aae15642948503098e13b410e821b028200041fd83910ca61ae40768855000a04ac0918199032a0bb4410406d802a01ac044805d00021adc04e805880bb125c24a848b00d90166000888e802f000403586c70d92228c0be40158002005400b808900d6122c4448059015200340378141012a1ffc451872a80b31b1c15e86c2802f0004035848b057e183c16286c70e6202a41f8800d02821bea00ac08900d6122c00a8059005e034407b84fd002e02a4006806f023a03041da80f709fa00bc02e82d1054a0b3c1e082450276012427085290a8203ac1f880970956105209dc4890e021bf437f84ab04be1882068c01500b200bc044842b01a101664648311058a01641f8872881a301ac2458017015200340378141012a03063ff86a9011a1a4a04ac85101d60fc4066401780ba0a94000848b0d861b243ff817d0d8a054443c813d0d6a19e40a18049002e0a3c4208032802b0224035848b012a02a4006806f028213f4060811d076a222416280d100290306245806b015200340a0806f1112) (ReplayFast.packedGroup 6 0x17921dcc39107ed045608a83b88013002400680848c0f02e405d801f0109180e3f2880a8a93112c2a442c5858a0a1a300c2f9089117fe15d828682ff169c0bf85d08bfb17f431e45d986960d242ec45fd869e18ca2fdc2c5050914661ca85188bd30e540b44519848e14621c6c38d0bd116ce1fe83ff0b6517e60048011046517a62f4834b0682188a2f4c625068a18e2288c5110b75119622984648bbb09d42f545db889607422e1c3dd0bad0f4e1e985f28a8f112c2a345bf86960d042ed459985de16622d5c5ab054116f61158205050916ee1fe862e87bf10141ef433181260cc225dc2050511066625d8198873b11d41ce84488b6f17741a285e88b37166c2bb83470bd1166e1a0834d0ae90cde22583368b17166c1a5834d0b15166e31883530b3515c62b885dd06a615da2b8c34b069a15c229ac35705e200a4012813a88570fec21584de89ab100c0e844ad89aa14d207ac0f509bd117e207845f0959138610c83ae896b04143f7438d86860d3c1a4862c845b05ac0da822d0719119623b84b487af0f5c270419988ca06622c9c3fb0b250fd61c9840f07e916861ff83fd0b41164e1ff83fd0b6d16262c485bb0b0a0d2c2c945bb869a0d4c3124589869e0d241a885888b6311c40ca42c384160b0c142426581ea09922d7c4730891166624485988b5b0aec17345ab85160aec151459988de11222c1c1c104950f361e6816a895f013c2c14461801e002c042432b87f60caa0e6c461039a12ba2c3c4bf033103fe163858281e303fc07881b48b070504008828a87bf089426b41f387be07ca233c467078915fe207861c8af3103c3204569881e17ca2b2c2fb08910ad617d83aa80c7018c15a4563885a12922b0c18502cd092e228824a8abf08b42aec10902a1156e0e8854d0aa115662a6847a8aaf012c0a0800d014115562f9840f0bed152622c83368a8f219413d454588b211742e7454387f617c2270c3fb09c113ae22a84ea8a8305d442a44ff86ce13fa147c1cd1019029e000828e814b122c053800f014a013c14580d5000506b625f81ac8a7f12ec40441ad83ae06b229ec00d000e043a11ec46f047914e625e81948a670d0c299453787fa0fec31a453386a20d3c2c3453188ea0e541e2408b8e9e022c3a4452b85e205f2043c0d7010d015e02b82ad006514a61ce80128a4f116440784ac8a3b15ac08285788a3311cc1e240f981f20472133c40104cd14561b380be8a270d8c09d427586860bac13a451186860bac28b82748a1b0d94286450f888604ea286c2ef027507ce1ca817083e307cc0f8450b888e10ec18a448189021542284c6130009131e1a184c68a0f0e441fd82648a0b0e540da448f891e1d921e6c3e907ce0e540a843c9879a10dc1e4450384a61f3a280c459095913fe204803f054513f63b584fb84ae096c3e644f9880e1ff2235c46b0356045a279c407094913c63a6808b0e8d123e0908766878307141e0445b811e02443c644578f261e54099873c884b0d6c252439f8f361d04095879686bb1ea40958756867f048c3be42ed872a0f2a0d6c4710359083617c820d0891086e1ac827f05d9072619f821b057e0abc20681c706f212f422d845d084a112c247835d0c0e18042d48417039217f41af839f03b203542fd80dd0b0200fc0e280ba873f0d7c22b435d867e086c157840d089613c41ae835f06c20e7c27944f1855e0de425e84f105820e3a278c4bd057e0de4157833f03b6109422581c70436123c206845709f20e3c157844b081a0c5c279839f00a2019c27844f98b7a07242dc44f38c76072431344f1838a02ec180806f01510e7e22582af081a116c22e8425084613cc03e80dd04fa0e7c27844f38b3207242c6445780a20b7616e838e867f0d541bc84bd08ad086e15782bf06f212f422d845d067e0c5c10d8457871e115c17b837906760abc16a82c7057e035418a820b00a20b7414244ed858e0834142421b897a086c1a28343068e189c2ff86410b2a076c20b84dd05ba014210dc4bd0c02191c31d81db082e0d441a780510b3213b431741c9884209e41fe81c904360fd2278c2bf06f2071c27884f9096e13cc30044f9857e071c1bc860d09e70d5419d8093037513c615f82af038e13cc30885fb082e076c02881b9037604e404980990b5a13c42c144f3857e0abc0e38379096e07643038417037206ec0288139012602642d4858109e3071401a880489db0b7426e44eb85de139e23b844889b7100426d44e3898614c2270c21709bf0e4413344dd86c20e3a25bc47103ae12da26dc21507ae099a26bc39509ad08a60e28409007e058a10fc21f0452004a023c023008d13661ca82470795045e260811689af0f840b844d5843a09d214fc367053d02be3c880af0f05134e22581cf0aa9133e1c88264898f0bac13e44b9869606da25bc4bf032912d61ca8448867304e419c83f689630bdc0bb437f86fe06da23ec44b08f912a60118044891f0ffc09c855b09ea06e207ec0fd01fe1122243c06905c91206258854a88571fb423d4427889621943ef441f804a021203ac0750151105625e8198882305442028407008d08e6161823887e7056c1e1c06500890f061b3803f017d0ef62fa83b587b217c2125c4c10949021e03780a08107021c00380828473082c12542318462002c11c43b380ce01121d8c0230532)))) (q (q (ReplayFast.packedGroup 6 0x1372211c4090ff90ebe1c084b684cf0d3c10c83af0842108c2568266866313842ac40bd838a00fc2fe80bd04e60cc230dc409007e059230bc1f703b219240fd45298c2e14a430d441586ee1052307c1190c1d0eb626181c303f50d5e1ab83ac8c33071401f840902cd0ebe20083ae8a03191c0fb40ef873203bc0da43d98a020f641ee86188a03193c30f41ff849e07fc33e447788ee140233ec2b7107919ee1fe858c8187030c062874a855b1f7c3f181cc80c70ab4031406b80d602fc1ad8634889b01a417340f5889a03d233cc3e10a0909a61fe862684c709d4108848e80a709a4131403380a600ca33bc34d0a8d19d61a4857681f3111407c45af87fa177a292c1c5038203762bd80dd0ba113a632d80a0888f0dcc1c74433887610cc22084470ca1138620084e089cf11542d7414d87fe053204fc00d013d0b360e182cc899b01a42d1426b86be09aa0afc2a902bd044e414811282e70d540b9420586be081219ec35706790f2e2448435087a10641e582cb08390e760e08560813f001c04f42dd892e133214cc48b09cd08d60c7839c840b130c16e40f3804a03ca0f7c023040a0a6411a41e983d207bc252436f86de149427444fd89fa1f421d7c34b04320eba08ec11d10220e640da4673872a20cc1e2467182320402270c34f09c113ce22984f28ccf024c19d428186b2101414082210541168e16082e6896304142f84237861208da042c0270612200404240f981f20692230c40d056509de22e847c831b063413b442d84de0b7a1aec4b310650cfe1df811e83ef12fc0fb4237804e118411b401f8176007c05c4087810e12c2135c42d086a09aa092c36d02d1048e0918125067e0e2c1ae433f8f5604ac3ac4125826204943b1838b0ec1048e09187bb07161ee2091c33f0b46048c1c587c68b470e2c3bf433f867e1f121bfc42306a20dfa2a0c5e500fa15ea0a3c2bb103d05160a3878b0f0e05143c441f5893212840fa449d8986070c0fb449b80d21fda247c40702a106e609c81b8853f102414f414b853212ea0a4c1c303f1051e0a387c902921eca0a3c14b028e1eba189c49b0939031e15d80c685c70b8c18982e704d7102427140c784d6031a189c2e306be0b9a121c06910b9057e127815e818f0a4417140af818e05b412140ad815a02ba187c313061e11221cfc56b00fa168a11fc2b70a820edc11f413382661ed43e081230edd04ce099812b024a1d52099c7a702621d7a093c39f02661d240938798826704cc094873e825f123c09786670ce2123c09786670ea504be247812f026204943ae467182521d422d7c2ef0b5d098e13181708cdf1f7c40387dc826704ac09987968cdb075c15f466b88121fca333c12b026604c43d245ed90f6199a116c40504590dd6202817084ff0ff41a981d081671224059417384fe0dd40b9455d880e08bc2ae404382ca019402142b387020aca231c5ed020a169214bc29700ce0aec17140f587f603d208ac46302290b3e22a81c5059d021e0438172875f0ebc2ac4565880e200a29fc407036914062b28012891f1404247875a8a03140409381230f6514063d6812d0f7d039e1c580e68333127c25080ba80db0664036853e86d70dac280466980420eca0bbc177040a000a0dcc1cf031a06e2058c365027502b605880ac8ccf031c03088a08cc7198c3da87cb02421f02331c663025e04943de46638f6204a43d34661897e191c0ca465f889e0d440e840ad815a1e12327c3db0c9d19760e180ba811b0294046465b8096013c17141bb831a06ea088c0290026088c088417d86aa0ddc0be465986a20cda088c02902210996226847d0842099217cc38105f114ae1ab852a8caf089c20384d68cab0d2c0e8465386ca0ba2287c4070a1e0542328c0fd028117f601f85fc87730fec1dc464b898613722afc4090abd137e1fd84de874310141d0433b86aa0cea322c4070c89135622684d48c9306140284345897a0de41c741b7868a06da2dfc4bd06aa16fa323c1d900a116fe1bb838e8ac305040b242cd806a158211cc239059a0a722b2c1910ac916de2df85b684670e5c111817082d705ac0da839704650c060e183008a23153428885b283bf03640ef42f585e20bd405446458732041c0da40f181e20502320c0bf017601bc20f463d813e004a300c04f050e000a23bc4770c01053609c814c86770dcc19d4113812e044c05b449d893a02fa31dc48b0c75142604b80030a1220ba31dc19109cf0bdc2734639894a21c405d4113827a044c0a380048c6b0354054430b801a0c2a266c0bb017e0bfc03784cd004e000c318c2050025156e225855a8bf70a241cb820502a1142609e850885ff0044006848b0152208c02781779182000a04fc35b05fe027c31885fb02ed18c61ad817d013e004a316c475032211222b2c4770ac906460c781908413008c10442f985ee0be20c8c1910025180e22c86028c4b06cc272461d86d20be230ac47705f60644224429f807e0a7a039c027010901c60388073089117f61b382d885f30d6c0b9420f85f2083a2ecc5d90bf9184e2ef82d30bad0bf617e8284852b0a5425244db8722136a09bc13704e60fe2308c2c700a1183e23a83c68c1b18ec1a286268a53086410b8614873711cc224839b0a5112d61c883fb0969133e1fd84ce896b0f6425a44cf88f61fb426743f78692) (q (ReplayFast.packedGroup 6 0xd5a1adc5710a8d0d5e2b883478b5e151a19ec3e10bd10cd618b85ee8267047c1f381af026506ee30281bb0c990c4e2bd82f381be17ba0bcc5e50bde0af42e6405782f2015a170c2e10c150bbe18983ff0b6609d41fe85b482d30f9c0b441cd8986073214fc2c9066a0a7a080c44902020bca0cbc1970ee107860f0850685b711bc17c838105b5008601082ee842b085429442db85860b6a10cc45b09e103d610c80f48627112c23e847b017b14cc2a6854f01790c3e2d0854685d316242a342e18c860b8430d42e588f6153426a85c48123023c3cf408b8122022a150c5ad05410b862bc864285bb122c21240438086058210ac2150c7e084c10b8636842b085410b8628839b122c3294177892a122c249800302ee0732160c73908990af622e80ae8197031424485d5012e21640aa40c5818a032a15cc31105860cf2156c3bb061d0246048808f0f1d0a3e15782c105c90a163bb808f0f4101ae189806b03f1098e15e82e6832f1d3c0cb8764848f0b041e441cd85460a1a0c0c0d3019a093c068416f89fa05bc281876c82f715fc310416f89f6093c3b4413b89160d6c279405d80ba183209ac22f01020d5a05ec0bd05c2161203bc16f08e20d541bb841500ee0b1c142817b001e028208ac1150aea0d0c2b9411586a20d1c2f040f38afa0d442f340e3891a0fd422f82730c3900f61c8842b007a141a06dc393081e045205ec3fd027502ce1ff85a6812b15ec1a385ea80f701ec2e6407d872a139a03dc0dd01e617440d882dd00fa114c1b081c5080e02cc1c4823508ba11ec2a587e10aa613bc2a6851f0a2e07342f285f7072a0a3c15682b90826091c2eb802b01c6060403d80db012901ee1a182eb08fe09d403d8211042602f42ef40e3826a038c06d810304c60252123c3e1048d0b7618b81b18ba203942f7407d8be206c416e83fb0bca01f42bd42dd8be208d422e847b0a9a14bc2838105036211ec2a6853b0b4e0b742f241b1862e11e40d8823506f20c6417485e485bb0cc416e85de86f3175c1f4802b0edd0dd6040807f06d90ce62b88276839b15540e685f680a30e1402842dd87f6133c1c8842b007b040c108803c81cf0184073422d80a608b204fc00f013d065624a82dc82df12f40ca4053872e014a09bc0c50d4102be1a4847c80c705bc031405f80be02ba073c0c901cd00f617e81370bf9009e005803d004e16aa184c235071a151a17dc4170a0100de01b851485ef08d42a342ed86c20c04037865c80fb112c03e865880bb0d0c02e42358b860c6411a42e985d20d242f742e988961f7c2a6854303a108d623c83bd0052170c1e883d307be0ba42ec824705da0cdc2e1802907a2112c210845d0b5208d428c42ef82b20f0a176c3df048e1682170c3470c45046608c82e085d30c742e142e588360aba123c6450236091a170c62706a6165216dc2f70629036606c8314857f0afc2cb834f0b1d0afe1a883530c55091e23984d8846b103419c40f38b4e03cc2e8421f857e0de4102864682330d441a7858c81e704e433740ad838a13ca029c22106e900960108025017d00a61da8029091211c402983d305de114c1ca82350c2a03ca051c37f0ae60d342f1405387a6170c014847109120ed4229847907a20e541ef8247063a185429882ed082e046410f85e909ae09c424c849f0942101c334844505ca014c265804b050a190412481b3014602b42bd412580fe0204092427f849213b415940f381e609e6111827e81e70e541e885e902e21594079424987020b82119c5f70c3617420f6c45305320e6431e41db86c2130c174417d880e138a088c5df04f217aa02ec34f0c5d00a61e983b507ba00a42eb83d1048e017429882db083901e620f807302d100a601483d280a7003c0058803080e0bea014c3b500a600a402ec47507a2091c176811904e2087c33982b4805300a41da8525070e114c1e883950a7e0424203823305de18b431d817104560a240018645002612540c88475061204440ed8079075605f4124805d083a13241e34111862219ca014c3b5072a11d422983d108ee0c2c401838705de03cc1d48029022218b4077861e81e7114c1e881710926127c07941e783ce07b223bc3b5072a0f440da85e909260e1c11184e7031e09fa1c3c479064909fe1ca822f04fd014e1da839508f20f4423b8387080e121c1ef805305ca0b5c298448787a20e54203817105be08ac192438787a20ed423b838707be0b9416b82470a6111162438873088911de15e82c10a61111624381fa870f0f4416f84050a0a0e541ba80290216183c16b85a28227044c001437d81b20e1a17dc3d1043e0db40b841a5832213aa08ec445086e04740d241db8322004c23b82fb014a01e20cac47103b60df40ca465b86960cda329c3550949193e00f80450cb9192616180028b23115424582f10891044e00c811284ff1154179862c836f1e74047876c827709fc0db859081e703cc09d437f86a219d203ec07d06fd187e1e5860e8c37072c301452b838a13d601f8367017506ee0e787e109ea20341b481bb012614aa2eac4c30291174e22a86528a5b0d3423e43b982720ee20f0c52d03c20ee2028c38300a114e631a80a906fa14e22acc0a90cb913862ea834b0ba50bf60e2861a82fb035405c417b86ee05f417e817a80ef01dc0bd44dd8c96090c1d644ad8cb6) (ReplayFast.packedGroup 6 0x11e406d8001003e013401183950aba123c11181910c4a01f2011c01f072a013424784070cf2000429285f90ac2008c0d0803b008501760e2813a809b017411a85a100fe007c02e8227046a000406d8479036616840c3804d0a8d01fe18b8100809b013418b82b905be05bc270405d803e01741f0800108f208d40c381b30f6a1f2c23c81b307c204b43b7405d846a007c06d830f08a60e5402e838705320b541b982c30a1500ee0b080350315007e00080db08a611e403f801f007603f203fc43700fd007e00080db08f2020400f847108a60f9c03f853e803f11e41f380f90186007c2d080db010211c411a8125045e088c0c88101013e0db42c840f981f2030c2d0847901020f340b48499093e09fc18440f98002061c23c83e70186007c2fc813f0422020411a827b01f2153c101814507620be2080c5b70a8d03e613d851106110206061801f000211e4262808101f203f611a80c304f61534225832281f30d9420381c507ce0dfa040c4790186000411a801f098a02040e2813b071a09ec2a68517080e151c10082110799030e00f836101860a3c1a240c3862e0c7400f8001046a11e40618407079a101c0e28361100201cc0b580be81870b842d080bd8a8e0d3c2ef401f846a007c05e831706b502f600f831700020ff433d863301c2182203fc1b300fd0116225827b017a0bda000c00106320112058c44306ea02c2022c0450186000407e823501f103f6203845303b610f401d40f98bb20d1a061c001046a0c74040c5d9061d01fe221843d01f101160008319003f08d42d7801e8077123c136853e800300ec00080db046a11e40618365008a101c1e6822f044601fc2fd8191010203c403e408188a60f9c05a81f1023901fe20383cd044608bc229848b013e0bc4099862d0721011623c803b0186000406d80fd00fe019425480450102143203fc89306ca070c32e80bf00fe02a207ec13501fa088c1e683f301fa0bc4111809f026a0db41b282b9041e05a423a865d06660c5207ec135032207b2078c00303d61392061c479018600ec20383cd10020c9420381c308a60d840ed81cd032a052c00188230c0d030e2d08235018617642a340c3800200ec168864b06e60dec40e82ec808f0d840e1864e8077000406d8047072a00ec0c2848f060a030c20381c102ca0e54247847508a615741118191073a03dc2c885fb003203f418381a2818700ec20381c1008e0e542478001030a0c140d0816480d70c5c189403b8b4208d41ad83170075011e000847900d6101c0e08185079a0f9c182804680d701ac11a838080d70c5c23c803b080e07040b583e7008f03c40b2403b8b4208d400fc1190a8d000606d819f072a00040e1801f080e05840b3848f0076068411180f70322026c275401f8002070c23c801f008e0f3424c81fa808f036c0cf804d008d007e00080db033e011c23c804d079a124c24c813d06ca070c23a839508a607e40cd81d5033a007a026c22f044611d41ca81910b2212ec2848279027a063a00fc10108ca0bd400f4047800211e406d819f008e0f34192849f0926070c1ca8453075a17540cd81d508ca1fa430382990151011e000845301b6067c23a83871002070c1b083ad0baa181c0cd8073104601ac01182068003036c0cf839508a6011c20381c102c2059c2478305004601340d082230b7a06442ab859905ae139c00080970006030c0aa41a18bf20502023c23507020c5c06d819f008e06940eb81ad03ea14141df81a0834b168411a82e9008e130c0d284a103f5011e06d8479008e19b419240478b42011c2c482f6808f036c0cf84c3034a124c24f84a1008e17a40fc819b033a036c23284c308ea0e5422981b50ace0ab41e741b5861a0e3a0c7c18f0ce1011e04182350bf2011c1d2813f028a0e7c3ca879b025a1d220d2c4c3033e0e542d0823502a2084440082ef03d20afc17b419f88f20d540e1819f080e0cf20cfc35508f2036c19d819f0b4208d4225827b07ce15340e88125045e06940da836d013e16da0d2c493044608bc1d181a4833f070c1b284c3075a17540cd819f033a04f41f3837f06f204960b48443024a02c21bcc49308a608bc1d1810086ab11e41aa837887230f9c29f4379846a0de41c0c5a106b50dfe22981b5087a12921bcc31706750d5e2fd800282d70f9c1e6802302d50d5620381c1067b05841f386450281047608e81b486770e1c23c833b07ce036c1d685d5033a04ba176c36105da156219dc47901060f9c11a808a85df0d5419d41e988b215442a6851705dd068e0f481f103450cee19d84e9088d0c8e2d085ef0caa177a169c4bf0ba5036e06d85cc84d3153428b838484c30d9424783750a1d080e2d0844b0b8212e42dc420184d209d42dd4133880e0e641b6803b0739036e2ef835706f20d94229807b0266101c3fe8381046a117423d8553040608042f780db072a195c24785d704220b4c0158260826704cc2ef4227844e0cf2099c45d06f204cc2d7865b0bdd04ce1ab836500f6070c11a8479064606bc24e83ad038e0b4409981890c9601941b482ed017612042fb837f08da14e21c2c5dd0bc9036e2fb80db0be50e0620381c308a6076c0e685fb0222016a1bcc23506f10dfe2df82d1035e0eb21bcc5af08ba177c2f2834f08f90d5e2e685af06ae04642134179846a05e21abc317046a))) (q (ReplayFast.packedGroup 6 0x14c0b882250026052c14d80d3016a175c12a80d106220a9c2f54013891610f421a8489016a044c13987ff05220a2c07580d3058e09541e2817b102d003e0078013020e0502009c00f01ee00cc24b848b088210f421a843f051a101c0a1803b0442023441788490026059c05b801900360a4407f80a701a6205c0678056802703dc42481530242025a007c43d0abe125c2458033080e003c0b284110092052c00c400f892e125420383a7001e004c0b182d911460a8a009c033080e003c01c8045002601640464013891612541d3829d0ffe01043088817099200c400987090e1a04dc38386e1076e01840ff4013902e03142458495074e0a743ff828d0302018c069400f880e12541d3848b009e004c007828b002e0a72009c407092a0e9c0198497086a10fc009801d0082011414e8015041603640fc4045906e005e02d80050cca0fc440b4015874e010424a829d04e6082c00a83a70082221c027848b09120df400b80eb019a022406982a90bda057a00ac49509120a341c4838f03be03ac04b80890302034c00a82a900be0ac200ec3a7092a00cc146840705b20a8c3328273102e02dc07580cd011a001415b801d02ea0aaa019c453038a00fc01983c109ea01bc022866b00ba01fc31a82ff009e05dc0a0809e808b0f040e284f500de00cc01f8045008e12441e081c509ea01bc01f84530096004c11082810bfa0834257807480970f040e284f500de00cc30c804b0c32071427a8047092200cc229829f0ca1011e24883c1038a13d40378453087210ec21b855f008e08b42478483044a0e6c1f3404b90d202a2023c0470782071427a806f007e004c11082810bfa12bc05440478782071427a806f006600fc022c2fd0452004c4348281015100ce0238081074e13fc2fe82bb020e0d9c2298423007e071420383c109ea01bc0098281008a02a431a804b01ae159c03282e304d61274220800b01d200cc0d44047810e071401f80470129020602981c5013a0f0403784f480670d841b4819d0986070c0d585d50c9601a416883e9028613cc02e80030d1203140a086a70bfe031c14b828d019a02dc00e80328077114c0a884930891009629e802500760204087403b80760432008c0250215002e2728489001621642b682d70c22000a005c0c90bae002c245843d086a003c00880e7003203b43ff863101d60f3c0c080cd04a2036a073c0c9102e175c008809701ce016c0a083f10009039e424848b087a10d4005800f00221ffc31883cf030204a406dc1a701690326008811a8187070c2298489097e01ea009c109020e004a055c2930529028e20287ea80db1334036409f859208a204ac095080e158204ec645002604241164095880e0e640838150810f08ac130408185fe181a03fc367080a18e203dc367013901de22785e480e70fdc2f74067820a169a032c2a105bd011e01f81c506ce0f0402380ba80a3107c05f404d863a175a023c06f00e50116136826f09fd010e21a856280770574320403581ae12b2011c57b06a21792000c07b046a000401a840900460d8c22a87fd008d00d601d83fb0086117401a404387f600ec011800100860d8c1fd847d08f610ac2cd854d04220bc429d8513065609cc0434043808614b409c85a4808704e42b5403b862e008e01183fb014609dc01ac56f0cee172a011c02303820004261843104d6011c022837702e60814330402380460fec01a80a304ee00ea011c0010046087c10d80448047008c0214047804617da022c11504f617942f5854d05d6145c2a0827c808703cc2a282e48077167c2e584030ced00d62b5856f0ae615dc20182bc804715ec011855100020fec2a6854b094e156c32f834d0bca00d40dd859a806b11540e08409039a0252011c5a708b212d2000c5df046a15ec1a984010002040c1324001807600d4011800100520d6a01ac317006a162401180290a8e00060008536806b008c01480350086123415f80770089010e1fd82f6806b008c014811907f6156a011c07b000f008c0038035000208d40268043030a014425b4043846a12240c4840b1126019416983af05da0e3403f4035804612fc00381d7046a052402640078046122425f8001046a01340e180070086019c23c80350102011c0f584b303b2137404f408183d6061425981d9038602ac25381e3064e191c12182fb054a0f943ea87d301920e2c1b780e680cf008c01a8007046a01340e184bf08f2019c20b81af0c2d019e000847907ca047c3318479035d00d60118235009a001c0218081006a019c323404786ca0b3c0ad80470175027e29b830880cf11bc1c18586806b070c1668035093e0664023c0bf00de18d2021c023046a019c02640078002008c11a804d0912164c021804708160b4c03381d909660c2417680070c95019e0e18479035e07da023c023046a0b6c02640438002008c11a804d0086122420582d30b2605e2003c0670766011c00386348103008c25f82b2809b0134189407d81be15ea026c0230cda173403e8081009a0ce2040c0010b1601fe29b854680fb00ec18b811900fa11742e380f50b9101f623e804d8802177a021c2af004717dc0008479077a177c021803b009a15442a6852f09b6008a021c03b0bbe0c5c22c8042809b17bc13385e480870cc42f2403b800217c2011c3190bad007e0e182dc8003) (q (ReplayFast.packedGroup 6 0x3410c800902360c7c2f78321008e08dc01880170622048a006c00107a211ac00181c306420c7c260801d00d207e416f803709a2017c40a806f0019007600083d108d60c8418f801d0046046c08f80fb0b46119a011c00107a20074190831f002a091c173401d80020c8418f82628037000400f81c306420c7c2608023004e0004011832100320c7c234846b022e022c004811b005204bc0f5801d099a006c0cb87810b9e12ac24d877e80530004190831f008e130401482de8013011c0044027890a13940fd82c100b210b2011c001036e1214022401f80020c7c1894015804e17ca008c001090a128425180470a820004001805308d6011c04185830022016c01e823d05e600643a28581039e1672008c127002a043401d84568007000419080b500220014001802f01a2007c06682090329004602380830a820302001c00108d610d408b823b001e125c24a831101d603a4139832d054e000c04682ff03ba00140088508803b01b40004017802e007401987d8803b00e400e801f0ef1005e0158017004600d43b9402b80561ddc026877a80671f6c019877c80731dd409581310f86204c3db402f807202d2015c02b005e1f5a01bc1c3006d00e606880d3006b09542eb403384a6175a017c2570bad00ae12d85d6804f0f542eb402587b6175a011c2590bad007e12885d6803b09742eb400f891617aa006c0d50081001e00f85ea800b001424981c3000e058407b809a800f00140e18007007e009421a843f09ca07ac3248314800f1254249856105fe02ea002c4e50916070c0f18005000e022400187ff001e00342eb801d028e07bc0c0401d801e070c24a849300920c0c05f400f892a070c0ac801d017500362458143012e05b402a800d050e0b14152802f0305003624a8319007e08a43668050800f07ac062809702aa0d74244843f083a216416583aa800b12240198007000a000c0f586d1018a025c0aa841907c20f2a002c24d0916124c13985ff050e0b0c25d8289058e03ac13884d703fa205c413881107c606bc0028849032608fa003c00705be0084069400786c2130c003802b004600cc02e831d006a003c062800d02b2025c0aa835d0ace192a006c361000e00ac21e840702a200cc18e84c300ba00d400781c3008613940f580cb02c2003404280b8804b122c16280f0800f0c74023831f004e070c1b084c3004a001c11883d907d208541424029805200e2012c0290049017e01480aa803f00a400f405b8052079a02cc0290cd5015e014807080a700a40f8404b86b217aa013c02906c2130c0e08409009619ac01f852b039a009c17f810f0ac1013e10b85d68053114400040218c2617ba007c00f0986017401485d50042013a007c35f001e00aa027c407001e0d5a026c24f0bad00d61b084c30cba00d4176404b807e0c02006c0f7028210cc00686350351012643e8166808f0c6c00040458efa023c3d140418c6a0be4050403d8642000201dc46301be147201cc083083e0c2c29e800f0cd500c629e841e805b06ac272402986c202b200ac33f0029000600085f4803b10bc0528493092e125424882ff0022056431c80d5091621bc087801d0c01003e248800e8047114c27c401d82ae003c2794001846a00a400085e5004617ac1a182eb089600b42d78031003a15ec04c803908f6153427b851f06520cbc1f783ed06d206f40c681c70b62173201cc02903920bca016c0010bca008c01685ea805300042f280230bd60d0c2fb802901661522014c5f7007200f401440398bee08d42a8854b0fc2153428f80230bd600042f2852709a60dac1b485cd0bde149401d82730ffe00e419482b506c2024c30340298bee08d42a8854d0a2e00a420384590002179401185eb068615a426b85d7070a084c2ef803300720fac19b403b8052101c2fb802308a6180c0e381cb0006174401d81db022200e201ec211004600041348370807700a422980a3098608ca01cc5f708b2008c2f580010bca15ec04c83290a42148c2a7824108f61b8c01c402d84f615341a185da8057114c0be4023804616bc11a8001017a1792011c0230bde00ac03e4023800200ac01182f701660d6401484050916114c27180dc805708d413d854d0a7613dc1ac80290002179401980310b4e04e4015827307f2108421480af037e199c2f7402b8002092416a85f700e61522014c5f1005217bc1da804d0002179413d854d0a5e0f5a014c235000217941a485430a8d000611a80010bbe0c5c2f7834b068d0006000802d0a8600a401d85f6805300a42f5802d0be2000411a8455003a122433585a704f6153429d8461077100a601682350a860c5c2f783410a8d000601685f106c6115400080290a8600f42fb802b0ba2108c0d685a7081a04e403381e0805b01ac115823504f6153412280b10742040c01985a7006200b42fb80c302fe053201ec3350af60d342a4403b846a15442a6853b0a5e116401685f10a0e00f4033402d862e08ac05883a1020600cc2d38455046a15442a587e10a9a14ec27b82450bde156c0dc8139068217340a785eb005a122c17885350502038c31685f2805700ac19a403980521732018c543006602ca015c0e10af5007625e85ef097e03942e8401b81221dc200cc02b0bad005e12f85d6802b03bc08d401388a601ea007c43d006602942458407001e) (ReplayFast.packedGroup 3 0x80030361000618f8000800700041908005000610142f884090b4e000400c8025096204343ad84850ea9000e000831f06420084001400580020c8418f85ef0006011c03986130bca006400485f1000a001c108804d0016020c2a084c7001e012c12580110e85002e00081f30982070c009802d06ce002c11c80d0800b00040238321063e17bc00180770c2601cc260821d003e070c00980050166074a004c00106420c7c02385e500e6009402780070a36079426f40078002011c260828304ea001c2a04003800211a400d83d10006007c1908047001a08640048015072a015c03c40098002006c1e8846b003e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15527 : (runProg 6 (evenMask 217) (s15527,get4 s15527 0) p15527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h56 h64 h68 h75 h76 h80 h84 h87 h90 h93 h107 h108 h117 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u12 := (R (R (R (R (R Z4796 u26 26) u56 56) u76 76) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u29 := (R (R (R (R (R Z5337 u26 26) u56 56) u90 90) u93 93) u120 120)
  have u53 := (R (R (R (R (R Z5412 u26 26) u56 56) u90 90) u117 117) u120 120)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s15527 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u1 Z1666 1),(R u62 Z2789 62),(R (R Z5485 u56 56) u120 120)⟩,⟨Z484,Z1902,(R (R (R Z3097 u28 28) u44 44) u64 64),Z6060⟩,⟨Z859,(R Z2157 u44 44),Z3620,Z6492⟩,⟨(R u20 Z1199 20),(R u107 Z2439 107),(R (R Z4963 u56 56) u120 120),(R Z6883 u68 68)⟩⟩,⟨⟨(R u65 Z67 65),Z1744,(R u57 Z2939 57),(R (R Z5706 u56 56) u120 120)⟩,⟨(R (R Z646 u69 69) u93 93),Z1975,(R u126 Z3208 126),(R Z6192 u75 75)⟩,⟨(R u20 Z971 20),(R u108 (R u107 Z2276 107) 108),Z3737,Z6584⟩,⟨(R Z1388 u75 75),Z2582,(R (R Z5197 u26 26) u90 90),(R Z7270 u75 75)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z1790 u3 3) u43 43),(R u121 Z2960 121),(R (R Z5780 u56 56) u120 120)⟩,⟨Z705,(R u71 Z2013 71),(R u126 Z3303 126),Z6264⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R u62 Z2351 62),Z3824,(R Z6737 u68 68)⟩,⟨(R u126 Z1541 126),Z2649,(R (R Z5295 u56 56) u120 120),(R Z7595 u28 28)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z1844 u44 44),(R u57 Z3031 57),(R Z5984 u68 68)⟩,⟨(R u16 Z774 16),Z2078,Z3388,Z6408⟩,⟨Z1124,(R u126 Z2390 126),Z3876,(R Z6813 u68 68)⟩,⟨(R (R Z1605 u87 87) u93 93),Z2695,(R (R Z5374 u26 26) u90 90),(R (R Z1605 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u65 Z1695 65),(R u126 Z2818 126),(R (R Z5605 u56 56) u120 120)⟩,⟨(R (R Z519 u3 3) u43 43),(R (R Z1922 u69 69) u117 117),(R u126 (R u121 Z3151 121) 126),(R Z6104 u75 75)⟩,⟨Z909,(R u108 Z2177 108),Z3645,Z6508⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z2454,Z5005,Z6980⟩⟩,⟨⟨(R u65 Z71 65),Z1754,(R u57 Z2946 57),Z5715⟩,⟨(R (R Z651 u69 69) u93 93),(R u7 Z1984 7),Z3230,(R Z6208 u75 75)⟩,⟨(R u20 Z977 20),Z2297,Z3756,Z6632⟩,⟨(R Z1393 u75 75),Z2605,(R (R Z5219 u56 56) u120 120),Z7496⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u107 Z1808 107),(R u121 Z2964 121),Z5831⟩,⟨(R u16 (R u7 Z714 7) 16),(R u71 Z2021 71),Z3320,Z6292⟩,⟨Z1082,(R u62 Z2360 62),Z3854,(R Z6746 u68 68)⟩,⟨(R u29 Z1554 29),Z2662,(R (R Z5317 u26 26) u90 90),Z7641⟩⟩,⟨⟨(R u71 Z370 71),Z1850,(R u121 (R u107 Z3047 107) 121),(R Z6000 u68 68)⟩,⟨Z811,(R Z2082 u120 120),Z3469,Z6428⟩,⟨(R u7 Z1132 7),Z2401,Z3881,(R (R Z6840 u28 28) u68 68)⟩,⟨Z1634,(R (R Z2718 u84 84) u120 120),(R (R Z5390 u26 26) u90 90),Z1634⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1712,(R u53 Z2839 53),(R (R Z5644 u56 56) u120 120)⟩,⟨(R u16 (R u12 Z557 12) 16),Z1951,(R u126 Z3195 126),Z6136⟩,⟨(R Z915 u90 90),(R u108 (R u107 Z2220 107) 108),Z3663,Z6532⟩,⟨(R u121 Z1277 121),(R u57 (R u53 Z2512 53) 57),Z5013,(R Z7058 u28 28)⟩⟩,⟨⟨(R Z269 u5 5),Z1759,(R u121 Z2952 121),Z5732⟩,⟨(R u16 Z663 16),(R u7 Z1992 7),(R (R Z3234 u61 61) u64 64),(R Z6228 u75 75)⟩,⟨(R u20 Z986 20),(R Z2320 u61 61),Z3778,Z6656⟩,⟨(R (R Z1445 u76 76) u84 84),Z2611,Z5256,(R Z7512 u28 28)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),Z1821,(R u126 (R u121 Z2992 121) 126),(R Z5874 u68 68)⟩,⟨(R u7 Z722 7),Z2030,Z3337,(R Z6364 u28 28)⟩,⟨Z1103,(R u62 Z2367 62),Z3861,(R Z6793 u68 68)⟩,⟨(R u29 Z1568 29),Z2666,(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120),(R Z7749 u28 28)⟩⟩,⟨⟨(R u65 Z421 65),(R Z1867 u68 68),(R u121 Z3057 121),(R Z6020 u68 68)⟩,⟨(R u65 Z843 65),(R u121 Z2115 121),Z3528,Z6452⟩,⟨(R u7 Z1141 7),(R Z2427 u43 43),(R (R Z4941 u26 26) u90 90),(R Z6854 u68 68)⟩,⟨Z1643,(R u53 Z2735 53),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120),Z1643⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1729,(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R Z5695 u56 56) u120 120)⟩,⟨(R u29 Z609 29),Z1957,(R u126 Z3201 126),(R Z6172 u75 75)⟩,⟨Z958,(R u108 (R u107 Z2270 107) 108),Z3710,(R Z6560 u28 28)⟩,⟨Z1359,(R u121 Z2542 121),(R (R Z5033 u56 56) u120 120),Z7105⟩⟩,⟨⟨Z289,Z1764,(R u121 Z2956 121),Z5761⟩,⟨(R Z701 u80 80),(R u7 Z1997 7),Z3260,Z6248⟩,⟨(R u53 (R u29 Z1032 29) 53),Z2344,Z3801,Z6688⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z2635,(R (R Z5265 u56 56) u120 120),Z7559⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z1830,(R u57 Z3019 57),(R (R Z5964 u68 68) u75 75)⟩,⟨(R u71 Z751 71),(R Z2055 u56 56),Z3382,Z6384⟩,⟨Z1114,(R u126 Z2382 126),Z3868,(R Z6803 u68 68)⟩,⟨Z1589,(R u20 Z2681 20),(R (R Z5363 u26 26) u90 90),Z7810⟩⟩,⟨⟨(R Z436 u75 75),(R u53 Z1879 53),Z3071,Z6040⟩,⟨(R u65 Z851 65),(R u121 (R u107 Z2123 107) 121),Z3593,Z6472⟩,⟨(R u7 Z1148 7),(R u107 Z2433 107),(R (R Z4946 u26 26) u90 90),(R Z6864 u68 68)⟩,⟨(R Z1656 u80 80),(R (R u53 Z2744 53) u61 61),Z5435,(R Z1656 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u1 Z1672 1),(R u62 Z2790 62),Z5487⟩,⟨(R (R Z489 u76 76) u90 90),(R Z1918 u117 117),Z3102,Z6068⟩,⟨Z864,(R Z2159 u44 44),Z3632,(R Z6496 u28 28)⟩,⟨(R Z1206 u56 56),(R u107 Z2444 107),(R (R Z4988 u56 56) u120 120),(R Z6891 u28 28)⟩⟩,⟨⟨(R u65 Z68 65),Z1746,(R u57 Z2940 57),Z5709⟩,⟨(R Z647 u69 69),Z1976,(R u126 Z3209 126),(R (R Z6196 u28 28) u75 75)⟩,⟨(R u20 Z973 20),(R u108 Z2279 108),Z3741,Z6592⟩,⟨Z1389,Z2592,(R (R Z5198 u26 26) u90 90),(R Z7285 u75 75)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1791 u3 3) u43 43),(R u121 Z2961 121),(R (R Z5787 u56 56) u120 120)⟩,⟨(R u16 (R u7 Z707 7) 16),(R u71 Z2016 71),(R u126 Z3306 126),Z6268⟩,⟨Z1076,(R u62 Z2354 62),Z3830,(R (R Z6738 u28 28) u68 68)⟩,⟨(R u126 Z1542 126),Z2658,(R (R Z5304 u56 56) u120 120),Z7607⟩⟩,⟨⟨(R u7 Z344 7),Z1845,(R u57 Z3033 57),(R Z5988 u68 68)⟩,⟨(R u16 (R u12 Z775 12) 16),(R Z2079 u120 120),Z3390,(R Z6412 u28 28)⟩,⟨Z1126,(R u126 Z2391 126),Z3877,(R Z6815 u68 68)⟩,⟨Z1606,Z2706,(R (R Z5375 u26 26) u90 90),Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u65 Z1698 65),(R (R Z2821 u117 117) u120 120),(R (R Z5614 u56 56) u120 120)⟩,⟨(R u16 (R u12 Z547 12) 16),(R (R Z1923 u69 69) u117 117),(R u126 (R u121 Z3156 121) 126),Z6120⟩,⟨(R (R Z911 u84 84) u90 90),Z2187,Z3649,Z6512⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R u16 Z2463 16),Z5006,Z6990⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),Z1755,(R (R u57 Z2948 57) u61 61),Z5716⟩,⟨Z652,(R u7 Z1986 7),Z3231,(R Z6212 u75 75)⟩,⟨(R u20 Z980 20),Z2306,Z3763,Z6636⟩,⟨Z1427,Z2607,Z5239,Z7498⟩⟩,⟨⟨(R u71 Z320 71),(R Z1814 u67 67),(R u62 (R u57 Z2966 57) 62),(R (R Z5836 u56 56) u120 120)⟩,⟨(R u7 Z716 7),(R u71 Z2022 71),Z3322,Z6352⟩,⟨Z1088,(R u62 Z2362 62),Z3858,(R (R Z6748 u68 68) u75 75)⟩,⟨(R u29 Z1557 29),Z2663,(R (R Z5320 u26 26) u90 90),(R Z7695 u28 28)⟩⟩,⟨⟨Z387,Z1856,(R u121 Z3048 121),(R Z6004 u68 68)⟩,⟨(R u1 Z817 1),(R u57 Z2089 57),Z3501,Z6432⟩,⟨(R u7 Z1135 7),Z2404,(R (R Z4921 u26 26) u90 90),(R (R Z6841 u28 28) u68 68)⟩,⟨Z1637,(R u53 Z2722 53),(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120),Z1637⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1723,(R u53 Z2840 53),(R (R Z5651 u56 56) u120 120)⟩,⟨Z599,Z1952,(R u126 Z3197 126),Z6144⟩,⟨(R (R Z916 u84 84) u90 90),(R u108 (R u107 Z2223 107) 108),Z3689,(R Z6544 u28 28)⟩,⟨Z1341,(R u57 (R u53 Z2518 53) 57),Z5014,Z7084⟩⟩,⟨⟨(R Z270 u5 5),Z1760,(R u121 Z2953 121),(R (R Z5735 u56 56) u120 120)⟩,⟨Z683,(R u7 Z1993 7),Z3257,(R Z6232 u75 75)⟩,⟨(R u20 Z989 20),Z2336,Z3780,Z6664⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z2612,Z5258,Z7520⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z1822,(R u126 (R u121 Z2996 121) 126),Z5890⟩,⟨(R u7 Z725 7),Z2041,Z3372,Z6368⟩,⟨Z1105,(R u62 Z2368 62),Z3862,(R Z6795 u68 68)⟩,⟨Z1578,(R u20 Z2675 20),(R (R Z5352 u26 26) u90 90),(R Z7761 u28 28)⟩⟩,⟨⟨(R u65 Z422 65),Z1871,(R u121 (R u107 Z3058 107) 121),(R Z6024 u68 68)⟩,⟨(R u65 Z845 65),(R u121 Z2117 121),Z3550,(R Z6456 u28 28)⟩,⟨(R u7 Z1143 7),(R u107 Z2428 107),(R (R Z4942 u26 26) u90 90),(R Z6856 u68 68)⟩,⟨Z1650,(R u53 Z2738 53),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120),Z1650⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1734,(R (R (R Z2874 u87 87) u117 117) u120 120),Z5696⟩,⟨(R u29 Z615 29),Z1963,(R u126 Z3202 126),(R Z6180 u75 75)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R u108 (R u107 Z2271 107) 108),Z3712,Z6572⟩,⟨Z1368,(R u121 Z2547 121),Z5036,Z7126⟩⟩,⟨⟨Z290,Z1765,(R u121 Z2957 121),(R (R Z5765 u56 56) u120 120)⟩,⟨(R Z702 u80 80),(R u71 Z2007 71),(R u126 Z3291 126),Z6252⟩,⟨(R u53 (R u29 Z1038 29) 53),Z2345,Z3803,Z6708⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z2642,Z5287,Z7564⟩⟩,⟨⟨(R u7 Z340 7),Z1831,(R u57 Z3020 57),(R Z5968 u68 68)⟩,⟨(R u16 (R u12 Z764 12) 16),Z2061,Z3384,Z6392⟩,⟨Z1118,(R u126 Z2384 126),Z3873,(R Z6804 u68 68)⟩,⟨Z1598,(R u20 Z2682 20),(R (R Z5365 u26 26) u90 90),Z7825⟩⟩,⟨⟨Z440,(R u53 Z1885 53),(R (R Z3092 u44 44) u64 64),Z6048⟩,⟨(R u65 Z853 65),(R u121 (R u107 Z2125 107) 121),Z3596,Z6476⟩,⟨(R u7 Z1149 7),(R u107 Z2434 107),(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120),(R Z6867 u68 68)⟩,⟨(R Z1658 u80 80),(R u62 (R u53 Z2777 53) 62),(R (R Z5440 u56 56) u120 120),(R Z1658 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u65 Z1692 65),(R u126 Z2815 126),(R (R Z5491 u56 56) u120 120)⟩,⟨(R (R Z490 u76 76) u90 90),(R (R Z1920 u69 69) u117 117),(R u108 Z3117 108),Z6076⟩,⟨(R u20 Z877 20),(R Z2162 u44 44),Z3642,Z6500⟩,⟨Z1222,(R u107 Z2446 107),Z5002,(R Z6922 u28 28)⟩⟩,⟨⟨(R u65 Z69 65),Z1750,(R u57 Z2941 57),Z5710⟩,⟨(R (R Z649 u69 69) u93 93),Z1977,(R u126 Z3210 126),(R Z6200 u75 75)⟩,⟨(R u20 Z974 20),(R u108 (R Z2294 u76 76) 108),Z3750,Z6596⟩,⟨(R Z1391 u75 75),Z2598,(R (R Z5201 u26 26) u90 90),Z7490⟩⟩,⟨⟨(R Z296 u69 69),Z1797,(R u121 Z2962 121),Z5822⟩,⟨(R u16 (R u7 Z710 7) 16),(R u71 Z2018 71),(R Z3315 u120 120),Z6272⟩,⟨Z1077,(R u62 Z2356 62),Z3833,(R Z6739 u68 68)⟩,⟨(R u126 Z1546 126),Z2660,(R (R Z5311 u56 56) u120 120),Z7625⟩⟩,⟨⟨(R u71 Z363 71),Z1847,(R u121 Z3045 121),(R (R Z5992 u28 28) u68 68)⟩,⟨(R u16 (R u12 Z777 12) 16),(R Z2080 u120 120),Z3425,Z6416⟩,⟨Z1127,(R u126 Z2393 126),Z3878,(R Z6816 u68 68)⟩,⟨(R u16 Z1614 16),(R (R Z2714 u84 84) u120 120),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120),(R u16 Z1614 16)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u65 Z1704 65),Z2825,(R (R Z5629 u56 56) u120 120)⟩,⟨(R u12 Z548 12),Z1924,(R u62 Z3191 62),Z6124⟩,⟨(R (R Z912 u84 84) u90 90),(R u108 (R u107 Z2216 107) 108),Z3651,Z6516⟩,⟨(R u57 (R u29 Z1248 29) 57),(R u108 Z2485 108),(R (R Z5009 u56 56) u120 120),(R Z7048 u75 75)⟩⟩,⟨⟨Z247,Z1757,(R u121 Z2949 121),Z5725⟩,⟨(R u16 Z653 16),(R u7 Z1987 7),(R (R Z3232 u61 61) u64 64),(R Z6216 u75 75)⟩,⟨(R u20 Z982 20),Z2310,Z3775,Z6644⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z2608,(R (R Z5244 u56 56) u120 120),Z7499⟩⟩,⟨⟨(R u71 Z322 71),Z1818,(R u62 (R u57 Z2970 57) 62),(R (R Z5851 u56 56) u120 120)⟩,⟨(R u7 Z719 7),(R u71 Z2023 71),Z3326,Z6356⟩,⟨(R Z1098 u30 30),(R u62 Z2364 62),Z3859,(R (R Z6759 u68 68) u75 75)⟩,⟨Z1560,Z2664,(R (R (R (R Z5324 u26 26) u56 56) u90 90) u120 120),(R Z7741 u28 28)⟩⟩,⟨⟨(R u1 Z398 1),(R u108 Z1858 108),(R u121 Z3055 121),(R Z6008 u68 68)⟩,⟨(R u1 Z823 1),(R u57 Z2093 57),Z3505,Z6440⟩,⟨(R u7 Z1137 7),(R Z2423 u43 43),Z4929,(R (R Z6843 u28 28) u68 68)⟩,⟨Z1639,(R u53 Z2725 53),(R (R Z5397 u26 26) u90 90),Z1639⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1724,(R Z2850 u56 56),Z5661⟩,⟨(R u29 Z605 29),Z1953,(R u126 Z3198 126),Z6148⟩,⟨(R u20 Z926 20),(R u107 (R Z2241 u75 75) 107),Z3696,(R Z6548 u28 28)⟩,⟨Z1352,(R u121 Z2535 121),(R (R Z5018 u56 56) u120 120),Z7093⟩⟩,⟨⟨Z287,Z1761,(R u121 Z2954 121),(R (R Z5740 u56 56) u120 120)⟩,⟨(R Z699 u80 80),(R u7 Z1995 7),Z3258,Z6240⟩,⟨(R (R u20 Z996 20) u28 28),Z2339,Z3782,Z6672⟩,⟨(R u29 Z1458 29),Z2613,Z5260,(R Z7529 u28 28)⟩⟩,⟨⟨(R u7 Z337 7),Z1824,(R u126 (R u121 Z2997 121) 126),(R Z5956 u68 68)⟩,⟨(R u71 Z745 71),Z2052,Z3375,Z6376⟩,⟨Z1108,(R u126 Z2377 126),Z3863,(R (R Z6796 u28 28) u68 68)⟩,⟨Z1585,(R u20 Z2676 20),(R (R Z5356 u26 26) u90 90),(R Z7766 u28 28)⟩⟩,⟨⟨(R u65 Z430 65),Z1876,(R u121 Z3059 121),(R Z6028 u68 68)⟩,⟨(R u65 Z847 65),(R u121 Z2119 121),Z3589,Z6460⟩,⟨(R u7 Z1145 7),Z2429,(R (R Z4944 u26 26) u90 90),(R Z6858 u68 68)⟩,⟨Z1654,(R (R u53 Z2740 53) u61 61),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120),Z1654⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1735,(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R Z5699 u56 56) u120 120)⟩,⟨(R Z621 u5 5),Z1971,(R u126 Z3203 126),(R Z6184 u75 75)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R u108 (R u107 Z2273 107) 108),Z3713,Z6576⟩,⟨Z1372,(R u121 Z2548 121),(R (R Z5055 u56 56) u120 120),(R (R Z7252 u28 28) u75 75)⟩⟩,⟨⟨Z292,(R (R Z1787 u3 3) u43 43),(R u121 Z2958 121),(R (R Z5771 u56 56) u120 120)⟩,⟨Z703,(R u71 Z2010 71),(R u126 Z3293 126),(R Z6256 u28 28)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z2346,Z3806,(R Z6734 u68 68)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z2645,(R (R Z5289 u56 56) u120 120),(R Z7578 u28 28)⟩⟩,⟨⟨(R u7 Z341 7),Z1834,(R u57 Z3022 57),(R Z5976 u68 68)⟩,⟨(R u16 (R u12 Z770 12) 16),Z2071,Z3385,Z6400⟩,⟨Z1119,(R u126 Z2386 126),Z3874,(R Z6807 u68 68)⟩,⟨(R (R Z1601 u87 87) u93 93),(R u20 Z2686 20),(R (R Z5366 u26 26) u90 90),(R (R Z1601 u87 87) u93 93)⟩⟩,⟨⟨(R u12 Z453 12),(R Z1893 u5 5),(R (R Z3093 u28 28) u64 64),Z6052⟩,⟨(R u65 Z854 65),(R u121 Z2126 121),Z3610,Z6484⟩,⟨Z1182,Z2437,(R (R Z4951 u26 26) u90 90),(R Z6876 u68 68)⟩,⟨Z1659,(R u62 (R u53 Z2780 53) 62),(R (R Z5461 u56 56) u120 120),Z1659⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u65 Z1694 65),(R u126 Z2816 126),(R (R Z5500 u56 56) u120 120)⟩,⟨(R (R Z492 u76 76) u90 90),(R (R Z1921 u69 69) u117 117),Z3119,Z6092⟩,⟨Z897,Z2167,Z3644,Z6504⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z2451,Z5004,Z6957⟩⟩,⟨⟨(R u65 Z70 65),Z1752,(R u57 Z2945 57),(R (R Z5714 u56 56) u120 120)⟩,⟨(R (R Z650 u69 69) u93 93),(R u7 Z1981 7),Z3211,(R Z6204 u75 75)⟩,⟨(R u20 Z976 20),Z2295,Z3754,Z6600⟩,⟨(R Z1392 u75 75),Z2602,(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120),(R Z7491 u28 28)⟩⟩,⟨⟨(R Z298 u69 69),(R u107 Z1799 107),(R u121 Z2963 121),(R (R Z5829 u56 56) u120 120)⟩,⟨(R u16 (R u7 Z713 7) 16),(R u71 Z2019 71),Z3319,Z6276⟩,⟨Z1079,(R u62 Z2358 62),Z3835,(R Z6743 u68 68)⟩,⟨Z1553,Z2661,(R (R Z5316 u26 26) u90 90),Z7630⟩⟩,⟨⟨(R u71 Z364 71),(R u108 Z1849 108),(R u121 Z3046 121),(R Z5996 u68 68)⟩,⟨(R u16 Z782 16),(R Z2081 u120 120),Z3443,Z6424⟩,⟨Z1128,(R u126 Z2394 126),Z3880,(R Z6837 u68 68)⟩,⟨Z1633,(R (R Z2717 u84 84) u120 120),(R (R Z5381 u26 26) u90 90),Z1633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1706,(R u53 Z2836 53),Z5631⟩,⟨(R u16 (R u12 Z551 12) 16),Z1928,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6128⟩,⟨(R (R Z914 u84 84) u90 90),(R u108 (R u107 Z2217 107) 108),Z3656,Z6524⟩,⟨(R u121 Z1276 121),(R Z2504 u80 80),Z5011,(R Z7051 u75 75)⟩⟩,⟨⟨(R Z268 u5 5),Z1758,(R u121 Z2950 121),(R (R Z5729 u56 56) u120 120)⟩,⟨(R u16 Z654 16),(R u7 Z1990 7),(R (R Z3233 u61 61) u64 64),(R Z6224 u75 75)⟩,⟨(R u20 Z983 20),(R Z2318 u61 61),Z3776,Z6652⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z2610,Z5246,Z7510⟩⟩,⟨⟨(R u71 Z331 71),Z1819,(R u62 (R u57 Z2971 57) 62),(R (R Z5860 u56 56) u120 120)⟩,⟨(R u7 Z720 7),Z2024,Z3328,Z6360⟩,⟨(R Z1101 u30 30),(R u62 Z2365 62),Z3860,(R (R Z6762 u68 68) u75 75)⟩,⟨(R u29 Z1566 29),Z2665,(R (R Z5326 u26 26) u90 90),(R Z7743 u28 28)⟩⟩,⟨⟨(R u65 Z418 65),(R u108 Z1861 108),(R u121 (R u107 Z3056 107) 121),(R Z6012 u68 68)⟩,⟨(R u65 Z840 65),(R u121 (R u107 Z2112 107) 121),Z3512,Z6448⟩,⟨(R u7 Z1139 7),Z2425,(R (R Z4937 u26 26) u90 90),(R (R Z6846 u28 28) u68 68)⟩,⟨Z1641,(R u53 Z2729 53),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120),Z1641⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1726,Z2868,Z5670⟩,⟨Z606,Z1954,(R u126 Z3199 126),Z6168⟩,⟨(R Z943 u3 3),(R u108 (R u107 Z2269 107) 108),Z3708,(R Z6552 u28 28)⟩,⟨Z1358,(R u121 Z2541 121),Z5020,Z7096⟩⟩,⟨⟨Z288,Z1762,(R u121 Z2955 121),Z5741⟩,⟨(R Z700 u80 80),(R u7 Z1996 7),Z3259,Z6244⟩,⟨Z1023,Z2342,Z3789,Z6680⟩,⟨(R u29 Z1461 29),Z2632,Z5262,Z7541⟩⟩,⟨⟨(R u7 Z338 7),Z1825,Z3018,(R Z5960 u68 68)⟩,⟨(R u71 Z746 71),(R Z2053 u56 56),Z3380,Z6380⟩,⟨Z1113,(R u126 Z2380 126),Z3866,(R Z6801 u68 68)⟩,⟨Z1586,Z2680,(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120),Z7801⟩⟩,⟨⟨(R u65 Z431 65),(R u53 Z1877 53),(R u121 (R u107 Z3060 107) 121),(R Z6036 u75 75)⟩,⟨(R u65 Z849 65),(R u121 (R u107 Z2121 107) 121),Z3591,Z6468⟩,⟨(R u7 Z1146 7),Z2430,(R (R Z4945 u26 26) u90 90),(R Z6861 u68 68)⟩,⟨(R Z1655 u80 80),(R (R u53 Z2741 53) u61 61),(R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120),(R Z1655 u80 80)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1741,(R (R Z2877 u87 87) u117 117),(R (R Z5705 u56 56) u120 120)⟩,⟨Z632,Z1974,(R u126 Z3207 126),(R Z6188 u75 75)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R u108 (R u107 Z2274 107) 108),Z3735,Z6580⟩,⟨Z1374,Z2581,(R (R Z5193 u26 26) u90 90),(R Z7263 u75 75)⟩⟩,⟨⟨Z293,(R Z1788 u3 3),(R u121 Z2959 121),Z5777⟩,⟨(R Z704 u80 80),(R u71 Z2012 71),(R u126 Z3294 126),Z6260⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z2348,Z3823,(R Z6735 u68 68)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z2646,Z5291,Z7586⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z1837,(R u57 Z3029 57),(R Z5980 u68 68)⟩,⟨(R u16 (R u12 Z771 12) 16),(R Z2077 u120 120),Z3386,Z6404⟩,⟨Z1121,(R u126 Z2388 126),Z3875,(R (R Z6808 u28 28) u68 68)⟩,⟨(R (R Z1603 u87 87) u93 93),Z2694,(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120),(R (R Z1603 u87 87) u93 93)⟩⟩,⟨⟨Z473,Z1899,(R (R (R Z3094 u28 28) u44 44) u64 64),Z6056⟩,⟨(R u65 Z856 65),(R u121 Z2128 121),Z3613,Z6488⟩,⟨(R u20 Z1193 20),(R u107 Z2438 107),Z4958,(R Z6881 u68 68)⟩,⟨(R u1 Z1663 1),(R u62 (R u53 Z2781 53) 62),(R (R Z5470 u56 56) u120 120),(R u1 Z1663 1)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15527 ok15527)
