import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s39154 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408255) (lf 747678904554258440) (lf 90117)) (node (lf 3557138469) (lf 7379517368183718068248) (lf 8191291225207982391364) (lf 3557138469)) (node (lf 128106595147973) (lf 105560230330420) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355080093924) (lf 1035944469642133588) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1269899) (lf 1116987273641295883) (lf 127556636950536) (lf 1269899)) (node (lf 8707709974640019669132) (lf 7379472334386467536924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972619) (lf 7822320307239519846454) (lf 14966972619) (lf 14966972619)) (node (lf 8523800631) (lf 16443572232) (lf 8523800631) (lf 8523800631))) (node (node (lf 29139004497941) (lf 8456192011) (lf 7305793440084505690132) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 918820093004709916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843401) (lf 1008926169741606970) (lf 1843401) (lf 1843401)) (node (lf 3260687) (lf 1130512368456482842) (lf 3260687) (lf 3260687))) (node (node (lf 10537361557) (lf 1035951066443415563) (lf 1071984265669754916) (lf 10537361557)) (node (lf 17248559289) (lf 9150449846254446313516) (lf 17248559289) (lf 17248559289)) (node (lf 2105569) (lf 918844283602698312) (lf 2105569) (lf 2105569)) (node (lf 3162439) (lf 134705745100848) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138823) (lf 83566776221707) (lf 891795194289242120) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 1116976278525132824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 112157300195380) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523735147) (lf 1035947769519194202) (lf 8523735147) (lf 8523735147))) (node (node (lf 7526974222789667537028) (lf 125353654517812) (lf 7305577262904345001996) (lf 7526974222789667537028)) (node (lf 4362477613) (lf 981870486713958428) (lf 4362477613) (lf 4362477613)) (node (lf 123709085573325) (lf 954863183674900534) (lf 123709085573325) (lf 123709085573325)) (node (lf 17249018041) (lf 1130512367516958732) (lf 17249018041) (lf 17249018041))) (node (node (lf 954848892909928580) (lf 981894678989979720) (lf 828759098526138390) (lf 954848892909928580)) (node (lf 32439015923739) (lf 8412724189696705167388) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117015867118911640) (lf 126452293746746) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3277083) (lf 1130517866685792292) (lf 3277083) (lf 3277083))) (node (node (lf 1302679) (lf 126453166194790) (lf 7674728331454972461094) (lf 1302679)) (node (lf 15235375299) (lf 8412670155297269645356) (lf 15235375299) (lf 15235375299)) (node (lf 195719848542244) (lf 9150611991234194735176) (lf 195719848542244) (lf 195719848542244)) (node (lf 3244369) (lf 1130511271360757822) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409392645) (lf 819740903416971292) (lf 936839987327189000) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 9150485864056349065240) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436448781) (lf 123152416636980) (lf 5436448781) (lf 5436448781)) (node (lf 24696963120) (lf 1117018059967381604) (lf 24696963120) (lf 24696963120))) (node (node (lf 1695879) (lf 981884783653765174) (lf 7010528436916257636364) (lf 1695879)) (node (lf 3557187619) (lf 819740902544556060) (lf 3557187619) (lf 3557187619)) (node (lf 14295916739) (lf 100064014712886) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640382) (lf 1103490770289606676) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 153933305774088) (lf 1008918476045942860) (lf 6493992588950267789338) (lf 153933305774088)) (node (lf 69823216705583) (lf 900814488306352172) (lf 69823216705583) (lf 69823216705583)) (node (lf 745557) (lf 918839884214009920) (lf 745557) (lf 745557)) (node (lf 3440941) (lf 1103492970520854566) (lf 3440941) (lf 3440941))) (node (node (lf 15100780697) (lf 7084252369413516525592) (lf 1071957878195994672) (lf 15100780697)) (node (lf 125907840344261) (lf 1026915280154820652) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 8412697194487219961932) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457381) (lf 1130514570432561222) (lf 3457381) (lf 3457381)))) (node (node (node (lf 319495) (lf 1116978478823964700) (lf 111063023042568) (lf 319495)) (node (lf 1351106279510409228) (lf 981868290106933272) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1695823) (lf 981884780365168694) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 134701583253512) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 112155286781959) (lf 6494001592850987663380) (lf 1204243)) (node (lf 11437512784544503578662) (lf 8486367050803601473564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728711) (lf 109958276907066) (lf 1728711) (lf 1728711)) (node (lf 3482023) (lf 1103489670912180246) (lf 3482023) (lf 3482023))) (node (node (lf 85232590831888008332066826) (lf 116556688949259) (lf 1044928583044513828) (lf 85232590831888008332066826)) (node (lf 21475369022) (lf 819749698637578284) (lf 21475369022) (lf 21475369022)) (node (lf 12913288357932668928030) (lf 1008911876761583680) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162431) (lf 1130525563669954602) (lf 3162431) (lf 3162431))) (node (node (lf 3422871587) (lf 9150359763266782461976) (lf 999907981276201030) (lf 3422871587)) (node (lf 12027736546106405347334) (lf 100064014286900) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 127008828350631) (lf 112158642618444) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539313) (lf 1130534363252768862) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 155659) (lf 83571943604235) (lf 882786895388639240) (lf 155659)) (node (lf 55528894341157) (lf 819738702179123224) (lf 1071984267951456326) (lf 55528894341157)) (node (lf 14027399365) (lf 954873077803057204) (lf 14027399365) (lf 14027399365)) (node (lf 136355080077512) (lf 116556689129556) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 42334217805837) (lf 9328607284) (lf 1071971067906097160) (lf 42334217805837)) (node (lf 4228259887) (lf 8264916049926136627228) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 900819988146356278) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 1103463281961631756) (lf 16712130743) (lf 16712130743))) (node (node (lf 83417800140907063963435012) (lf 954868683447631936) (lf 7674737328758622568468) (lf 83417800140907063963435012)) (node (lf 106115288719513) (lf 8265096193911231774748) (lf 106115288719513) (lf 106115288719513)) (node (lf 1646745) (lf 1117012562409111610) (lf 1646745) (lf 1646745)) (node (lf 3195157) (lf 138004279803930) (lf 3195157) (lf 3195157))) (node (node (lf 10537312397) (lf 123154631311456) (lf 7674638259462424887334) (lf 10537312397)) (node (lf 4765294659) (lf 900814490588217388) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 954873079279550536) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 134702926594110) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204363) (lf 954846692946640920) (lf 999883785980035080) (lf 1204363)) (node (lf 1035927981061849222) (lf 7822284261949826400280) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043708269824413548682) (lf 1008922871206674484) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324327) (lf 8486529217773582450784) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 253969) (lf 9329000500) (lf 1044916486805815308) (lf 253969)) (node (lf 4362477585) (lf 1116978477548339228) (lf 4362477585) (lf 4362477585)) (node (lf 8265082710607389065360) (lf 8486484158687564480566) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105595) (lf 1103512759985618956) (lf 2105595) (lf 2105595))) (node (node (lf 84022336846697872777953286) (lf 1035937874518523976) (lf 936849887629803542) (lf 84022336846697872777953286)) (node (lf 1414162721943142426) (lf 1008892086894460956) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6107586635) (lf 7527172407557188288576) (lf 6107586635) (lf 6107586635)) (node (lf 3162407) (lf 1130534359360454692) (lf 3162407) (lf 3162407))) (node (node (lf 12819095707) (lf 126452293746699) (lf 1071984265803972646) (lf 12819095707)) (node (lf 55530505183301) (lf 954857687458938924) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474425541) (lf 1035937873914544200) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391835) (lf 1130517868430622782) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 864776899690758172) (lf 101166478606344) (lf 4630683653)) (node (lf 94569476931722) (lf 918817893981454360) (lf 94569476931722) (lf 94569476931722)) (node (lf 130305886871749) (lf 1117018059967332404) (lf 130305886871749) (lf 130305886871749)) (node (lf 974899) (lf 1117019159881777254) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 1035927979182309430) (lf 1044931879968833548) (lf 1140957193)) (node (lf 100067571941522) (lf 954848888547131420) (lf 100067571941522) (lf 100067571941522)) (node (lf 1728659) (lf 954868679756480570) (lf 1728659) (lf 1728659)) (node (lf 17248821441) (lf 134705744871444) (lf 17248821441) (lf 17248821441))) (node (node (lf 1253527) (lf 981901273039798279) (lf 7305793443383040573466) (lf 1253527)) (node (lf 96111964126363120197550110) (lf 1008900880973856812) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 794701) (lf 8265096213702441074752) (lf 794701) (lf 794701)) (node (lf 3391797) (lf 1103503965637296166) (lf 3391797) (lf 3391797))) (node (node (lf 15101075609) (lf 8264843990133075312664) (lf 1044943977012838448) (lf 15101075609)) (node (lf 125908377247941) (lf 1035922480751755308) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012121219142) (lf 981896877409255500) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457383) (lf 134705745281094) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1630343) (lf 819749699509993516) (lf 130854232637448) (lf 1630343)) (node (lf 95119232770189) (lf 9150593950447406153752) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 1116992771199549494) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 16443179016) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 119855827861562) (lf 7674593213570546450452) (lf 1812127763)) (node (lf 101717107957911) (lf 7527172387765978988572) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826967) (lf 981896874993221690) (lf 1826967) (lf 1826967)) (node (lf 3211529) (lf 1103496267982045206) (lf 3211529) (lf 3211529))) (node (node (lf 120407060603027) (lf 1035947770123173978) (lf 7674638258362913259556) (lf 120407060603027)) (node (lf 12953575613) (lf 1008900880973905964) (lf 12953575613) (lf 12953575613)) (node (lf 14967070879) (lf 1026926275271098432) (lf 14967070879) (lf 14967070879)) (node (lf 3309887) (lf 138001058758704) (lf 3309887) (lf 3309887))) (node (node (lf 11476967587) (lf 900803493190074392) (lf 999913478834339920) (lf 11476967587)) (node (lf 15503777987) (lf 119852807700532) (lf 15503777987) (lf 15503777987)) (node (lf 135805189808295) (lf 8486484175180238897236) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375481) (lf 693631310173929480) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 123154362793995) (lf 999880487445102600) (lf 548883)) (node (lf 125355869642914) (lf 900803493190123544) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 109958276907060) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098538) (lf 1008926170412744794) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 95118293082253) (lf 109960223064116) (lf 5682263784414951669772) (lf 95118293082253)) (node (lf 7449468971) (lf 9150359765465805717532) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 8043699250522946633782) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 1130493675819008012) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 1035933476472012864) (lf 1044957169273520148) (lf 117108525670547)) (node (lf 105565532897432) (lf 9150539909450900865052) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101239449) (lf 123152416636986) (lf 15101239449) (lf 15101239449)) (node (lf 3277079) (lf 1130496975964553252) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 123154363039840) (lf 882806693175001126) (lf 1302559)) (node (lf 6644359235) (lf 8043699245025388494892) (lf 6644359235) (lf 6644359235)) (node (lf 15504023779) (lf 981894677043822664) (lf 15504023779) (lf 15504023779)) (node (lf 3162443) (lf 138002266783818) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597587) (lf 1035911486239457304) (lf 855774093314916360) (lf 1597587)) (node (lf 3288653833) (lf 9150449835259330035736) (lf 3288653833) (lf 3288653833)) (node (lf 981897982089117834) (lf 116556688949300) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040902862) (lf 1035951066711900256) (lf 16040902862) (lf 16040902862))) (node (node (lf 81605370723245044590002182) (lf 8456142859) (lf 6272586616372495335436) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 7379517370382741323804) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229187940496) (lf 1008906379203444790) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105581) (lf 1103472078591655956) (lf 2105581) (lf 2105581))) (node (node (lf 10268893331) (lf 1117002667811340360) (lf 7305793441184017317910) (lf 10268893331)) (node (lf 105565801250972) (lf 1035913683316555804) (lf 105565801250972) (lf 105565801250972)) (node (lf 52232909840411) (lf 900825485704495168) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326247) (lf 1130500274633703462) (lf 3326247) (lf 3326247))) (node (node (lf 10671595673) (lf 9329164394) (lf 909828291207708714) (lf 10671595673)) (node (lf 97926090784102505085681668) (lf 981879283881033772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 125909316706469) (lf 8043735291414593568844) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 1103490773510832196) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 954848891969896476) (lf 101166881308680) (lf 13221601413)) (node (lf 1417261) (lf 8412670144302153367576) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 126452293746740) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 134700106678280) (lf 2023669) (lf 2023669))) (node (node (lf 5435957257) (lf 100064887128118) (lf 7231799298206673846292) (lf 5435957257)) (node (lf 169328347742228) (lf 85769020981276) (lf 169328347742228) (lf 169328347742228)) (node (lf 5704933445) (lf 105560230330426) (lf 5704933445) (lf 5704933445)) (node (lf 3227907) (lf 1130493676490096662) (lf 3227907) (lf 3227907))) (node (node (lf 12416393365) (lf 1026937272333533268) (lf 7010510435711887654948) (lf 12416393365)) (node (lf 106115691372703) (lf 94566456131628) (lf 106115691372703) (lf 106115691372703)) (node (lf 630813) (lf 9150539929242110165056) (lf 630813) (lf 630813)) (node (lf 3522869) (lf 1103478677137915946) (lf 3522869) (lf 3522869))) (node (node (lf 1008911880251736208) (lf 702645113209454616) (lf 891817192172601406) (lf 1008911880251736208)) (node (lf 7822338331541218279556) (lf 864791188308672564) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608643239) (lf 9150593979034708475980) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457387) (lf 1130525565817438282) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4899151881) (lf 954857688062918700) (lf 891820483057057800) (lf 4899151881)) (node (lf 103915728511117) (lf 9150620972045170425880) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 7822284278442500816950) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 138001863180296) (lf 2040053) (lf 2040053))) (node (node (lf 14161191059) (lf 126452897726522) (lf 7305703368091958116372) (lf 14161191059)) (node (lf 135802102669479) (lf 900805694495195164) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967005383) (lf 1117004865827602490) (lf 14967005383) (lf 14967005383)) (node (lf 3178765) (lf 1130534358420930582) (lf 3178765) (lf 3178765))) (node (node (lf 981870491076804746) (lf 1117012562409111563) (lf 891813892295540772) (lf 981870491076804746)) (node (lf 12953575601) (lf 94566456180780) (lf 12953575601) (lf 12953575601)) (node (lf 193520556818512) (lf 1035933475868033088) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440961) (lf 1130511270421233712) (lf 3440961) (lf 3440961))) (node (node (lf 12013854883) (lf 1008889885857579032) (lf 130857454469230) (lf 12013854883)) (node (lf 44535120453701) (lf 8456192052) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076843046387410583718) (lf 8412724220483030745172) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473785) (lf 792710503452475400) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 83572212269080) (lf 747680004065902600) (lf 1138821)) (node (lf 125355869642884) (lf 1008889885857628184) (lf 125355869642884) (lf 125355869642884)) (node (lf 99739700883462732043010058) (lf 981896874993221684) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 9150612001129799385178) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479093893) (lf 116557561364532) (lf 6493920523659648335884) (lf 112710479093893)) (node (lf 1450033) (lf 864776894657495068) (lf 1450033) (lf 1450033)) (node (lf 53331750363153) (lf 918834387998048310) (lf 53331750363153) (lf 53331750363153)) (node (lf 3080313) (lf 1103478675124649996) (lf 3080313) (lf 3080313))) (node (node (lf 702645114753925252) (lf 918844284206678088) (lf 7674584207470803320854) (lf 702645114753925252)) (node (lf 1116998273120780440) (lf 8486484144393913319452) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16711950537) (lf 1117018059967332410) (lf 16711950537) (lf 16711950537)) (node (lf 3490073) (lf 1130507971080994852) (lf 3490073) (lf 3490073))) (node (node (lf 4228112407) (lf 1117018059967332363) (lf 999900283486847014) (lf 4228112407)) (node (lf 15235326147) (lf 9150503889449974857772) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 1008916274808094792) (lf 15504007331) (lf 15504007331)) (node (lf 3293515) (lf 16443572408) (lf 3293515) (lf 3293515)))) (node (node (node (lf 872488965) (lf 83571944439832) (lf 101166210138120) (lf 872488965)) (node (lf 162730942431240) (lf 8265042148516679974936) (lf 162730942431240) (lf 162730942431240)) (node (lf 44535388921869) (lf 1117012562409111604) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040902862) (lf 123153758896224) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695889) (lf 900819990092513334) (lf 1044925282898968588) (lf 1695889)) (node (lf 12886352016) (lf 8264961085922410414108) (lf 12886352016) (lf 12886352016)) (node (lf 6107586627) (lf 1026920779055136822) (lf 6107586627) (lf 6107586627)) (node (lf 1941693) (lf 1130496974890811412) (lf 1941693) (lf 1941693))) (node (node (lf 6715326495144419672198) (lf 981896878281670732) (lf 1044949472826228758) (lf 6715326495144419672198)) (node (lf 69823350956091) (lf 1116978477951549468) (lf 69823350956091) (lf 69823350956091)) (node (lf 1126021967331868826) (lf 8043699256020504772672) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260715) (lf 1130507971215212582) (lf 3260715) (lf 3260715))) (node (node (lf 15100797081) (lf 6346382606463792283672) (lf 1044942877098541098) (lf 15100797081)) (node (lf 117111747289283) (lf 8486511174787770613804) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307497435301) (lf 954875278302806092) (lf 130307497435301) (lf 130307497435301)) (node (lf 3514795) (lf 1130525565414785092) (lf 3514795) (lf 3514795)))) (node (node (node (lf 882795696851353733) (lf 85769020735499) (lf 127555160375304) (lf 882795696851353733)) (node (lf 26941055082509) (lf 8265123213309972791320) (lf 26941055082509) (lf 26941055082509)) (node (lf 936861435992506508) (lf 864791188308705334) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007219) (lf 134701180551176) (lf 2007219) (lf 2007219))) (node (node (lf 14026940557) (lf 105562176487482) (lf 7305649324896429572116) (lf 14026940557)) (node (lf 34638307581975) (lf 7822284264148849655836) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916693) (lf 981894675969933370) (lf 14295916693) (lf 14295916693)) (node (lf 3318163) (lf 1103478675795738646) (lf 3318163) (lf 3318163))) (node (node (lf 50029725442067) (lf 1117009264881107028) (lf 828755800930730020) (lf 50029725442067)) (node (lf 105565935550622) (lf 7822239236948668891180) (lf 105565935550622) (lf 105565935550622)) (node (lf 69825498701855) (lf 981890278997311552) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391803) (lf 1130511270018580522) (lf 3391803) (lf 3391803))) (node (node (lf 2617548835) (lf 8264916047727113371672) (lf 909834889216999492) (lf 2617548835)) (node (lf 1630279) (lf 981884780365135924) (lf 1630279) (lf 1630279)) (node (lf 135805324288167) (lf 1026932873683042380) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408241) (lf 134705745363024) (lf 3408241) (lf 3408241)))) (node (node (node (lf 221195) (lf 1008900883859898412) (lf 127556502716424) (lf 221195)) (node (lf 6936768500368374268044) (lf 1116976278928293912) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448519) (lf 864791191127326774) (lf 14027448519) (lf 14027448519)) (node (lf 8523817079) (lf 138002265882632) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 9329000506) (lf 891813891221798932) (lf 12013756563)) (node (lf 105015642742935) (lf 8043699236229295472668) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843413) (lf 1026937269984591930) (lf 1843413) (lf 1843413)) (node (lf 3326221) (lf 1130500273828397082) (lf 3326221) (lf 3326221))) (node (node (lf 1946378261) (lf 1026943867054456839) (lf 7674728330355460833316) (lf 1946378261)) (node (lf 12953559225) (lf 8043645201829859950636) (lf 12953559225) (lf 12953559225)) (node (lf 15101321425) (lf 7822338331533634011208) (lf 15101321425) (lf 15101321425)) (node (lf 3178821) (lf 1130514568956166192) (lf 3178821) (lf 3178821))) (node (node (lf 8338730055520019054755) (lf 1116976278525083672) (lf 7674737355146901635140) (lf 8338730055520019054755)) (node (lf 1477220814650114056) (lf 981890277923356724) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 128108608659657) (lf 1008922873220038740) (lf 128108608659657) (lf 128108608659657)) (node (lf 3219847) (lf 936825693675814920) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 792714901499052040) (lf 155653)) (node (lf 6778363941) (lf 7822239225953552613400) (lf 1044949475913236548) (lf 6778363941)) (node (lf 14027399367) (lf 1116998268757737524) (lf 14027399367) (lf 14027399367)) (node (lf 128108541542600) (lf 9150621005030519259220) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1400971) (lf 1116987274916986924) (lf 127556905418760) (lf 1400971)) (node (lf 8707709976289488437388) (lf 7527046286976412385308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714443) (lf 8043681236124437119030) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 16846225416) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190542357) (lf 900825487650652224) (lf 7674728321559367811092) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 9150503880653881835548) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2040033) (lf 1026940568519524410) (lf 2040033) (lf 2040033)) (node (lf 3293455) (lf 1130514567479771162) (lf 3293455) (lf 3293455))) (node (node (lf 10537361549) (lf 1035951068926492768) (lf 828755801064947750) (lf 10537361549)) (node (lf 17248559281) (lf 864785694911365164) (lf 17248559281) (lf 17248559281)) (node (lf 17248821457) (lf 8043735289215570313288) (lf 17248821457) (lf 17248821457)) (node (lf 3211591) (lf 138004279984176) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204359) (lf 900803493189844999) (lf 936831191234035720) (lf 1204359)) (node (lf 127005875298467) (lf 83571339903000) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 1117004865827602484) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449960527) (lf 1117012562409242714) (lf 7449960527) (lf 7449960527))) (node (node (lf 7527046280383705464964) (lf 126450682724363) (lf 7453151215494289850380) (lf 7527046280383705464964)) (node (lf 3288702993) (lf 1008892084880834588) (lf 3288702993) (lf 3288702993)) (node (lf 123709085556937) (lf 954863185017077814) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712016057) (lf 1130514566540247052) (lf 16712016057) (lf 16712016057))) (node (node (lf 954848893111279748) (lf 981894679258415176) (lf 7674638250666331865110) (lf 954848893111279748)) (node (lf 1414164371814629418) (lf 8486511165991677591580) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1794139) (lf 136347495776314) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 1130525563267301412) (lf 3293467) (lf 3293467))) (node (node (lf 1564831) (lf 1117019160485757030) (lf 7674737338654227218470) (lf 1564831)) (node (lf 8338874188302428700867) (lf 8486457131592242069548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603336999258325028) (lf 1026930674659786824) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342673) (lf 1130512370872401982) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483134469) (lf 85765799510027) (lf 127554489204744) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 900803496814116888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 1117015860944044084) (lf 114912724082885) (lf 114912724082885)) (node (lf 202317522141232) (lf 125352782151780) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1695903) (lf 1008906381149601846) (lf 7453250294686092181516) (lf 1695903)) (node (lf 3959873587) (lf 864776894657544220) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 1116992771602710582) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563509310) (lf 1130512368053829652) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10268893333) (lf 1026932874287022156) (lf 828753601236353050) (lf 10268893333)) (node (lf 69823216705567) (lf 918828887084269612) (lf 69823216705567) (lf 69823216705567)) (node (lf 745549) (lf 9150503900445091135552) (lf 745549) (lf 745549)) (node (lf 3457325) (lf 1130514568285077542) (lf 3457325) (lf 3457325))) (node (node (lf 12953297041) (lf 7379400274593406222360) (lf 7305793455477668479024) (lf 12953297041)) (node (lf 125908377215173) (lf 9150611975841031946284) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 8486484170782192386124) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3539301) (lf 1103496271203270726) (lf 3539301) (lf 3539301)))) (node (node (node (lf 581639) (lf 85770362912779) (lf 114361557975048) (lf 581639)) (node (lf 97318390292645) (lf 8412724187497681911832) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 1008906378532044854) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 138000118136840) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 112159514787898) (lf 828753600833699860) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 864776897476165660) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728663) (lf 1117002666804314170) (lf 1728663) (lf 1728663)) (node (lf 3514795) (lf 1130511268676403222) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897477251082) (lf 116557561708628) (lf 828759099465662500) (lf 85232590957989897477251082)) (node (lf 21475369008) (lf 918828887084318764) (lf 21475369008) (lf 21475369008)) (node (lf 12913288357382577569822) (lf 9150593972437638709312) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211583) (lf 138004279935018) (lf 3211583) (lf 3211583))) (node (node (lf 6644097059) (lf 774702707247513624) (lf 127556637884486) (lf 6644097059)) (node (lf 12027736546106338197510) (lf 105557411708980) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941383) (lf 1117004866230616140) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359091) (lf 134706148212846) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286731) (lf 94567060045835) (lf 891794094777597960) (lf 286731)) (node (lf 125905692565667) (lf 9150404799263056248856) (lf 1071984268622544976) (lf 125905692565667)) (node (lf 15638012101) (lf 981894675969933364) (lf 15638012101) (lf 15638012101)) (node (lf 61030076801067) (lf 1117009264277127252) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 80999653353768227677749252) (lf 105562176487476) (lf 127558247759880) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 8412490002516081475612) (lf 7449485359) (lf 7449485359)) (node (lf 8781650092566125297862) (lf 9150485880549023481910) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023655) (lf 1130484879725854732) (lf 2023655) (lf 2023655))) (node (node (lf 83418980732527781374738436) (lf 981890277923356679) (lf 8191246162823429537812) (lf 83418980732527781374738436)) (node (lf 136902151184567) (lf 8412670146501176623132) (lf 136902151184567) (lf 136902151184567)) (node (lf 2039961) (lf 119855223881786) (lf 2039961) (lf 2039961)) (node (lf 3162391) (lf 1130534358689366042) (lf 3162391) (lf 3162391))) (node (node (lf 12684861589) (lf 1117015861950873696) (lf 1044931881713664038) (lf 12684861589)) (node (lf 5033730115) (lf 9150485875051465343020) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 9150539933640156676168) (lf 6778806339) (lf 6778806339)) (node (lf 3342663) (lf 138001461477438) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335435) (lf 954846693215076376) (lf 765702099425329160) (lf 1335435)) (node (lf 126456052375686) (lf 8265006119719660945432) (lf 126456052375686) (lf 126456052375686)) (node (lf 927853687049044106) (lf 1026937269984591924) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076833839) (lf 1026943867457142880) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647185) (lf 136348502523956) (lf 8781316788803793485836) (lf 647185)) (node (lf 532529) (lf 85770363109404) (lf 532529) (lf 532529)) (node (lf 941365585509941392) (lf 981884781439172662) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056429) (lf 1130534357749841932) (lf 2056429) (lf 2056429))) (node (node (lf 10256524826167014998022) (lf 1035937872303685643) (lf 127555698081814) (lf 10256524826167014998022)) (node (lf 12953559213) (lf 1026906484061798428) (lf 12953559213) (lf 12953559213)) (node (lf 6107521051) (lf 7822320312737077985344) (lf 6107521051) (lf 6107521051)) (node (lf 3227943) (lf 1103475378334548006) (lf 3227943) (lf 3227943))) (node (node (lf 14966579355) (lf 136347495776267) (lf 828759099868315690) (lf 14966579355)) (node (lf 55531042054213) (lf 8265123224305089069100) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474425509) (lf 1117002666804592712) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211615) (lf 1130525565012131902) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630814725) (lf 900805692213133319) (lf 882798990016725000) (lf 4630814725)) (node (lf 11544125578) (lf 9150503878454858579992) (lf 11544125578) (lf 11544125578)) (node (lf 112713566560397) (lf 125352782102580) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 136347898544234) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 100062672109575) (lf 882806691430170636) (lf 3288473613)) (node (lf 169328347856932) (lf 981870486714007580) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698569923) (lf 981890277923356730) (lf 14698569923) (lf 14698569923)) (node (lf 141303889002688) (lf 138004279754772) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12416393367) (lf 981901276328181844) (lf 6272640672762163413028) (lf 12416393367)) (node (lf 96114251527134608856825886) (lf 1035922479140732972) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 794653) (lf 8412670166292385923136) (lf 794653) (lf 794653)) (node (lf 3424565) (lf 1130525563401519142) (lf 3424565) (lf 3424565))) (node (node (lf 864778000343957648) (lf 8412417942723020161048) (lf 8781541988576371720240) (lf 864778000343957648)) (node (lf 117111747289221) (lf 1116987273641803820) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400242012121219110) (lf 8412724216084984234060) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359083) (lf 1103512763877933126) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1677860873) (lf 900814492534374444) (lf 882809985133166600) (lf 1677860873)) (node (lf 130303739125901) (lf 1008889887871205400) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214727) (lf 100064014319670) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 16845832200) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 119856096297018) (lf 8191102047635353419796) (lf 10134659219)) (node (lf 105015777091751) (lf 7822320292945868685340) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023623) (lf 1008918473160097850) (lf 2023623) (lf 2023623)) (node (lf 3227913) (lf 1130517865746268182) (lf 3227913) (lf 3227913))) (node (node (lf 711654513434574986) (lf 1035947767908483083) (lf 1044931881579446308) (lf 711654513434574986)) (node (lf 106115691389105) (lf 1026915279751823404) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926708908190) (lf 9150611986836148224064) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3350935) (lf 1103486374122078256) (lf 3350935) (lf 3350935))) (node (node (lf 12013838499) (lf 918817891967991832) (lf 127557308973136) (lf 12013838499)) (node (lf 15503843527) (lf 123151745237044) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266394310) (lf 981901274113589332) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408249) (lf 738667307118723080) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 702645113813434392) (lf 127553281097736) (lf 548899)) (node (lf 1026915284114751620) (lf 918817891968040984) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50032947060803) (lf 1117002666804314164) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630363545428901930) (lf 9150593986731289870426) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112710479126669) (lf 109960491499572) (lf 6051198665889813790732) (lf 112710479126669)) (node (lf 4228243495) (lf 774704906270769180) (lf 4228243495) (lf 4228243495)) (node (lf 5436448841) (lf 8265060179407863906358) (lf 5436448841) (lf 5436448841)) (node (lf 25233924214) (lf 1103473177566429196) (lf 25233924214) (lf 25233924214))) (node (node (lf 117108525703317) (lf 1035933474257109003) (lf 6051225692985136201750) (lf 117108525703317)) (node (lf 136352328261814) (lf 954848891365916700) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711852233) (lf 1117015860944044090) (lf 16711852233) (lf 16711852233)) (node (lf 3293463) (lf 1103478676735262756) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 123153758814219) (lf 891813892429758502) (lf 2080595991)) (node (lf 13356277955) (lf 8265060173910305767468) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 9150566955237920948296) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 134704134553680) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597603) (lf 83571944275992) (lf 882795691481792520) (lf 1597603)) (node (lf 3288637449) (lf 864774699795087384) (lf 3288637449) (lf 3288637449)) (node (lf 1679437) (lf 1008926169741606964) (lf 1679437) (lf 1679437)) (node (lf 1958118) (lf 9150621011627589025888) (lf 1958118) (lf 1958118))) (node (node (lf 1187979) (lf 100064886734902) (lf 828752500785184780) (lf 1187979)) (node (lf 105564995944592) (lf 7527091322972686172188) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728595) (lf 9150593966940080570422) (lf 1728595) (lf 1728595)) (node (lf 2105533) (lf 1130493676355878932) (lf 2105533) (lf 2105533))) (node (node (lf 12282175639) (lf 109960223506504) (lf 7674728322658879438870) (lf 12282175639)) (node (lf 1564735) (lf 9150620974244193681436) (lf 1564735) (lf 1564735)) (node (lf 12765570287405265141786) (lf 9150485886046581620800) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3457321) (lf 134702523793446) (lf 3457321) (lf 3457321))) (node (node (lf 12953313437) (lf 136348502573176) (lf 936849888971980842) (lf 12953313437)) (node (lf 97926681079912863791333380) (lf 9150566939844758159404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132933) (lf 8265096220299510841420) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342687) (lf 1130512371275055172) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074183301) (lf 954848892238331932) (lf 882802288551657480) (lf 11074183301)) (node (lf 26941055131685) (lf 954846691000483864) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 136347495776308) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056437) (lf 137998641561608) (lf 2056437) (lf 2056437))) (node (node (lf 5436219409) (lf 1116992772206690358) (lf 6125057704176870785044) (lf 5436219409)) (node (lf 1499191) (lf 1116978477548388380) (lf 1499191) (lf 1499191)) (node (lf 5704818709) (lf 1116998268757737530) (lf 5704818709) (lf 5704818709)) (node (lf 3252619) (lf 1103473178237517846) (lf 3252619) (lf 3252619))) (node (node (lf 1515673) (lf 1035944471588290644) (lf 7305658340891777351716) (lf 1515673)) (node (lf 105565935550622) (lf 7084369473998944649260) (lf 105565935550622) (lf 105565935550622)) (node (lf 1826911) (lf 954868682575216704) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 1130500274902138922) (lf 3359031) (lf 3359031))) (node (node (lf 1008911880251703440) (lf 774702702281457688) (lf 936853188446388286) (lf 1008911880251703440)) (node (lf 8412634141899923931268) (lf 900819985864507444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777095) (lf 1008918475173527628) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539307) (lf 138004280197194) (lf 3539307) (lf 3539307)))) (node (node (node (lf 79791760533807327459983364) (lf 954857688331354156) (lf 909834881834975240) (lf 79791760533807327459983364)) (node (lf 130304007577741) (lf 1035911485635477528) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 8043645207327418089526) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 134703462531080) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 126450682773515) (lf 7674638249566820237332) (lf 10403111059)) (node (lf 105015642841255) (lf 9150485866255372320796) (lf 105015642841255) (lf 105015642841255)) (node (lf 14161600663) (lf 112158642372666) (lf 14161600663) (lf 14161600663)) (node (lf 3195149) (lf 1130493676758532122) (lf 3195149) (lf 3195149))) (node (node (lf 981871590588432522) (lf 1117012563684425818) (lf 936849888569327652) (lf 981871590588432522)) (node (lf 141300197744817) (lf 7379562415175108132908) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321425) (lf 1116998268758081600) (lf 15101321425) (lf 15101321425)) (node (lf 3473729) (lf 1103490772168654896) (lf 3473729) (lf 3473729))) (node (node (lf 15235080355) (lf 1026904284635496472) (lf 7305793463174249873470) (lf 15235080355)) (node (lf 40136939708425) (lf 900825483422728244) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 8486511196778003169364) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506553) (lf 101164465094664) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 819738704125280280) (lf 792716001010696200) (lf 1204357)) (node (lf 1368103) (lf 1026904284635545624) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 1008918473160097844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 1026940570264436826) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835717) (lf 119856096297012) (lf 828743704692031500) (lf 112711552835717)) (node (lf 3288719405) (lf 900805692213329948) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 8043735279319965663286) (lf 5436416017) (lf 5436416017)) (node (lf 17249018103) (lf 1130500272888872972) (lf 17249018103) (lf 17249018103))) (node (node (lf 7822122132367603810436) (lf 918844284475113544) (lf 828753600967917590) (lf 7822122132367603810436)) (node (lf 136352328261784) (lf 981870487788011548) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101141145) (lf 125352782102586) (lf 15101141145) (lf 15101141145)) (node (lf 3162395) (lf 1130512369127571492) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 1117018061242564708) (lf 127555698212902) (lf 6375596055)) (node (lf 13624729795) (lf 918828890439909420) (lf 13624729795) (lf 13624729795)) (node (lf 1035953273856082082) (lf 9150593976835685220424) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342667) (lf 16846225592) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409359877) (lf 774704907143184412) (lf 855775192826560520) (lf 1409359877)) (node (lf 1400875) (lf 8412616101106624823320) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 119855223881780) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040902862) (lf 1117015861346893920) (lf 16040902862) (lf 16040902862))) (node (node (lf 1302667) (lf 900819990360948790) (lf 6272640659568023879692) (lf 1302667)) (node (lf 1466419) (lf 8412535038512355262492) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 9150620988537844842550) (lf 6107586579) (lf 6107586579)) (node (lf 1153058959936815292) (lf 1130500273425743892) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1253401) (lf 1008918473160097799) (lf 1044957169407737878) (lf 1253401)) (node (lf 69823350956087) (lf 819749693805723692) (lf 69823350956087) (lf 69823350956087)) (node (lf 1126021967331803290) (lf 8265060184905422045248) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3309867) (lf 1103489671985922086) (lf 3309867) (lf 3309867))) (node (node (lf 15101075615) (lf 702645108243398680) (lf 855785096081817648) (lf 15101075615)) (node (lf 125907840311491) (lf 1008900881645305900) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229124) (lf 9150539935839179931724) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375461) (lf 134705745264708) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1105927) (lf 85771235967004) (lf 104465953177608) (lf 1105927)) (node (lf 1351106279510458404) (lf 8412697165899917639704) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1062963875027697804) (lf 900819985864540214) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056439) (lf 137999715434504) (lf 2056439) (lf 2056439))) (node (node (lf 1450129) (lf 105557411708939) (lf 7674584206371291693076) (lf 1450129)) (node (lf 65425170161703) (lf 8043645193033766928412) (lf 65425170161703) (lf 65425170161703)) (node (lf 14295802005) (lf 1008916274136809530) (lf 14295802005) (lf 14295802005)) (node (lf 3326211) (lf 1130500273559961622) (lf 3326211) (lf 3326211))) (node (node (lf 50031738724379) (lf 1117009263874179083) (lf 7010528450110397169700) (lf 50031738724379)) (node (lf 12819284126) (lf 8264961094718503436332) (lf 12819284126) (lf 12819284126)) (node (lf 69825364451407) (lf 981890280339488832) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440955) (lf 1130512369530224682) (lf 3440955) (lf 3440955))) (node (node (lf 2885984291) (lf 8412490000317058220056) (lf 936856486981271620) (lf 2885984291)) (node (lf 56629748359235) (lf 1008906378532012084) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608413863) (lf 9150621000632472748108) (lf 128108608413863) (lf 128108608413863)) (node (lf 3441009) (lf 1103512764549021776) (lf 3441009) (lf 3441009)))) (node (node (node (lf 352267) (lf 1035922479140667403) (lf 1071964470836232200) (lf 352267)) (node (lf 8707709976289488486564) (lf 774704901304713244) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966989007) (lf 9150449851752004452406) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 134704133701640) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 136348502523962) (lf 936849887495585812) (lf 14161240211)) (node (lf 135802505322647) (lf 8265060165114212745244) (lf 135802505322647) (lf 135802505322647)) (node (lf 1745097) (lf 116555346772026) (lf 1745097) (lf 1745097)) (node (lf 3162383) (lf 138001058578458) (lf 3162383) (lf 3162383))) (node (node (lf 1946378253) (lf 1026943869403299936) (lf 7674737337554715590692) (lf 1946378253)) (node (lf 12953559217) (lf 8265006130714777223212) (lf 12953559217) (lf 12953559217)) (node (lf 17248821471) (lf 8265060189303468556360) (lf 17248821471) (lf 17248821471)) (node (lf 3195205) (lf 1103496269726875696) (lf 3195205) (lf 3195205))) (node (node (lf 1351717) (lf 83571339853848) (lf 8191246189211708604484) (lf 1351717)) (node (lf 1477224663142137864) (lf 1008911876090232884) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 136904835915977) (lf 1026937270387376212) (lf 136904835915977) (lf 136904835915977)) (node (lf 3416479) (lf 127552744161288) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 101165002031112) (lf 548869)) (node (lf 6778429477) (lf 8264961083723387158552) (lf 1071984267817238596) (lf 6778429477)) (node (lf 128107132035271) (lf 105561572507700) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425608) (lf 1035944470984310868) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1663115) (lf 100064886702132) (lf 999913472794427400) (lf 1663115)) (node (lf 3288719403) (lf 7822194192156302082076) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 8265042165009354391606) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 134706147213320) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801155093) (lf 954868679756480519) (lf 8191237155624174780436) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 918820094346887196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843353) (lf 1035947767908483130) (lf 1843353) (lf 1843353)) (node (lf 3326223) (lf 1130517866014703642) (lf 3326223) (lf 3326223))) (node (node (lf 12684861595) (lf 123154362876000) (lf 828759099599880230) (lf 12684861595)) (node (lf 9445602264933595545776) (lf 8265042159511796252716) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859683) (lf 8265096218100487585864) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 1103512762401538096) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335431) (lf 900803497418096664) (lf 127553415331848) (lf 1335431)) (node (lf 100066766635142) (lf 7379562404179991855128) (lf 100066766635142) (lf 100066766635142)) (node (lf 120410416439491) (lf 112158642372660) (lf 120410416439491) (lf 120410416439491)) (node (lf 8523735143) (lf 119855224012890) (lf 8523735143) (lf 8523735143))) (node (node (lf 7527046286980976582794) (lf 126453166161972) (lf 7674512144379207122956) (lf 7527046286980976582794)) (node (lf 401453) (lf 1026906483658752028) (lf 401453) (lf 401453)) (node (lf 114912724066449) (lf 8265123229802647207990) (lf 114912724066449) (lf 114912724066449)) (node (lf 9445854497302812360888) (lf 1130517865075179532) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237015) (lf 1008916276754251848) (lf 855785094336987158) (lf 1237015)) (node (lf 1414164371814629402) (lf 1008892085552283676) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6376087627) (lf 8456585274) (lf 6376087627) (lf 6376087627)) (node (lf 3326235) (lf 134705745002532) (lf 3326235) (lf 3326235))) (node (node (lf 1826975) (lf 1117019159478976523) (lf 1044943976341749798) (lf 1826975)) (node (lf 1613893) (lf 954857686116761644) (lf 1613893) (lf 1613893)) (node (lf 195719848296484) (lf 1035937872572366920) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391829) (lf 1130514569895690302) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 85771235573788) (lf 1071947978161569800) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 8265060162915189489688) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323595) (lf 123153758814260) (lf 130306155323595) (lf 130306155323595)) (node (lf 24696717360) (lf 1117018060370149476) (lf 24696717360) (lf 24696717360))) (node (node (lf 927828394321723526) (lf 1008906381418037302) (lf 1044928581433901068) (lf 927828394321723526)) (node (lf 12282388643) (lf 900805692213379100) (lf 12282388643) (lf 12282388643)) (node (lf 1794259) (lf 900825483422728250) (lf 1794259) (lf 1794259)) (node (lf 17249018081) (lf 1130514567077117972) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715094462613) (lf 1035940071326973963) (lf 828755800259641370) (lf 101715094462613)) (node (lf 69823216672815) (lf 954857684640104492) (lf 69823216672815) (lf 69823216672815)) (node (lf 745501) (lf 918839885556187200) (lf 745501) (lf 745501)) (node (lf 3522861) (lf 1103496269055787046) (lf 3522861) (lf 3522861))) (node (node (lf 15100780689) (lf 7822122132363240767512) (lf 7674728336952530599984) (lf 15100780689)) (node (lf 117111478853765) (lf 1026915281496997932) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 981896876067078220) (lf 1892455) (lf 1892455)) (node (lf 3359079) (lf 1130517868967493702) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1237127) (lf 85771236130844) (lf 122058139484168) (lf 1237127)) (node (lf 97318390292621) (lf 8486511163792654336024) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 1026920777309962294) (lf 5436465223) (lf 5436465223)) (node (lf 2056403) (lf 134701985955848) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 116557292929082) (lf 7010510426915794632724) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 9150449837458353291292) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827015) (lf 109959619084346) (lf 1827015) (lf 1827015)) (node (lf 3383707) (lf 1130512368188047382) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897410068490) (lf 1008926172627337306) (lf 7010555471708161441828) (lf 85232590957989897410068490)) (node (lf 106115691421881) (lf 954857684640153644) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101321435) (lf 1008911878103760960) (lf 15101321435) (lf 15101321435)) (node (lf 3244351) (lf 1130534359763107882) (lf 3244351) (lf 3244351))) (node (node (lf 3422904355) (lf 83566776451096) (lf 936859785516154954) (lf 3422904355)) (node (lf 15503794375) (lf 109955995090996) (lf 15503794375) (lf 15503794375)) (node (lf 135805726941351) (lf 8265123246295321624660) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391859) (lf 138004683096174) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548875) (lf 109960223064075) (lf 909808493555515400) (lf 548875)) (node (lf 125905692565637) (lf 819738703521300504) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638077641) (lf 1008916274136809524) (lf 15638077641) (lf 15638077641)) (node (lf 61030076604459) (lf 8412724223781565628506) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 105557411659787) (lf 130857453862920) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 8486276978811053899804) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 900819989488533558) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 1130485979237498892) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321931657363) (lf 1008911878707740736) (lf 1044943975133790228) (lf 86321931657363)) (node (lf 136901614297241) (lf 8486457122796149047324) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101239497) (lf 1026943867054456890) (lf 15101239497) (lf 15101239497)) (node (lf 3211543) (lf 1103473179177041956) (lf 3211543) (lf 3211543))) (node (node (lf 12684861581) (lf 1117015860944044043) (lf 8781442903887011250214) (lf 12684861581)) (node (lf 5033746499) (lf 900814491930394668) (lf 5033746499) (lf 5033746499)) (node (lf 6778806307) (lf 954873080621727816) (lf 6778806307) (lf 6778806307)) (node (lf 3457353) (lf 134703463465030) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597579) (lf 1008889888475185176) (lf 792723697592205320) (lf 1597579)) (node (lf 3288653861) (lf 8412580072309605793816) (lf 3288653861) (lf 3288653861)) (node (lf 981897982156300426) (lf 116555346772020) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324303) (lf 9150612004428334268512) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 385035) (lf 136347495333899) (lf 6272568601973985820684) (lf 385035)) (node (lf 401425) (lf 819740897981153308) (lf 401425) (lf 401425)) (node (lf 1008921229322190992) (lf 981884782781349942) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056381) (lf 1130485979774369812) (lf 2056381) (lf 2056381))) (node (node (lf 10256632912558071889926) (lf 109960223342664) (lf 7305766419586253045782) (lf 10256632912558071889926)) (node (lf 12953559197) (lf 9150611967044938924060) (lf 12953559197) (lf 12953559197)) (node (lf 52232909905995) (lf 8412616123096857378880) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260711) (lf 1130496976098770982) (lf 3260711) (lf 3260711))) (node (node (lf 12819095703) (lf 136348770959466) (lf 7674638261661448142890) (lf 12819095703)) (node (lf 55531042086981) (lf 8412697176895033917484) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497681093) (lf 109959619362888) (lf 130307497681093) (lf 130307497681093)) (node (lf 3244383) (lf 138004280098878) (lf 3244383) (lf 3244383)))) (node (node (node (lf 10000375941) (lf 900805696441352220) (lf 891806189405683720) (lf 10000375941)) (node (lf 94569476931722) (lf 918817895323631640) (lf 94569476931722) (lf 94569476931722)) (node (lf 130305886871693) (lf 126450951569460) (lf 130305886871693) (lf 130305886871693)) (node (lf 679987) (lf 134699569741832) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 100064618692662) (lf 909828289194442764) (lf 5435957261)) (node (lf 169328347856916) (lf 1008892084880883740) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698569875) (lf 1008911876090232890) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 1130534358286712852) (lf 3195139) (lf 3195139))) (node (node (lf 12416393365) (lf 1008922873824018516) (lf 6494001601647080685604) (lf 12416393365)) (node (lf 96114251527134608588390430) (lf 94565113954348) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 696397) (lf 8486457142587358347328) (lf 696397) (lf 696397)) (node (lf 3473717) (lf 134705745018918) (lf 3473717) (lf 3473717))) (node (node (lf 1008893188419813520) (lf 702645111867277336) (lf 1071984266475061296) (lf 1008893188419813520)) (node (lf 125907840311429) (lf 94566456573996) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777123) (lf 8486511192379956658252) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391851) (lf 1130534361642156102) (lf 3391851) (lf 3391851)))) (node (node (node (lf 40133852274697) (lf 900814492802809900) (lf 891817184522125320) (lf 40133852274697)) (node (lf 97318390243469) (lf 9150611964845915668504) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 7379562420672666271798) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 138001460477960) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 123154631229498) (lf 1044926382947483668) (lf 10403094675)) (node (lf 105015777091735) (lf 8265042150715703230492) (lf 105015777091735) (lf 105015777091735)) (node (lf 1630359) (lf 1035940071326974010) (lf 1630359) (lf 1630359)) (node (lf 3260681) (lf 1130525562327777302) (lf 3260681) (lf 3260681))) (node (node (lf 8043492070650799079562) (lf 1035947770391609434) (lf 855785095276511268) (lf 8043492070650799079562)) (node (lf 12953575609) (lf 94565114003500) (lf 12953575609) (lf 12953575609)) (node (lf 1843297) (lf 1026926276613275712) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 1130507971886301232) (lf 3375425) (lf 3375425))) (node (node (lf 15235063971) (lf 954846689523826712) (lf 1071971072872398928) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 7114014772) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394278) (lf 9150566961834990714964) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424633) (lf 747674506507681800) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 702645114081869848) (lf 1071938082556772360) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 954846689523875864) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979623499) (lf 109959619084340) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630361895557480490) (lf 1008926171754922074) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112711552868493) (lf 112159514787892) (lf 6124985642184786214924) (lf 112711552868493)) (node (lf 7449468967) (lf 819740897712701468) (lf 7449468967) (lf 7449468967)) (node (lf 6510223437) (lf 8412634131997808754742) (lf 6510223437) (lf 6510223437)) (node (lf 25233924214) (lf 1130494775330652172) (lf 25233924214) (lf 25233924214))) (node (node (lf 117108257235077) (lf 1116998269764829248) (lf 6272631657866327261206) (lf 117108257235077)) (node (lf 1116998273120780440) (lf 8265123215508996046876) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14295834777) (lf 123153758814266) (lf 14295834777) (lf 14295834777)) (node (lf 3326231) (lf 1130500274499485732) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 1035953267681312868) (lf 909828290939273254) (lf 4228112411)) (node (lf 13624713411) (lf 8486421102795223040044) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 981894678385999944) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 138002669437008) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7158066364012550996100) (lf 83569997447179) (lf 936838887815544840) (lf 7158066364012550996100)) (node (lf 162730942447652) (lf 7527172385566955733016) (lf 162730942447652) (lf 162730942447652)) (node (lf 44535388921925) (lf 1026940568519524404) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040902862) (lf 1035951068054077536) (lf 16040902862) (lf 16040902862))) (node (node (lf 1187975) (lf 864791188308672519) (lf 7010501415318493364236) (lf 1187975)) (node (lf 12886352044) (lf 7822239228152575868956) (lf 12886352044) (lf 12886352044)) (node (lf 6107603027) (lf 1008906380545622070) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 1103473178103300116) (lf 2007277) (lf 2007277))) (node (node (lf 12282159251) (lf 954875280248963148) (lf 1044942875756363798) (lf 12282159251)) (node (lf 35738356244535) (lf 1116978477548781596) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245001371) (lf 900825487046672448) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195179) (lf 138001058676774) (lf 3195179) (lf 3195179))) (node (node (lf 15100797085) (lf 136347898544139) (lf 127555698245674) (lf 15100797085)) (node (lf 117111478853827) (lf 981879285223211052) (lf 117111478853827) (lf 117111478853827)) (node (lf 130307766132901) (lf 8412670172889455689804) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440993) (lf 1103496271069052996) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221666949) (lf 981870490002604060) (lf 891809487940616200) (lf 13221666949)) (node (lf 26941055131661) (lf 9150539907251877609496) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 8456585268) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007267) (lf 137998775795720) (lf 2007267) (lf 2007267))) (node (node (lf 1187981) (lf 1116992772475125814) (lf 6493992585651732906004) (lf 1187981)) (node (lf 34638307680295) (lf 85770363158556) (lf 34638307680295) (lf 34638307680295)) (node (lf 1531270608053633044) (lf 918844280247222330) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260675) (lf 1130494776001740822) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 1035944469373550603) (lf 7674593222366639472676) (lf 1269787)) (node (lf 12886466742) (lf 7379517379178834346028) (lf 12886466742) (lf 12886466742)) (node (lf 53332690034767) (lf 8265123235300205346880) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424567) (lf 138001058709546) (lf 3424567) (lf 3424567))) (node (node (lf 1008911880117485712) (lf 7379472332187444281368) (lf 127556101013566) (lf 1008911880117485712)) (node (lf 8412670170696942895236) (lf 918834384642424884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407277777063) (lf 1026932872340865100) (lf 131407277777063) (lf 131407277777063)) (node (lf 3285391) (lf 1130534361910591562) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 981879286095626284) (lf 936856480001851400) (lf 1138699)) (node (lf 103915460010125) (lf 1116976278525526040) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 8265006136212335362102) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 138001997414408) (lf 2007253) (lf 2007253))) (node (node (lf 12013723795) (lf 9060565050) (lf 1044931880505704468) (lf 12013723795)) (node (lf 105015642841239) (lf 900805695837372444) (lf 105015642841239) (lf 105015642841239)) (node (lf 14966907031) (lf 981901273039798330) (lf 14966907031) (lf 14966907031)) (node (lf 3244301) (lf 1130494776270176282) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 119855828156506) (lf 127555698196516) (lf 1286173)) (node (lf 17248559295) (lf 7527136367765052981292) (lf 17248559295) (lf 17248559295)) (node (lf 17248821471) (lf 105561572851776) (lf 17248821471) (lf 17248821471)) (node (lf 3522881) (lf 1130512369932877872) (lf 3522881) (lf 3522881))) (node (node (lf 12013887651) (lf 1035911484024455192) (lf 7674728344649111994430) (lf 12013887651)) (node (lf 44535120453641) (lf 918839882200645684) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870067985174806694) (lf 1008922871877861460) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539321) (lf 882782497342062600) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 83566776221703) (lf 101165136265224) (lf 1335429)) (node (lf 3691307043) (lf 1035911484024504344) (lf 3691307043) (lf 3691307043)) (node (lf 99740291233317385855918090) (lf 1026932871938015284) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 1035947768177016922) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 123154362794036) (lf 7010429357724455305228) (lf 112711552966797)) (node (lf 401455) (lf 918820090991247388) (lf 401455) (lf 401455)) (node (lf 101553310987325458780586000) (lf 8265096208204882935862) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130745) (lf 138001058463756) (lf 16712130745) (lf 16712130745))) (node (node (lf 954848893111279762) (lf 954873077803057159) (lf 7010510428015306260502) (lf 954848893111279762)) (node (lf 34638576115755) (lf 9150566931048665137180) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711950489) (lf 126450951569466) (lf 16711950489) (lf 16711950489)) (node (lf 3195163) (lf 1130514568150859812) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 125353654730852) (lf 1071957877524906022) (lf 6375858207)) (node (lf 14161600707) (lf 8043735273822407524396) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 1008916276150272072) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 134706147819630) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483101701) (lf 85770967089180) (lf 882796790993436680) (lf 2483101701)) (node (lf 58827026571307) (lf 8486403077401597247512) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436448837) (lf 1026943867054456884) (lf 5436448837) (lf 5436448837)) (node (lf 7449747505) (lf 9150621013826612281444) (lf 7449747505) (lf 7449747505))) (node (node (lf 1695883) (lf 954863185621057590) (lf 828753600296828940) (lf 1695883)) (node (lf 3691421747) (lf 819740901202378780) (lf 3691421747) (lf 3691421747)) (node (lf 1745107) (lf 1035927978309894198) (lf 1745107) (lf 1745107)) (node (lf 69826438225983) (lf 138001058529300) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 13745439023113) (lf 1008918475777507404) (lf 6125057707475405668378) (lf 13745439023113)) (node (lf 69823350956063) (lf 94561892728876) (lf 69823350956063) (lf 69823350956063)) (node (lf 1126020317460381850) (lf 8412634137495366893632) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3375405) (lf 1103490771497566246) (lf 3375405) (lf 3375405))) (node (node (lf 10537345169) (lf 6715317487938654404632) (lf 891813893100847152) (lf 10537345169)) (node (lf 125908377182403) (lf 9150593961442522431532) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074085041039229092) (lf 954875279644983372) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391845) (lf 1103512763743715396) (lf 3391845) (lf 3391845)))) (node (node (node (lf 73735) (lf 1116978478555529244) (lf 107764488110088) (lf 73735)) (node (lf 1351106279510458380) (lf 981868288764755992) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1062962225558880396) (lf 918834384642457654) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023651) (lf 134701314785288) (lf 2023651) (lf 2023651))) (node (node (lf 1712273) (lf 109960223064122) (lf 8191093040436098662420) (lf 1712273)) (node (lf 65425170161687) (lf 8265006121918684200988) (lf 65425170161687) (lf 65425170161687)) (node (lf 1098995421161226388) (lf 1026930672914726970) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3350935) (lf 138001058545686) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 1117009265149542484) (lf 7453250307880231714852) (lf 50031738740763)) (node (lf 1581121) (lf 8412535047308448284716) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756454942) (lf 8412724209487914467392) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473723) (lf 1130514568553513002) (lf 3473723) (lf 3473723))) (node (node (lf 3422855203) (lf 8486276976612030644248) (lf 127556503666756) (lf 3422855203)) (node (lf 12027628456416746422278) (lf 100062672109620) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143526599) (lf 1035940072937799756) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457393) (lf 1130534362313244752) (lf 3457393) (lf 3457393)))) (node (node (node (lf 614411) (lf 94565113888779) (lf 936857579513495560) (lf 614411)) (node (lf 8707655931444491223180) (lf 6715389547731715719196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730831) (lf 864791192469504054) (lf 16040730831) (lf 16040730831)) (node (lf 8121147447) (lf 138002668584968) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 136347495383051) (lf 127555698065428) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 8412634117704157593628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040021) (lf 1117009263874179130) (lf 2040021) (lf 2040021)) (node (lf 3211535) (lf 1130507970409906202) (lf 3211535) (lf 3211535))) (node (node (lf 1946329101) (lf 1026943869671735392) (lf 1044943976207532068) (lf 1946329101)) (node (lf 12953526449) (lf 8412580083304722071596) (lf 12953526449) (lf 12953526449)) (node (lf 17248821457) (lf 8412634141893413404744) (lf 17248821457) (lf 17248821457)) (node (lf 3227973) (lf 1130517867491098672) (lf 3227973) (lf 3227973))) (node (node (lf 3557072931) (lf 819738698957897752) (lf 1044943978355015748) (lf 3557072931)) (node (lf 114912455614661) (lf 1026926274868150324) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899593) (lf 9150611997831264501844) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359103) (lf 675621309442588680) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 548871) (lf 3539327) (lf 855765297221763080) (lf 548871)) (node (lf 29140078338053) (lf 8412535036313332006936) (lf 1044949476047454278) (lf 29140078338053)) (node (lf 15638012103) (lf 918844280247222324) (lf 15638012103) (lf 15638012103)) (node (lf 136355080093896) (lf 1117009263874359380) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1155085) (lf 3892740107) (lf 127557308121096) (lf 1155085)) (node (lf 3288719399) (lf 8043555121041219354652) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 8412616117599299239990) (lf 16040714439) (lf 16040714439)) (node (lf 2040055) (lf 138004682096648) (lf 2040055) (lf 2040055))) (node (node (lf 46732801187861) (lf 954868679756480523) (lf 1044942875622146068) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 8043735265026314502172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2040009) (lf 119853881704506) (lf 2040009) (lf 2040009)) (node (lf 3178773) (lf 1130525562596212762) (lf 3178773) (lf 3178773))) (node (node (lf 86322065875085) (lf 123152416636939) (lf 7305703377987562766374) (lf 86322065875085)) (node (lf 1597507) (lf 8412616112101741101100) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 8412670170690432434248) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 1130534360165761072) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597575) (lf 900803493189845003) (lf 891797393312530440) (lf 1597575)) (node (lf 126455045701766) (lf 7527136356769936703512) (lf 126455045701766) (lf 126455045701766)) (node (lf 981897982156300482) (lf 981901273039798324) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8523735087) (lf 1117012562812010586) (lf 8523735087) (lf 8523735087))) (node (node (lf 7527046286980775231620) (lf 9060565044) (lf 8191020978444014092300) (lf 7527046286980775231620)) (node (lf 4362477613) (lf 85769020932124) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322191048) (lf 8412697182392592056374) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056411) (lf 1130525561656688652) (lf 2056411) (lf 2056411))) (node (node (lf 30238247673875) (lf 1026930675263766600) (lf 882806692101259286) (lf 30238247673875)) (node (lf 1414164371814563866) (lf 9150593952646429409308) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6376087579) (lf 136347898544186) (lf 6376087579) (lf 6376087579)) (node (lf 3522845) (lf 1103512761596231716) (lf 3522845) (lf 3522845))) (node (node (lf 10671579287) (lf 1117019160754192486) (lf 1044949473899970598) (lf 10671579287)) (node (lf 46734412161093) (lf 9150539918246993887276) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132963) (lf 9150620998433449492552) (lf 130307766132963) (lf 130307766132963)) (node (lf 3490133) (lf 1103496270666399806) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483200005) (lf 864776894657298443) (lf 792726996127137800) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 8486421091800106762264) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082829) (lf 125351439925300) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 1117019159479009382) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 1026920779659116598) (lf 828759097855049740) (lf 1187857)) (node (lf 12282388627) (lf 918820090991296540) (lf 12282388627) (lf 12282388627)) (node (lf 1728707) (lf 918839882200645690) (lf 1728707) (lf 1728707)) (node (lf 17249018049) (lf 1130517865612050452) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416393367) (lf 1117004865827602443) (lf 127555698114586) (lf 12416393367)) (node (lf 69823216672799) (lf 981879282806980652) (lf 69823216672799) (lf 69823216672799)) (node (lf 794709) (lf 8043735284817523802176) (lf 794709) (lf 794709)) (node (lf 3375413) (lf 1130517866820010022) (lf 3375413) (lf 3375413))) (node (node (lf 15101075613) (lf 8043483061248158040088) (lf 7674737344151785357360) (lf 15101075613)) (node (lf 125907571875973) (lf 9150620983040286703660) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 9150566957436944203852) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424615) (lf 1130525565549002822) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1368199) (lf 94567328546860) (lf 15570763784) (lf 1368199)) (node (lf 130304007577771) (lf 1008889886529028120) (lf 130304007577771) (lf 130304007577771)) (node (lf 6376005711) (lf 100062672142390) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 138000520839176) (lf 2056371) (lf 2056371))) (node (node (lf 3422724115) (lf 116557561364538) (lf 7305658332095684329492) (lf 3422724115)) (node (lf 101717107957927) (lf 864776898818342940) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023647) (lf 954875276826345530) (lf 2023647) (lf 2023647)) (node (lf 3178761) (lf 1130514567211335702) (lf 3178761) (lf 3178761))) (node (node (lf 120407194837147) (lf 1026940571136852058) (lf 7305703376888051138596) (lf 120407194837147)) (node (lf 106115691421873) (lf 981879282807029804) (lf 106115691421873) (lf 106115691421873)) (node (lf 14967070927) (lf 8486529200181396406336) (lf 14967070927) (lf 14967070927)) (node (lf 3277119) (lf 134702523875376) (lf 3277119) (lf 3277119))) (node (node (lf 11208532131) (lf 864774695634239512) (lf 127556906319946) (lf 11208532131)) (node (lf 13893165251) (lf 116553870164020) (lf 13893165251) (lf 13893165251)) (node (lf 131407143297191) (lf 8412697198885266473044) (lf 131407143297191) (lf 131407143297191)) (node (lf 3252619) (lf 666609712007053320) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 112159246352395) (lf 936830091722391560) (lf 286739)) (node (lf 94569074278532) (lf 864774695634288664) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249747652) (lf 1026930672914726964) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1630363545429098570) (lf 8486511200076538052698) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000834017446539126980612) (lf 109955995041799) (lf 5534689831825006821388) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 774704904928591900) (lf 4228243499) (lf 4228243499)) (node (lf 5436465225) (lf 7822338321638029361206) (lf 5436465225) (lf 5436465225)) (node (lf 2023607) (lf 1130488178260787212) (lf 2023607) (lf 2023607))) (node (node (lf 117108257235091) (lf 1026926274868150279) (lf 1044949472692011028) (lf 117108257235091)) (node (lf 136902151184537) (lf 954848890023739420) (lf 136902151184537) (lf 136902151184537)) (node (lf 16711950549) (lf 1035951066443415610) (lf 16711950549) (lf 16711950549)) (node (lf 3227927) (lf 1130494776941264932) (lf 3227927) (lf 3227927))) (node (node (lf 846763051944411276) (lf 1117015862219309152) (lf 855785095410728998) (lf 846763051944411276)) (node (lf 5570617411) (lf 7822338316140471222316) (lf 5570617411) (lf 5570617411)) (node (lf 7181492323) (lf 8412697192288196706376) (lf 7181492323) (lf 7181492323)) (node (lf 3490121) (lf 138001998348358) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1335443) (lf 1026904286984699928) (lf 101166075904008) (lf 1335443)) (node (lf 2617548809) (lf 864774698452910104) (lf 2617548809) (lf 2617548809)) (node (lf 981896882577490058) (lf 1117009263874179124) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826438291535) (lf 1026943868799320160) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647199) (lf 136348770959412) (lf 6051225687487578062860) (lf 647199)) (node (lf 4362477585) (lf 7084369465202851627036) (lf 4362477585) (lf 4362477585)) (node (lf 1008921229322158224) (lf 8412724203990356328502) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105589) (lf 1130488178797658132) (lf 2105589) (lf 2105589))) (node (node (lf 10256632915856606773254) (lf 109960491778120) (lf 8781505945485701529622) (lf 10256632915856606773254)) (node (lf 12684992669) (lf 1026906485403975708) (lf 12684992669) (lf 12684992669)) (node (lf 52232909905947) (lf 8486403099391829803072) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309863) (lf 1103478676869480486) (lf 3309863) (lf 3309863))) (node (node (lf 14966841503) (lf 9060728938) (lf 1044931881982099498) (lf 14966841503)) (node (lf 55531042021381) (lf 8486484153190006341676) (lf 55531042021381) (lf 55531042021381)) (node (lf 130307497681061) (lf 1117002667207360584) (lf 130307497681061) (lf 130307497681061)) (node (lf 3277151) (lf 1130534361105285182) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074117765) (lf 900805696709787676) (lf 127554757672968) (lf 11074117765)) (node (lf 11476942986) (lf 8043735262827291246616) (lf 11476942986) (lf 11476942986)) (node (lf 130306155323589) (lf 1117019159478976564) (lf 130306155323589) (lf 130306155323589)) (node (lf 1666396739890462770) (lf 137998104625160) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473609) (lf 100062672109579) (lf 936849886958714892) (lf 3288473609)) (node (lf 1387137825643986964) (lf 1026906483658801180) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1744981) (lf 1026926274868150330) (lf 1744981) (lf 1744981)) (node (lf 3219847) (lf 1130488178931875862) (lf 3219847) (lf 3219847))) (node (node (lf 1253525) (lf 1008922874092453972) (lf 828753601907441700) (lf 1253525)) (node (lf 96114251522628260181950494) (lf 1116987273641361452) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 696349) (lf 954868681233039424) (lf 696349) (lf 696349)) (node (lf 3506485) (lf 1130534359494672422) (lf 3506485) (lf 3506485))) (node (node (lf 1008911880251736216) (lf 9150287705672744402968) (lf 882809992917844030) (lf 1008911880251736216)) (node (lf 125908377182341) (lf 1116987274044571692) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608643271) (lf 1008918473831350348) (lf 128108608643271) (lf 128108608643271)) (node (lf 3441003) (lf 1130517869235929162) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4899086345) (lf 954857684640038919) (lf 936853181466918920) (lf 4899086345)) (node (lf 130304007577765) (lf 1026904286380720152) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731147) (lf 7527136373262611120182) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056518695862450) (lf 134703328296968) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 125351036928007) (lf 828759098391920660) (lf 12013707411)) (node (lf 101717107859607) (lf 8412616103305648078876) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023575) (lf 112157300195386) (lf 2023575) (lf 2023575)) (node (lf 3326217) (lf 134705744887830) (lf 3326217) (lf 3326217))) (node (node (lf 981871590655615114) (lf 119856096428122) (lf 882806693040783396) (lf 981871590655615114)) (node (lf 141300197744825) (lf 1116987273641410604) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510338129) (lf 9150620994035402981440) (lf 6510338129) (lf 6510338129)) (node (lf 3408193) (lf 1103489672657010736) (lf 3408193) (lf 3408193))) (node (node (lf 11476983971) (lf 981868287690702872) (lf 127558248497246) (lf 11476983971)) (node (lf 1646665) (lf 136347495383092) (lf 1646665) (lf 1646665)) (node (lf 8781695141208057757862) (lf 981901275455766612) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3449251) (lf 765688905285599240) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 83571943833624) (lf 738672804676943880) (lf 1106053)) (node (lf 1026915284114751620) (lf 981868287690752024) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 954875276826345524) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676941) (lf 1026940568922259546) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293049477) (lf 116557292929076) (lf 6272559594774731063308) (lf 95118293049477)) (node (lf 7449600047) (lf 85765799706652) (lf 7449600047) (lf 7449600047)) (node (lf 6510223433) (lf 918834386655871030) (lf 6510223433) (lf 6510223433)) (node (lf 25233924214) (lf 1130496974353940492) (lf 25233924214) (lf 25233924214))) (node (node (lf 117108525670533) (lf 1116998268757737483) (lf 828752501456273430) (lf 117108525670533)) (node (lf 136351858475160) (lf 8412697168098940895260) (lf 136351858475160) (lf 136351858475160)) (node (lf 16711852185) (lf 125351439925306) (lf 16711852185) (lf 16711852185)) (node (lf 3424537) (lf 138001058660388) (lf 3424537) (lf 3424537))) (node (node (lf 6375596059) (lf 1035953265466703883) (lf 936849888703545382) (lf 6375596059)) (node (lf 14161584323) (lf 918828889097732140) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 8412724213885960978504) (lf 15504007363) (lf 15504007363)) (node (lf 3260747) (lf 138003608961118) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1089541) (lf 1116976279532273688) (lf 127554354970632) (lf 1089541)) (node (lf 162730942447624) (lf 7822320290746845429784) (lf 162730942447624) (lf 162730942447624)) (node (lf 5436448843) (lf 119853881704500) (lf 5436448843) (lf 5436448843)) (node (lf 1958094) (lf 1117015860944126048) (lf 1958094) (lf 1958094))) (node (node (lf 1302673) (lf 864791188308672523) (lf 7674584201973245181964) (lf 1302673)) (node (lf 11879678096) (lf 8043600157037493141532) (lf 11879678096) (lf 11879678096)) (node (lf 5704933395) (lf 1026920777712959542) (lf 5704933395) (lf 5704933395)) (node (lf 2007229) (lf 1130494775867523092) (lf 2007229) (lf 2007229))) (node (node (lf 12282224791) (lf 954875280517398604) (lf 7674737329858134196246) (lf 12282224791)) (node (lf 35738356244511) (lf 85770363551772) (lf 35738356244511) (lf 35738356244511)) (node (lf 1126021967331868874) (lf 7822338327135587500096) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244331) (lf 1103486373450989606) (lf 3244331) (lf 3244331))) (node (node (lf 12953313433) (lf 136348771008632) (lf 8781505956480817807402) (lf 12953313433)) (node (lf 125907571876035) (lf 8412724198492798189612) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108474179749) (lf 8486457149184428113996) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490145) (lf 1130517868833275972) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221798021) (lf 1035913683047514123) (lf 936845484885409800) (lf 13221798021)) (node (lf 24741897609229) (lf 954846692342661144) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027697860) (lf 136347898544180) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007251) (lf 137999044263944) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 100064014286859) (lf 828752501322055700) (lf 11879456909)) (node (lf 30239992635415) (lf 7527136358968959959068) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916741) (lf 954873077803057210) (lf 14295916741) (lf 14295916741)) (node (lf 3285391) (lf 1130496975025029142) (lf 3285391) (lf 3285391))) (node (node (lf 32437673631771) (lf 116557561544788) (lf 1044926384021225508) (lf 32437673631771)) (node (lf 12886466718) (lf 7527091331768779194412) (lf 12886466718) (lf 12886466718)) (node (lf 69825498701915) (lf 8412697187890150195264) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359035) (lf 1130507971483648042) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 7822194189957278826520) (lf 891820490707484740) (lf 1335331)) (node (lf 8412670172895966150788) (lf 954863182198259764) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805324288199) (lf 9150611993433217990732) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375473) (lf 1130525566220091472) (lf 3375473) (lf 3375473)))) (node (node (node (lf 106507) (lf 1008900883591462956) (lf 999906875724562440) (lf 106507)) (node (lf 130303739076749) (lf 83571340296216) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 8412580088802280210486) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 134703730999304) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 7114014731) (lf 855785094202769428) (lf 14161207443)) (node (lf 100617327796375) (lf 7822338307344378200092) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568218308758) (lf 1008922871206674490) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3260685) (lf 1130496975293464602) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 119856096591962) (lf 7305793448880598712356) (lf 15944730714125)) (node (lf 106115557171377) (lf 7822284272944942678060) (lf 106115557171377) (lf 106115557171377)) (node (lf 1843423) (lf 1116998269160849472) (lf 1843423) (lf 1843423)) (node (lf 3547567) (lf 1103492971191943216) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 83569997676568) (lf 7674737351848366751806) (lf 15235113123)) (node (lf 44535120437257) (lf 954868679756480564) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835916005) (lf 9150593983432754987092) (lf 136904835916005) (lf 136904835916005)) (node (lf 3187075) (lf 891789696731021320) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 83571943882776) (lf 882787994900283400) (lf 1597573)) (node (lf 6912663591) (lf 83569997725720) (lf 6912663591) (lf 6912663591)) (node (lf 99740291233317385788735498) (lf 1035940071326974004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960551) (lf 9150621008329054142554) (lf 7449960551) (lf 7449960551))) (node (node (lf 6346382602072256233604) (lf 123154631229492) (lf 7231790286609372577804) (lf 6346382602072256233604)) (node (lf 4362477615) (lf 954848888547082268) (lf 4362477615) (lf 4362477615)) (node (lf 114912858317001) (lf 8412670160794827784246) (lf 114912858317001) (lf 114912858317001)) (node (lf 17249018089) (lf 1130507969470382092) (lf 17249018089) (lf 17249018089))) (node (node (lf 954846693886673028) (lf 954873081225707592) (lf 7674593214670058078230) (lf 954846693886673028)) (node (lf 34638576050203) (lf 981870489130188828) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711753881) (lf 1117019159478976570) (lf 16711753881) (lf 16711753881)) (node (lf 3244315) (lf 1103496268921569316) (lf 3244315) (lf 3244315))) (node (node (lf 1302683) (lf 126450951569419) (lf 7305793449980110340134) (lf 1302683)) (node (lf 15235342531) (lf 8265096202707324796972) (lf 15235342531) (lf 15235342531)) (node (lf 195719848542276) (lf 1026930673317609544) (lf 195719848542276) (lf 195719848542276)) (node (lf 3211601) (lf 138004682702958) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630585349) (lf 85771235524636) (lf 891803990382395400) (lf 4630585349)) (node (lf 58827831877675) (lf 900803495471939608) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 1035951066443415604) (lf 44535388872717) (lf 44535388872717)) (node (lf 24696963152) (lf 1035953267077333092) (lf 24696963152) (lf 24696963152))) (node (node (lf 1302663) (lf 954863185889493046) (lf 828755799320117260) (lf 1302663)) (node (lf 3959857203) (lf 9150404801462079504412) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 1116992771199942710) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640414) (lf 1130507970007253012) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1261021641035644936) (lf 1008918473160097803) (lf 6272631660065350516762) (lf 1261021641035644936)) (node (lf 69823216705591) (lf 864785690750517292) (lf 69823216705591) (lf 69823216705591)) (node (lf 794715) (lf 8486421113790339317824) (lf 794715) (lf 794715)) (node (lf 3391789) (lf 1130512369261789222) (lf 3391789) (lf 3391789))) (node (node (lf 12953297049) (lf 702645108646051864) (lf 127555698294832) (lf 12953297049)) (node (lf 117111747322053) (lf 1008900882987483180) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003056068993060733092) (lf 8265123241897275113548) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424613) (lf 1130534361507938372) (lf 3424613) (lf 3424613)))) (node (node (node (lf 188423) (lf 1116978477548142603) (lf 108863999754248) (lf 188423)) (node (lf 1351104630041640972) (lf 9150566928849641881624) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1062963875027648652) (lf 954863182198292534) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023635) (lf 137999849668616) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 109960491499578) (lf 1044925283435839508) (lf 14027202705)) (node (lf 65424633159703) (lf 8412580074508629049372) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827027) (lf 1035937872303685690) (lf 1827027) (lf 1827027)) (node (lf 3449251) (lf 1130507970141470742) (lf 3449251) (lf 3449251))) (node (node (lf 85231410240267290920763402) (lf 116557293273172) (lf 7674611236765148987428) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 819749697295401004) (lf 175926223028272) (lf 175926223028272)) (node (lf 105785658228184424664121374) (lf 8486511185782886891584) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522875) (lf 1130517867088445482) (lf 3522875) (lf 3522875))) (node (node (lf 2886000675) (lf 774702705905336344) (lf 936857586492899398) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 1116992771199516724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 1117004865827848268) (lf 131407143526567) (lf 131407143526567)) (node (lf 3482023) (lf 134705745477726) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155211) (lf 94567328989228) (lf 999907975236206600) (lf 1155211)) (node (lf 8707709976289488486540) (lf 774704901707366428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198023) (lf 7527172402059630149686) (lf 13893198023) (lf 13893198023)) (node (lf 8523800679) (lf 138003608223752) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 136348770959418) (lf 7305766418486741418004) (lf 1220629)) (node (lf 9076653869361651925158) (lf 8486421093999130017820) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1745049) (lf 116556688949306) (lf 1745049) (lf 1745049)) (node (lf 3244303) (lf 1130511268944838682) (lf 3244303) (lf 3244303))) (node (node (lf 1279038238836817932) (lf 1035951068658057312) (lf 1044949473765752868) (lf 1279038238836817932)) (node (lf 141300197695665) (lf 864785693569187884) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843409) (lf 9150503904843137646664) (lf 1843409) (lf 1843409)) (node (lf 3342661) (lf 1130525564072607792) (lf 3342661) (lf 3342661))) (node (node (lf 55528894275619) (lf 7084369463003828371480) (lf 1044946177378304068) (lf 55528894275619)) (node (lf 13490512069) (lf 1035933474257109044) (lf 13490512069) (lf 13490512069)) (node (lf 1117020816129425608) (lf 1026937271729553492) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3383707) (lf 738671705165299720) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p39154 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ffc3fe9286a6e30afc372536f9dee1834781536d85324db443f92b926dd4db695c936d26df3cd41188e6aa46b48d472b536d83460d6c17c86330cb619942f3936b89ee4da62448636a6cf11f40625365850a0a1c7965363891215aa9b0d35906b54d7e1198f0ea6bb03b4957535b861e0c341aa535580ca06b49aa5359818618da9abc4610c6d4d561768138a5e70afc99c462fa5e618ba9a2c12901d2038c757462f80c21c0439680b10c5e08825c1c2ab17054ca69a293291d2d4d4e3538f5d24b63d6a9a8c1df0b8e08829a7c7e70e554d3676b8eb91cc64d2e09e8128a693033c0658e4ea68f08b41188e5aa68b096412a8f108dd71f9c37553318d4e39e492d8e7480eb01d497ec1ad05da0d6a03ac87f00ea4d1495f86a71daa4cc40cd8f4b245e18f47a3407580ea01e403d8ef51e5a06a497e5345819e397a998c87f1daa4cc495f933d05160db41aa934385a61b4a9a0c05f02554cfe3068f42a67b1a9c23784731e86496c79f46d380be1b4a998c0e101d24cc299dc0d301614ce6165926f06494cde3ff8756a66b0374999c57f03a54cc69578ef4a65f030c1ad532d8d4e021492d842d1d42111c7e2532b85964a169428694a653094c74853278e920b2a992c6670cb6068c95c830306b54c8e7a185c71f814c863fc86f2a63f1a9c77a8f030b8e496c780531da42e1eea98dcfc509ea3f5a955c5a10c9e4aac3dd53198c3e389298bc04f013d4c563fc8734a6271bec3fb86f09a4334843108d1ca54f11dc953531188de11cc7e046dd8f1602c436e8704a61f1bfc058530d8c7a3d7a985c0b107be1bfc984c7e70f094c1e03080631e7d4c160eb824ea607171c97f52a780fe1a9c95353018312072a97fc38d07c54bf694892e5805e093a96fc6a708de11cc967cf7924b63dd210cc08104313e6e92d8fc690ff3e6c96792a9257221fc7aa4e9d8e1e04a243fd2e5257e3e6c95c92cf03460d6c16982f91d3a3b7403392df032603a402f80cb04aa0a4403d887f25fa031423086d2a5fb037431e8f9490ff021443f860d1f214b7e77d9291003600bc10792dea5cb4ae47b452e1810a11dc0624f9b80ce4b840f392e503463e6a97bd2f701614bee3f3870ea5f31c3c3f386fea5ef1c04979d25102513e6e06a92e103ce01fc96d8067257e0d6c06282d305f24b5c975822725e63bec7b48f9b051611842ed8edd00be03a497b80cf0da702c437f86d30e1e04ba97bc6650cb64bd423d84f6a5eb18f473e52f39dba064c77d52f18c7a3baa977c63d1e094bb60c981971dd94bae03c807b1ded4ba677c81931db54a7e03f8189253d1c2e3fb870aa5434a8437352e780ce4b961758224a5c3068c97052e38faa1c82970c35b05d64b7e78b92dd9ed208cc73552db83de093a96cc36b05d60d5296bc18325794b561188f868e531fdc39452d3a5824b3a968c7f90e394b3e35686ab259b09fc965c283258f020c96352c985064b1e0f4824ea58b1fdc3c052c388ca018c0cb879781621bfc36bc6d30f0a0f72367c71d0ff21bf2003c1610e3a1c8436786d70dfa1e5c058800708314b060d1837106ad4afe95c8f9ea57b1a9c95dc08102dd4a66333865b00ca019c1819298a573068c1b68356a56f02c495ac6ff0da64ace387812aa56308c47a752af83524a42956c0eb02711c263fc8708a5571ffc3f152a98106092a953c4470859492604292488db31b6439752a5a4b613da951c8010f9b1fec3e642198d4e4a8a108c211003a0862951c0f302e54a863fb86faa53f013404f529d8d4e11c4236929b9f9a496c7ea5299817e0d6a94bc0b706b51f7603381e704491b8637087dca52b007c019820ea527123422b52918d4e4a3e0408172a43719e490d46e5864a1b943ab526fa4de1d5a0f8c1f103e619ba371c6e30fe54a3693a928b8dca1ff2944c1330605024e049845ea50f19e436152858fd64a0e3fd87488dbf1fb436f877106bd1b9637292818fd21a5a93fc0ff059949f633c8696a4f7493401a476d8dca1db293cc1e9009e084a93bc547174149d634086c2a4e71b943b68360a4e31ffc3a9474b8e960d8436f8770a4df1ffc3a3526d857a0b3238cc6e30e3149ae3f7874aa4d300bc018859aa4cf198c32a9226a4cb185c1e48456a4c71afc31f87fd0ffe1f5a258c7ed0fde1ed2253c4a7017212c2930c68106760b8292fc01b00620f42124c08303d20922278c4f509e203f292ec0ef023148de1cd9236a4b7021423f839b086149660a180eb02311d863fb8760a4af0cac35d52558172030c0e652538f0e49463ea87108baf01a423f85cf87da173c2eb866ea49f02f40608034a49b07ac0f6866ea497021473f9249890210c2923c6a302a61482922c4890189490e0a7852083ab02d405f81d0839f075405b81cea48315e491fc47b095d48f606d923b86fa0ae291cc7f70f3948de042847f0851160e2c186baa46b39e42988e7ea46706940e581cd24631b2435d522b810a0e5491543fd88f201a41fe839307d948be0d2922d8af211ec2b5522b888611dc2145229865e1aea913c32d0d75489634a85a124471fac3dec7fb0f7948863328657243f186c35d45338ab614cc23786bea43b19e42fa861d24371a5436092198fd2485e3ff87fca42b19f434b44c38982130c01a5213854e1912908c2c3066a0c8a907c21f0469483624984971ba1) (ReplayFast.packedGroup 6 0x1ddc3fa8698a7130afc979832504664e229cbc801271b1fec3ac53458faa1ce24e6c1a906ad20d605b82b88e93395c0db93451df23bec4e68efd04623bd41778ecf03320a2441a8eaf04663bcc0298f0900ba4e3416986a306360d749cb8749069a29dc3b280710fce36b438784fb025e038408f5397836e4d1477c8efb139a3bf41188ef51e124e5c2ea86328e931a9c3a48a751c4601c46d584fb0a82381a3a4c6a724fa1fac3fd8749273227dc61b80710a82304427d8c2ca71b20d475781511df54d1698b938d262e06dc333865b268a4e461be8300a68b4c5c0db86670cb64d141be82fea71f1a8c18d5345836e0bbc77d531781b60ae265fc7a319571dac37c4a539de6035c504c26d056520d641a81531df5273617592c1119526be03f80d704da4c5a47ad2c11df1233e9d48770906b3bec41a831b0d463c22466ca77143e28bc19c92f2906b395c0db8efb061603fc4668a77143e20d44fb8a75119e1fec3f5927c919f0afc02e81b705a61d243ac82cb064a0ca40fe8201045e0d041a182431dea1cdc17787e71d9e1c3c9a248cd827a3b3c177837d11973bd41188ef88e671ccc0808105161d1cce52981071399194e1f98efe86231d3416ec7df0e6506de0db82dd0622194c46688cb1d5e08640cf92911d5a00bc16c8cbe9197194c188833f136223349c393910d4e232c10c819f252205bc01781bf11ea233c1be8e6b027a4e72467c8cf1caa26bc76d48cf827a0b641128e5e9197194c188833f1df6054c46788cb1c11233e1888653067e3bec0a988f5020a3152465c4fd062d1d5e32d8665029213da0dbc2dd0ca60c449c393910d4e232c66088cf195623441a083430eae282409d81bf036e07240b78cb11d5e155c01d8f070ad648bc23084851e0a3c0406883f5254302c4950807294131d5c16e83110ca623349c3939114123abc0cf9291005e3af41be8ebb046232fe1128eb694130c4432988f50eae33044669387272204f49ce837d14123b3c77c81a1046204e477a8f09005e13a411485d5271d282610c819f25223b6c01789af8462089476a47578622194c6608343068223443538cab119e4e1c9c88e570432067c94892d71caa05bc0708e4f038e32c42ab8e6b1cfe0df42b58e6708c2032c36942dd8d4e0b74040875685bb0c449c393911412050c76780ff1df60c3c16e48cd935e0cfc46642dd8ca60b746608bdd197e4ec615f93af859a4e8e3a887770fea49f216ec65306220b0c19f82dd18aa4e7c7254a099df63c24351831691eb282419f8a768ea718dc785465391ea194c3a98ecf274603ac0a181a102714e8e32987531d9e4e8c3a98eaf0d4e341c6928311270e4e442ab8d110392287c27c81c719f6040c56847538432194c69283110ea603b494880c303563bb435e92818c6e3bc23a9c6530ea613f427f831727391d4e10c86531d5a319c692868106224e1c9c88cfb0ea60b549ce8bed020a287c1878d230d2e1fac72a87fb045e4c9a3a9ccfb0432194c7568bed0ca6319c692868106224e1c9c882bd020a0b949ce8a1f0ea60c3c3ff92811a45194e3538d070ca613fc3d3c54119f51b8e37187a68ca7319c18882d911ea4e1c9c886531df63bd41be8ef9044a395c0f382331de5194e47c86a70ca61d5e076818102e1194e3298eb711ea23e4353819f02e600bc112465397da287c09e810519f613f49df43118ca61d5c77e8f8b275e0c441be93b0a75f1a9c47c8f8b033e05cc01788f50a160c4c11293aea7632fb435686ab1eda4ec40cf92d71e320a0c1008b6ca75f3e2c79c93b3276208b478c475786aa4dfc1b68efa8dcb0dac1aa46538ca64ebc37293b50ead4ce615f820126714ed61b68c788eaf4ed4329cf8b0dca2f743728cc10ca6198c35582bf064a1d5c3ff87470fd20b2c0fd8205196e16f493e86a3197d1b969d782c30dca07ec9db933918014ede9db836d0dca3bf49d893b386fa3db29d8c0810d5a1a9c3558299033e05cc96b802f0036083c127827e80eb01d479846e58dca1a0416193b927660c943ab875b0ebe1ffc3f787770e8e1d5440382cb05c20814117821f277a1b0c9d893bf862e39aa9ded2750ca6198c35593bf277a1a9c70e85570a0638c29dfc6a71c2e155c2818e2aa77b17dc2de53b38dca4ee462993bb24ea4ecc40053bb8d4e30dc2ab850318814ee634086950fd64ece3fd875926ed1b9616193b31c9619f437253b385860c943ab87ff0e8e4ecc9dbcf8b276b4dfc77d53b38ca6198c3558c55059607ec1028e430d4616f29d7d3af24e70b0c93953b19c961a9c71185570a0a38da9d7cbdd275b0afc939d27306494eae155835ea4e749cc3ab53a98fde1fb29d3c70301614e9677e82191dbd4e8e2748f06a74313f418d539fa50a0b329cecedd2737086477d47a58ff61e929ccc2bf05994e2e15f8324a70f0d749c593871a494e5e7858ef90d4e349435e8f07272b48bc977539396da2f3419c8b7ea7234e2c668538f9e161af4783538d86d63bea9c5d38b066a0cfc6ba538b99820ce463c538986be1db63b68756a70f0cec6335385857e0b2a9c1cfa508de3eba9c0c08104954dfe0d4835aa6fb08ec1be92d726523a6c12b8f148433069c10c537981021a9c9bc537b81021a9c01c803b1d3e3afc9bcc0ed030e05c29bbc2c3067e0c9294fc0d5253d4dd623e8636a6e7)) (q (ReplayFast.packedGroup 6 0x3f1c9e48ee2a5371a9c94d53f18d4e3e8c7d5925b0a623e929f7d3530a623d829f6c60d1f494fae0748ed6a7d33d5c1488faea7a710c49e983951f414f9e35e8562a7cb10cc21653e3827a04aa9f0c22b05660b4c1ae8348a76b017405887010faa1d9c37f87e70f0a1bf43fc873507e60e241ef85c5044e08ac0eb82d304824ed41a453df83721ff40cf93dd82de4f6e9b78f0a883f183420f53c3851e4f0a9ecc55327af0f649eac65b0cca13da9e9c6ff0fce1e141c3803300ba0fcc9e083dea7730b4c112537988623d72988d2d91f2d105e147831f0022004c0b28417048d4a960198224a5030f6432d86650342069427b4f9b8dba0f82329c387072a194c1ee4f2381d23c3e2a2815e9dc7496c7e84edd8aa2107274ec7e71d393b569888fcd08d63f52768c6fb01613b3e9e582891ead3ab67c185d31ee93a367468295052e3ce2746cf4f05263eba529cf9b1fa128260f4822f1e451d9611787528e07098c1178ef28aab1af4298856287fb183468341b9834206e405d8ed507fa3b5c12781e9045e3b421fec1b901864a040dc8ed5051a06947768a09033e3b3c35383fd1dce14c43068e250d7a4c9476f43fd87fa067c76780790322030c05d805d0d4e496c21684311dca10cc018801f070e0e542e38ee3007e0fcc1ef87810f061e143fb87f90fce1de436686ff0762005405884cf01ca03247568e8d1dba05340c4811a87fb02ec0eb81df049e3b5a0dccf0f07fa4a9409286670cb60ccc18382d90526067c0c880c300ba08c411781b90aaa3bec77c8ef306fa098c3b288b70e063bda0dcc22f04620b6414981a50372294c7cb837d1efd06e60dc831f0ea63c5c1be8d5b18fa056c2ab8aaf036a31d278bcf5504c63c5a0dcc6a703723182952cf0f26f208c47c58f6d06fa4a929c3c60d1ead4de6092932487fb0ff41ae8f0f024a08c499292a5816e0ae47b64f098d460c523f2c7fb0fca193a389c72f0f621c4c09743fd86ba3c3c09286670cb60ccc18383fd034a294e05b823105723dfa46bc1df063e09441204555834a3c1a1fed38705b24ee4149835d024a067c061865b0cca154c2aa83fd0d7a3c2c31d84f70ba63c221fec8d70aa604940cf819100ba1a9c32d86ab0cca13dc92d8f0308da105464c92a501621b4c37f800f0fce1cac1108a530b8a11741fe845aa54b067c06180b701a23c142adc57f080612ba2aac1250aa64ee40c886a70cb6199403c80e90a6206e419c815b158206c40da8a0d196a155436984f701a201b492d8c8d08063f3a0dcc0e900f20644635855b0aae1b4c63181b90a0227f40368c5a9e1f04940cf86a70cce196c3328ef5264a06941838f391e963c3c95292dd8d4e4ee419a833b1a153c3e0618f0f25b9356e3538c731ab60cfc6654f0f834a3d2c09293251e72196c0cf8ef50d4e199435e8f0f1e5a0c7c68592a58a624a947a14f0f834a3d2c09293251e721af40cf8ef5018602ec353824f006607a42188f0f1e8614c46ad8f3506fa4de29e8c31f06914f3e2728fa2a79b3d941318f2894a7067c118822f14a63be29e5c28f050a3db29e4c0c308d611bc7e38fe1278f179c31d53c58c1a3f429bcc2331e613ade01c803b1d2a4de475b53c3852e3d929e0c5c5044d4efe1ae82b8a77b030c9ddc5d50c754a7623a929ca7731a9c656833918c10d3635e834ca76f1f543b353b586ba3c5612882b294131a9c23684711dce496c7724765818e0324747837d14111cee3d8873a8ea73c549638f528e07077c3818349069a0c7c35e87528e071d943b487e70f621cac38182210162171423a863925394e4e9c98f0a84c707a41315393863e3d92391c19500f21c8a3bec7e70ef94e2610a937d83d209fa994c76b0f154c9e1b582b8a5cf01fc132824aa5bb18dc7a747238692057c3b487b10e4548e698980b09d7b013c13481e9041d3ace37e80b08d9f0c7c05886cf02bd2336058849d24721bea43ecf53063e3db23fec08325b5098e041826304991fb60f392e68eb3017406487588f5304f475e4759811601cc361c6eb0de912ee18f8240897301ec120416f8e9206dc0b7821901021ab4333865b0d56067c96b92d309720c021a0c7fb264d05be3a48219068212ec7689381010206dc353819f02de4b5c0c08eb3027a3c5c36181bf037a1d6478c939326520acc78a4759a5820bac78a82311e1d1b0e3a4819f27023c444fb89df26fa233225dc749036e12ec10782190cce196c01781e7255e0c1a299c2a106c512ee04086a70036067c0b944b9860e4b6c91e827e86831d2404081fb0682067c94892d7005e4b7462a820117990d0e19c835e86831b0c93e87ed0fde1dc411981fb0e92086404081b7033e14cc94892d7005e4b749c0834104020d8c600937d06fa3d4a1a0c749010207ec0cf92d7252200bc96e86a7036e086429986c324fa1fa43ff87fd0fd61fec3d487590cf200f402e8b4d176221f45b681fd057e12ec192832916fe0d0c1a08243061212e403589de8d8708cc0fd8749043202040db819f25224b5c01785330d86080496e8bcd16da2f2c25d830b16fd4b7635686ab049e0a02361c1b718aa314c5f693bb061630041b183390ede1dd43fd87770eb2201c19286490d8514ce333865b06024b0496e44bb86724e2225cc7370e6a1f9c3fc86d10dfa02c429984b9097600529d9c3630eea) (q (ReplayFast.packedGroup 6 0x4b6c7a783331d1a065403c805d01621bfc3f38785283a3f3427a8f971de1507603686a7071a50741fa922d1fb9507602e83dca79b3d9404192db1e9e08bc9e65419a8323f0423193751f895066235846526ea3f3a9e4c28905263cc2988cf971dad3ee62b98f5e9f2f03a4504c2d90da500860108527283228241a58fab069f4c447cb941c86970d3c03c8195063e0d2a1a7c0c901a24f221a5cfe105221a9c92d8fc708e6021402e80b10df61fdc378834b1efe18f47eb92a708ee4f94753434b8d4e496c7dc8fe11f8e11cc148805d01621bfc3f38785283e019c38087d50ece1bf43fc873500da158c7eb834b27fe1714113822b03ae0b4c1238629069d0d2e14880850d4e0e1c0098431048e02e4310834aa83f3f847e3847300ba3d2c2e383e09413149ca0c8a091ec150761188f7e9f731a9c92d8fc707e60fd47dc922b1fad28260428a08a837171c68e54198a4e14ac7e853119e964c4443f4f9780da3e5c1ab54178b8e0f8a209d3330116104c0acc15900294f9612a93e4a82b187c9fb53e5a7ca4cca03ac0751e69504e7d1835706d63e3aa08c06d277f3ce49df8356a81f0b4c1ad4563810a1a9c2b1540d872a502e06b845e8ac711dc06f8563086150261ad82f909ed4efe1b58f349f5f4afc7d752d5a5aa3d3a1a5c7fd27864efc1a553338072023a959c0cf25653c8e38087d50ece11e47e080b91faa0a440cb831f0d7a0d2c791835d1f22051c999540781720ae2a02c63d1ef1500e1188f9106d63de2010d2c326ea0082a00cf7f04623d2a010c0210c6d4bf6231805d071a4bf29ffc05d25fb0fd41ef402180423f447eb80bd090e3f1ca008fab14123d849ff92fd25d94ffe1fa80211fa20e34231805d28064ffa7cbc36b1f2d500e7e8846301a201e402e87850fce1bfc058828525823dfaa00c021090e3f1c1fa838d017a118c068807900ba06545048f61051e02c437f87e70f0a4ffe1ef93fd8b8a18ca9fac0cf01923a6a9f6cf5304623cb29bccf791dbb08c47a140218c6e0084298865b0cca121c2418edd09ed4ace9608f7880434dd4010455b8106093c01292b280434b0c2ad828f27da14c40cb802100f201749fa8fcf01d2034423380b10df61bf437f87f70ff21f9c3ce871d0e6a1e14395815f26f218ec2e293fd1f824f1c7a182d903be08829bccfcf08ce034405e80c10172121c7e083f527824de4120455b8a621a9c2aa855b010a120c0138430a7db4dd49f652b38d5a1aac041824b049e03140f492b2a7db0194010855b051e4b0c298819700f201747e780d108ce02c437f87e70f0a4fb431d85c527fa3f042e98fd2a7fb119c9fbc05d07ea0f829f6c0790a623f3c068819700ba119c05886ff0fce1e1437e87f90e6a1c7437d87f70f3a019405e80b9090e3f041fa93c104824de40af93df80220f729e0c05d03ae004c0ef83df27823d0a9bcc1750d5609449bc809f014a014422b53799f9e119c355845b1d46022467985570939156e29885552502156c9a9402180424f7c7d592b91f2d158e01380c480434b0c01085311f4a4ae47c840218a621a9c18f8563004a008401380c1049e4de297ed2fd1f2d4f7e18f8f610106282696d824f14123d2a961c4830c6d3b767d292fd1f21158e298831f0ac64fbc04192db049e07a49408edca567036414152818106093c01986a7090610c276ec12b1e85158e18f85628f5b03540624563a6ea156e298806d0d4e1aac2aa8085090610b42188033070e0e5422f80870ab6158c1278edc8ac701e406883f52585156e14480c5049e035c7a945559eba06e604192db049e3d0c0f4812b845e3c72036c0c3033e155406480d100da3a3c78292a70c6e4f7a036c55501a2032406186a703460694940932d27ee18dc2b1806d1f563f447f0831f07f901b62b193f70aaa032406880c325024cb40d186a70ab6341c685806d0d7a4fb2036c55b0322067c0dc87fd25d64fdc0d081a30ac6030c2aa80d1250218dc9fd871f0fce1c3c77880e91fba3f3402e86a70256100c0368cd88ab7068c061855501a24a042b1831f1f52156c7d14563818606e42aa80d1250218dc3fe8f6503463d5c0d28f610d7a068476b80e91ebe3d6c9fb80ab03220174353856308061eb46ca87e700da4aca9fbd2810186155406480d1265a4fdc7e7855b1f814fde94081a50a623f1c2aa80d1034a3f5c061855b816e156a9f5c57f095d4f2675392a71fad3c8e9ec8fd09dbb3d8474b8f5f0a624a9c7ae45558372067c06186a725021554780925b278e4f7a2aad281033e06e43fe92eb0322030c02e8f230342068c0d293f3279202c437e87010ff21f5438e87350f261ebc9fe93c70aaa05849fb93ea8aab1a9c9fe925b0aaa4fec9f880e902ca0c7c7d2860d1db94fee77893fb1f5d15567ab93531ec215547b253fd9dca3d6c7d193fb81d24fe618f8164a7ef05840b180e9063e3b7a9f8cedf1dce105c20f53c5a5b23d52952c6bd27891c1638280b09e474a040cf81b90ffa4bac0c880c3017e02ec02e86a70342068c0d293f127e64fbc9e4831f01621bf438087f90faa1c743b39359254a496c79193f59dda14c477352a58ffa4fbc18f86a71f9a3f1c29886bd1f820d3c21882d325494fce9f9828f05223e8c9e38faea7e71ff47ab8f5b278e4f0a368c7e70da14fa69e193e8a793030c3538637253a) (ReplayFast.packedGroup 6 0x847878245288d3ee617c835a93631ff43538fb90ad50916036815928163c3ca228f0f00ba056401086a700da15ac2b6824507ea18dc7d7846500f20e341ee87810f0a1fdc3f3879d0dfe127421c8415136202c40ae850119c126c63fe82910c4e3a5c4d880d7287509167878021048a511e353922f25823ea2692c47307b21a9c036856b00ba34941c3838d28264c8ca1883e0a8271a9ca08c08508613c7694c80c49a4b11cc353806d0ad601741f185c71e39091678781590c6e3ebc12285c725823ce2122c05d02b20084353806d0ad615b478783d90c6e3ebc1fa8d25084e11cc32d86630bea01e41228d20884f11cc1ec86a70df61bfc3fb87e70f3a1e1424e83dd07c210cc1c38427264534961fa8f0f07b2056431b8faf08e6196c33185f50d4e0084036856b0ada01e402e838d07ba1e043c287f70fce1e7437f849d082a3494122c15d01620a54a0841599e1e008424284891f5e0564a1f8245281f18f47ba424580da3c3c0108485282605667878021091211ec0ac8fa9048a3df443f930d84623d1a122c06d1e1e008423d81591f520d5c1b58f9482b33c3c01084891f5e09140ac92d990fe3e4631e8f6c82b3008424482451e1e3ebc0ac829109021214230807900ba198c32d85f526f2183439b80b102ba349669086251a491cde37f87e70f0a1b5e1fa805d26210916787802109024c341228fa525b23e42122d40f261a3c3c01084891f5e056414883f508c202e4060807900ba0e343068245044e075c12386d70e6d09162e292fd0f060adc3fc82510e6a0912a07c02109023c3ca079445a5823e92a07c46100f23c3c01084891f5e0564148805d02ba4efe05886ff0fce1e141fa9311871a0f72986cf0f00420564240806d261a4c447d2835706d63e42988c0210912196c24286630bea3c3c7d7806d0c1a34742e393bea61b3c3c01084891f5e0564148848108c201e4036805d02ba02c437f87e70f0a1caca0881df0b8e4bf4110940f1f49056601084891e1e056498687fd10fe3d5a986c021091211ec0ac8f0f1f5e120424284610cc6196c2fa930d26220574a02cd210b8e18f47985311a78a4c44a0253c585160a54798530da61a3d4a0accf0f02b21ff49e28f5682b33c3c01084891f5e1204242847b0cc6196c2fa8159285e5114a2392e725823d5aa23cf0f25823a7aa22c6ab010e10e422d944399de33cc3148cec82b33c3c230807900da05740ad9443283a05649738f5706ae0dac7aa41599e1e00842448faf0902118474b81591d29510e787802109123ebc24084611eba3d0c0acc29502b1507601c838d0872023437a87e70f0a5072a20c2d90c1a319aa1fc47b090a3f12787c02100da1a9c787943d8aee15aaa1dc06701893c3e01084811e1d50e6353922f1ef950d6353922f282f3a949738f5e9f6f3d949738eaa9e1f3c3c068802108f614ac7e74f0f80421a9c787841124b612047db9417286a11a4a0fc6372535505e7db80211e1e11cc2329417090218daa0bc6a7283e00827dbc6a7004201b478784810ad615b40428431072a0e1c216843324b6505c147819500f2017405886fb0dfe1fdc3f386f10f3a1e147db8fb3007e502c7ba9437265a0954047543787ee1272a05c0850d4e10c41ca8027085a1aac2b1940b018950b67cb84e91dc93ede02e941d07ba0fcc2b98fb69e1f0084787942d28660084787942d08c211bc31b8eaca86b1a9c9178fc4a85b1a9c03684610ad611ac232942c9e1f0084787852b286713947e04ead89ca3f32318cead0c614c6e98d8eea9d5b08c47564f97832a01e47cb53c1890a12247e64f0fa82e0a3c03c819500ba02c437f87e70f0a1bf43fc831f004201b4353852b278215aca188f0f07b950c61fa942d8ae63f3a787c71d00f2004478753c1a82e0a3c03c819500ba02c437e87f90e6a50b4295943100ce1bfc3f38785063e008423d8fcf07ea4f041208251280a02e415b5431a85a18741ec9417063e198c32d85f50a5650be9918d20a85b0084a1693691fa950b6a0b828f00f2065402e80b10dfe1f9c3c286fd0ff21cd438e8021082e5074a15c06d00ba1a9ca11856b07c6171431d94278ae63f72a11c47b09123f72a0ec05d2845505e0ca802100f21a9ca0b8085090210c4019941d049e10449a9847325863d92a0ec6a7090202142188033049e1a9c240808508620e1c208805d26a6509c3c287e70dfe02c496193c2a82f00849b4941709ca3b52a0bd41d052e0654010807900ba02c437f87e70f0a505c3fe8f5d284a50a62728f5aa84b1ff402e838d284a509e036805d0d4e15ac1ee83f51f71509623d8f5f28470fd41ee5417a83a0a5c03c819500424c0c0ac9417284214ac7e084f51f2e3b9aa10c4e51e7d505e14b819526f24c4603c84131d223cc278ec5731e8d3a46041824f03d24d7a209c38d00ba02c437f87e70f0a505a0acc08300f20174058802104c64b9c125824f04a2075c0ac84e51f821bf43fc86cd0df61fdc378807900ba3c6c750803d0825056603c805d01621bf43fc86cd0df61fdc3788e91007a08bc7a18e95071a0562748c6fd0ff21b3437d87f70de201e402e8f1d1d220e3401c815982b2022a981c29700f2065402e80b10dfe1f9c3c28f5d1e5a4c0c7ad84f526214c0e02e9302a83b00849b486a71faa5074231941fa45e3f72a0ecf650106)))) (q (q (ReplayFast.packedGroup 6 0x3aaa0dcc12b00421a9c0dc8e8d1f3632ac23c8fd71e8e3f7435e8d0b063e3d7c131822f1e413e6e0ca807900ba02c438087d50f5e0084331865b07b217d4991819500f2017405886ff0fce1cac05e80210d4e3e6c2e38d051c420c7c19f86bd1ec24c141104f9b832a01e402e80b10dfa1fe43c987350e3a00840368fe11fba4f3423b8f231eb30c7c78dc4171e33058c750c551083106e60ca812b00f20174241847d090e3f3c7a38fc5071a0a4c05886ff0fce1e149fe83e2825715540958f390372008475086371f5e4f3c78bc6a70cc6196c1ec8f0f8b8e17d4753ce210c423872750c02100f2121424484811f463ebc7d285c7071a4bf47d088d78f061b5e3fc8792825704ac2aac46108ca11a4231941e825706e409586371d1a13942aa455f810603122aac63700f2065402e80b10dfe1f9c3c28245285a3cfa248c0850859091602e83f50aa904ae0ca81b900f20174242848909023a3405886ff0fce1e140958f3f0dae3d0a095c079032a017405886fd0ff21e4c39a86fb0fee1bc42408485017a008409583f527823f0446b841d083218340028ea0825701e40ca805d01621bf43fc87930e6a1c742448485090200840958fc111ae3c3c20c412b80f2065402e80b10dfe1f9c3c286fd0ff21c74010812b063e4f7c0b2412b80f2065402e80b10dfe1f9c3c293cd2606171c13192fd025506e6246802100f2017435382451e3612440dc8fab1e723e8c0cb925b1f4a18dc7468faf01621bf43fc871d0f263c647d044918d4e119c2318a5283733c6c122802100da1a9c31b8e8d289e01a40dc8f4b1e9e1af44bb83ff81b603120dcc6a724b601e40ca805d01621bf43fc8793004206e41ff8491063e342c2af819500f2008437e87f90e3a13b49fd44918e021f543d786fd0ff21e4c0ca802100f212449e643ff87de01a403c819500ba02c438087d50f5e1bfc3f3872b0dfa1fe438e80210d4e0e1c008801307da05942e2831f04423e5c9e6833f00e208bc9f38a611e2e052c77641b98d4e496c37e87f90f261c7437d87f70dce0654010807900ba51440dc831f1a16058c0b28175000601cc09d83ff0abf107ca0243ff80da3e6c7cf41b98d4e496c38087d50f5e1bf43fc8793032a008403c93cd1d4e1af42af8d9507fe06e424a841887ff4d4c20c83ff086a3d62a28c6fd0ff21c7437d87f70dce0654010807900da0174002801100e605940b0813b045e0c7c0ba8f171f37036c7cd544f8d4e198c32d8fc71f9a17d435e93191c41512e06d81cc9e370914010807900ba1a9c05e84611e363eac7d1819724b6121c7d28e8d1f5e02c437d86fd0fee1fe437887931f420014a258f57289b183421b841ca8974b9c1258e9f04a210e40474fa1883e10647ab843925ce3a7a78cc6a724b63e9401080790d560e1c008838b02c23e8411781751f5a3c6420085b700ae26bc22d83d2a80b1af47e84491891a1a9c3558ea70d7a157c24884191b924d4c973845a9d4f3f447b0841925ce10e47534f1b848a01740108f1b08c201e40ca8e8d01623ecc65587010faa1ebca02819508c23e5c9f384ed1dd93ece37e87f90e6a1c740ca807925364f3420b8fb2a80b065423093239e964f9c7a74fb38dfa1fe43c9871d032a118405c80bd004201e494d93cd08320c7c21984350872058c7df8eab02ea01440504f9b86fa072a655c0210d4e3f1c79f8fcd0d7a342c18f8caa9e37065423080bd00f2120c2438fc11e7e0a4c05886fb0dfa1fdc3fc86f10e3a1cd43c988d70832001420b8ea19eb64b9c1258ea104a2023a46bc293017202f403c8433086a10e47d98ea125ce01447ad88d701453c3e0ca8079082e32ae7ad822f04c63c6a122c07900ba11941fa82450c6e3a347878fab032e32aa787c2450c6e3a341fa846500f201740ca8cab81621bfc3f387850aa91e2e79692e71d2915561ec83dd07c20e1c1c6941326463f52122c3f508ca01e402e82451f563ce40cb85551f5e3a342e38f9a8aab1194010807900ba120c7d2838d0aaa4ff497e45558f061e143fc87e70f261bfc20c80b108720a34213ce9f25ce3d5a122c46507b2123403c805d032a0914746848b01621bfc3f387850dfa1fe438e86fb0fee1e743738195017202f41fa8465004201e4036805d0d4e0f741c38005002210bc0398161086604ec0ba849d0ada0732122c483032a02f41fa846500f201740ac80b1051e0a4c2aa8f2d071a4b9c12583dd1d2a09443c5843919564cca0acc05d0dfa1bfc3fc87e70e3a1e141ee8195004201e4008838d02ca0c7c2aa402180423c3c0ac80cf01a24b64960943882b3109c12286a7004201b40ac856b0ae613947e24d218c6e3eba213c1591a4218dca02887f084d501696084269a430914010806d1e1e512c7d784271a421394a074d218cce196c1ab835b06d613a41814427848a008478793ce848b0084353806d02b215ac7878245084e348431b887f28093486213824502b23c3c010807900ba1a9ca258faf08e634949e287850fce1bfc058815d245e196c1ec86630bea3d1c2e38d20a5b31a9c96c544b82b218daa02c5731f514b669178fa8884f09140ac8f0f084e18dc96c8fae884f0fd423282450d4e008403681590ad615b4787807900ba18dc7d793c5280a05740588737084d501632d83d90cc617d4a0254499e7251161188f6c848b) (q (ReplayFast.packedGroup 6 0x5640584003804201b4353812b00ce1ff4001846102ae3ecc31b8f9b1f5e11bc75080df018a25dc316896e9f374a740108f9b07f93ece0ab846107b211ac75085630c6e3b52750d40b1f9d055e230846508d2118c94d93c728163f02001c00302ae065496094471ea9055e9608157000604ac3fe8067004201b411586371f7e3ecc7508fa09f7f3ea47d780df0ac64c0a750c6a71d413e863538f651eae3d7c35e80df254908aea1f822b069e26c47918f1b07f93c8e7d484791f453c6e353831f0d7a342a4d8c22b1fba11e47e6434f9ebe11e47ad422b88fa121c7e24157800604ac03c806d02ae0d6c16982f9045618dc95f8f2301d24f641a789b105221b4a115c157025601b41ad82f900061ff4010807900ba08ac95f93d9069e11ec2408f5f1f9e0a4478d4f199e3202c2791c157025601b41ad82f900061ff4010807900ba3bac76b856305223b9c78dc0b11dc63c6636b86fc84570f6432d86650455055e001812b0ffa008403c806d00ba1a9c0ab863727d202c437e86ff0ff21f9c3c987851e323c6c9e6834b0ad6502c91d9431071a3b8ca154f1b80f2017409587fd0006055c31b93e90162019c010806d0d4e3c6c750c31f1a1623ac35e80c501be3f720abc00302561ff403c805d02ae3a849f480b11e463ea423d8faa9e471bf43fc879300063a8409587fd004201e498d834b08f61204a118ee31f9d3a86244847d1fad055e001812b0ffa008403c806d00ba055c9f480b10dfa1fe43c98ea11e333d5c7d48faf0ac63b8c7d24ea180f2017405886fd0ff21e4c38e85530172000c0958067004201b43538f1b063e342c9da816502c61af47df80111fba48ac7508f2282af01e4241847d1f9e3ea47af838d051e0c7c05886fd0ff21c743c98f18800704ac033802100f201b435380031f4206540c992c101b63d5476f80c509ea01fc04288eb1f463a7c7d2815728393e86960800302564e1c7d086371f664f3c7d54fb38ffa008403686a707fa3ab4a059429063e341c306943287fb1a9c7e38f611fc2496c18f83fd1fa13e8603c805d000604ac9c393f301621bf43fc87930ffa00843538fb326463e829c3c00302561ff4010807900da01741fa93870c6e4fa405886fd0ff21e4c9e68f571f5e3b8ca058fa4a79b1bfc3f387850dfa1fe43c9871d02561ff4010807900da01741a5940b07ba48ec00893f88697008403c8fe11ec20d2c7718fd0a70f000c09587fd00ce008403c805d0d4e3ecc9f480b10dfa1fe43c993231eae3ebc7718fa5010a4f4a991c00302561ff4033802102aa01b435380db018a23ac4bb86bd27253ece31b8003a582000a7c7c4871f1d3b8e1c6841e8457122427b4003800608ac0ca8f55090a3e8a115c00302561ff477193e9004201e402e86a701621bf43fc879304563e867ab8fa31f5e496ca268fa4845704ac3fe8ee327d201e402e80b10e021f543d7800300421a9c7d993e704560c7c3b3cd070c42342a115cf61090a3d6a001cee30256008403c805d07ea000c0ca81931eaa3ebc76f84811f4a0e347d087950fce1e14115400382561ff477193e9004201e402e80b100061bf43fc87930ece3eac7d784811f4a0e347d0476782561ff477193e900f2017405887010faa1d9c37f87e70f0a1bf43fc87350e3a000c05c806700424c6c18f81650022003c9ff82410b8a09449f0531b8ffa3d84240923b8dfe1f9c3c287fd284a3d72001c3f51dc604ac03c805d01621bfc3f3878500064f64115c22b1f15000e03c805d01621bf43fc871d0df61fdc373848d07b2154c24583f5017202f4095806700421a9c78d831f1a164ed466c816302ca1af47df817501c2000c072839500e63b34217813b00aa0efc08d4f1b8e021f543d7802127ce4f32115c06705de08ac2e283e09dc704ac3fe802100f201742448483090e3d547718fa31eb63f0418f828f01621bf43fc871d0e6a1e4c78d4f55832a065c7d54ee380f2017477180b112ea3d541478f8a9eab04ac3fe89751ea93b8e4ba848307ea05647c54975817248ea0dcc6a71d4d04ae960812b03723ea406f802100da1a9c4ba86371f5e3b8c7d1806924b64c0e7d280c51e2f1a9c041938712dd3b8e7d78f171e7125d609581b91f523ce401086a70cc6196c23c847d1f4617d47538fae837304ac01081b908c225d431b8ee31f371394787c6a708c201b42b585731f893b8e353846100da15ac239942692eb1a9c9ab929d1fc211cc2378ee3289d06e60ca812b00f201740dc89750c6e3a3405886ff0fce1e147878d25284206e40958975032a01e402e806d0c6e3a3405886ff0fce1e147878d250d4e15ac2a98f970ae64c6a787c6a700da509c2b5497580421a9c331865b08f612142449423287e3c3c7a341b98256008403686a7037218dc7cd8f4b1e8e3d3c35e80df12ea4a964bb80c49f37065403c805d025606e431b8e8d01621c043ea87af00421a9c7cd83d924b64c0c991831f1a0e4a94685532380d201b499193df9fae3d8406f855ea6470654982c02127cd4c0e0ca807900ba02c437e87f90f261cd438e80210d4e3f749e6929b01be0c7c0ef8417083223ac0b18241086602240ba8251014a3aaa7cdce8d00421a9c331865b0bea513c7cd8ea78b8e3a9a7cdc6fd0ff21cd438e8195004201e49e6831f03be058c0b2824101ca0944766817b253e) (ReplayFast.packedGroup 6 0x496c2398f0e8c6309545b3441fa5ba356a20ec07500061a9c0ab929d02c60c841a5847308de48bc3538a5286973d9404192db25610c8603a929d02561a9c7ee8fd708e611bc787925b1f9d058e96f8f8682af4d5c03ac0030642055c0b1887f00e9058e0ab812b00da0d6c1908163050a1cdc9ba82d300f23d1c17c8eeb045703a40c986d282c70c8409593751ebe020c96d930c82af0c840958003004201e402e86a70c62055c3fe8ecf01621bf43fc871d0e6a1e4c3a9834b10fa058c7d48faf1f46496c7d28f170c1a107c20e8011002610cc0b0824302ea094412a8e9f01b202920b1c22b1d9e18c403c86a7063e341c475816502c61d9400780e501d205d4120825104aa094c996876727e23c6c30683fd09ea3f0243ec34b0ea604ac318807900ba0c8400181570ffa3b3c05886fd0ff21e4c37d87f70de20084353887d1f523ebc7718fa5010a4a9c23b93e51d3d21f61a58753025618c403c805d0642000c0ab87fd1d9e02c437f87e70f0a1bf43fc87350e3a0084353831f1a0e342c475816502c6004400780e502ea0904128825504a61d943b3862907c51d9e7668eab1e52014c3b347658d4e342c68386211fb90d2e3a9812b0c6201e402e83210006055c3fe8ecf01621c043ea87af1eae0d2c7b2802128524f9c1fe434b82ae1ff40958f5f1eae1d4c7b2863100f2017419080031d9e02c438087d50f5e1bf43fc879300421a9c91793e706951d4e095863100f20174190800302ae1ff476780b10dfa1fe439a871d0ea61d947d4847d0c7617547d647658256008403c86a7063e23ac0b28163001e03940ba824104a2095412993751d8e3a94790863700a602e404f47538ffa3d7c23e863b0baa3d8a2aad33f1e9d055e19081570eca04ac318807900ba155474680b10e021f543d780210e6e3d3ca1087528ecb155419083d90eca21f432d86630bea000c01086a71a0e342c682862925a91d9e06c809e8ecb0c8439b8e911e591d4e9f38f4a8e6f08c41904631832a4b647aa4555a6ea0c84095930c864304ac001802100da1a9c7be85550c623e1c43f8f310e563dd40ac84790ab63d4c3068d071c4a0c841178f831ed210146c8807114ba4d6c61b8e2327460b2a395c87f1e623e1c35686a70cc6196c35583d90b8e17d470e8d05045e1d4c11d860d047e3de45d792a704fd18c62aa83330256000c7be861d08fa34822aac00300f201747b681950aaa3e1c14b80b10e021f543d786311eea3db47c38195004213949f38f7e8c63000c7b6819500f201742aa8f87052e02c437f87e70f0a1bf43fc879302563df4010806d0d4e18c43fe8f53247648b41a546319f0e3df494d847b1a491556001812b26ea3df2095c5550255091618f82d918c1056635392ce8257056412292bf0c7a04aa03ac23100e904ae095800302b2091443f92bf281e3f1c03c815500ba3cc431880b1032e4ba427a8f7e8c631bf43fc87930eca1a9c92d8f79004201e4306841f083a0e2c2498f711f0610046c84245848a18f40ac86310ffa4fa403c805d048a1d9c0ca80b10dfa1fe439a871d02aa1caa318c159048a1d9c122863d02b23a3409582450c623d3c2768f971de11cae7b293930e6d18c631e8fcc848b000c0ac812b1eda3dd47c384e51efe065403c805d052e02c438087d50f5e4c120acc12b00da05641ad82450c6e0bac7c744179eea121c31b41598256000c010807900ba056431887fd0c6e3b3c2448483090e3d547e08fa31eb602c437e87f90e3a1cd43c98417086e1062318c12b048b056431b848704623cfa0acc0031eea121c9e386311e6104ae00180210d4e198c32d83d91f3604ac43f92bf0bea18f47538f308257000c7cd802102561ff439589771f3604ac3fe802100060562095c0031f3604ac03c805d1d1a091405881951f223eba122c6ff0fce1e14122529b87b2196c33185f50d4e3db47988f871efe3ee635e85c71c413e6e095863690fb0c7c0abc2311e7104ae001802102561ff40ab887f0e5621f44bbc1950ecd21f6010800302561ff40ab887f02b31cac9f4807900ba02c437e87f90e3a1cd40ac8737063e1d9e31e8fae8e6f008403c8165001e0a94120472b8d4e21f43b38f8682b33d4c31e8f6482af04ac036848902ae3d547dc92ec82af122409583d900da196c33294090906000c03c805d02ae4f2c05886ff0fce1e141fa805d02b24c447d24157890604ac3fe83f502ad04ae1ec800300421a9c331865b025617d43958195032e3ebc31e8f311efe25dc2e384811c3a18349bc472b800604ac7e3807900da01740588f9b0dfe1f9c395873706b64afc169935100e91cde001812b1f8e3e6c11d807900ba02c41ec865b0cc617d4010929b260608c47a58f391e9e120418f8737285d4c0e1ec865b0cc617d43538f3110fa3e1c2e38d04a537000c010923b04623ce478d8f4ea4773db478d8f869f8f3a349e292be9f37000c09589770c7a4b52095c003091204ac0cb94008257000c7cd823b02564d941468f30825701b4095835709063f1ca018f429f8f01e402e93be9f3702f4001807927da093c0f48f9b1f8e0a1c9af4fc7800625da7d9c6e70fee1e041ee4f9b8906017405886ff0fce1e144bb86330b8a08c497e8f4292ef1d94798412b8906000ca2483f5000601e402e93c90255055e001807900ba3d4c7ab82890257))) (q (ReplayFast.packedGroup 6 0xbc1278f5e884f196c1ec81b9000601b4332855b0ac6109a2adc00300de01ac74680bd02de01b435386670cb6107410c8173060e00bc07080ed049e25dc064855b0eae183496b8ea28ab7196c33183d90bea3d843a9855a883b000c0b78f0b1dea1c0c9b741b988c2030405e806b000601b402e86a701a210740dc806f142e1ff49e1887d043205cc01780e101da089c529841124b64d4c7728ec300f604f40588a5d844a1bfc1698e9c94a71ff4001848d02de122c2ed8f631fca18347e94a17800610740dc806f00d63a3450b41b9817a000c0b793c109ca12040dc860d1f81285e0688461017a01b402e86a710fa08640b9802f01c203b412789770822496c9a98f3f1dca3b0c03d82d9027a4bda4bbc461000605bc02e897700f602c437f87e70e1e28243068f431dce1e2c7624a0980ba3bc4766878b1e9d25de23080bd00ba055c7968ed700fa0b6405892f9269921f60688461017a000c0b7805d0d4e3c04785925b26de3c0c13192e7049601f47798e8f04a202c401e84392626023a20ec0c1017a01ac001816f00da1a9c20e821902e600bc076824f2786155411385c510fa12043cb83f501a2118405e805d0042055c7738ec500f600ec09e92a090fb01ac3b3841c8aab02f4353806d02e600bc12780ed01c20864001816f0cce196c1838767090215543cbc1991de23b9c317c60d1dad15569e180d108c2000c0b7805d0c5e1d4c03d80b10dfe1f9c387855500ba171c7788ecd0f170b649a5462f87b2196c33185f501a2118405e805d00423f547a181571dce3b140ef807b0c5d1d9e10c93d68eaf4b5c755462f85b204f43178cbc8ea73d942e38f2c8ab73d947968ed70d7a0b6465e441d81a21184001816f00ba3c2c14b841d0ffa4bac9b7848100de02c437f87e70f0a505220ec0031e1605bc77a855b26de120420e455b80061c0a20ec0031e163bd42e383d90cb6198c2fa829701a2118402e806f1e0e1af44d480b10dfe1f9c3c293f680d7000c03686a726ea1cac0358efd1f5202040b9802307fe000c9d28efd0d4e0204036817301da3afc09e937b00ba118424184871f4a3e8c1c6841c80d718dc9ba80030cb6199424484870ab601ac213c4271e09156e001848900de121c23080c1017a4dd4395806d00ba1a9c0dc8f0100f60a3c10c817301623b9407080ed0dfe3b0c3f3813d0e1e04a42ad82d91e7d01ae0018489090e120c32d866500d63c0c213c21909ed01ae21387fd000612240378461018202f49ba872b00da0174353806b043205cc01780e101da089c2e292fd00421e1c14787d51dae3ae438893e280d7109c3fe8003091201bc23093750e563bdc147806a884f000c244806f0906118405e93750e5601b435387531e86055c781829300f6109a3a9c003091201bc23080bd00da1a9c3a98173005e093c3ab828f0ecb0a4c7964757871a01f41fa93750e5601743cb475380061224037846126ea1cac77a829300d51cde040817300460ffa395c00300da03240688ea525ae3c12316d3e31d8d156e001806d00ba1a9c780821902e63b9401780e101da3b0c09e93b90251109e10c81731dce0384504441d87ea3ecc0394321a58a1b9a03ac00300da1a9c77e8f57010201d20dcc00300da1a9c78080751eb5055e001806d0d4e3c0c7ae8075a5ca05ca037c199033a3bb410c8f0680d74ff4010c05d00fa1b7497e400380da1a9c0108003018e033c068806b00ea4fd47be807f254e4acc09592bf0e563dd423c855b1ea6183403781571b2104ae23e92b91e3901d6960806b800603440678021025606e4035943924763dfa035c0790042000c05581b9025601d47d780d100da01ac0338fbf1e46033c06483210ac63e9477187950fce1e141c6805d00de0f7203ac1b9063e01b40108003019e0324068812b0642031c03586a711d650ec23c847b00e901ae0dc806d0042000c06780c901a204ac190806b1d3e3ebc9538fa50c1a0ff40dc812b1f5e01b40108003019e032406883211d3e4a9c7d2860d0d4e01bc6c884051f590ff679c8faf0d4e198c32d85f51f46171c70e406b837208ec03680210006033c06480d102560c84353806b07b2107478d922f07f9107603581b9063e01b40108003019e0324068812b06421a9c0378cd9080a3f92035c6a7004206e418f812b0cc6196c2fa8d0502561a9c0108d071a1618a47a780030cce196c035821f142e3e7c6308147060d06e603680210006033c06480d102560c840dc93f528723db47c38f5300fe3dfc96d86bd25363dd400180cf00421a9c03781571b2906e603680210006033c06480d102560c843538fb7286a109c0dc80670ffa3d847d086bd08f21d5c0358a608373000c064878b01a250d40958fb700da008406386a703721074a27806927be1af4952441d8d4e198c32d83d90b8e17d44b48e210d7a4f7a0dcc06d0042000c06780c901a204ac19086630cb611e42fa81b919550c863538f7d1f523f74a0b831f1e36341c7eb860d1f9e1204750412ba6ea04aa0abc4051f0504ae00180d10192033c063802100da1a9c7be8fa91d4a505c18f807f11d20314244848700eb000c01086a700d61d5c50b4003800601d40958157257e21fc0b18231267904ae03a80210d4e10740ab929d064204ac18f8d071a1618b49178fe0825701d40ab929d02561a9c9c18faf1f56) (q (ReplayFast.packedGroup 6 0x564333865b02c60c1c7ab8f5d1e5a3b5c7b282d903720f6427286a71ec24fbc11ec6bd195906e635386630cb63d6c2fa87530a5632a20b7c6670cb60c1c00186a71cbe395473692350489058e036807502ae05669ed874882af000c35386630cb6397c7368e791d0e0c7c3068d07246a13d42fa941b1ce901d631b80031cae1224001812b00ea39fa095c0031cf101d6243930708c201b403592eb02561fe437e87830f5602c42988487260e11849ba80031cfa39d41c680750ab904ae23080ad8f261cd438e853100063d64736407589320f72036c0031cc501ae035828f051a3ce2035c7651ead000e03592c1000601d4056806a800701ac9b6807500d606e443f806d0256020403392bd06ae0d6c0e180c509120be40018edb03363dfa095c06b00ea01b41ad82f90ffa058a001c06b000601d40dc80ada58621fa001c06b000605649608702800701ac03a806d06b60be41ab87fd02ae058c04092bd26ba05d40dc887f25ae070c095834b26da02b4001816f1d763d4c74d84171efa00ec09e823d07ea1d621a5cedb050a3b5a0b1c34f0c6e196c33284890839055e035807500da0d5c033805d0d4e058c04092bd02e64d7407081c3018a11841a580b100f601f40ab434b80d601b41ad82eb05a6017437f87e70e1e0d2c3d48128869701ac036835b05d6000c9ce41b9a58201aa0b1c06b00ea01b41ad82eb00063bea0acc0cf00d6000c47a407580ea0864992806a80eb10b4035800300da199c32d835706b60dac9cd830280d7000c036805d0d4e01ac0ac8efd1eda4e94040821902e61c0c017803101c203b40b18fa5086211842418477090201d412793e91f5e3eac03d819b0ab602c20b1c00302b24e9477e86a7010201b40b980ed1d7e04f40708023005e01ac381816f00fa058c79c87fd1eae109c3068faf069606e40cd93691f5506e602e81b901610d2e230846b278e3e8a0dcc05d14b9058e035944502b301ac001815906961ff421392c302c601bc240872a82c71a9c92d8085000601b432d866502c606e478041638d4e496c042806d0cb619942aa81630825156e02e86ff0fce1c3c31e862d1dd5104e001805d08251556001805d0432104e77c92eb1e16033c23980b10dfe1f9c3c284130ca6504a209c0031e163be423b92ee869701ac0ac86a724b60214036865b0cca10b40dcc21902c705cc0188431090213da0acc00302de06e40ac87fd069e08643cb81b902b21ff41a786a7010201b40b980ed01c201ac38182192786104c02e81631f823b9c7628f5d027a01ec1a580b1253a13947e8434b80ba4ad20b1c1b902b21ff41a786a7010201b40b980ed01c201ac38182192786017403e816301623b54236846f09ca3f820b1c00302de1ff42ad805d0dfe1f9c38781630c1a18ba0b1c6ff0fce1c3c02e875682b306e403580030d4e10b410c8159033201bc76d8ef1245e4bc20acc06b0826058c76e815882c706e4746806b082610b42aa823b0df6058c237834a8df74e04128807d0d4e0204036817301da038495e81750e06086402e80b10df61bfc3fb87e70de21c3c38882311d6e022c74a826926bd1c4602e8edb1d761e2c79845558e223ab439b4413837201ac001816f08261ff41a782190e061e5c9e1834f0d4e0204036817301da038410c83d91daa000c0b7805d0aaa01f405886ff0fce1c3c2ad872f0c1a1d5e9f18ecc8e5f0174317d3e31d71156e3178ef08aab01747ae8ee71d8a01ec09e92b6882706e403580031d1a104c397806f0e5615542ad472f80d606e474684130d4e0204036817301da038401782190e061cbca1e81b900d63a343b384128e5f093c4bb441387b23b5400186a71e163be47818ef508264e54037441380fa000c77c80cf08251cae001806d0d4e50f4037470380da4b5c9fa41b9837218da216c0031195109e9e58ecf1ea506e603584890372086432d8665083b121c27b41b980061224037847d0e56121c230805d1df23c0c7828f01051201f49df406b800605bc036805d0d4e01ac0dc8efd274a3ebc040817326f600c40768ebf027a107403d82910c1a3e9492d84311f46118423b84810e563ea47d583f503364a8220ec075037301ac03686a70d5606e420e87fd0e06109c1a7848d010a10b4218940d287510760dc800300da1a9c397841d010a496c2188f01006205ca388c6a7010201b40b980ed01c20864001816f00ba01f4237860d1e5a3ae476b813d05b204a438887d50e0202c406492d71d2d1cde001806f0d4e0204036817301da038410c805d1eca3f84504807b253a1c443ea87010e6e02c2397c06b1d1a06e4001806d00ba1a9c20e8411010a10b42188433006600c41c3839525223bfc7858ef5263e00fc1f9847307c61e043c187890fee1fe43d887790d9a1cbc1d983b1049e000c0b7858900ba4bac77b81df26a2005411782db05aa12dc955441d837201b4035870308391cde06487568e071a9c39b434f80064f720dcc1b9069e030403587fd084e086435380bd00da05cc01786670cb6158e112923d0601109e001816f00da3c14785856326dd0d3e00181b90ab601bc05e806b02de01b43538e8d084e26c4381821902e600bc07080ed049e0d3c306887d24b6158c7e2487d92ee1cac23c8fc08e073c1423c8f008ab702f4001816f00da1a9c23d942309023c147e781730c1a) (ReplayFast.packedGroup 6 0x173e03485ce804311ac01045d78736175a25dc07b09751e3e06894368f1b11d49f3478b85263e5a3c2c46d25fd1d6603b87588f0301dc999477f800648d23bdc053041d1de6353924a80e70174039415f80f2057a047c077011d090e03d824282c301e40b0416580f205921efc06307bd022e03b808a883701f420d43dd80c60f721f1c06307c50f8603183e084430184110412f80be04ba096c05f025904a602f8128883301f420c408d80ee0232123c07b048d1dde3f787c68eab1fbc3aa47178fde1c5a3bac7ef0f7d1cfe3fd873e8ed71fdc76847698fee1e423b3c7770ee91d7e3bb875e8ea31ddc3a847458eee1d12393c7770e4d1d963dc87b68ec71ee43c747578fbe1f423a9c7df0f911d0e3ef878c8e6f1f7c3e0464f8ffe193a39ac7ff0f951cbe3ff87c48e571dac3d947218ed61e8a38ec76b0efd1c6e3ea87ae8d9b1fe436646db8ff21dea327c7e30c9d005636d80148dab1b5400a46cd8d9a0052389c05324b91c4606e92408853021421440a780fe029a051c07f014516f633985bc844b019c112442b810a10aa217c085085d08a60338228844f019c113424d8106093229cc6a70a7114ee353853a8a7b1a9c29e45378d4e14da1f6c06907d904e60328138814301fc050409f80fe027a052c07f014916ee33985ba8b8719cc2e145bf8ce616fa2e0c6730b81137633a84dc8d4b19c4352416d810205b20b5c08102d505c604081708e1f10440b7424f8106093a381c00326611c060018e7e8dff000c73e46fd800639d237dc0031ce11bce0018e5e8da3000c72d465380063952318c0031ca518be0018e4e8c5b185c35d4143834201940a192ac8ac71144255455b8e9a15563ef874289330e0435d8617042510c606a807f0142027c0e584310c360cac13d443181aa01fc050809f039a072c30d8275246110b630d827a884f1b24195921e883f186c22b441d834a15dc0e643fd8ad6131429e434fa68a1c82125c0dd095508663d8876882e71dac3cd416f837201ac1b5883506ad02c63fb871a80d705bc03580031cf239b403e819f257a06040ba92d70432000c3538e671caa4d247278e530512017c0cc804102e6022c37987f90dfa0ff40588e7d08da48bc73f41738006094412a93811cc505be0b7806700d6086404086a70cce196c0cf8173005e158a0b7c06b01021a9c0cf8173005e093c03582190cce196c18380031cda067c96b8155036e08640b781b9800639aa0b7c37d083e000c3558e5f1cf2395473182d9082a18340b78e8726ea116a0b7c1b918dd055e102922480d701bc0ae842d063e109c03587fd00061ab435386ab1cce05bc125834f19960a845b38e6b04f6079c0ab434f80064da491a424b80d61ab4354838502ae00741a7416f8006399c3538e87049605ba1a7c7fd069e035403f80031cce019c35686a70d56055c0f38e5b04f6094c04f8b670366491491a415782ae019c32d8665044a0bbc9b5434f8006399c73c86ad0d4e1aac13f8e4f083a09549178b6d16ce116c1a7442d80d61ff4036442781b60ae4001837d1cd50aa60f382148547000c741426381621c043ea87af0ab9055e24393c680d701ac037c0031cad01ae0ae806b00de1a9c0ab922f048205620dcc1b906723262120c241082d092e917824180064bd211ec4850be905be0018e63246a3c6c73f4157800639e4035806f0006055c72f8159082e01840b78ebd268d05be23784172792065403c8003246a39fc9a480b10e021f543d793e682af01bc333865b02ae0c1c11e415780de055c036414781061ab435592c9049501be035806f0106093c0f480ad882e000c9a38e5e80df4d640018e7900d601bc0368417063e1a9c917806b2792065403c80031cbe05bc91a8e7f00c2077c131846d015a051c3fc86fd0ec602c412082a919950906032831f032a01e41ae93d105a604e407081650e421f5439c82a30481107600186a7246a18c472744178006399a209c701016101be035806e87fb118c99d434f882a2d8a131c6ad0cce196c35482ff070a107a037d3c9032a01e40018e5f1cfa398c733806101a6118c18f81df01621bf43fc871d0e6a0904128825504a6393c72d807f009e4a7c06a8e53013e03940ba815e80d7000c736806b034a199c32d8263060e01bc11ec0030d4e397c72a8e87246a39fc16c823c84c7068403541b98d4e319c630841518b905760018e6c82b3000c743406b8006395c0018e6d00f201bc0358083049e0094125825125ce098c0ca815d0372000c0ac8e788373037c23c80c482b3000c743846f1cbe01840ac415d80f206540378ed5260e01ac041824f004a092c12892e704c606e40ae834b81be091623d80c4837301bc32d86630bea000c3538e5f1d0e39d491a8fb91cfd01be0018e570c6e121c0018e6d00f201bc9ba806b0106092c12892e704c64c1ca0c815c82c7005436886f482bb000c73c81598006397c73e8e5b1c9e0a4c0218439019a01d691c808e80d7198c32d806b00de05640ca81931eaa3e9479c8f571f5e3b7c27a860d0bea3e8c1fe85c702ba3472037c0751dfa4da40374075a6d23d52035c00302c601d40ac81b91cda199c32d830700d60c7c1228f431dce3f5403081df01d20b646358c670c521c4c1104245863e199c32d830704890be6556833b158509160018e5f1caa510474341b980ea))))) (q (q (q (ReplayFast.packedGroup 6 0x259e11f8967040222a24b3c8d10cfa1a5c45488a18fd64a0c9c2483f84a20064015820f044a01fc0418841107e08047b88989063e42d412a9164912b080410188a090cf080444a430f817602141ad806a82bb3cfc0428019005619c4363830f044a266c196837d06da071c0358f6d12ce22240ae820f10ce25bc10188a1115208fc35d889f017a02cc0418617112a12b424a82a5235925be0418f7482bb0db41be832d010625bc0ae4967810a0c3c196836d00d6071c1be86c70ce201fc0408f5f10a61aec0c780ff12ce25bc43a853f10f125be00c802b1ec6186410a4967857a00640158251041e0b343a6873712de259a7bacf7113120c7c8a89031046245924c4d15b222a0b648a5496f810a020c29f88ed04023dc44c4852b047e45724b3c9650402152449c861712ce3d544b74f5f80fe00a400c80811ebd3db603f80290032020446288991ebf047c0c7489990a614fc4604853810a02047b6482b8a9e22fa40cce4f1181205640a88531032041c41548538206040444c4815902a20fc082885293370c3c05d80b30a060732430c8ff1e7e266c7b4886102b63d7a7b8c07f01060204857913f04aa45027b6c4bf0a793da60df83169ec701fc041837d04f1266e7b1899b267222ba7b1c99b11aa00ac0408f69044a3d8c10088ae9ed309447b2c0190056083a4cdc8d51106266c19f89b69ec744f416c911293370cac03f8083115e4bcc0fd8205050218644cd4f61857209e22e6c5cd0cdd3d7e7a389729ebb1d5c3ae4f5b84fe02cc15c4f598b2219ba7abc019005608527aac5890b413d4e6358f4f84de0ada7a5c4af08b53d1e04280811e87131429e4f3f805202ec0a481389e7302cc15b4f3183de089a796c05101453ca635786a91e4707d40fb866e9e4301ec14293a69e3b079c1134a538726294a78dc46f071a171c1f14f178b8e0f82787ce9128213c1e33f86c09e0b036c0d180c49dff112435d4efd81b63bee0d280c49df311e42554ef3a6e61fa2778c5a51287488c34a45a38b12168a1d3c3a712320eac4a143a7875a0e9c4934eed8c823bae37087f0802b05cc00a4ee781ba03548524ee5807210e40464ee38a6210620afc0e5027a057a76fc053023d3b76378808a9db7034423187b780be4ada38fc5b70429057e0c987b70e3e057a76bc05700693b562cb868d0cdd3b462e086170c32029a4cbc47f132d3b3e32386be9d9b13e428083d09d5b09cc743c0d701451dc69358770935308fc31091b682bb09ec13f818304ea01bc036831f02b9269619f928c933f161c2d049818d8e1aea4b5c0ed02d50476091801b0239255631086c090af215c756896a92571d5c75248579352269442b89810a8e13f44aa48578d4e26a44d2850f12aa215c28c892a932f0e6c1f649458b3e1f3e3ba87ce9227192c2d148a38dc2191243dc05108960e541e848578a9e153442b894510f63a1c30b899f0f9e265c2c487750756167a43dc9a9134a1b14338807700f61aec19788a3065a21ec3ae89130aaa0972763c4bf09b90c9e19c83269d8b01dc03d825c9d8712fc75fc3c909b93aee34784f686031a3c1804ea78e6a1cf24d4c9a90cf21a5c75387ea9d730f242e04ea78f9a26a403e807b1d4d3ade2b285389d5b14fc2a0898109f22552755c5530a713a9e4cf8ea58c42184a751c59500693a861e0845e9d3f19cc3164e9d8556191274dc11709b93a5e2ca859300693a5625f8536914701e403d88a29d23131429c4e8f80fa01ec30948f3919e0d8212ec2a704b9228e47988a31d1b0afc1944e878c2e267c4cb8e7f80fa01ec73f4e83a7521f3a73fc5890c291eb603f87ac9cfb006c1074e7980a2028273ac49128220e5422f4e7180a60852736d3210f0509160d280dd04891e1602f878524a604ba735c70b0de1399e33982149cc700fc1f983df064201ca72fc5671cb7131429b4e57834e03cc0b54e558c361172729c0b90c6d04a60cc82d90251393e26285650a6d3876076819f030205aa6adc0cd008a10fc0474d2581b634149804d2183420dc40e942719a0a4a7c0c4804d04e609c40e781230cea160a2f1c5810d7517762ee85e30cdd34762cd866e9a0b4a7c0c4804d04e6048c33a8c6a873f0e7c1ce866e8d9f01ec14786ce997b15fc2534cab872e0f42654c2b918d70e0c1bd86ba975f11e41f647d184e61f4252ec0df0571294e20083ec942f15e40e9437786ee1aea361c03907ee10fc03982ed8d8602320a2c05301d6051408c41ad835a0dac176835294130a4498749b186e61aea4bbc1af248923d61c483dc85f70bec17a866e91971c2408540b18162058243ec2bf064520d616592830ede0d7a36ad34124a21b523ffc47909511fee351860884eb09dc13a86ba86df0dbc18d47f98b8a181a3fbc36f0d751fbe01983d28fcf15cc25747e3804a083a3efd24d042d1f561c483de8fa3114c05147cb835a1f26075813884fb064c074934084f309f435c82788f8f0e4c20083d48f8b1e7424e47c1809e035413a818d013d1efe2db83d48f7315b429047b7a5f64d021cbc399072e19ba3d9c04f04ee115405147b1829a10c23d7c70b26811ea606e84a88e5b1cb4928812e8f471a8c3034431809a0624218479b8d1e0c1a182c68f05fd0bf617e866106091e5e074812e8f271ce49db8348800f01f4003407580ee01d23c8c67d26e1) (q (ReplayFast.packedGroup 6 0x402c1f89008824f13f434e86a31f42009c00b8fdd132a422c28383d5024e24944a690af12f5049e2838fa10d46265446385c5024e125c45c4127804e005c1ea806900ca016c10e901d20ba417c093846507120fc41f0880d123e249c3c183af0d99231e013801707aa01a47dc88c7216a087c82e905f07e224a285ac8b9215f0eac82e508b9f421a747ee89950d46009c00b850707aa422c856c9250a8e247a845c06920630fd41fb91d69fbb1a743518fdd00ce04ec0328023002e446c09e811f21c53f9637392c507b93f7603390389cdb39b40464fb7804e005c2d983d48d3b2114283869c908b1a2418588448d3b1b1c7d08fdd0d4a3f941fa806720861a7400b80251f6e3df410a9037045a0df482c4fb79fca019c1fa8fb720853f96034807121011a9634386a49fc30fd48454fdd9fba22e279fcf3f04293f7609d80670046005c34384fd123e224408f810521da224400b8025043e24a47be8927042a081486f4fd7892e20b241ac2bd10693f561558362932b17dc4ca8fb7892e3eda731c3891cc53f4e0348067207e454c11991869fa3019c8209155046646227c1c547117926562fb85fd1f05231e463821f13293f3e45982ca9f9b0ccc1834fb992a6087c45e4fb79186087c4bf4fa19f6e141c7d08fb88e5b1cb41104fc78046005c08f4fa1817e13f4273813b016a008c00b81d31ee23e847e3811f21f53f1e03290631f8b04f48944fa18d460c2c7d04fb989fa3ee27e0c0bf016a3efe0e9832d03993ee62838fb91ee247a27dccfb70d4604ec0118017023e422c7dc813d22213ee6032913a9f6f142c41684fd1efd3ece31286be9f533ea435d4fad867649d47d5c35f0ece201a7d4c017004a185c7d2c61b042d3e8e94182cc9f43005c0128f97042a3df4843806700e222e4494821f234d3e6e05a82b8907b205c9c2881e902720f44094f9780ce3e4684391a7045e45fa7c7c22d20a13e1e118822f22c53e0e45c821f12513dfe2a388289efb01a403385910be13de6034905f045e45c27bac017004a08527b8c0c1016a12ba002c6ed0f0e0fd41ee800500e51e56231843508320ec43be87949edb493c1f64487890e0fb2528c5db1e3910a61ca8428939703940bb8160936f14c40b2479783261e5a4d4c4c7074219ba4d0c28d0441266e0c3896a931f066409749738842397a4b3c3cf00a617024b1c8f30d3125760aa84110a75255e0aa8324929f253c4ab89cb020a2c2a4abc101020e29424a7c9f3154a040c6154813902620a40838816907b253c41e810510a1253e0818101112d00ae0338227005603124a2c7eb0f7a167a476c67b0d25239e25e88d58d1e19ba468c6c924ad23061d588bf8b12167a452c4c50a6e265c27b48698b2221a244dc6b10afa117a44cc6210b12251430748678c3e163c307482b865e186c04e827e8c6b0edc1e38034814f0144053430f870a0a64320415d903218d4363867106560c3c79f815c8fb740e48c883f3232505760ae86350fb61a1c31a47db908a141c301463590562064195815d017a01fc04187db0c02186431a827f05020a640fd8866910b460c8ca860d2339219e015822510ce269c46a89ad043e187c8ce486790ce1a543f587f125060b749c28885241e22923edc15d017a021404187db236a479c31a89a10c1a47c23edc15d017a18d401582251132226c8f847758eea1f6a44dc61f11a1226610f919a90eb16441f285f090b71a14422c6c70d49206640c882b90b623b40e388450a8a153c4154873a242461416c91ba90b7151c29f882b91ce214c475481990b6140c40c882b017a02ec041888306b626dc31b889b1359216e415885b10e6263c429853f12e521ce415885b131e151c4ae48698bf216ea432c259217d216e27e8f4710b6253c2a0896490b713f44394855892618fa420c085010214ea41dc28d0ed5206645f815d1032071c420815b10b621a240cc085103120ae0ae883b10ea226442a88411056214c460815b10b7020c0409145047e234242ac83b10ea226443288550a8a21d4432885309f2259242ac85310aa057404280830102216c11f91450a5646c2432c83b10ea226443280bb12ae153c1ad8963067e258c05e80830c6e26a24abc957107621d444c854f10c9231690b86c090cb216c05e80bb01060d6c432863711370cfc4d44899838e231433e81c7065a01fc040818f01fe227c43cd285273121d62a5889910e6214c43a853f10a921d6429807f01020cb40c780ff0a7e226c41f921490e7151c29f8f47129520ee43a887310f2153c41d4879838e151c43c487590a621d42a2853f1076071c43c483f8fd64a0c9cc415d82ba20fc4cd89671076153c7b6887292cf0cb44b34f6d90a6151443a4967838e259c43c854710e5266e1be899a803301fc00c8083005608541404f6386563d5e3398f3f8c321aea4cdc32b131301fc041827f04f218647ab496f8b4222ce39b874c91130af408082cc90c301fc040818e907f0574430883f111222ca4b3c07f0102063c0898316911319f444488c984020af499548bf918a22662a38899117d225619f921a90cf19f433d88c8907f3cfc0ae8861061e3da441f81c9062d20fe1bc838106da0df40158225107e22544b38866912b152c462486784a20064015820f00fe020c4c488950ce61aec30b8867011242ec85682d92181) (ReplayFast.packedGroup 6 0x1bc430480c1016a009c00b86170c3216d4051842b20663fd483982570872023a8f0c025049a186430449518046005c33a811e874f0e9c49a83a912a146ee88887170b9a01a482f91ad82a2461a888c7170b9a444427c83f307ee0e9403491ad0ae642fc8f051ad80d2008c00b90dd22b5444638b85cd07de01a403391110ae646b40a88511237643648a5d14b232d43661f7806900ce0fd486c51bba062476a8d6c5cd0e2e461e27c8fc6a283009c00b83d50c2e0f42888d11107ea45040a7c14f2293136c7e351418afe4802888c06923f64784882c4db217d43ae26d90dd82a2047a85fc1511f8d42ee255885d8c2e182238bc5cd0e2e049c4c590dd10ba25fc33d86930fd64a0c3d290bb07ea0fcc85f918709fe253426a864d059a227285dd0dd024e17341f780c1016a42ec42e8127127b0fbc303485d824e17341f7885d09b6490a42ec7170b9a437488283ef018202d449e905d07e2217249ec7170b9a43748889105024e0fbc0a891411ee241d4249893d21d618228a0c1270b9a01a4345871721ba4444882806707e2442c2c885f50c3a48d2888d105024e0fbc06080b5217742ec83c83f1095e421a85dc3ef2176419a882c3ef018202d41fa9105237612bc8f5510587ea049c1f780c1016a019c88290bb09b61efc2579149232d44161fa83ef018202d403484af22b642fe0a890bea1bb173486e9105024e0fbc034852102a2417c8189140a20b441438b84ff217d44162e690dd0e2e049c88280692102442e1f78608a20b01a41f7905f02a2420406080b5095e41f4249893d21d7185c0118017004a45ec10790c1023143762e684db024e0fbc0348067217643668c991e30f7e3de2408c64905991f9e3f5928324d9173686c85cd00d2402c38b90bf0b9a01a43f3910909fe01a4805910d043a019c87383ef102143662e690d890231efc40850db86ba0cc286cc0690aee442a808c5b7102308bc86c47e780d217348858573228917361f780c1016a17341fa8811221e1f9c88848118b9a0fbc4088f7107e60fd48089102a17f01c44165011a02244fc86d501180ce08bc874481187de17341f983f500ce13e440890eb220a1efc11790dc902313e4033857321d246b488145cd8b9a140c09345cd8b9a404a3fcc4af201d173638b90110b9a141480283ef09fe491a2e6c4df09ce15dc80283ef13164514807901308ca42fc92587f9102217344bf524b817e02d4069900306fa074a85fc0651ffa02fc05a8199217e401a2e6d00503c6019c80080651ffa3944318805b24960b7c80a82bb0b99078e0339001016a0a4c1439007264e400a0f0c1e303c2193a16fd30f26120f8c0088391071e1b4c16f908aa497171c14a930f26120f8c0088391071e1b4c16f82d721171a4c32787e88e2f15b424b908b0e2e4514807523b8f0e4c24928930f00124d0238bc56d0e2d48d61f780c1016a12bc31b9088a3d347a435d4717824e125c845871690bb12bc83147b58a96217238bc5710f6a4ea438b8141029e48c634c8836a43f16442de47638ec61fca8c4c639211145ee30486070b2217028a8c0b50c12186415b508b892e0fbc8a89189211645ec1f981272176487a916c067234242d41be822d2389487e06080b500ce12bc11791a0a3d304648dbc32d063545ee06080b500d2019c257822f2345422e8c483ef024e45440a885210cea46dc24b908b018202d40348067004a47a41f9917b1ce21dec18d85b506561aec1bf84af2346483e11891c6a2f7030405a8069095e45ea8f4d18907de049c8a890bb092e030405a920f23120fbc093915102a2148433a90bb236e125c8f4520f895e45e28f4d08b024e030405a8067004a39c43bd831b0b6a0cac35d837f095e471411891a0a3770fbc09380c1016a42ec8f483f3237546de24b91b707de47a606080b500d212bc90351b7892e0fbc06080b507e646dc8ddc4af240546de8c4915107de049c85d5189892e0fbc06080b5231246c6257910e8be74a0c16845ef8be619742f75189892e0fbc06080b500d246242579108a313125c1f783f31ee2440c8c481270c1142d605f80b52169462603390e90b6e46228d6c7bf231308bc86d5151892e0fbc06080b522a212bc87d518787de049c034852109b645967b8915aa2a3125c1f78127018202d403491510a42136c257915aa2bb47741f991e2a2b7477c8a9c3f323b5454624b83ef00ce13fc8a083f3228a465c8ed914ba3d61efc8a4c22f22e545161f78f708f7f009c00b87bea283030405a8069095e477a89fc5b71ee944f62db826d042544ee8f9878b229144862c49115928a1a62889c4bd1d7d43b633c86bea183186c04e845e8dbb1b741f150bf86da074a85dc15109b6148285ac15303a542be19c9286a15b0e3420c508b818202fc353856b0e0140961a087ea9fbb13fc18d4fd7840a4e1241fc83f0d313ee610485a4901f01dc03e880f1fe6112c8304fb78f6e13fc4044fa1a062417a4cac49711850ebe3a59398824f049c1d788c7817e02d409d81d2901b019481243af9f420ebc285850710491a761fb9130824f142c0938fa10a0e3f5c41243af8a163f5a093c6c71f4219c4034806700ca008c00b813b0d3a1a8c09382fd253213f408f8507215a3f0435d8fb7043a0ebc82e83f120bd0ebe1fb813d224d0876034821d07ea0fdc880421d80d2))) (q (ReplayFast.packedGroup 6 0xacc3f18d25a29201a47e9822f22cd1f8e00b87e28f1701a40a6905f00d2019481080e307de34943c58f7120f91e2e85a806900ca40841b6906d0332019c81f837d20aa0a1c16c8e5101a6123c369878b00ee409c0c18ff69a4b01a40a9857f00ca40842bb907f0336349472881c7063539460a9806700d240fc0329021017e02d4011841d0396073483f837d06da15fc82a906d20fa034c233878b22213496034907d0aee41fc233858100ce40fc73986fd07de02fc05a805b004e005c01286a30a1e17348a083d10d7610cc1bc81cb02ea06341978ff7049a01dc02080cd011a41344a8c83b0de11d8e2dd83f98cd213720a7c6930ec60fe20a6c3ef018202d40a684af029d087629081e3897a13720a7c1e3029e01a410e905f20ba0fc4831421d829e078c10e85cc8e5718944c845cd80d242042b0d07907e2421a10ec5cd0aa601940f1814f043a05440a683ef00d21a8c92384d90ac1178e1f89040896f3fe41f88ff48863414c1f89056829b078c0a785cd017e01a4032805b004a12dc4a885e30e561bf483890212016054c2bf814d033641f421884671fee0114066843f247a4154143807504a20954126904c8e57178c1f780bf00ca1cac6929009203e05440cd857f029a41d4218850320f23fd4066904b008640cc2da86089a4b15fc1c483f10e5611c42f180c1017e016c10e881702a2066c0a684311ff248f482b8d2526520f8c2e285c72311349603b828701961c12218cd25253e09ac218495183c6053c034905f20ba0fc42bf9062927b01a4033868b0be1205e032901f0ff30fc481143a787de0e9a10ec21d201d1cae2a9806900ca4f522f1c023002e19d486e8e508afb3bac31f44b783c6019c81c91ad2001078e2e6855307de01a403381e3096e464c87387f9234912de0f1800300d21cac25b85e30afa205c87c8f8d0d7624f401180170242144408c493d802e0094197820f1ef1205e2be800300d2008c00b88171f92443435d81511f8e046428791b6902f15f4034881712a23b0400183771279254652e893d846243c240bc6a30006008c00b815112a247a22f1d145096f12dc1fb81e30b9a154c1f7806923be44243fc9206829b05342f147f98d46054403480650046005c08f84d90c0e1a2c27b472b8e5612dc1fb814f07de01a486c915a8e57078c39580b500d208c411791c91e9e45f2395c4b707ee078c1f786a322a21cac06080b521751cae034920e8c63096404744b783c6000c0a785cd07de01a48eb91011f62452c8fe86a3096e05342c086bb00d2019c8cf91510462470a25bc06923f2119c068815100d2019c8cf8065226202fc05a81d3039a0db40c0913a896b16442dd44a98fe21a620f1c1e3095204ec1fa83f3029e1cac2bf81e3895204ec0f183f507e6000c0a783ef096a18c44a880bf016a3dc49169179029a074c1c08fa8896b0fbc034916489530fd41f985cd029e0fbc06080b500d212a425b915b095e11c428284b4896f0fbc0a783f307ea12dc0a885050c611cae8c391028c633dc488144b78b9a0fbc0a783f307ea12a423880c1016a12d42579103029e0fcc1fa80c1016a0fbc2e68471095212d425792030aa618c43fc44b5833615b428184f9106e20a434c87eb0f4a135425b84b52682157439587148c6301a4032868b09ee136485f44a980ca449c86891350d46054441b86990fd64a0c40b9399103d078e1fa83f3029e0fbc06080b500d218c40f181510a0a12a48ad4631818202d4255910283c717342a9863107ea0fcc0a783ef00d201940f191db0d46461c29084d909ee1a2c3fcc6a31279078e06080b503c518c61fa83f3029e0fbc06080b500d24574883920302a2078e8c384a8829f0fbc06080b5004e005c80881e307a2136c0a787f907ea18c488747f987de009c00b83d109b6404a318cecd0951053e1f78027002e078c1e884ff002e0fbc01381e3029e1a8c1e884d70b9a154c03480650ac313dc347831683c7053c011801721d6078c2b086310afe443a318c1e30ac218c42bf900e8c63053c1f787170d4618c41f786090b6e1fe403382310466434a3fcc06721c208bc86a46318c62401a2b0c1e3029e0fbc2b087f90c620fbc38b8f710d463ff48799007a2a23e6c1bbc37f06ed3ff6033823121d11fe606080b52361158606080b50ff1078e2e6901108e2053c1f783f5202644141e481e30ada491a0f1c5610b6e3ffc24d81e28ac301dc03e8fe7089640320f1c067200207640f180651ffa066c02d930f0e0a4d3c3958561202a088411682d92006490c80350158182171431286392029441680883f5029e404c351910aa023053c882806920164434351806721ce0fbc8088608a4870dac7cd5105a20a053a908c23f24211b8e3718698a46b01a403286690cba13da0a7c14f22970fbc86cc57f1ee1053e034814f09b6401487c83f521f5053e1f78067029e452c831414fa1b20fd40a79004a1b301a48ef806921b2417a900c66d0cc213da8fdc0c1004e504c95c806aa3c33f0c1fb8fb0a37722cc2d25149853208c47e94ef39de649f20a6c14d0046005c0c58118a22305ac8135073804a094412690731fd6094c7f7507384aa09648154717804e005c33a867307a9173638b857f222217348dd9073210a41941f88151229241da839c5770e2d412e232805b23c2412c03d828d0ed6) (q (ReplayFast.packedGroup 6 0x44fc86c812f00ce410481a923d045a415a094c0e3105a14842b884cf02521c7a0f0c12f07de05340f0813d21b2421a0f0c1e109fa078410b88290a06151c41641e1842e202409783ef074a0534071869d004e005c41b880b07aa148424c86970fe21fa43a188390fc63df441883db07f600ec0f0819b03323bca0f0c05b26821c3436690d900d2019c03291a703c215dc25984f68fc7085c41b8027002e0fbc40583d50932450434b87eb250619743f185bc9017085c097814d01c601a403284d709f220b491887eb0fe64e343b285710aa6066c38f854b0a7e13dc386868f25a2206c41c816126ee207a3f1c1fb1079126633b867b1efa20c2115d28b0d7d04be34e83f507de085c000812f04561c5c05a8027002e47ec85a8fc1101e12641e986bb0b6618640518ffa89330df48fd871700ce005c01286bb08aa186c7f68ff109321f8a115c12f0d3a0fd41f78717042e00048fd8581107608ac7fd882f08aa071c760422b8e2e1a8c89f822b0b661822115c6a323f6119405f80b500ce1aec3cb837903963b0419781851fda3fc418a90731fd2034c14382d3101608aa41dc58100020fbc34e83f50e2e085c013801707a20f4c28788cb10763fea465d1fb016a005c41780a3038e1864760483b87de009c00b83d3000247ec34e83f50e2e085c033913f0b661aec3cb83791d823fb47f5822d1fe104be34e8217029a000409784f907de1c5c0138017004a47ec85a8fc1101e0df435d883b07a6186c24c87fb07ea019c419483b87ea019c2d985b91067410c82c822d206d203e1c090b48f2f0ddc18d412f819a010404383f507de1c5c07180c1004e005c1e89141101e504c419883b0d46009c0609413086602fc05a85810aee3bfc1bc81cb02ea061404683150dea0b4c97d8797025e066c814483b87de1c5c1fa9141004e0304043880f2826005c1e888330866033403b8465017e02d4033805b004a410c2c085771dfe3f841bc819b039605d4197808d049a1bc441d904e90670fbc29086a11f821aea407c3ef091a009c00b83d12282116a3f1c22d1fd5195e32b865109ed1f0625c873b1e41178e84483f120f5158e03385e32079085e0a9800083b308bc8b441d58e2e3ed20b1c29900ce08c48d38fd10f7e4682094c54b11961c32023c66d060d00060a680010d3a0fbc0328047203a0fd486c8fc4808f0534000813d008e1a741f7905d07e243648314047808e00040a6813d1cd204ec0dc869d07de02fc05a90d920c611948338129118e072c2c0857720ca066c0b18433101e075435d91410b66143c30441d582ea019c81c805b004a06341978ff3049a033404689512091058e01380171d9904a60338001029a04f481c83ef21b2418c0ea902f03b2419c0238027002e085c0b183d30b6604a210bc001029a04f41f781b91cd2436483181d5205e019c81c821718d63e3a10bc4f92281058e000814d027a10cc40780e302761a7405f80b500b607340ba812908aa11247f99061019a02341c6816283ab00040a6813d07de419c3df81d509f2231a0eac01707de009c000814d027a419c2db83d3004a3e94000814d027a39a40dc8129002e009446882168253019c000814d027a40e4734813b037201947e081290d75011e0338001029a04f481c8e69027606e41f780bf016a01940208049008e3fcc82e902f0f82158c3d986bb20c616040e9812986ea0bf482d82d91329000634e814d07de019400b802510664074071914b20c60fc4232906720ba34940cd8e5120a2000402080471fe644f4817400183aa10cc000883307de0534032901d01c6452c831869d08ca0fc482e8d250336394482881290e1a1c24990906700ce40e473481b9016a016c3f191410f7e40bc0ec86cd071a41842258c6b1fe6033478a808e8fc7019480e80e3017e02d4267810b02ea13e427f81cc83ab20cc1f7814d00ca4074071914b20c61a7423283f120ba34940cd8e5120a204a4386870920ce39a40dc80bf016a009c00b83d107a6133c2d985b718d640bc023810b02ea075428881ca800304a4386870910661a748a5906307e241740a68065203a038c1f780770002203c7f984330fc53946032901d00ce40e40138017050e034c3db8fb7101e10cc1e84d259066452c831806700ca41942bb8497024e262c72888c305fa0ccc6924e51824e262c032901d00ce40e416c8d24825320cc8a59063029a019480e80e300ce40e4094871f20ca15dc24b81271316349677989908ac7030405a856290671a741fa806900ce452c8ad919723d608bc89f91728f17038c9a0471f83364d0234ec3ef018202d4034878b0d3a1c7c81888328e3f01a434e871f23c520ce9f591de8e3f01a434e878b00ce464c00b8025045e1c7c8b847e3816a009c00b80a107a205d4728469d8d3a1e2c7a787e3227e3492417c0bf016a005c0e581cd013e028422a88d08fc73d3c0348067234a08c48e4469d8f1601a41f7869d21b23de234ec14d01fe0fbc34e81e3248d1a763c580692296054c8f086fd017e02d42c0869d0d760de43f181ca8d3b1e2c0a6914b0d46054c34e813d106e3d3c00b802509f220a441c927d1a4a1fac2da87bd0426186441788c110651a7603480650d3a44da7bcd1fd07ee481a7a7c37d1f353b0605f80b502a642d40e58581031a1aea728c4cf02151f8e196832f016a) (ReplayFast.packedGroup 6 0x1a52888c33b1069250e4a188bea21b0a641b1510ba0fe4a8c33f51018a9e4402884c5410a9a3702883c5410a9a3062882c1052095440e2a085471c2144062a08547162943e62a0854d1b9143ce02b83d48cff18a433f86bea1e3080c91250eb8a8215342a38dbea1d31504873c5471c29437606a809ea1b3040c4fd50d18a8e2ae2397c72f0fd13a8e2e185bd079a3a8a7acc68f1eb142fe0438260a17704144e1491385a20b2c2698912a04b409490a508b8d7a2f82844c209210b0af4165507f8b1e18a43074f0b9e1617d283ed07d20fe2bdc2a48b08a0ff152c2a88db2a0fb15342a3854f15f541ee02780a0a0ef2c442a88dbaa0eb34dc2a88ad88e970cec3a550738742166a838c477085541961cd847f0855409615e9024a0c3164482ac68b0cdd414e23b84aea09b056c577504b9f1e1a5a824d41108ee117a41cc085006a046441c504381860d6281ac3cb1d353946728875aa0670cac4c0502981da0462813c33511e5408e000893092070004481501d867623ca496c0011259406e8bd85c2a033030c09c5017805e093a80ac0ff273140460aa8e8ca01f14fc6a4500d892e18fa252c4a50189402e08282cc8d8b19c436286baa0131a0419d86c0a00f03fc0aa818e9ffb0e84a084ffb8d1617d27fcc58f0cf6422a7fac4831fe93fde1d083950b7507de0fb81e90b793fd612780332821202633d880910cd3fce7d98fed9ca2200a7f4c3c110d105b60d380f302d93f860fd85c09fa703742574fd1a04a1a623a5c74b24d93f1e33c8808896b17dc25a4fc58f9a3f063ec863e9f6719fc7d94fb78b12203a7d8c6251c013ea693582d09f4b041c08289d09f3704e427b4f8f8be61faa7c6c4c90cdd1f3e2c487cf11813de6314921a9e9f04d4790c4c901f93c5e3b883629e2b007c10a4f0b8ca21aea784c105143d3c0e012824e930319c44c04f019d1a49bc9c247cf8f9e1852702c61f1c093bfe310822a9def0ce468c4ef58c42486a775c05708bd1f9e3f392149dc31d5c40286c091e723cc90a4ec1879a3a0e10685c09ca34ea493e4dad8c4a3c1a6d4c19f018936961e6845e9a4b041408389c8912300044484d218cf248924dbc6870cdd2136000884c934b3a0c752491f8002247a4d0c4970c8926562c888a492a307a410a4945a72e1b02473c68113491b3e0ca86ce800b0344002479587161e523c2c19b0f09008606880208b9b12342e648cb81b63482318c0430c6121760cb89b690af19d4473483d88e63c5a417c0df1df11b0e06686c289770a3c25d478d833a1e323acc0390eb10e9e23183a685af06ac16b47d1867649d23c0c0d90fa11de606487808007000c3bc481780f21a9c03e8f0324b63c0403d8ef70ffa3bd49408f0b0cc6196c40b481b8d4e05c401892bb018650440d4806a804f019401386a701825044033932500d509ae226826b103620bc051483b892210ac25f8839872a1372417c01d0499207e03c807b1d19206e05c824d006610aa40bc5c70bea215a409c20904bd203e10285a0901b00bc00d82149017079c11448099d061a5a3f1c66b0be11efe32287559dd61a6238bc66d060506be0d7856a8d3b077c4d045e38a82178a32bc3ad0b45178e2a7854d15f117361fa8f788b0f161c6d4861f1b59161e31286211b49158e6078d87020e2bba2b0c7750c8112de25f8538896306ac4b54075819a11a403a44998cde0e5c218c599006908ae33c822a874f0e2c21a841886f3174c24342df83de093216bc4810a6a15aa10bc21714f6081454542178402080c55241d98d1617aa0eac6250d82200c3aa877705c2192c2e541638cba19543318669029b07c4113412f839a23440e541298cf6161c4a286948003019409480010d3a0fbc033814d02c6406486c90b5025e0df4406901b227e07520b1c3ef018202d425783ef07e6058c1fa80650ca6019c097911f227244fc3519007223208b489141d5845a405a0b1c0650e2e3b820a6c57f0252058c032880d0d3a04bc0a6913f202d0536032812902c60fbc00086530d3a04bc38b880d0d4614140a6901b00ce08b480c416387de1a74094812f00ca000403383f52272447c35181d50a221efc0b141d582521a7403283f522720fbc09787170ca600040ea814d2245075609480650d3a0fd40338231223d058e1179118825f019440b83f307ea44ca094c0010d3a04bc1f983f50252452c90186a307de075403391a10006085c11891c5029b45443cb412f8252085c0a680010d3a058c2bf814d0d3a000410b812902c601a403285770cae1a74094814d0002085c0b18577025e41dc1f89084825f053434e8001042e04a40ec81630b02173407184f9025e47ec16f82d70d1e204c0e38f0885bf11c40cd85630d761e5c1bc84311d820a1c25b831500ee032c9a142d78d3a053409485630002085c0b184f9247a10c414383a7096e01dc06583db0d3a04a42b1819b029a038c2388001042e058c36982d70aee48d4097806900ce016c2f185f50b8e0b7c4d143db818218da1d3c0b5002e028c30c8277074e08b481941d982c6173409791fb03b107860c180a083b30fbc42e85810d76117c1bc8ec082c703fc1f7821d025f0fbc35190d90ac104a600081e10d4604bc1f78217029a436489f83db007604f40b184f9025212c49184163874a48f40b181d91fa10f6e1f7800103c2)))) (q (q (ReplayFast.packedGroup 6 0x14be9c687e50a5e0c92391c28f063e1c8a661cd27066a330a8e3c33906c1471696487712709415e82b91c507e6471a927c4cd02d2493c9f6d2df0a79493e29b8539085605a492753e982ce14e29e1c68d27be19ba63dd3c318f5414619c8c5aa05f00ec0394f87a0a240bc7c3914ea7cf08049c252f39aa20ce467e50e9a5e643a29f2c0b706ad139e5f7823f18a5137e26f84e724994f8e3478f8ca7bf0b149ef53e185d219ba9ebc4ef09c619ba828d3d720a14f7e1638034a7bb0c6c0dc53db834a4aaa63dccd3067e31ea9ecc5470a9236f29ebc233045a40e29ead067237e4f4e118919aa7a31a3c26482c70cdd4a263479288a79f33fc9c28c30a79b027422d53cb866a288a828d1851f0e41429e4c2c9072d4f1e02a811ea78b332419f8c70a7870cec19c8c68a78304dc75d40f181de03c433753bf8172030c0e953b98bee1a142f853b783460d5a1d1c4c707452286450927ca4c3087c9304fad85563eb29dac3391b594e9626685389d6f05a42668eb6906b0cd441a4dc789f2371a893d0f9224d498e3109262a37708244b751338d1617b2898d1bb0595407e899901f07ea44c29d1cc250a8630ea9cec00110d54e4e11d9392a73718845e7539594be150c5255393882218529c3c5890c1d4e0e2a0854d1b894dee10493799fa2192c2544fc18f7a3f029b9c54116f14dc6310934ca6df1b5c3cf4dc79b8e15042a18dba9b8f37b42a68dc6a6d7163c30853658a92375a9afc42300694d7629f8c368e4703943915019a62640629adc549184543c6345866f0863165c21843b9877213727e7c58921e112a625485a08b470e947e785a2a6af131c2cb9054a44738b42a38dfc83b319ac0ec44a98e6e12a23e0d2230d310a1614287c0a6a71a4c911d2231ea923162a08e0c8faf23143eb5351975615045cf534d855615862b08f54a1d343a46fc4e358c4238d29a5c5471bf5402e15e900aa693151c618480f9166203a9a2c6210d7e4c747aa5343840a2d42767cecf0c214cfe1558640a23f151c88f4ee19dc24cf62c48610a66308149985339a6723d5299dc6210c3e314299cc7450f854cce2a3853f1bcd4cc684288b31ea94cb6104932b9f9e3d52991d32306bd4c9e1b093258ee20b32341c547185912962c786830c3e087c2e5449f893e1292991c6e10ee54c7e15587bea63703740e980c309592dce1558b72a5271044949531389021242988c2a50c81268615289a0a61b131c3375307892a4c1615287bea607188494d4fe99fd23f1a980c411074a115a3cdc79b0a8e14fc61352ff81464be6028818ea5ef18d42dd52f58c424022979c53f0a8e37ba978c2a70c814bbe1e385bea5db37e42a68dd29c6b187c71a52eb8a8e152460b52e59852153460d4dd1a5ca3742974c6210d021afa972c54725c94b9e262866ea5cb15246dd4dd19bee15346e852df890210aa96ac5910b7d1e6e96a8c288147063c06a80a2826704cc3cd50eb8c4218fa7acc01d00660f426d9d0eb1b66152429f8db09b0b19cc7ac4d799af215246c252dd8a82151c6524da58c2e02646d252db8d021b02967c617003e02641e69048a56f4b3c95b52d9854a4a6a0eac68103a91b8e37184d4a5af0af433e82e0a5ab150461952cf8a8e150470952b7a56e37da964c2a106bd4af62a385411aa93d2e03f8085016602f47a548258002209295cc64d273d4ade29f8dec91471a4c45187f08127037404952b1892a125c60351b7a56246da95ac58f0c3e184285fd0bf08bd4ace24a863ea563152429f8c18a55b02cc05d81d29db701f476d5019a4b6124480c84f6a557063c06a81d29923152429f8c90a093412422e5281a5022eaa952c3a300694a8e1ca842aa1db1884876527f8966193493f51ed8c6647b2950cfab0d814a7610082ca9edb16542c88f6c8a4b18843f587e90f9a485c752852521d94a6e776927ca533189431f4fe9a4fa1fa490b85250cfd379630b8fe88afb15f493e4db39bca150c6d9528d81fe4e7a93fd27f09b94a2e652854319254a1e0fd932aa50b493410752818a862e4a937c2012109497692e85470a962c3a92ecdf50a9e2c92929d25324af151c29f8deaa4a7440c6fa4341841219e41a0520fa41e152c2a48b00a4970e5421752478cf219f46604341a4fa48943f5864b0681490e7c786989c2338442a4853f1b89384670885431b9d48c619986dea45b152c29f8b1aa41f373c2a88b24a3fb152429f8dc0a3f704043a551f9a3f2150c29f8dd0a3f3384c2a48dc6a3d3155c33f51e18d1a166433751d7a3ae384c2a28b26a3af14fc2a58b1ca36f306c8d8c543186546b68d68aa30a8a30ca8d6c53f0a962a826e4d1ad0a7e15246e44ca7995e14fc65351ad9ba6150c70a51a7a34e34ec2a18d54a34f14fc2a48d38a34b372c2a18e0ca3132b6c29f8adca30f01541e94fc79f8e41fa8becd6322f3152c572496f92de0b428b2cc4322bb152c554515ba2b62c0c2a48b26a2b715442a58dd0a29345242a4854b15f945468a58d3b0aa22b728a5c5490a962b5a8a4cdcb0aa22c828a2d1451ba6154459451458a92152c58251419c5e15246ec513fa27e306c2a88aa2a27f15242a58a9ca27b30742a88aa4a27712fc89ac05700a61372893cdef0a8636f2891cc9b0a7e327288fcb9d0a7e2e7a88cd1190a7e151458451199bca152c58346df8dbe) (q (ReplayFast.packedGroup 6 0x150456454859596520e2a78cf4a9035204680854b159552062a2853f1599226622f845b074a104444c5189a312152c2a28d54a8ff15242a88acc9d0718641e78e82a8fb0a0406b80a0a8f71654105863092f70ce44bd91c6a8f30eb445f54779d023f641fa8fc8a8eb05d4736547381a2033c7bd412d81c604b2a38cc3d04062d22a37c20504022edaa36c64b059551ae33986710c110c86190898aa8d3111c06c84770955519e22583d6a8cb114473c4e6d819a262c21c8e6ca8c74c84046543781a250daa30c9f9041229b2a2fcb11020a2aa2a2eca71020a313a194c2bf047e0ca2a2dc205114151668cd912b05b24752a2bc19f28954ce699c825a87b70a641ed54558cea48a2a29c2031ea9514607f883ea89f14f42588536a89b19bc2fa81f128991fbe00e87eea89b0bcc1125449840a4de2a23c6190b794f8e2498644a3170a9424987bea2af4f8c01a483389123bf2350c8330d4208c4117916a8d43455c119918a86df1a841b751cb88ca11a48e54e7183ce39c2a22c67528831a9c35d543fa7de0e54035543d867e0b0c19145c38c2e170aa1cc201040631229e4ce7d02314ee60178118a63b03a40b0528d9e460932901c81b00dd0f7e1c6846b07bd472601c8072a383104429b51bd82d644be00d912e864b0b0c192518d835605aa897c03107a544b601980312791447638e86f8a1ff16442fb85bc83df07bc11250b583424aaa7d5c44104c136b66d682ab1f551e8e20587a29ff30e8429e85390b7e1eae1ca92de85cb017c03082e4874319a429c853d07424b7a2aec55d02c24b443d54e8f8c4a225225cc6211f823d52187c625133e12e43de83330fb20c3a3c9c493075218fc3ba859e8e57343419f8cae8b932554199872a897336b498e899e8833188433c858f24fa486c115929b25b21fac3f8819d05560a7415687cd0ea61b8474788670c2217242e5929908da018c1c6821f0e0a07940b98ff90a5a10dc20c41e5863a07943c984b887b7162439b875707b616827e2cfc50c1d3a8604e8ea0a08b015c9fa4f838b8e478a783c19f02d5268e0f882289323066c3c5498b88d60e341ee436986ea0da435d497b92f61dba4bfc3c30c3221a24abc2c312ad25ee9c6938a92a7041c936494d82aa4dda418c3f3240519de034806700ca44bc88e85c7225904a641881290d0e13ec811412990621a2c000812909f624a2094c68f10622534000867709f622e415e8129251a078a094c00109f6016c0948549123104a61d28001079204a4493494d89f62242428c54b10a120c6345868f0d0e20c44d188ab12b2008c00b90230a1220dc08f810511a626cc05f806900ce23ec1ad9399067e1d1c87290ff242e171c78348319062016c2a388969063016c3478f830cee1a2c4a686970fd64a0c0008953125214248058830929b24944af8625112a2392492c54700b52436335865d0605230e15f864e913b4a0c15f927f0c9d0f6e99e81fb047609ea02dc3db00b521de10284a8905b1644034806727711cae14c838480b7016c4c580010a0e249202dc72b121a25fc4c8867b0d2a1fa490b87f10dc21d4c3f587cd25060004492806700ca3ecc3128dad033a0ccc96c887700b60cfc46182fd061222744169399270a041407f81fb040a25344bd83c3130b18641fc85c080b7016c4c286250cf6219c2c7861125324a6c23685cb03be4112486c06900ce26444868ffaa08b034c142490d8cf20004492806700d217bc2fc897b0b0a48944c28621253608cc11690448e572434155872b1322019c03485ef000224942fd898b253618844c2472b921a02d415c897f0e5646344c5867b0d2a1fc437090b4a31b0aac8e489910c4a1a8c8e0472b92fe02d415c8067121a0aac395918ca16b0aac0349439216a46f2a1cc5c70c8147260348067239a47242e3918aa2333c8c127400588ca0012880c09d1ca93b0688091189d73186c76046318c2e3ae2065c0cb0c61505e30c941699530364654523b80be48eaa1bc3f7007e01ca78bcf1727310ac615880c4a86b041c9cc5433857e50c6080939ea64b4c948e3542f849e0a02a16c339254150ae03f808508b950a604080850a79509e4cb8baf08ad509609a8302a7c74f7c9f154238cda0c02a10c65f0cc203f2a0fc593077a16eaa06d40d1a7215346a3541d8a82153449c541b8b8616f42c983d08bcb179433749fd867227f272fc5370a7a397c0d580c49af335e42a3854d1af5506634685f090c3218408992aca82f165410585bc83ef07dc127528f833e4a3aa0ac169021a063a986cf47249e00d2661ccc31aed3f367e686dea4631a3c9864133a46204ca12dc23f04b5503e2b28e90a20f441c6138543182d50362a085431a6d4db69b68416a80b0afca02540b8792117a8e2c201238950261de84c109b94f969f28d010a8633aa9f2c53f0a9233a29ecc25310f93e363458f8ca357068c9f281d2a2b30ce49644865a35621948ac52eda7b24bb29fac08527e94fe635393f8a80b0ce41925403882e4db4035540196ee151c5bd53ff8a9234da9fecbf118a231545a8858f047e18529fdc2ff02660c6a9fcd3df11a94e960b493a491ab131446a453b87fa14ea9fbc1a701e604e273ec02f1cf94fd61ca8034a7e710bc2c983950b81139e2738b4ea7e3183412152af806600bc353928f255e030c9f7d41300d5) (ReplayFast.packedGroup 6 0x530a098c009214e008c0148245214903de0118029277a031ca6b80c508f64292004c02f001242543968009212a003c847819b2982038407b86d300f61ff484b40f7805e03dc2e282268013003c847834b02ca428409890ab0b8e003c847819b2982038407b80090da5002e00594b4826352b484c800f211e066ca6080e1277a04c40d686d305a6091a0d6c02f00f6084a009c1ad002642620d6c1ad2156008c01493bd02620ffc0d690ab001e423c0c9807902ca428402f94c108c2120c23e870521464294994838d29660f72009c01306a752b484a41ad82ca428400990950b8e003c84793bd06a606b4a6480f72132091e16c909d048e426a0d6c013212a0b54007908f002642540d6909b05b242741a993bd048d06b60b281ad21410d4e0b290a108e6004c84a85c7001e423c0c980792982038416986d301ef0594850800f211e03840118029277a031ca6b80c5214a11ec23b90a70f0a428a009c15501ee003c0178013045103de01780f7295e089207bc00f02aa508401780f729ae53248529099044a2974163939081ef42a42ea80f702ca428485581ad88e6003c847807903260384a6086d282cb003c8478165035a42541a5d09b05b2427416993bd295a4264123c36b06a506b607b8165801e423ca6080e102ca1184242847f08f2429c85190a5033601f4a6b86d282cb059485294d51dce4faa0b2d4c529ae00c4a6a83ed0b8a1324007908f298203847458e890336119c36980790012424484a80f90bd103de017872c80270b1c790400fa9be4254007909d1fce08c484d81ad2131003e079909101c200bc009824725c6003c24484830696429a007c24725c603cc848819501c200c401780f702ca428c1279249212e148c007416581e642440ca824725c60384017824f212e0c7c295816481ef03cc848803101ee091c97180e1005e429c16d834ba146217418f821285b714e4a084247802604c40799091032a537c84a806100f203dc07a94c10062104c12390a705b6119427a90a085b700c407a80f7002603cc848819500f25304a6f909500c204c4209802900464ef412390a7214a0d2c16ad4ad2131091e7458e8908ce11c485085dd297e121a098c02300524ef406394d7018a11f4852401381e64244a6f9095004600a49de90ab0026031ca6b80c5214a11e423d84772142429c85185310261084e127909682633c6c38d878c802742ac0799091032a537c84a806100f2530410984f1274e4c3c36c9309026213b485085c7107a0f8c0098391071e088416d82d52136193c7f387e900e21a4c85486a314e1084e34590ab01e642440ca94df212a018403c80f701ea53040708031003600bc7458e890cde1644127909703be0c7c39c84bb048e094430690a309e2104c97181650426148c84992490406429c35e8d1a89e303d4079847508e6429c27890a08e7301e4a6080e10e724c549718eb302ca11cc23785232142496c85154dfa962537a2f4c5e10bd219baa70c02f044d537e0178224a983537c017822529be5304855829729855306a6f802f2982089a2f2c5df0bc9537e84a828d202e425aa6ec469052e4c3aa6dc149266952d684e94b5262d53662e283e0a7e30a449f8523ba4760f72a67d4cf1fcd535e0688fe6a9ab101c85454d387e223d29ded3bd1fcd53461189094a77b4ef484a94cf8462533684c94cba47a426aa64c0cf1fcd530ea57909ca77b530c9de90aaa98f11cc85553bda77a42a238dc71b0f0d531627290a6a987426c85480c3016e48f484c863d214a4d3e20693ea8e5b0b4c112400f863e0592005c19900be0b64004930f0da64d3c007822080130024005872ca983175485454b9a9723f9aa5fc403214952f684d87ed212552ee03d828f261d3b5e1cb8ed6a97308cc84c54b784663f9aa5ac36b213552ce1fa8fe6a9630bbc84d54af85d6426aa56c2311fcd52ae1199092a953052c84d54a78c7a42aa200c40106f15296964877125393bde77b8d6aa79727f49e58a3293fb27f45064cc398f6330aa51d2151971528663a833f1999527e284831a94af3e9452b49b99372527c542810514f5527e0808103168926e64eb89b9020e274a73bce6f28ce39da154c6730551527602b83d6a8cf01443398675072a519aa4dc7b7247600441ee50d9a2ea466c117906693fb27f44ff4fa59f4a4364555541d97b62d6c1048caea1870ce419d8c62a16303e40b550518676414283ccca319fe0cd46a9505587ea0fc483c49658a9e15446db494b897a415247cc6171295022611f808500fe020c0408089218642c420a815b11f1252e1e4942a91d723ac471841511f125067a389399296250429f89389297150c2a48964926f50744a58543126d14ee35380bd01760214040853aa93301fc04186b10d660a02914c61b24514c9609e90f6a1cb0afc9925047842a09e27f8c13d21c93fbe3398feb8c3223427a5c6171e960f04a1549839fde260c7f582531fe1260e12a825720591f8e33087e292db260c29f896ca057136c1ea4fef9fde40ac12c90469d47185c7514f8f840a3e3c93e54978c424b62a4ac03300620b22781c6170b750fe61e483f90c61157e1408f030abd524ea498acd0a8e2b22a49c54b2923153c67b548f8062132c8c6c53d231a14daa46cd490a962b62a45cb110a8e2c9aa44c54b0a8e2c2aa43d4850a8a))) (q (ReplayFast.packedGroup 6 0x397e06f92ee9cb71194a6945978d16165a62ac26924f1314e0d094da989b03248e440a183120282623c0d928c931062628e5e986f0caca174c2d8036493a46ac6a711a930862c98f6c98030b148f0439d87260e7426e4bed88f2092a5eec0d51cf1078606a81e09363014c93d471780a20e5422583d2869b0a5c1a6436786ce26c232fc65f0e2d2d367d091de919f045c08884308947185c25183c108ad216e467927c8d071a0c42d8c5518a6300434c87f50ece4e42553d0651d2922a614c848d0c89229e2ce860090b74eec620885b0d4e4d7242dcb4d0d06314c6238aa718424eec62088a71152315442d927d0fd64e345f68c4d186e396c26293a50a72108c0aa937717ba151c6168675206a4f7c8784c4da77614fc6204b4da6be48fc3418c53189a30846238aa70d623154319862523e24b643008607169a1034750535f870248fe3418c53189a311c5538c21065a3154319862525b22d3430d86bb0ce618047f14c2198424eec2a48c40988f4eec2a58c4093ef089c78e85950b79259e2aa826084430a54110485b8aa6259a2fdc5fb10b5259e62a93bb1882229c45489f7188e19cc3418c531fe631342c885490a8e14fc2a58c21185a30dc5538617222612f49de86a712ce044427284df26be425a608c59126d217aa341d3bb188213f434149f78b3a4eec62093cb185a13ec2a58aa709fe27dc27e8c1100e24eec620849718a6182498f90871802070c91f41f9844607e29e5d3bb0a8e3102776ceed0d294ef62c88630a7774eec27c8c2ca77731542818c530cf21a4c3fa87670a9e2a9c0e38c012723471c5f6536b8bee2112167c5a111660b3a9b3c6210c4a391a9a7ce490c3e392a991c61708460eec22e52ef88fa12ba970c0f91e0d4ad61828138a54b354c0838ae6a51315a49f452498b32093a7e0c6211f8222fa3ebc7d70c7d40ae02a902aa36b036c0e951afa92a0e7a167c2bf059d46a626d93c692df08144b74a818a962a020a6c14d060545b62a984b6a2c3152c54251318a922e3a88fc56d223d44a616187e4a22f01141d8911d011943ee10490c98f7a4a0ca3685a0a18b49f4854d0a90fe942e619c90a71de542ae40390a98ece471a853c5531d2205544bd50a58c524daa851d14f22da0b6488b50a183e20b2284fccff213b151c68a509b99fa151c6895099881a129a84bc11709b64a9284ac3092511424e080810515b1424615f9130a11f0f042e147d589021f520b8c16b02e206ac29b4fe7810e09544324f5d980e0eb460440a581aa0292790c621267902ae3c186e907ba02ac0394f1b866a0cfc69a4ee388da3b8a77dc053009e063a0e8c0b301760742773c23f25693b5e3088f5d0645028606a804d01413a2e2fa8e898c3a08aa528ce970b7d283e8d49181045e42321e5c3cb09b927f62c885f925dd263e33c898e901f203c16545978b2e0fa42f5498f9022385242ed1d5236a0c7c8a348118cf230ec33c86990fd64a0c27c8def102204140838a6103822c7a41ec07120cd1fb699186408fab0e54a0847b58062007c08c478d8f0a2c1c0808c268f0b040c0828aa08e7302142408efa801f003c86490b904a64312396c6b10d720e1238dc4a308bd1b7689490fb027a418a369c32d02d5171e15f8209065208fc4098177059d14d615e94308a57187c31f44f18c3217021a7d43d26ee090c1a7816089770e942089100890f08fca1e448586764b22213c23307f510163da805a8803522c2a7854b1bed0ffe01a84c307710e4606c809e871f19d435d43538c364f321a5c66b0cba0bfa178c467033a1daa123c44b2495052e4fe93cb06760cfc507400f801e46bc12b916a801f096412a91608013003c06d909900120a2484e8287212a52dca5e4009848e42647f38231212a091c84c80091fce052ca5542478012003c06f824721490b562038378848f091c85084672989091e00784651dcd052e0f38227215229442ea94c72141002600494cf212a52bc0078fe70fba424c119814a8013003c0a580091fce08cc11882472126079c84a42479fce08c4112909480134274a679095001e00240a5c0db21310026004807b212e003c77390a9048e3cc2004c14b211e066400780c71fce0174987930905aa532c0049099213e08cc854909314a23c7485085c502c90b56773800e80133f9c00780b5016600247458e892996426484d82e705e252ac0f38ed68297003c06d909906a600249de94a9296204e2007d4cd06a6019ca6694c91fce01749de814b214a4b84851807d05aa4284235838d0466003c849909b21563c743f687dd05de0a2c2e2909d211e066436e42d58296429403393bd08f2031401690a90bb610145d7414ba15253340a582478baa529a0a5d4cd0296089a109c4ab084e12ba0d6c1ef0fba0a020b2c46507e21f520a5c29903ce52e48494131829604e427184ef27c1003e7f3800f213242a423e93bb29a103de06e847d269d004e1c98400801f42a423e8e8b1d12037c20684ab2136037c52e83770c360ada005c0df26cd002601881652142004c848800908c211c423590a7214614d4a084009801642ac09890950012429c011802910660b52005c009214e06b484c800f211e04c484a80f72982059485085c7001506b61a9813182620594850800f211e03840178fe707ea53842e283e10f0e494411282d3131e) (q (ReplayFast.packedGroup 6 0x175c61847658eca253493d81051ca22c4a258c31502d61404197940f1cae12c43e8894d9bf22aaa3e8c32f02d6503c0aa83151cae13e428084b10aca1adc3e8883f15a91f4693e93af1ca21fac32682bb057a2b2456287a509aa2ab41d5868f11aa2654567476593a226ec72889be8c53153c4f644b189f212c42eb85dd8a9e30c22ebd0c5277512c627c8565098a153c258927d218a1d2c9d787f518be0aec3b3868f1d760d84452833325b112c641f8cfe862b0cbca54816b09f21414280940f1cae159419584c5215a0c543478ebb114a0c6c25845718ae2517c0818101185d12c672b92e1211d0c5608e8355062a31ec87b84b10ae329544e7810713f112c687b8e57224a04f482d416b86560cbca54816b0d1e12c42eb85dd0ae218a42a590c5203a2ab2314c5710bba0cac19794a902d61a3c25885d7152e25342a58aae8ae31774195832f295205ac34784b10bae1a2c31485711abe33347478c748c531774195832f295205ac34784b10bae1a2c3b245718c5215c456646298c52318c8fd84ff143118a6872817912f51776195832f295205ac34784b10bae177468a8d65204e32d22eec32b065e5194195832f295205ac34784b10bae17742a594ad15a91776a32854b11e62b022ebd2790bae310c5938d63196647ec2ee45d7a2ba45e42a58629214e2b4a258d4a906560cbc25893e90bae152c2008547159242e456c45d78a96175a3b2cc3f17d63a3c5ed44b1865e12c4a488acc896305ac34794a9065e1a2c9f484b10a9e2c9c2b8cb231d1e2ae2258c16b0d1e52a4197868b27d237dc6f98e8f193910162a38d5282d70cbc20293e9080a13140b585390aa63d0ca54832b065e49e427f84b12796152c68a8a6b020220fa258c411098a2ca45558ad515ce15245828b37096203fc26e9113074a448459744b1a7323c5c43c874d0e9e191c3ab87650c1e18f42b8440582d652a4195832f096210148be462995a61f4455f44058c521ab435b832f2952273426285390aa63d0ca1491c909fe10148ad84231456310c5938a6902024392515c3390822152c5548b35057e1f44993910b157e03fc59983cb180220e49ef80fc8c5352a4197840089630cac19784b1272228ac258832b065e18a454bc54b158518a651584b1098a05ac7a1832b065e2a5c07f84dd239213ec1ca854b229621341e584c50a72154ca1486b7129a2abc9ef93f90c5203f42184a97945612c4195832f2762152c54c4a2b896219e4195832f15ba33345fd82bf286228ac2b4c4ff272112c6262816b0a72154c19584b11fda12c419790c50a962a5a258c32b065e12c42a585472172508456444b1898a05ac29c8553249e13140b585390aa63bfc688416b865e05540b58553096249a42b4867906560cbc563854b0a9e154488a8eab199a352415f84ff286228aa88ac32b1fdb3fb491f4eab8cf2131488a949319d6137488983a51d56250c6884ac7958e2a8c5668add222b42bc9cb9404958f19e42628549158e2b5c9c884dd22260e9456f894315c52b1e5638df9a18a2a5a563c5490cf2131485c9493158e137488983a5159e250c5684569a4d21adc35684c5065e05ac2b490b10cde1614258832b228a37e459485471626137488983a5222a2cba6fcc54b0a9e37e4a10c4ff039d49a619794a924d249e659c854b1c7549a6197815529520cac4e6917d12f64592856cb390a9e382a0b5c32f02d6142419581cea11733ac2a58ac6939b344c2a58ad282d70cbc72b88a502d6131427b832b2116273496c508b898a0cbc72b84f70a6e41940b586b70d5a2294600839b00d250a485880f927be42b405b809b2116131427b853708fe12ba2ebcaa90bae2aaa845c32b0d72422a847c6b70d5a49e2845c45f0572411413c416b833e05aa755cd0d1aba394471745dd89fe29a22ebc54b152e431454c416b898a14dc1978e5709ee52a419586b70d5a42c40b5866f20ca3aac84788a50bae17742f4835524d20c4c8f891ef28b2422a934c35506264752847c407211d3aae195832f1d56073a847c3e50806423c9344eab86560cbc7558155295213fc9c8840129263944a104eab899e1314197815529520caca4984cf0a9e3aac20085471ca22ca2a56c339066a2b02755cae51d562abaa55c54f0a8e2a8a614ca9f0a9630a29f0d3e1272152a6195832f0a16140c0e754a78cd60532a47c54b1555523615f948b840a4caaa36c2bf265551962a58ae6a7d34fa4a10cb130a9637e29f4c54f0a8e2ca29f0c33929254f3655593cb8a9631129ddc54f17cd4e46a46854f0a8e2b72847c6b70d5a1acc35c83c1211e09d422f535f867236b2314cae715c618a4570535d87421702728ce5128094b6635b86ad0bd20c1a952cb210a9e37c24a6c681067e3bcc34b85530fd63a449c6894c9d5719f434b88790fd61fa4952938d242e0cfc9bb8eab24e949ee93d8ac9020a26fa93dc10702022852855d27b0d051f4685587d0a4f72b440838cfaa4f317a4181429385260a3c8c146298c5208aa927c3391de506a60d490b0a47f2fac5fd90af18894786783940ea39313a472b8e909f4337fc2a78b2e9d57055475546598cc219647d050ad8cc23e86333866d22313db619f92749d43043c08a8034869b06741a6494b8cea252a211c423291d285e0d28a16985b00bc6164e7988d642b25f6c40317d9) (ReplayFast.packedGroup 6 0x11e0828878804b005c4128505004a005c02d8547123d009600b84ff1049005e27d8016804708b472e4017802e140402d854710a1005e18681bf0a02016c7bf80170a02016c186806700ca240c4af88e524fa1fac94180231de6239c19988bd0a920bf449a837d0702009444b88c7057e4a7443840239206257c02380231179011e186806900ce01942a9865f0d1e3aec1b680468047140402d855300d201942ab8023067e23a4262812909ed008e280805b0aae154c05f82d306b6005c03480672436187401188e91d2248d470e8ffb11e2087c33b8ff12075008e280805b002e155c90a87e924e2154c05f82d306b619f416182e300463e0c70e92351d2221da011c2d31ed20c3200bc30d037e142c1be838112b220dc0118017023e009445581050a0d142e186806700ca142c46982fd06e20dd40128f868a1723ec4d9830d004e02fc05a806700ca0b4c19f835b1f12463c82d822f0462428c7a98872804b005c012850b041d21de03480671d1e0cfc4b4868b2439141e033850710ee4004116900290ef08bc11990e09053162443b450b861a0cac0138017004a399c79f450780ce434c7ff823121a9049e000806900ca049c09485530a0e13dc48f84c50a822482186c50b061a4e3c01280171052019c05a82b3041e1a82414c30d0a16236418d830d004e02fc05a81d31052072a46cc067016a0ae47ba86a09117187c978429f853e1a8a416c61928a91e162b288a48d4719ec46c430d8a12000405a802511220c340fd8201040a21ac49386190572093c85b430d8a161a8c448830d204600043c2882d125223b43f59283270a2372416c0010d1a3df4a2489268f0b222c28586a311220c34811860705561a347e8806700ca0aec3248fcc8d470004284878512621a8c05a8067105a0ae4350482d800222e444882bd1116005c01281fb042a42144168747125249c493089328d471a8c28548d98c3e3bb2463c32f013a186c1414829865e186436240a9815201ca3c2c7850a17231c488850b11b220a2285c5090a15244628589038a022492463c50b0a02231a46cc4fb0a15197e034806700ca197c75d450b8a16408c44580011206236445c490380ce019417e833312c5236644892150fea1d9c812836303f60a6482a450b816a02fc285850303a5222e481888b0a0e2452445c88b2102244474480b500ce0ae44768f870fd607ec941938511b142068408e89016a019c15c93d4a10302d400b80250bf20ae410a8e8920ab019c7c34e899206141ca4f483180d2019c7448ffa8e8b015497c45c78f761f0c99b87450ea2171a2e6c5cd210e20c490345cd8b9a415484047638c2e0f243b1511581f6028a311c623091e18fa728ce510c7d442e21c8778a1ef1ff413c50b9a8de51c285bc4b104f536a60408da8a167094c85950ad8a9a35fa006d49b001a48ea65fc4630872127465f808ea14f130c26e508f8712423a849d23122ad423e0318473261541de353866f099713342658034a0b31a543f587cd1dda094c3084fed809e08520a8c1511f4b136c08e424383be0a341214fa3a0b218f484345738ae6129a7c1d32520b53d0e04192448baf02dc06184ae85f30be42eb8ad49d57457c85b825522d1394621a860e9bf3485490c90089bef48148dc860d23fd24ee49d82629abf080c9a14d258aa215345754c7ba3e23e0c8cd4b03a0ee153c2a68b0297d3068409c4b2981be12ba593d367269d235e73c88d713150c4618882389613027430d904895bb1ed441d4adb83f64e12556c2052121271e0aa93ac89630cbc0b5c16b0962271ca5491d693930cd493949c7955a272441f89c6959312543224ac78c923e8a561d05119c92ab6197816b096246b24e4c4b102d60cbc8d684b102d60cac19789c923112a5e2fc921e949f164427849c98962272427f816b065e3b024e4c9c702d60cbc4e48a4f218a14fc58f4a6b8a922bfa527c54b139312c40b5832f149e29642a289c8949f12c41978d2501fe05ac0808b09162a12f426e8a4f16420f2452bc54315f5293e4e382bf040a3f42515cac5020228424e3c16b065e12c4a4045dd8bba2aaa42dc54f15750d8642d8360938b3e9452b8b13020230c24ddc54f137526fe52a854f139d26562a08b1c92f7150c58247d18fa225362a78541163d1f466f7854516251f1ea0b92f68f1b2b6c2a78d46862b0c542a785451a8d1e16348831289631414258476580ae16dc3e342f985f2175ea568ae7067e2aba258c16b065e140c27c84b10bae1d94314878d0f0a271c2a089c48f1b2c742a08b108f0b521c33c86970fd64a0c9cc8e51249e149c3c647658bae12c428184f902d60cbc3b287850fa215045f447d18a8a431461c4785985e43145f347658eca040487294868ecb1d942b8810724f639440ad8a4e8ecb153c52a93b11429175e27c816b0bae153c2a28dee8baf13e40b5832f0bae18a65508541153d175e281832f09f205ac589856d0a822c744e38acb131e1e1443c44b189f2140c0b5832f065612c418a84f90bad12c6195832f0c520c5656d854115b105ae197832b295205ac27c831509621d945738ae515862a644e082bf21264eba3b2c4f90bae18a62a78a2917ee33246a881012761175e2a78d52896314140b5431582d6141427c940f02aa0cbc18a84b10eca175c3148a571ca249ea2ebc1030202)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x152c5354e1d89ae19ba6dbd07b04fd36a631a8856860719ac32e89f70605364693e87f50ece1fac9c6833911424f641a14d8f8a9a2bfa6c1c5470a9236da6bdcf2304f5335e2a88db4998b12f427b4c87896e12045764c838a9a37c2636c4c52511310676391bd096d2bb625f944e95d34c24a5d4add8cea1a9c25f866e958b05bc9b64ac38a923112186c675061a2092528c66d05ee13da51dc4b1050126ce13d8fed04fd26c62a085471a0125a62a88543160d178633485e109ed258e2088e948ee34e143b88342878b088ca0c43b58cea1a9c25f8c0109ba0f141df83b5185a00d24afd035022200d2499c5490a8e36d2498c28905e124a62a58c0c922b32142a38c80917b131c4194791857a4a1a1a7c09707a50b8e27f831685c31884959428d8a9e32020efcaf3017f152c0ef406580ca02fc6d08c8b1b5e304c671828d1b2605e43a38fd682f30cfc90b933724ea154c0bc8324851b14fc0efc4f91b3505e60aa84b6817f02fc032828d05c20b8c161834f067e3bcc2a989310fd64e341928155096e4a0c16181df0a8a05e41668c0a869f19f457a8c15273e152c0808d9d0a22290a171c28d191a2f4c55893b1123204042888a0085c3368c6438c0f067e1e44779815522da24ca146cc5b17ca19f415e939f122a144451540bf80ca05d414680bf117a24a44af81df867e0b0c33e8931112a3bcc3f587e90c4e154c9c6921724e250f49bb82e305c205540cb80e903be0d3a4afd449182924a64d98c8c91e7152464248bd9b46321c607833f0f223bcc0aa8553096e071c6c7853f1b2d02fe05f8cdc86c3336c2a48cd4851b01940ba8929117a24c43f587e9271a485c938895f06c219f4161832506460b8c1708155051a064c07481df11e63bcc2a9834f896e3bcc192867d12aa149c6058341069d23ce4798d3492bf24c43f492711252316c5f28cc50cfa4de449ed2d7045a1b7a032c06519c6322c6d7833f0d02362c4b18d9312be1d7c49e49638a82362a49ac179276107fe083939e80cb24d44b1817500ca36346c38c8118120cfc93e879126f20d049d888951de61fac0cb852703fe03943138621271a0d3a032c963136228ec0328969067e19e493e8ef30fd6154c9c6937702aa14e425991290b12516c3414a3b9362258c4b489b3a8b62f4a4d8c96312d2303c9d888bd020a25de0df8a3a92d3323460a867d05864e7c0828547148607046ce496399ae316c5f28ce50d020af42a7939f0a8e2b140828cdb038228424afc80712aa36aa49ed37702aa151ca078d9a926b24d449e867924fa1fa490b895f19020cfc4aa8d8892bf256419f927d0fd2485c33c89550a9e2bc24acc54f156124f66c6854f15e924d666b854f158924b6310806680cb24b4032893d067e24d46c6493d8cfa1a4c3f5938d064a24f46c68d8311cf149c473493d8cfa1a4c3f49217126a15044aa8d90926b15046ca4933a09a363a498c69524fa19f4646492d990215046414361991a322c1b08c6c925324a463689291e363312494cac3066a4144646492795ba4b7a492c27f249a3fb22e7c39f0b9d248633a9226923f1eec39a933c92332ac42a58c84922b2b142a58cda922303f41e5803492072ac42a28c8291f723ec2a8854b1af523ee576854915d123c605c80c3039523b615f932c887710ec4768439086a432a476d1d9087e433221dd0cf23ca10ec8ed48e9a51e063a454c8a92181239684281fb11b1237689683d291b3443446348d3859a233e6068549180d1f063e0868280d30cbc03448bd99ba36846969027190d22e69fb90b49157301c2a18c0a912f040c85d40018002429a448c0011e8521de0008da890e7000483b44cb8002132a438c001212521ae00089b090a3000475047c780021f1a426c001119d20e60009096906f0004528473980021ce2218c001086120ce00090f090630004822400b8002002a1ffc00107fd209600093c28f73000474b42b180020ac23d6c00110651e8e000930c8f2b0004620467780024fd232fc00127f118d600093de893f000424f450b80023a8a283c0011071126600084988987000431a43db80023bf21d7c0011e090dfe00087ac848b0004122435b800225da062c001018900d60008034861b00042614103820e040c4f441298f2a18fa093c101075d047e0fd8f5481830d7c11d8299105502fea248be4816b186c81940698c36027414040678dc20f6c320406599ae150466c405b833e06040e5402785d607ba000c0270a060002013c00109fa049a012c3f32341005e1c483b08003005c811802500b6005c000891f061a153c0e3884c804b009400b800102761ee2000c001002e019445c92150fd64a0c013939d24de2242013c0250002005c03288b909f2016c33e80c1016a009c257854912320f24860884d0a6a2242013c0170002249c27c8069061a0cac03288b9242a1fac3de867d0c12009c0fd9225133e161449e8928804f0c34013806721b21a841bf838e80d3016c000801700ca22e433e8f710c3618644968919124e18249a9849503f63e5a032c017004a02fc000806900ca12f475d8553023e0ccc7798932823f009400080170d1e237403280bf00d212f475d806705fa0c1c15d866b1122154c25e8001002e24cc41888a128b64ebc0fd8201124e03fc26e886b0f46511a05fc001123e237449988910cf2) (ReplayFast.packedGroup 6 0x31dc34c87e9242e1fc437087430fd64a0c45b88b517a21b7c63e86791dea188498190ed0512067431f82ad08ce4e9c10c834927324e1402380ff03f634d463846df8296055c63b86990fd631d436f854718e11b7e63a8bd12506152429f8c6f18e60f2462c90151d8d055e4148bd082971b7c0a5815722d22702513c1fb01fe0fe24e0c9c10aa2289c2a78a28944f289c4f34a4d89f2073a519d26f15251b7e8b4814b039e13e433e86930fd64a0c36f888922ad1b7e56c900b1531053e2c8894a8297055c33e86930fd64a0c0a7814b1bf21b7c4f1926f13f51b7e6fc867d0d261fd43b387f10ea61fac94184a5263e29cc36f8a430926293447289fa8dbf25fc36f89fa8297053c519814b1de924f62db90c090eb19f449e9084829f19f434987eb271a4a0c86a8be31bf2053c43a8df916a248445f84875a01608de9378ba8829f2f8c6fc90d502ae19f434987f10dc21d4c15584a5263e190430e86df091a19f434982ab0fd2485c3f882dd1b8216443458875182a01c42498237184a086c86085f5074a0f640a746df855619f434987f50ece1fac94188e519321b7a5f1d1bd180a3bd419f8be2a37b435433e86930fd64a0c8058d53278a3bd28dcd317118d21d62fc8874a1ab45a486a51a58926233a8d0d08503f60cbc30c91a106c5435627c90d49a6b0fe4286869106320cbc30c8985074a34d498191a185323e1c0f7827a9a6b34d46a2917980e2124c1fd50d58d22055c33e86930fe21b843a987eb2506129486a8bfb17fe3d0c6f28bf3201a188460250d5863249bc936908501fe07ec1fc91a70d4e30b476383c3094e31b43658139105a1b745bd849516e9055e0ab91790cfa1a4c3fa87671faa43520abd16922f219f434987eb0f7a3d540ab820517ee23042808f88a2fb1034304517989f2055e0ab81cea2db13ec304415782ae45a633e869322bb1fd488fc7671fa9055e33e86930fd61ef43488319223e055c7c486091079447e5168fb713cd055e27d867d0d261fac3de9283223e1f340ab90d5a1aa352a0abcf0302ad455e2a78bf6a2970fe43189129822e04443dc512587f218c408b811111f21ee2891d0c10cee0d4a0abc5890cfa055c7a1511fa23e2df49378bfca23f3d5488ac20504062cfa454c8a9118d44362a3941ca04f2cdc4448a76a03b36e42a48df4a00713e4813901d200525ee2a2897aa213125c5c9510396ee35347738cc8a1e3125c29550e18a8e34ea747ce8f1889435633e86930fd64a0c516900b17f9434e6a58b7721122fda868c3f320cd433e6dc85431bd5225e5eb8c9f26f62d62081c103112e2a6a781d3530b12250c57dc1fb074a4332513d0250fce14d40fd80ff07f2289a57ccafb15f1178632e85e094a31984528450b8982142a50bc0dd142d30b60188c2c8983164c78143b989820ee27f3c6ad0d5650ba41cc4d9107115760cb855c8a6b19f429a428f85323f9a0f2c28f03c9433603493932201432e19a8b6ca177124c9094a07940e040455d50b7803e026c02a9048990f47f48d24aed95da10ac061896b190d42d693e892d0fe131060618c40a14f16244a184d10c9d3dc63538f471ee138e671c85471c11428e6ff85471c5d1f56035925b0faa13da64dcc9b0a9e150455b4c9b9936151455a5097993e151c6575093a4ee2eda840c3391de941d678d9075220608fc4d85075a0ea08fc67accf50a7e33da83bd2dd224537c69998df0a0eb495c6fa45c98c421f6440085c90c814156568854f19f541465ac854f14f937166e28b1b0a862c026e2c5450aa23712822c6ab0cde03c488a4f7599422f5c5ac832918bd3a1e19f89549bf318846fc4dc18d062ffc97a8c508d671ac4359827a84db09b4743413f9eea15446e04125824a04fa6f9c0ff1d8d363e2a28db0961b2c342a3854f16452c366f9854b16192bee29f8afa92cb41144b28d8ea09b413454f854d153941362a78551182d3ffe7ff8b0f0a9a2c027ffc54f0aa236e264acc950aa22aea74acdfb0a9e2caa43ad417044a21d26dad1091b6a150c6f34cd79aba151c6a54b0b9ffe2c2a641c6691d2a1ee2499c9331906372a585ccd7161541164b28b0ca0772acc812913ea0472e6c2a48bbea00734542a48cf2a0034bac9724c99a0f2153464c8d45066a33ca64ecdd90a9a37fa589cb131926153464e4c8f9962151c6504b138a92151c6474405880a3592559cab30a9615446494b05a0022c4c2a68b04a003153c2a88dbc95af41d42a7854d15ad3d4e7a98c9d0a962ad27ffc54f0a9a2bf27f8c33f14f92ace559854915713f5e7eb8c8f0aa22ad27ebc54f0a9a2aca43ac68b10e93f36a4492a49c1f150c2a48e0e9b6f36dc13d4f9781aa09fa7c4c69100c9258e8768ea50aa6258a7c1caf50aa236027bfc61b071d3df62c8895c9eeb2c5c2a18afc9b8315146e04f71898a20ca7a9c54f21a13d0e5fd854917e9387633985b11c393cfe1978f569e37447c9a84f0387763c0a614d4ab18513c160888117106d3a5e1de8e9692bb0f2478147a38ce623542ca87a28c2708fc194895d0c253bf636492269de7132c29b4d839b0637342a68df29d47154c8e04ea18d4e3d5a3e3c6190f8d1fde348852086cb0d943fb4e978b220f3c1864e539ca64bba562cac500d53a5608884dc9d1f2fac19c8bfa9d1304d41834a6b94d62c8c2a88dcc94d7)) (q (ReplayFast.packedGroup 6 0x1aac035943f17b131ce30482a298e317fc55c4c6f8c6631ba497c92f18fd31be2c391f091bf182446f4c618d1610c42fa4aa789ca2a9a62cd019006210ba5bdcc5916f60fcc1fb91f698b347d483583f523e522f67c688bd0069309e1f580c4952b1a2c54a84f69307260c61383f707ea470c1199176984f260c82b82331d55122e1f5848a980b35fc24a8d9a946b28d424a8a3896f741b41f8906e948b125c2498a44925f12546424425884a0312436c86d20711fe680f8b7b0ff24082491c0b50c11237e57b806490db464c1fa9196909f01541ea4089925e246c46f886d109e02244914b7fa29e42f412b9182804b00945bf4bd988be124208dc031003e046a5bfd041207a0fc481f4025804a0fdc1fa919e804b00948d14009807600e40044b7b87ee0fcc89b4b4da106413c306908c95f73e8c8464af7a3d6419c1fb91dc8faf18843eb4a99969a2a648a9906295cf0f242534ad98c2e0e3a55cd06723d60fd48f14ab78926125c64949958a9e265254cd03107e2417254ad3692899295e3dc8da8945f0f3c08b8ec6945323e41e48c82944f1cbc34a400180020fe24ffce0f1b8614fc6e640d98a92150c2a88b14800323e41e4861728124124027800128f6027c05c80d9282249924b4c9691b1e2bda4e0ca850aa22e3a314c6290a9e151461349158f7a1f3445f9301270d22d625f88b5072a14f2482c54514ad22a62118634912f3b5421888248cff446403443ada0fe3a8c33f41ff9a760eb46a440b183fe02c44ff414b829607040ff80b1029613fc64743378b0a3f82103cca30a9e2b02058c14b0a0a02c2089c2ab2535042e5ac854716b502c6085890503fe1a643f59283022602c41038547112d081e5eb938518bd02c60ff89050216044c7a9814b066e41dc29181750d321fac9c69283027602c42a38bdb04022d6a058cb5918e22f5c62f8f75040e0afc9cc823f064603940584337a0ee3d4c197809d1e964c8c19b820d0416505401a43379ea61a643fa87670fe21b8446388a905320f043df8915092e0d8c63a411383fe1a643f5928302960f24089810f03f60cdc5ed8ab92486151407f8ec719490cde2a5853f152a2adc08acdf32485043e47c83f90c62043c08a87b882270f2408983f91d8e07ec19b853f112f2f6c9c28c62866f2f649c28c60821727040ff814b09fe425c44b8589221a12a2058c10b066e02c24e0c90503fe052c27f86990fd61f343de8f53212e16242548afb117d241e152825a920b07fc0a584ff16252396648928a85f34e0c86741ff85f207fc341867d0d2a1fac94187e924e228a49378b7e90eb40742a689068dbf020c03f8f5a83ff241447282f90cfa1a0c15e86df138207fc9cf90ab0cfa1a543f492710fd64a0c19a887483ff0be4482868311ca1b7c4e082bd0cfa07fc57149c1857a19f49cf8a2720491b7e17c8683057a239433e814b0d2a4e7c3f5928309fe1b7c08389c08dbf2cac33e86950fd64a0c36f41ff83fe353a482c8e505f2052c27f8ffe91cb0be433e89050d2a1fac3fa92830ece28bc4728682945f052c28282f9145e052c27f89071b7128be0a584ff05f215242a68df4920f151c6e749058296070417c814b09fe1d4e6a785471ac115a61fc83c928f6083400042f9a2d20be21a2c08300fe0a0217cc14b0a0a052c27f82f90cfa1a543f59283068a151c5fd926f16f50d1633e86950fd64a0c5bb926f17ed0be6602814b0ad213fc51793910ada19f434a87eb0fe21fa49418753242e2a641a2854f15ce0be44aa43458cfa1a543f492170fe21b8456c8907120a354c695862125d225543118eed0c7e0d1c1a2854501a6098a54ccde5153128be0a585050d22052c602856909fe28bc95e84b10d4e1b2c7ab4a2f8cfa1a543f5928317ee42140fd91b88ad3052c51785050ad128be0a58505029613fc602867d0d2a1fac3e68a2f1e063162517cd4b145e3522633c58912862bec7aa4c598a8e3572602c14b0a0a052c27f8c051bf24bb2602c14b09fe2ffe5ff85470a9a34ea5ffd3ff1a9123166f89333118924e6429893897cf1a443034be3968a151c5a44bd18a92339a557cbe70a8e2faa494c92915352a665578a9912a612946a64b538c422152557c4a515c12a662528bfe94e7185c8bd85c28e0f0cfc77a40b181621c1a517c67d0d261fac3e692831e06151c86948b5897e4fb425b414b829622d44ffcc7918ce1a643fa8767238e330245ac14b116a28bc33e86930fd249c43f59283143e0cd443a8682916b27fc0a588b50cfa1a4c3f492710fd64a0c34188750676409a4ffc9ff116a19f434987e924e21fac941814b0d0628a643a926f219527fe0a589ff0d0528361aa8f8a93ff1a4433e8693116a1fac94187f50ece27fc18c91a093ff22d433e86930fd64a0c3fa876711ca052c80590031383055c6fd48b58cfa1a4c3f59283029622d45bf926f0d0522d60a5867d0d261fc43a187eb250622d4341900b24da42146a780ff03f626141fc83a5078635048bc8d30916b19f434987eb250635a436fc68302af0814842414b8296055c4ff82ab260628320a0c10102820b420abc15702961b7c45a48b78fea14ce3b38532916b2f445a986990fd64a0c9f38c5882af1b7c0ab4141846605020abc15702962f445578101107e3162414c2ab2605055e0ab86dfa2ba1a620abc14b02ae) (q (ReplayFast.packedGroup 6 0x4d43c242ff838e25920a5c36706ee0bfa051c4270dca052c051869107f6232447283fb0d22109c372814b065a028c46486190e5e14ec4c283c3116a1d0c34c81550fd64e34746823b04f60a643df8ab7125d232630c867309fe2344451c3170371028e1fd896911ca0fec21386e512d21cbc517814b065a1d0c34c87eb25064e349cc80ff014605544518549192e0ca45ab48a399620ca45ad474398ba1524631472f97aa15245ed46e587f625a458943fb87f62a7c451867d0d261fc437087430c321b942a4872f1c221c1c6e446e5884e228c4648a9f07f61d0c30c93f30cfa1a4c3f492710dca20b4a4c898507862ad430c814b105a52644c283c3065a19cc348827b0ffa1a8430384d70d1644624c2c4f1225226123a1cfa30bb3281494043fb9192214c2138a2f185a1ee425f86a7153e052c19688a30cfa19cc34886930fe21fa43a186e11566186441684f1288e0e941e183bd094e181c01a8aff0a921cbc0bc8d8107f617640f84aff8cfa1a2c794827b156b0a6455a8dd319d61c1c6e74ab58f7e3bb455a84930c423662559cfa315662d8c2a48b6895673e8c33e86930fd205e48114a9f89f22322502c5490a7e2e42464c8a30cfa109c33988c90c3228140a593f30d2a1fa493886e51dfa36ca372c06b06664b5c0dc93470dca105a524c6190b2a1ee404b8c368e5f33bc6798ceb0e5e18848068ced152e3352502c42711920cbc750861902960cbc1c1827b0ffa0e0c1c08f869193228c33e88c912d2268e781854d0a8e2e4a4bfcba50a8e2eea451c67d084e052c34189a31146071c34a87f10dc2281460d8c250e5e188460f900d12fe301a502c67d084e268c0a588a30d2a1fc437081c70d061cbc524897f140a4052524c6950fe21b848d2863f0a92188462248a3934625a434188a31686306c982872f2562307c523c3c31f61228e4d189690d061cbc45183c31f6240549838b4a914715244514a0585c231424d1d00112d3109c4a9c1c70295228e8018c0c884f109c7eb84270162228c33e82bd0d2a1fac94189a30d92254c502855112d24a743538f63171d281621389530162268c364867d0d2a1fac9418673153e0cac30c944112d1254e4d1867d0d2a1fac94188a3057a02c44a986730a9a178c94e86a71fd62a0a4d1c42720f9228e8268427884e0f0c7d884f90ce61a4475184f10cd2198c32e89a30a2a228c14c8ab30d321fc437087eb250644fc5028a490e5e2b24523853515fd29265648a48940b281429a8b230e5e2c9280ac72f187d3ec62fc92d49147145418b8f86884f1a643f887431d461864058832b0d22406c1e78b1103de0e9427c84a7084e23ec1fdc49707f61efc119823122a9109e21386990fd2485c3f587cd1d461864058832b0d22406c1e78b11047613e46e78fb112c64512213c4f9156613e447d86911d46402c30c901b0d321fac3f8874325060e9433e90850926109c451496792ce1d32751c4f91d46402e27c913e9d471a643f5928320163a8c54485511725402e9378ab2a0072d248c58c1a9ffb18641414fe1982a124c6124aed8f6a2bb27d8c9051b7d36762b7863e94931a0c5808c971112292255acd9d0926374a14ad1d123a60fd482d4075852a01d254fca9f150a49bc55a4fa3840240927c6cea31725382631f92f1221137761278b109aa70aac3514b978d7607043654b7593ba10644ef488b91162e6a220c6990fea1d9c2208b63172e42045ba4441a92e35048ac8cee84bb1a643fa87670fd61cfc6ee825d08822ddc8408ba488834564a4b8d4e84bb38246a98ba91b7a08fc12e8441263d37765b28cfb292e33fa445cd451bba222c6f04d8f998e2d8ca2192f09acb1a643f492170fe21b843f587cd1aca363a015c5a900561ee22dfc6070b7d3dd636494409ec351fc845496592ca2c1420c8ffe805702ec05980bd00561a8270ece1d1d8d299e3dc887294cb020c03f80b31ec128165338a650e5e2812761c2ab1d85247e48f8f549cf30eec5394d1da49a347200ac38d002a39e27adcefb01453c0e8988b9e9def1cbc688426d809e09b2761c2a517013aae07f80008e5f485439784a480033b0c0004ea38a9615245414e35966a152c71b4e0f9c0e153c59a4e059522152c5de4df9965a152c7164df3a3c643448ee4a45966615446ed496ba89e10ac96f80c312d614e241dc83b225e463251acef71c890e5e3f783970b350e465228a34813f41240268391013e115c05c8ffc9be3178c4b44dcd8d1e1594a078e570a0222926e1c52b252620226e0c62525e1363e8818d4e9acb32649788b6517464ed45d44d358c7e24562468914973b34d42a78545173934ee8708d369a6b2a142a08a869a57151c6864cf7999a151c6644cc18a9a33da19ac33521865282652c9cf0a9629a220acdab1afe10546c9411b89b6046a427ca750c4229e208dc11b109d3106829845c9077492c3d58c41107526de26389b68f9732642a38e350f9638e264ccc990c423ec219acd151aca0cd465a4c999c0a3822649c6211c152c46a3e827a932b26546f685451621324683c93c506720cec62f48ff910608fc47f4c05a41a3012642c39b09ed320e2a2854b1b7d31f62498d3c8f97189471841af8f964cbc0d784f698f3178445e442598da10943ca4c758cc219b463a4c77a41e456c981914498eb101c27b4bd98d4e) (ReplayFast.packedGroup 6 0x44fc93e87f10dc21fac3de904d0d06162445f83a509e22a742a28c1903920222278c7cd08831884728442b8056307422081c708551106015913c86d70dac13c442b8a9230f2213c62510a90eb64598fb886a34dec61842ff887a034488b42b9a892413212ed449227d053e1968f69070904c649994492001028e102868281230cb4a20402b8d22028c015805904ba02442c88e8309e20ef45328635029e3f740dc409180b2164412e84f10c322a5c01584b11eb250bc0288131162209ec04882b885f30cbc750425d84ba0d4402c825d148e1a643f592830056028c17c869106360ad417f43518d321fac94184f907590bfe2c884bd0d1a214c56e85bf057613e455384dd094e03fc54c88d285f313fc12ec05905f217e4015869104ba0ad418d9175237e1a4418d85f90466419a17cc02b0d22016412e8591014619cc15a831b05f20d4496a82ff11aa159414f8f8686a300ac02c80a30ce6164417c842711aa393c2b2835120ca29443f1442784ba1fda1a8ce4f0aca41941ca842b053e120c7fd429f8bb6294212ec02b053e070412e92ed0a9a110217fc35105562ffa17cd127281a20a417c429f8a0a41f20fbc6771de5016602c802b053e0bfc3a1832f03ee0f0c430898483ef01643a1832f0c320bfc01580a30ce61a4421384f114ca19742ca850903ee04d412787b9012e0a023a1c2ff09f600ac14f874310ea360c15286a2884f0bfc14f80590146109c6d9474390ea360c6a994008bb304d40a643ada7ca46dc9f385d885ff0a7c02c802b0d221b2c3d1802b053e0eb49f282ff234e0ce46e443ad80b20a7c051802b0e8630b449c8a2f0f7212fc35386990fd2485c3f886e10fd61f349418857015a0aec1628ec701fe2a9c41c82cd08223d0c9fe83ad0f091e8e30c832f0c0e23223a1c691053e00ac02c86cb0e860cbc7508db28e87359434c87f10f9615346bc86e11c1234ea1d6c743075a2d4c697908119bd1d0e34193b119a2338485d8b6c853f13e4280829e867b033465f429f80b200ac348829f0c32406c30c833d065e497c28293c70e8623a219ec32f0b023a8214fcd650a9a150414f940d224e4e0c8408ce8853f153434c87e9242e1fc437087eb0f9a13144458d8f0f460eb49da8d40814f01346ee405992ca13ec02c802b125e1a4434c87e9242e1fc437088fb22a2483c8a28c77014e29ac878829f1f66188c157833d1fd224fc49d492f80b21a643f886e111f645145a9920e8f63320c57c41f7863607da3d1cb9519da307c6c88d3e8f0b2d0c6e08c1e8607198c2e0414b8d1e47243c2402b814600ac0a5832d060616447d885f913fa2a5c34683c3288e4aa40fc87a3037e3d7a3d1c3b70ce618d482284c2860700ac27d83028e5f19a489484dc884f14ec2134303805614041814427878e0edc3d1430390ea4bb420c8d8283ef19a433194a6829700ac27d907d0a0200aa056c3cf077a295a015c0ad065a00ac0518691084e1ec430c901b079e0ef449793f3029601fc132863503ee04d4181872f029d0c0e339860705460ddc18141f7949200d4a2381f90c0d052e30c82810296181c0fb492f8c32406c1de83cf0ce61a9c6168853097e2924412892e8f6302b43d8802a926f006c08b88e88f63070c15b47a38c6a1e8a397c06b06d606e2396c24702dd109e015829906a2071c056435190ea4c0c976414b8c320cac14080830b2213c434686731d060ef431a87fd15ba4fcc0b7814a815b00ac14c869118ee13e401582991ffe4c0c582405989f22592015c0a30056164402c832d06a2186413d828309e2262404b8131077a1ff431a80ad10ad0d4602c80a30056109c0e385910ce61a4439787b120361aac3968351038624e406284bd07d60bec54a47b1814600ac02c8427038e24e42df472f80b2028c0158427038e1a44253868d0b2219cc34c87eb250624e42df901b0d564aa40fc81b3097a252c9e884dd05760b9c17480ff022e295c2d983e90aa63a2c1669023182a1ec44c145bf879e0ef434685910c6a2b7492594031d2e4aa40fc442780b21a440e381bf0a410166015859100b21864195828317ba13c2098cf59049d029e9078ef52289016602c869111f61a64907914518ee1fc431082a50dc221547c6408995da3b1a02cc4f920fa00ac33980a30b2204c421386ab0e5a4aa40e481f9023a029c05292d500b215fc9e891e11f0e176c1798a99011221c2098d07d014600ac2c88673084e1aac95481f90612029c08e868d014a06ec02c93d123c215dc09889370b6507e616281f88b6722f401a866d07d213da053c11d1eb2029c2d9824d001e26e486f90f50466404a213c02b0b22170492f91e11be100ae3488427065a00ac30c872e85ff38446e48f7913fd00ae50284270d22028c17f832d0c0e16fc358901b0b7a0c0c1e7802b022203cc97f45bf8d22109c17f832d0c0e028c0e388c9127225a42df4a05884e1a4405182ff038e0cb430389390b7e25a41c088c892d31aac1de83cf0b5a36a22dfc5bf0cd23c1426e44278d22109c30c832b0e5f1cbc13d492f8c0e511a213c42709fe0bfa213c4270d321fc437088fb227e483c8a28f61057e1884a4b867916ea50c48068a88919319cc2de86630d75109e27c82ff884e0bfc0df87f68e87181c80d805128351cbe30386e5a82e093a213c2ff20f90c0e18185bc87f7)))) (q (q (ReplayFast.packedGroup 6 0x2bb49b783a681e303c476f4aed88c610d43c74ac384ea3d6a524ca49031d2b069df8fd2956f0174031905e80b301642e1c3c90b852ad61fc8058935b51844f0423d891208f2238d19308e2466247fc8ff13590e8e26383a309ee12042b54ab38c3250ba438c635006a21c440d8a04953f505c01a820d0a152a7630c801d041a026c61b45d98d1e18d42ec8034952f186410683cf20352a5630c859504161702535cf971b6d298e35380b49493067c8da492d8d1e24b2523d0ad1b1526161e48984940b0b1c7a748518d261fc43708dc28ec71d8c2ca895c8ec71304428876293ff043c01549d9897e27624fed27d0fd61f349c68eff0c42154c30949df879229ca4ecc6a70cea44ec94249d78b521cba4dbcb2f136e312a4e0c3bb079a18d24dbc1071bfd26a630290d8932f18048b54983856a18248b5497d9c06041c59949699c0e151c71b4965a8960e124abc20504062d0225ccdb30f3643a4929861b013a081425c889889773f0425d8fc49287231c1d28a5d21811fe63fc8b9f0a9e2a2249fc203040a2f8a49dc20504062d1a49ccc41094d24be101820513a524b61639424924f04dc0d294231d751ed63da83b8922b26a42174745822e1d1426e49119c6615246ed4905892e3f02469c3ab182d23266218547185d171e10485c69167123485f47b19e462c4206cc0d90f6121e653d854f168921564eb854713b11fe62a391608faf2efc2a38ba8835b4af40d647a3a69231122f9c6210d05127e041807f04fd0fae92487fd28310b663108d348573026477541b7801602c20d6d00f1a8d042e2fa84070bd9009631089550fae2454400400b842e1a442ce88c9001619d4012861b021614343d1410b8d321fac08583a50f7a22fc10b88c9001619d4012861b013a0cb492381ad031e05540db8c6b118e07ec77841ad81fe1a0c10285f28217085c00588c9004a4304880847709f62ca441592c7118d009610b81c7001600941d286990fd61ef445f87e9099e1a0c87d88b3177614fc42a40258016078c10b81891192071c00584fb004a117c22e84771fa5009600582171192071c34c87eb01fe12f427d81430312060408b81111032070c33a86ab035a1a2c426810b1066127ca4a802507d613942578f0f08b100962ce8f891ff6331430e8e530aa61fe45bd802504560b6415c41ad842e071c4648691037e002c27d859d1f1212f42ff8879132e06b4445c4791fa521e618b8df28f4731cc77e410b8d1612f433a929726c2042c43c849e82174e3419993611ff6139408582b90f461f9c25b895717e1042e33c921b0c42042a3d1c2b90f461f9c29f8c3a90f30adc43f449fa14219ba0d6c45903121372085c68321f621e45b6400b842e2324196810b013a002c1ba837125a620ac463922926fe07a477d8e668017085c19688c9037e3d7c0d9810b0c36027446986910b3a0c5c29086990fd6222c1c181ad0562499c005849f06a611fc0dc8905245218047cc488b813a167441588c7047607ec4068edf031e05543de938d1eaa1a0c2f98e8d1e1233ea41dc8cd10d5002e9ac800b25860d4a1a8c40b081a4302085c8d3042e06fc48883511076222c383810a92231a0c923937b13be2e940238b6c86a31e8c2a3835117512416785865b00d611fc2fa48d3838e085a464c04b03f64de446448cd80663c52464c04b03f61f023d1c7a318890ae615c8be0842f085c058473b89f218a2121c73b0485085e10b88cd119219f448248c9919a232410b889d11a616244a183a50d2a1fac941927f0fca0af4482ccb50a962b02469c8cd042e4f32466c4f91193512410b85dc91674dec5e642b9a6f62d8210bd27d113a085c19587f10572186c496489da8921a0a10bc21724fa1fa490b87eb0cf2153c2a2883b10aa16244a183a511163a1c828889d1675222e93e87eb0f7a3edc59e485596da2ec45af8179174920ee93e87eb0f7a0d0434185891eaa19e43109058842f49f43f587bd0b3a085c7aa868326f62a3a41cc0d311991e4633e8791027d0ae641c82b88b8f171c7aa42b985722f5433e813f03f648942c486828573154415c44b9891a12e215cc2b9107304fc0fd937885732aac09f81fb24fa1fac3de85a507524de48268a9b0a1a44fa09fc2b9005604fc8a4433189620cc2053c0a7285d0ae6a24900b05711fde61e8a631642222465747a3a6f62efa3c2c9c10a9a153c5414425805a10923a1c671136d07e62cc81f88e5714fc48245bf87722442215c481124d0ed6088883884bb214c1da413f827e13e415c413f805613e4585404b809600ac09f825d2892450209fc04b005649f43f587bd027e097421585bf0a921d0a2dfd27d0fd61ef4a2d8fb71a2110ae93e87e9242e1fc4370842b0a923754278c6211b3a43b2215d27d0fd2485c3f886e10fd64a0c33c897d1b9638ac686895516a610649cc89330a861cac6cb8e2901fe0ed4706425d838e04fe09f825d0056452209fc04b005613c421585bf289204fa3a1d45b040a19de7aa8cee8b7f12fc2868aed107602222abc5890882250a278c04b00561444215d449161504a633e8ca28097012c6128ac3009630942a684f91861012e215927d0fd61fc43de87cd0dc213c434188bf1eaa012c80084cf0b7e306c77f86210aae403409493868b7f49f43f587bd117e1f342c487f10dc21102278c42b038e) (q (ReplayFast.packedGroup 6 0x4852081c0df02064e4406f8f5318524fa419d907d0c2e2e4c6d681fb21fe2c32081c0b10801037e06f8401036a037c200815902063f320acc0df080241f476086731e9616449f48159054a1fe475c88a911a906d69f48b0d083249720d8c3cd0cbd0566981925c8207512461440df82b2037c7e681031851056606f8fcd1d821a9c83e80b527224fa492e8621269a081461440df9d821a9c06f907d0c2e4fa44c093911e96056458693e11b59056630b86890ce21a9c25a859113824b9a095c5330fc1037e06f93910656030c3fc9493021b251492e4103a9260afc3fc932d24b9037e06f84b10ff1037e12890da81870cb4614409597ee151c5fd4075820628dc5758101181101865078bd50d41005603e8014808718d418240038546030c001820b049d000e06187fd01f6206c40b86ad0d4e199c331865b0cca10cc30c825109ae0f041dd92030da21bcc0308095050618bc0b7804308863fd400186ff02b2065c03a40958ffa1bcc03080830d4e10cc123809508a20994035812b0dfe105c23180d3050e18f40ac837906b61bf4380838d1dc6065c78c40c38cc63ae435686a701f6186406182811da21cb421640c38d5a18642db942b0186043413f8e5508be11dc06f80c4821b16dc35380fb086609444d7810d254e48bc03586fb240601b4095870126ea21fc1c58ee3257e1bcc3cc860d0485043630c85b708ae06c407d810c83634b0c0ac410d935e0902061c0c3021a00c40d193ee821b18642db942b171e068c0d281a10219051e17887c4821b199432d8c8500d503ee372861901f6430459483bb23722e3c80b9317105503ee0da81c11e961b940e28351038a06d40e08f4b282e2a7c0da81c5028e06c4372809d065e1864339810d031e03ec0b480f9285e0d5c584922b00d616c4316869b0cdd051e0da86e5013a0cbc30c867314ba20ac0a38b9686a346e404e832f0b6e2e3ca0a8b08838b06d40de81c1013a186426083bb06a106d61a981b5006600c400f857f224506d61a9809d065e186433981b50942160c96993ee836b027430c845b06a62ca40da8673065e1b94a03882b028e160431641b5838a06d419786190ce639d4a20857b274a2e3c2af435186a224e21a9c6e5277e0d4c04e8673099a1b2c91491ab28262f6426083511581133637293bf06a61d3c26084cc86a70d4c06e8612899b3d2c34386e5277e5044a0984cc8e9f1b942fe8fd3127a46e2343c6e5171e46e2266c6e5013a0cbc3398169099a4e940c78a17034a03bc34390c1236a19bc2d888c68dcb1b943a785b72202430423b81c706a23f4a3a7c74f013a231c4c2832f0c3219cc0df8c6b0cca196c33186671fce4abc26b802f278e063a3a7c085016602f40e386128dcb19cc30c86e510560a8c635461386a644041e084ae824b347c0928e488a5307ec129c76711b1030612980ff27321d1c94193370ede030443e4253813a0cbc4e3818e824b313c0929385250614a2092c1251ade0ce4129887d271a14a63b7861284a707ec3f2823b04a62f1c29480690e9d1f960928d6f06720d7c3b8876f271a21f411d81fb0a521d3c0348bc7047e391a3a7cddb122215345224613824a471c6b74529824a35bc19c8c4f1666049c53890e509fe25f2184c339013a471c3b79283271a4e64803938a824b347c18485290c3219cc1958125185a2cca092ce490c26380c0928cbb067e0c2429486190ce6269c9b386331f5e3bf44888e3312be3102309c3090a521864339832b0a82387c7ba874e8a5338f47238589024a32ec1618e49164e1a0419f86c110024e343e687e5270e12cc20885291c3e14f40aa938b189d121e152926f0402259a184cbc7024a32ec7238d1f1c922c9c3408486824b04940df8308824b313c3098e03024a1d3e2a38e32824b241468f93990e9e1c644608e1f120a29c434785650a02369c4528071024923064608613920a13e461b8bc71c66347c62793990e8e4cdc90b874d0eae392429f8e1f1c8e2c9c11f86130aa63b3a61bc4f91c66241468f8309189e4e643a68737134e14fc4888e1f12be38f47db8e46920b30dc7198905188314fc70f4905986e244407f945d1c063b1c1d28c371c660f241df8e3d1b4e391c4828e48986f5174522c4f91c050c265228d1f1c8e0c245e38945189d0c265998c4f164e391c195861b061218cc7ce8c2c8613347c1848a7102024e643a687371f6e38f43398c2d8a9615147198f751c3d255e30091f09183150470144d78ce61704355866e8147028c460895681fb19a433580fc87ab135c1ea4c1f803a4ee2504c07b14111576298855c969f307ca1c8205169d307ea1c8bc2982f1a4473c802a980f07ec5394be18c6207ec4504bd5a80e18e25dfc1fb00952eee150855a972b08145924945854a156a321c643086e183a243c487067e25125c9c2ab2221156e100825b84b6156c9f34b7d85560a945be4b91982a4e146724b8f841a082c01a4009801201ca5bdca79067e28825bad17320c608bc8cb4b6381aa41ea5b0c06300fa11ac98748a7887e0fc61f886f50efa4c241c48165076617144534b5fa22a2ff41008b7c96b717dca234b5780ae0144a174b4b8ffa26ca3e0d3790f812ca603f808508b52c9615587708eeb1dd4a294b238c3e019a4afc09d264612fc2b4947b12bd2bfe3648e9e95f3278411f8a2095db) (ReplayFast.packedGroup 6 0x19c03686a70ce60cb401286c70c5a251443a4015802a037a085c62106463b5c3af864702d1037e06f8025128a02d206fd34b1c550056033832d00da1a9c00a8981004a426c4768968802b00941048015213651b44b44015804a082400a887528da070200ac6b1002a037c085802504124cc415293390185042e012820901ce323c08685471c621a1493782a50e9a424439b82dd0dc20eac2d08235262236642c2821b0c3a042a086c0e7004a082403381751bea49bc15284870e9a424439b82dd0dc2168411c86450b16125c17f40df804a082418590fb0fb2037c3a687371eaa16940868e011bea17ec4d08d88821b151c1d58e310bf6366206fc067065a4e14165864901be1724073ccfb0a8e344206fd09d279d0056219802504a21ac4104806d0a4617144cf87bb0f861cd43a8821101be04340b381b5035a211416582d1080e102c07382c122e245bc55b8867009200520dad26f004906b60128ee701850436012820906164e1484480c281bf009406f830b2112323a06fc067004a0824196830f1c71030e62f854718c501b6061879b004a0804874806d01be4ada036c02504a20434033832d1302092483a806c821b1e6c012820100ce0cb4128810d256e260483a92a91e2104363cd8025040243a406fc8a101bd030e6d980250c2e494c46280df012f0a941019338804b04340da92b7004a019c06180970dca06b446241b580ce009406180970a76027430d832d03664b344b982b082d3201c4aa40b59a5633e204bcbe3004a019c0df810d0fae025c93e87e9242e1fc43708679016a21540238b9f09e225fa0b3c6c70c061a92086c10d01860094363867100ce0cb478d86a70c5a424c05a897f17c60afc49f932a821b019c061802514c61b9425c88c4818700944d18db30d4e019c19680c30d8e3d5c49988750382523480040c39ba2055c3f59283038240045df9384804b030c0e080250186055c08687ea82af1a646e84131831e08ec808410da5063744800938503f600ac09840c3804a055c0b385470186232484d82bf021a08149958e0682af059c01280c3021a05a4086854702ae51245fb415782ae019a0b3c025018604340b38e37213652344644167804a030c0b38ccd1a9204345fd8d612242134c41f41ada8921e6a0b3c025018604340b39449155d059e0b380c282d307ec3e0416780ce43140b38c44821b019c07d8cd7244604346868c3d00ce059e15f86991fa214a43fa410d80ce03ec9118cd7021a055e34c82530fe9043603380fb0a8e30ac0fd806701f6488c67c82bf1fa1040e46382991e2d030e0128097016a50043eb8339243618844bf4097974e151c5de4025804a50045f189a3016a025c0fd893f2126185c87f80c326be1f5a04bc0b5164a1f5a012c0670206025c29d809d237203ec40688cd004a00d402b861b065e0ae406e89391df6059c28f81d2804b019c04b80fb0a7646e440688cd03f60094338801d03d207b40f5882b053204343e5865f212e1584647410d8ce23dc2012c067012e46e416980670a76043419a80fb065e07ec466880d02d2009401a8efb02aa0c943ad926b1392335c0ab8bfa804b019c169810d03f605a419a861b01f607a44158299035a335c2028d610d0200920d6c8350f461a0c9b88c3c82d32abc67b8b931a2904362a382d300ce324408687a3080a030467f410d8d02151c0b482d31922186c08680251a9d04362a3816905a604320b4c06701f60cbc66b90a319f20c24615410d8556019c2a38c9127561dbc3b987bd0dc2043432285890ade3eb471c41599946151c65a410d8b42167c0fd8942812f4bb40ac89330c3205a45898097096a360c10f810d03a9025e0b48b1302b224cc10b86a700ce4bb429d81b5035a130c04b83990e8506b60d68066836b4bb40b48b1300ce06d40d6d3a50aa606b20dac16902b224cc10b80670a76130c0da8097812e0f420dac6610d4e19c4896416982b224cc10b80670a761a240e081690cd60b1c04b81c5036a40020e2c6a700ce3cfc30c869f0b7506d629d8217006a1a9c0338f3f25da07dc1c98553036a07ec2db93850e8e485c7d98c111b0506d630c869f0b79025e1978097041a2aca0b4c6710d12085c19781c502d207fc0da8a66842f2a54a0b85fd1eb107fe105820d14cd0716344832f0ce207141058efb074221ca0e2c6710d12186435381c526ba32ac2fe941709963fe20e2c32f003a06d604b8ab282b34bb40da9001038a33dc1029385155a1d340ff86e102b107165ca81c0836b4bb48008205036a4d1443a41c18382330467541c18a8e2f420dac2050c8e192440741ad9f5a2ffa0acc5470a9215bc74e8d36821b0cfc19d8cf6820706b478d80671b6643a406f833901f62314197809d0c36494c310810304760a040fd934c8207162477086491dad037e4d88cf481872ee42a38ba2813302641e6845c816b2d942a38b6880cf019c0da93e880cf037c0618fcd042e100476086a720fa49740339391016a1fe43ba931080cf4fa406f8f532012040c3fc84b120fa4fa406f8f532012040c3fc861b01863f3492e80671009040e403876727d2037c2428f528187040c83e861702b21004a498ec10d4e260406180b5021a1fe20dac62124b905669f480df1ea6056419f949282b3037c7a993e90d0205644aa925c82b3037c7a988032752))) (q (ReplayFast.packedGroup 6 0x464403a80b7019605d48718041019a01dc246903900ba13b427184e9232621b48cc84711cda4654042839501aa4b048c78043033a0a4c02b876b16fe3b7206ac68f1e663cd488c40cba1c624b416981a1027600340e5835d06e2463c95a8f07058a450c0bb87230115031e81c803900aa12341ca8393232a464c436947524b102de0229191027602da061c4ed10d901d67c38075008a464481c9185018646541ca93d300ae102c2db821107a6254441540c380ea05d485e8045232240e48c280cd1dca1bd431e93d52612467420585b70026180c8c985c525f901d609d8045232240e48c2848d0c7a46748cd801310da102c03a911b027a438c08d85b71f0d01d6205813b001a06840e680b721c613e403a40b781d646a2022c157217a10fc1d2848d008a030c96080b6818702cc81c805d087e033403b813b1e663cd4960918f018609446ad86f926421c843c7856d262e0e0c1bd80c7289606440658eb2818f0dec1c182511ab61bc48c780b31e663cd40d982b1018e032e14982670d75031e8c780cd00ee00343b582f1033206548cc911b228612040798795251d030e00682b6816f463c0408083010a450c8c18459063e238a022d039217a461405b877d2072461485e80b727a64c2421f83a5091a011404284591236396c2039192816f10fc37a8779019609440614045a30a40e421f804526124f4c7c380b721c6031c72d91931e663cd431e919d05aa0e1c26384eb0766167441d40c7806218f48ce82d51cb6464a05bc13d2236396c2769192816711a4233919d0f5a466204ad30911e9023e132824c8117093c8c1400d82ce02e405b837f01b642f48c2800d04a209548c181f50499003600686f5016e02e41bf90bd207200e404580dd232e031c6ad910b011e46448ca84330851003605990e3016e02e41bf90bd207200348cc809526121bac626813d223613b48c9816913160562059c0b701720dfc85e90390072036c0b386610cda025406e919701663ccc79a80ef01aa039c0f5886b070e4f5410a820f0b3a16dc1289191087e356c88e83b281cf036c7c340d581b6014c7c3408b801a059c33685230a72022c0ba8167016e42c2045c0dd232e00348cc8467018e035485e807701b640e48c2805d0072039c0b49193037a13b488d81c5263a450c0d881c10116463c49886f0838b00e402e807725c61bdc209829b0115070606d91852072059c04a81a9036206043ac813d21c506f60068169232646640cd81b589da446a073c0db01aa42f400680e7233105660ac91948363094412a81b0801b00348c880dd232e40e427291931cb61e0c99080b9016e0dfc85e843f03a9003606e9197001a1194272919283634e048c1400d82ce03748cb800d09ca13a48c9911b036240e400292510aee09f48a181a9037a070c8d541b18276059c81c813d21c603bc8d4400da31e02cc05c83db230a0a2406a90bd2072017403b8167012a031c27284e92326446c0cc800d0e0a04f49948f8721c6262c0f580ef106246520b3c0d5217a06c48c98167012a02e405b80b31e663cd481c857707b606d48cd8f87038a46440e091950ad6148c46b41c581ba465c0ea81c50de9075605980b907b646141528778838b4c2472d41c1872a102c2bb80570b6e43cc81583d507a60b5c27484df0b7d06d6219816701aa42f406e91970872465421f87ab232106c6272816781723ccc79a816702d2464c8cd840709d613842e7416981ba465c8cc8495016e02e41bf90bd01b646140b4825104b2030e12a80c3229d05a605b80b901ba465c1bf90bd2072036c8c28467012a1de437a930927a63e1c72d83e1232217142db840b0c05059e8cc80d5217a036c073c15901ce46520acd03901b6461406e919708ce02540638159093a1e7c7c393210ef2094412a80c282b303748cb80b9086610fc951919081cf40e401c918501ba465c04a833d04a209540618f86812b466c07380dd017205642e9809482b3056406d918482b3467406e863d232d055e1fb9038821b18f48c240e781ba21b2061c24923050266274911a812b40e48cb886d07ee294c8c840679d963b2435d40258b12027444c848d0975005600a8095004a00540338cf701ce0a84310812b0c81019e033802501320ce405ad1c50d05026601282a1004a08fc04c86210672042c32492a080cf009405a894500cd02d600a87528133005404ac0251c7210143d18bbb213d019e04a801580ce009400a869102ae07043f5928327ce4002033c067002a00940b4927d0fd64a0c05a806da92e1a0a033c0c302ce37942c8806700da19cc29d802504a2043494a80990842197c7e98da4813300941288067252a164430b86730a76026432f410d80da059c2c88de50c2e19cc061853b002a170460b81b0818700540368025038a06d4061810d13fa05620dac025002a3e8c0da41c5838a00540738e39112a323a0e2c015004a07143418fa3191d071601280150c421e8c7d18158836b00943d18aaf067e0b0c34181ad847e042a0b4d0a328921e8a05ac02528924f9c05a41678f96005401280df8eaa4c4200ac015119200548008067065a01b435389810c2e037c00a80250d06059c2a380971879059e04b8c2a821b2f6c2a38bd681bf2abc00ac06d0d4e019c19680150ce6037c84d86c70c5a070206fc01501be25a44a2802481bf) (q (ReplayFast.packedGroup 6 0x465401f870d25f64b445b081610a6246640d2837f091246741458291230a09948c1403f8326005c87180070f1500460ed93f0801300349204005801a002485e800508ee111c2bf84ac800b465c0029191000e00443738054802300148c892c50e16396c02f91928013021c00b90e3001a40e4064801102ee450c004847f10ed002681c80052322005c871800723261f6c00486e7258a1c2c47a80af08e21e2c04c4011a072032400b90e3000a46440248007001a010423b857f00221f6c03a843309590046020801721c600148c8804917da13942199199007e0232002c011000a42f2022c32100e501068cb80cd002e438c0208007207201148ca84391dca01d437a886d25f6017e27280392331011600291972322001c3619038807f1bd497d8039802e438c00384ed007100462258051072a001c766801110f613fca34803e800b0014008c40b2335001600b90e3000e001402284e509da466488d819b0f1649443768c4d20710016002919708ee110c1254005a072033402f919308ca005c8718041000e001403992e30dce1ba4962932107ba0044045911b09d2466404a9143032e05dc4e5808d0a4610cc9254095a326017c0668007002e438c020807308ca1b9c96283dd0022022c88d81a709d24664042800d012a120c0624095a326001c00b90e30082033403986e700c601dc8ce8095231e0a5c1784095a5820432045c007000a4944006871f0e72466202fc48d10d90116022847f00b7003443b4045a072139400b90e30076001c8a180450866110c2259197018642f4066911b02ee016c04640459d2248da01cc9912235005e00b80390a0a011201cc039031242f202ad437207100e681c803900be464402a8175002e001c0c091430116446c2bf9197018e030c03a84331d99022e0038193011615e48cc827d0e1a4b4498e85230a6248ac8ca408b81d2064c00387af232e40e401c80c90de23b94046919508660e54766405f802e05d400390390d86017a03acc4d01920bb202dce6b04f9005e00b8014807f0e448cb401789f6016c8cb807509fe016c8cb84db2322055c2678007147240e401f94370dce1ba438586db002e0ec48c9801109ca290c27691990ab24d0488d407589b610f48c8405b80b613ec253405b8866133c0038f3509b640e48c8803f09fe016c8c987db002e1c743778c4d00e642f406782712309016e201888a80870e342358fe51899001e021919700b6003409d8043232e15fc00385d70399001e02191970afe001c85e90390072032409d800d1e6a05d403a8ac1095e129c230847908ee11f42199193232a02341c686f10ed2106c8cd888525521b9449140758086465c02dc40d2335001e81c8043232e022c223919508a610cc02d81832286062487180e502ea3ccc79a813d2236314c03a84e906d231ac8cc918f230a11b42988289019e001a045c08b0086465c2538043232e103404a826d21b102560219197081a4f52045c04300bf15fc8cb405b8086465c09d800d00b615fc0e6405ba07201740219197188e464409d8f350322067c0d281a30342450c8cc918f223601e409e90e304e202848c28433088e033c1449195071611b478c8ee2808704ec006805b00be022c02181ca8117068488d805b027640e409e90e3008b13e408e404380be15b402d804523261194021848d207221b4068808b014a43742198051093a464404a87a081173cd4799800d0276010c02d805f03761b2413a812f04e63e1a02fc0452326003409d805b039a068488d819f228601e40d1918f032249540e7846500c6010c2468f35207221b4068813d21c634148c2863d0512467498786392612536202dc045232611940318043091a04ec0068f331e6a05d40c4818321c6450c072903910da034409e911b0342016c0e9807500be46441c484e92332022c8c783dd00f21e0c98492d129ba05848ce853106fe120c8ca408b82760da4465837509de138c9ea8f87009e16d413a87de80eb065c274919880bf40e40688f331e6a017c1b48c6b231e1b3c8c193d51f0e16dc62a405f80a2003402f405b808606340068f331e6a160435d805b2322014402fc7b308aa3ab47c3405b8086060c8a190390aee46642c0856d00b646542988aec80b73cd40218f33031a1aec81c80d10312438c0c1914301ca05d4022919308ca018c226826b1586460c7c386cf2582463a022c043091a04ec0068f331e6a40e4022805b21c602840c4929f0c36107402f839b08fe04bc0cf8f0e80bf4a7c20f80a080b7016c81c404580860114871805b827a06d2022c13b03123e92021c05b0086446c0229191207204f487184db00ea04ec08e81b3262d016e03a80432236017c85e80cd027600347998f35207204f487192c1231e022c0e591b500b605d40c585770b02450c35d919901d202ca045c13b008a4644021911b207204f487184db00aa022c0e38122811701d41c1804322363ccc006813b207204f487192c1231e066402f90bd019a3cd40e681750302489c8a180e901164664059c4670d9e460c13392a88117033403b800d09ca464c23286cf2306224439c919d232a0a5c91c8ee4808713b485e81a10276010c03a8139005202cc066919300c6068409d87c921c64fdc8a181770272038401780b7231e1b3c04540b7834204e4014837120860eba021d0bd008a) (ReplayFast.packedGroup 6 0x48e00a810d0d8e04240918c3d0c320cac0978c1b00060e3a097c109024630f430c810d06561b1ca2291b0824701cc0db8c42821b3114341862117f6043474787ec821b0aac5fd410981fa01cc62140098012303207ec683188a525c5a440f781c6311493e87f50ece03dc8e38bfa81ef164444f80f7154615442a28c1b1866005454e86a7084651ec18640f7988a49f43f886e10b2219cc44f80fb18361a0c5a98c0d0bf21f1c15193d081e730fc62284190d0503be6218c4524fa1fac3de80151836310c27d8c0d07522efc2d240e998ea181a073c3112709038e00a84fb002a03a427e8d1301c607ec4ef802a81c7038c5f584fd1a26039c687867b0d261fac94180ef05a203fc0748acd0002154467540ef81d203ec67584fd1a26336c0738d0f0cf61a4c3f886e1084e3452071cbeb09fa344c66d80e301ce343c5b482a50cf61a4c3f5928316d24a7415d87f105ba08d411c821b00e228640779095199903be50c867b0d261fac941929d057604ca073c4fd1a261a643f5928317d613f468986990fd61cfc27e8d1301d2164406481fb01c61a3407382cb05762b74a4040e789fa344c0748591019207ec071868d05960aec56e8d010a8633ac30b83c901f62da415288b30f7d038e27e8d1301d2318c33e86930fd64a0c0738d0f0b22038c06440e789fa039a075c2ab27c503a60398d1317d6512468640e79a263bdc63140e58a2e0052071c1fb210a2faa070c6252535035699d8640819b12fc29e84491169032e7408fc907e63eea064c6310055031e33c86930fd2485c3f886e109e1030e28c801480db13f4003405f819a27e406480cd13f2017c4f980c708660f2430b80c3203601b406a80e113de14fc06540e1897e14e4763913b2051035606689f913f619e434a87e9242e154c8768682819b13f406340c98192031e4f680c70a9a27aa063c007086627b44fd89f900be19e44f980c313d21a4c3f886e10d06188406389ba80e713f400a405f8d221a0c02f858913f601cc690832b03f642d430d804a80bf27ec4fc89e70d06188402f407393f219e403989d2819713e44f840c9819213ec4f440c98d321fc437089eb0d062d4c4fd40c781f6274c978863f13ce125c0e389f080db03ec4e9806d13f5030e4f586171bca0f044fa867b10a21a0a05bc053279102ce5ce86291f46326a057c0bd0c7502ae1e483bf0c0902a65b78bcf06722e02052c68f27f502663399060812b357c5e28201189501564978054811f2d3c8ba408d89fe1ed2012c6210c360092045c95d079223e439740758c4215f2026c04d01da061c08c40739f9e1a0a031c9d90c61017e02289e480b70cbc04e813100d1012633d8a270b95011619c921a80870ad4108805f00860a94022404380be01240218211056a01cc09d806322c6265c8b5831305a612a43df86470b1a3bc4776805b205901ce021804900be084415a831b22c6018e1559379167d017e5af82ab00864ecc5af405b8b8a11a40688e63286e459c37385db0e5208848a6405593b608044f9404996fa010c34c87f50ece01241b18b5e80932df410882b5008b458ca4f898280873b0c1088b4f056a260c8b1831b0a360ad41088ec3169e458c18d89830a2a0052020c4fb002900fe86b90ef0466401201dd1cd211a08cc8c0400f80fe020c79c800f110500e62588ffc802f13ec009c5010029003605d81ab01fa00d2004c513000f140c00a4005800a00fc203919a800b00248cc8005232240e401f8007001a00e492886ed286e465c23c93ea8013139401f4005802e438c81c805d007e00148ca807d000e00348cd8013233a11bc004919701a213942769199223600e4071819b0e1a4bec76d94dd14124c84145918f230646141b882b304a2099488590bc801300fc006847909563cd4799800d007e010485e8479000a46548cd8013233a11bc00b90e30866113c004911b09ea13cc8cc8537095e15b42c1803b228606140b6403b81ca05dc2ae4009801a00fc02090bd08f200ec0049198807740e4064801721c600ec003819b00b61e2c8a1870d02ee518a020c4511df100fe020804502ea00fc0d0801721c600347998f35207200ec02183ef0fb6466c0a4857f266a03dc7df835d233a012402a90bd00be10cc227808d09d2063c1b486f123324fdc8c7876105a60d3202fc041233615fc84c40558afe114484c4049819242f422884a68087005c871803b008201140ba8005232a464c1c6806300fa001c7998f350086262c05590bd26521c240c186ef228640bc07280cf0d9a04248c281fd1952453c0278780808321b48cb8041000a46548c9898b26521bbc00b90e3000e40bc81c4045a32600148ca801721c6001c0249197207221b401d80d1008901262bf803f034200340a481cc807f446c8c98005232a005c8718007207200ec01f8055131500fe00b90e3207200ec01f911b01c600148ca9193071a11ac031807d000e0fbc436919b01ee4674004919903361c7c36a870d0e2a075c36b932908360f8c442862b0f6e033c0649185011e42f201fc01721c6446c0029195232611ac003803f232240e43ed804911ea01563c3932924a21bbc054878a807f446c01f91970866102465e403f886600148ca800d087210d485e919100a22f7479681e102ea450c01f804181a240e201fc193002e438c0719193000a))))) (q (q (q (ReplayFast.packedGroup 6 0x47548f891ef0b0e1af46e4813315ed02f616282c7006a0fa42cb829f18c102ee0508619058a1964046808309fe4efc0d2837f07b6411a050c08d0cce00b4a2a9420811b199c258802d1efe0b1404680a128aa196410a8b108143020c05082c5058e00d40168667096212f427f80bb0a0e05c408c925502a20e740b483fd240102ee050808d09fa199c258802d1efe13ec25380bb04de012c30481468177020c16281c309f6199c258802d0366028404684fd058e00d4335868f097a19d41c282fb05e61094062928f07ce0e8c90084db017a063c2ff82770d41028627e808d058a0b1c041803505ce0df446684fb0c121a82046c66b0c32020c1638667015a1704258802d1efe20b45b182c5006a507c27e8675259a036c27f923302a205240744083805a199c25880bb09f2020c30c882d093e13fca2540838cce12c40168f7f09f2074427e885309f618244c4837106fa020a016c4f90d6212c40168635093e0e0c0e8402d8d62199c2588675005a31ac050808d0cb229aa050c6670d6219d4016836918d613f416281f7096212f427d80a109ba0ee4a04816d16960bf20b6c6b1058e0b1425882f709d204cc47489b3094e09a40258c0516e9028633a86b10cce00b4635868f096212f40c4911904fd00b6162802d09fe07dc35882c70cd6199c2588675039e02840e0818902da04dc0d281a305fa052478e41c189fe073c0fb86b1096212f41dc839d038205a40f0816da36a07b2050c2c509fe073c35886670d1e12c425e8675285e19fc050816d073a07020e8c86103a107de1c084ff274107069ed93c12555054609b82f505d225920a3cc0523d501560258c05094e3e42017d2ad006900a627f8a4c8037054450281ab03ea15ac00d80290489006e16381350d1e0c1c0a88a0528ae005c0a88a050ffa206c16388570b0a13f41d2868f0036276401783c90076051c02a807115f501560c6805f109e015445081c0828f03cc4948aad145625ba017c04b22b5006e00d84b1005e0f240a385ad162100be017912f0c3626ca0fac151140a06ac2b392ba82a33e940a882c7005e00a401884c9003614248158673037202642ec41ed8cb209fa041c0850106020442e88eb23cd059e1e383b70c6a19cc1f285f90b22059c45e41db914e356a0ebc1e71fd907561d6908883a7151452d41cd984e17d20e5c80d1dbd071622784a6838327440c889e314de171c53b41bd99860a520dacdeb0a8a2c3a0d8d39901c5069e25f8ec70e2e14f205ec0bd086208f20d0c2a516e5065e9c280e2832b3d54341416d82da060c47841938a0606320c8c18d0322140c0714191831a15b4039418d831a284c2a480e309f2153450a418d831a286c5118a21143e031c07181911bca128c50e84111f8d064650f8a211446031c0c88a151042207403080751dfe3bd4981849b091e0674144854104c506465108a2309f2038c0638a1e831b2884a24805e82c30aac5644061947e01844ea82a500be156c508406183220184363832b032606340b0830b26d618cc7cf8f5682c305840c6c621148505860b0818d14850586500819300be0644400880325061ddc2528a3d034205820c6ca01031a28420c9c05f01e63edc10287c30ea2065a030ca2500c203cc0c98a4280c3018451282ab032217dc51e861f0c82447c3f04061944a0aac0ca8a3d0c3e19043ec87bd2506017c7db80f300c206860fd8197a70a2842030c61913ee01820caca2503220aac521819301e605840fd805f0ee228420c9c621269a081402f419183222904521927d0fe21fa43fa86e1242e1d9c2788a39038e3f5451241919482209c41189c31486041e93e862126061fc42a5921b04560a242a886e1020e18fa0c6c33f25b5062e9cc805e830f07ec07f83f9005506162e193bd09f6181a0b6c19f06fd05a60d1892682c716440b141678b320f120b0c59116b505660c9931c82af23e42b441498d1616ca0a3c6a71c3904ce42081f6826329cc0fd8114825f34cc1538b8a82474e1446181fb0b0a0322077d27d0fe21b84312921b1fe6038494c854b01dd041e0698467028d03de64680f30246041c63f80f7191600ac93e87eb25060522083c0f3026204bc0988ab11916181c93e85910fd64a0c08381fb01920a32083cab105a2041c64083c9022a240a091c8bb024604cc3b18c8102622562099cc7f0a9a13fc6404123991a048c64583170cf21a543f59283026600ac0a4c1fb270a316a099ca01026603ec0458b5519020804882413394022ac408090fd05a204740fd8f7d00b1048e0998122826303ec5aa813118b504ce62d812f01f62d54098c945191104be55889190a9e143c640412398fe03de28188f281e703dc07980071b4103ce6d1867901ee361c0798d2d181e33749d8804712ee158a07bc4f91b2e368c27e8da10cf21a543f492170fe21b842788d9e81e733746cf80f31b46188402285031b4103ce6cb8c0f1b46337415f83390a962bbc2a48d7d01822e1c0d68d9e81df067423382891071002634180ef1886311431080f3187a162407b8c1b0f26002207bc10d021203bc6218c4501e630f45318025235903be0798c3d02120434195869101de186c85a8c4481e7048c08680f326d6310c07b810881e7042430c8123021a30fc30f80f318860c2c3198f9f2065048e0918c4317b63114310889501c5) (q (ReplayFast.packedGroup 6 0x14625e84dd00720ef4466403989f600ec25e84dd09fa13fc006808100a2015405683d30072082c5c785b70b6203e418b81b9129602be11493d48073060c01c40ad801a00ec0288055097a137427e84b1003a2d5c053c6b126fe053a02ac4bd09ba13f427c84ff09f6003433a80a707a61fbc3049135044a0152053c317037218646354051807613f427d86750c3603ec0288c7318d5014625e9035013a03ec30d84b12712231a01dc00d09f600ec00680b109fa13fc18c84f909620d546618f8b00fe014430d809d14924b2c415407f89fa13e4365882c80a3003427e84ff063212f426e84f909f612c41e980a1226a292487b8f86807713f405884ff063213e425e84dd07720ef41c993bf0f52067c1ac81bd00c900b6492827a80532c9c319831712ad006e9be8282801b13ec33a84bd0d1e00b4042800d003613f40148605054500a64668d1c8037006c33a868f001a12f49268085226a085200dc00d003613f404284bd00521a9c331868f037200ec17582ef0fa900ee30485f08053198c34784bd09ba06e473887fb0be1006e353925b1589003627f84fb097a00bc26e800d015a00ec01784f9010a13f401684bd0cea014400d804b18e6215c2f28c050052129c17791ea805317842b9910f210e44e4905813d109d006e01d8051044602b400684b1005a00bc27c808509fa12f433a861b07960ee41a28035026a01fc01482eb0e2e027403585e5003631e203fc61b005a12c433a81b906023dfc1b3824f0d65014601d80ad001a021427e84b1005a00bc27c868f097a19d402a861b07960d1402881b9125a1262028c4b10c360d143478c7306ca3a2424c4029850631cc1bb400d815a021427e802d005e13e425e800d0d56186c42b84dd038a16141d2831b21fa47ac8338c05072204f434c912b0fd613b43de8ab90b3e03ca006c4fd005e13e410e84b1007600b404284fd097a19d4006828300a201fc3548ed507a6231c014407fa7ba1aea006c4b1068a021433a80a70e2e00340b786ba801b00ec13281f9010a1c5c02880d7015a00b401784fd0d1e12f433a86a910ae3b5424c83d3026a114404e807f017202bc00684e5287617ba057c02d0d52215c2f080ae817307d4245407f8bbe01fa053c4bd015a00ec27c80850d1e19d451d80a7223102be34785ef09da02f448640a79476198c3538fe70ffa0fac89987ef24b6397c22d40a1869e137201dc08509fa1814017808509fa00b434784b1097a19d401d861b07720a8c42b8f7f0b363c8c0f9827b00fe0ddc1b9834a80ff0c6c86c403b805e0214016868f097a19d41518857072e1372017c68f097a19d401d86ab00fe07c4113807f005e00b401d86ab10ae186c04284fd097a19d476a85d1230e13e425385cd01e602840258c05182608148bf40a18076186c01686ab09f2129c27e807f10ae1744532884d063604fc0a3407f815a436491e86a0805f19d425e868f005a021401d86ab10ae028427e861b09f22a9c053802f00fe3ab4057884d01b102be2ff86a081430e7c0f885e90b3500be25e868f005a00ec355861b10ae13e433a839f09da2a9c053890d060e00bc2cc8f2307da25d413c402f814200bc08880d8814f045c06c40a1849e0daa01dc03b096213f4016868f097a19d427c80a1014e07c435d80af0602093c3cb827a815f0dd436540a780761a3c01683070142215c48684b10cea0dbc35d40a1810a13f4639403b89b602b4151803b026a1a3c25884bd0cea02848e490b70231028605080a6807702b427c8137026a12c41a2808509fa00b434784bd0cea045c27684e9015e02ec062889728aa02e409a80c52202013401d8df3228e479c8f780f3082a14c4a248c0a8077129c2e686330d96161c1bb803a818b06e49aa806a817713e4016868f0cea02ec04e82a3122902ee09b868f096212f433a80b994760a0c88c81b906fa46d2057c117026e04d4042802d0d1e12f433a86a715ba3dc429b84b720e6266c7918a3a815b021427e8608810b021427d84ff017218642588345015e04d405680ba815f12c4016808510ae13fc0578595097a02643478f57044e02f61b78306817713f480d40b9805a021442b85b1015e12f427e84b1017602e426e40bb8b62186433a872f0f2e127a05cc0af09fa0c6c0168085097a026430c868f0cea05141b28f1d060d02be27d8085096219d401684bd0132215c2ca85930c3213f454b80af0bb23fbc36f40af8cea1a3c01684bd010a02640a6813510ae16542c984fd0c0e2a5c2ec81631842214c4b680af18f5021627f84fd0176021427d80030d4e186427e842f0c0e3fda042c4ff0cc6000c35384fd0d1e12f40dc80bb010a10bc1cd931309224f0427b80b909060bbc0e640bb837201ac1b6831a814300743d8409ba6b60022016c2c5005a026c05d8051014102ee162802d013602f427e866b1d0613ec2ff84ff09f212c425e9135017624dc63682270d4201548da409b896212f430d809b0796014ca1740bd89f600b427e866b1d0612c40508051017624dc55386090fc607649b48a50817700b4050805709f213f41638f07027e22d48fc40a1805a13e400f84bd09ba045c4b580d8811b182457b402d89f200b2041c5ff18dd00b604684ff274200b427e808d01420b1404184ff09f6199c2588f7f26364efc30c82c701764edc31b80bd0bfe) (ReplayFast.packedGroup 6 0x71c0c689cf00fe29d402f806f13c22be44df8a79014e1d343a385550eae4cdc8528329024a05ec9de881314d9029e056818a80df02b403f80611462017c195861b00de047405386a71eea3fbc05740a780c228c44e7807f00be297c0ad80a71fde2344057ca6d040a3ac2053c81b1d5d01be30d806114620cac4e786c91efe511440d8a5f02b601ba03fc0611462071c0c6805f057e018451886c901720cac03f9221017603fc53a80a714da07ec2b885a309b901fe0fd805f00fe1f0c3a880ae8177063402f81fb14ea029c5368589059d01fe0538a6d14ea07ec525865700fd02e610880a783f602e405e874d0e8e155499b818d0ce6018451886c9018a0cac05386190175031602f8a7500c228c44f08af90652097c0bb81c7139d02f60fd80af00bd02e60fd805f1f52018451880b90656186405e800315fd02f6339806114621b2405dd441272902e60c689e10e8229d40fd8906815f4e140c840ad89f215c2053c0fb01fe055c2b840a1928a0642030c06114f1020e07f805a80c301840c6404d913615d402684b68103273c652854f00ff13e452a407d8aa2273a030c33900be0afca5289e100c2292c06089cf164a36b49d58b9503f604943b78a6d25064ef4a1a8a5480c3017c19c82bf294a27845928dad05564eac5ca81fb024a1dcc536854d149e1b8452a83c327c6018203cc00d002901de03b86990fd601e403e87eb00f21a0a03ec7eb271a207c47b407b8a92038a03cd38d00f222c440f890080f301dc03e807b134a49f203bc07f00ee218c03b80a70a9601e4287899280f301dc2a7896080ef01fc03e807b00ee152c42c80a100f101de03b80ae80f301fc041807900f6210c193884680ef01f403d8ea50fa61d7c03f807901020c9c03b88428103020c056407780fa01ec75287d30ebe1c9c053807900ee0c9c071851d110e02040c940af814e140c4c34081820205fa03fc07f0e7a1cd4036807d00f602e44da407f80da01fc44080831d8a245a03fc06d11fa02bc3ae875700fe251c07d808080ff01b403f84f90a9a256a03fc06d11fa020c0368917115a02ec440898d00f201ec40f8f01271a07ec3b788d900fd02ee03680bc815b236c40f888c810702b428180c510be020c2a7895a8107031442f80d9110226ac06b8999017601e403e807700f622b447e83290eba15543ab808304be0cdc30a40d981ae266433980bb018a217c056832b1eea15144b840d7935639fc3e9875f015e23f205dc9ab018a217c05686c90d561ae4456854f0aa2256c4a38f7f15b2220405d8998818b26ac45680c5133239fc3e9875f103e23f2062c0c5015a1b2417c80fb12e2150c4a340c5910202f64d588ad00ee01ec10080bd0e7a097a05ec079266e0ca447e40bb80ee01ec73f8ea7102502e675289aa815f207c45640ad80e6029e03e807b136a22b44d588fd103e0286495875c811b006400a408380ee01ec40989990aa20f244a34081933239fc4d5407f8a92251a032c06504a2357c3e040658682094407e927d0fd2485c3f886e100ab13c434140518d22010a01dc1b1001100e66bf85431b2500ce27d84f9094d00c62a48a4a803313ec00684b1097a13fc01884fd003213e426e818f013a00e43458033063222e49ed81b909ee01fc1c980a0806700e401884b10032063c04e84fb09fe12f426e84f909fa05d40068675006600ec30c8591094e06e4635894b06d2015407a8051180a1b748e98b7b1415014601582690b6e419c87e885d228e057c895403b806212c400c81b309f600e4345818f013a13fc25e84dd09f213f400680a1225e069c1ce8139198a4d8c3048596806713f4019403989fe13f40068317007213ec27e800d0cea00ec30c86070372505c63580ae8077006425e84fb006212c40c7809d01420e7427c84fd094e31c40414039897a006426e80310962063c04e88b509f213f400680b123f100a693186210c8e3f1200cc4db09f613fc01c84fd001a19d401d8355252e4cbc00c82130c3200a201dc4db09f213ec27f84fd001a00ec00c861b0c32129c014c065062e023200cc0390062070c26d84f9096213ec25e8745022213f4006867500a2129c0148019129601541648377152a237a00cc4310b220062014c4fb09f2136c01881c300a2129c25884ff097a1d1408884fd001a057430380290f72019418b8af6805300340ae84db09fa13ec040806509f613e401c84db0386014425384ff097a044427e800d0cea020430385cd09d646bc435804b0051020601c811109fa12f425880310e8a13ec0068675152a16ec01a82c926ae181a02ac00d096212f433a868b12960b240f58d7a80a3027449c90c08077136c27c84fb09fe00c425e803901fe13f40068675063202c466191cf20b600ec1fb83f323a6474406e87ff08f213ac27291af05b6440201dcd331b5e322c3a58c12807313f401884ff09f6003425e84f909b600e418c80b11986283201cc6a70cc6196c0e18039035e01ac62c8b090366050c1d140398df601bc353817507b213b4272925b0e06194c3bf910102b21ffc39286ff02e60e9a018c181006100ce27f800d062d00c625e84dd00720e4c1de83b9003e00c427d84ff001a4fdc33a80330d1633140d5929111b900ce02884fb007212c425e84dd077a00cc01d84fd001a060c02a923d044a26a202ac0a70505))) (q (ReplayFast.packedGroup 6 0x33e0098f81019e04f481786e70e1603cc169812c81e703cc07b880b1e9903de00982311f0103ce32a86510fba17c206bc40d017d032e05f840d1d0102fe01c946b019651ac009867308f23a047c088cd07da13942768fdf1dde02fc2f380c384623d3205fc19b00263e04067805d0caa194435b86af0d6a3f8c2f6828b08ea02fc061806724a204f43c5401b80ae004c33986b70cea1ad410888cd1cce0f5c228801a81a719cc338917d1f3102fe02982a8815b349c3108d22802702b433a8012815b4c5c33986710c120df47cc40a38a0a005204fc0ff013d0196153942c807300e40398503007101569588008807300e402a806501e61a643f587bd0f9a02fc0ca8c150d0619e445f84f9181202b42a78a9b18ce028a05fc039025e019605f803900aa019406986990fd64a0c5c881fb040200ac07d8b8c81a702fc01c805500ca49f43f5928301a600ac0fd88a10596192c0e3927d0fe21b843f587cd19c2188487588290c1e10dc69440d3817e00e402a80fb038e49f40d09303171222dc69840bf8072015405f80d315e2153c27c8d8881a749f43f886e10ada4c0c310921b04560a24875846701a603dc42580d70f3a127427c8d2481ef036c2a784f9123902fe01c805500ca3e0c57a854f0a8a363401783c902610196447868300ca2a6c06d8c1480cb071c0328b410d062fcc1539303182901963398619065e03ec34188ab182a3dd44148bf280ab01940798055017e24a407d88ce817f015400a801900720194079801501fa0154006891880ab0194079801500721a643f5928300aa03dc47d80bf000203fc10082d081ef00540b688f9079203dc397853f0c622b6c071416d80562b6c1b040f791f20f24397863103f64e1408a8cd880ab00e402a86990fd61cfc00a806501e619cc449800916821a0c49488cf0a7e0f246058be50e5e28bc11f863103f6197c12f80872645015603280f3002a00e407b867d0d2a1fc43f486e1242e03f40048055182903f681281870fcd019601c816d0d321fa490b87f10dc216740328b8901fa13c45c2416d80f206da097d44901e502fe5408b848073304c0b68039017e2bcc00c8a46807300e40978b8b040200e46998ce30ee236ba0b6cce31b5e02fc57980391a660ce406091c5171502fe2a780bf1b1500e601c8af302da00e40ef416d8a9e362a01ccce30072366c609816f1b5605b407d85491afd05be5c589451b5500e66098ce30d9236ac4a28b8b02da0be40a2803882db0afca4580f282d34dcc003407d90ca01f485990c6811f0844047414d829a1faa0b3c80d0095058e85c815882bb04040e9415b98ca22245674159832e002207bc0f717a5016602c89d70191001e00381519aa21a643f59283009205440158bf703f6056a0a8c15d1a95041e0ce8106809305640ae8d4b01f6054433980491a9a164400193d11d72242418a815f91523dc20aecbf7000e51246a84159800e35445bb8cc90d321fac94193e717ed01260ac80488177034c23380ba820f041c1a44049800e354433d80071aa201242c78d4e8093012477686990fd64a0c5fb822d02b74e1466441598c3e353a0a8c007016235420a7c0091c6e2ef412d80e2829b4a0ca438b9d27ce18a20a4ca8f0a9e2e920a3c583153105160018fee82872d445a18b53168104e65a8890717e104de41486828267083475c802a821f059c4344107843202ea07ec0f300ca2e3207cc0fd038e03e207ec02f054a150c6f0855b19e503e6a4b8dc481df185ca0540e9a276295a06ec94515a501de03b80ee81b701dc08340d980ee423a06bc07705e1031603b8262818701dc20940bd80ee4c3a05dc077274d02e66ef8b99047e33c2057c2a5170502b67ae83a911a5029e0538de681571a543f59283015a0b4475580aa815b1a543f59283270a5212055c6950fd64a0c9c28acb0aa233a2053c54f162d0286a248e16813f016c3b688d880ff153c6f64069854a0aac5bc402f805e0284713402f987600bc0348201176900be0178d9500fe204434a87eb250614346f782d1020a146c530407f805e365470a854709f637ba034c0691c3601fc6f780b9224e01fe01784fb1b2901a61028069204a37bc0068cac805f01b4713802f00fe386a017c06d1c4e1a643f59283005e027c0fd90851875027e017806d1c4e1a643f59283005630ec9378bb501f62c7c2a788891bde043c530402f80da389c1f78cad014e02bc0158617015a2c7c2a78def0192016455a810f0156164c017809e815b01b471380af0056029c71086990fe21b8407d8bb526324c42053c0a7187629840368e270d321fac94180bb03f602b205dc59100da389c34c87eb07de00ac0648a731bde0e9408286e3158e4ae2053c06d1c4e1a643f59283015e30ec01589ff1bde153c58f80fb014e2ed205cc0fb0a9e2c7a057c1fb00da389c34c87eb250630ec056d3851a15029e9f38d0a814313f428190e71bdd020601592cf14520322034c0691c4e01fea248c3a80d330ec03484cf018501a66ca83ab00fe07ec1048bb5129a43e430d832f00d2231c11d85471c2a1b14712870f0f9d01fe8488d0a80fb2194147825722c501be59a8621167100c60308a6900620184652806f14da213c53c8a75004a26b457c891e80df29d402f808101f602844f0406180de292c03e8061038e28c2037c0611462) (q (ReplayFast.packedGroup 6 0x14201ec01300761a643f587bd005e3edca2d8d06807700ec02e8011038e004c0178011007a22840fd8081002900f6341802f0c42004c017927d0fe21b8401e9311168d017601d803d002600bc683949716cd00f6009802f002203ec01581fb00a2228401e4051802600bc93e87f10dc200443418c1905c2071c004403d8022071c00880fb00f633a201dc011038e340c61a8013005e00ec5d68201114100ee0178013002249f49d888a10fd603fc0fd938d00b6321a013c4fb0071004e0098dc723f1004e68480110026386407d8bb31c46251461c4013805e00440138d091766004c61c4027804a388a00dc09f0205004e15f932d1c4500460088505003500460098011003601b40304011802200bc01388291635009e01d8011005e153c4148dea802300ec008878c803b167402840138036007401c850d0026017400e8027003600e401e8b17094637942088b1910122c6a01ec43300ba009c00e802f0072153c01e89491bca01dc6f4405d803a00e402e84fb0c51017600e803909f6009c017834100ba2a1c34c87f10dc21fac58385e30c360b6458d405d804e00bc0808f8e804f007401c801b0a322c7400e803909f601fa00ec03b0c52009c4ca801d003615b44c79433290500f62a78de6803b009c1f7801b0ada2a8458e898f0d2e1fac3d2803b003a2c1c825939f03f6004c32684d5074a0eac5398b16807713e400d40278a06006a010d45107f1006e00891890042152c00d80210a962b2c862802e8043002400880e31aaa2c5401783392152049c34c8a5901ca384a00dc07316390046036801b0d3200bc3f587e90cf24a0c0108011004e00ec58a8bab068215447068dbf002a0f2493f812301c500ee27c801100da006c0a68698806f2ec41a08e16804f008439d80088023009c0088145006e2a842a88c18806f01b400d8027028a04fc0fd802f0cf202aa008c011004e01b400d802f186a340c58b80a7276214440ae4011800a009c036801b0d321fc437087eb0f7a00bc008861b05b223443418b1b1a0e206c49a8748804f0084036801b0d321fac9418009162a15446df803b01fe00540ab8e0d00470814864402180da006c017856d008200e424b8075245900760808105160d006e4ca84f923ad004e2f18db10aa22c1a008c13f023e3712002c0370042004400d80130ce61adc33886b50046084413f803d000a39ec72e8e691cc23a0430483ef02a61714338831705a61a7439893290c7a3a142e98026800b1ad400986b70ce608444d9801d04fe233440685c50ce219d402e947304623d147a680051e561824033813b03960c6c75a813d1da6102c203836d09d23cec79e8f371e9211940b2819d15d1019e1f78f4d0b8a019c79d94370dce4b140b283e51e79019e33986750eca519ca4e8f3d1e82027497e81212652019c75a403d806e004c33980110042006c3388f7b1cca3d447978f6728e63e04304803d08163dba033c6ef205d00f62e280130ce20f947b9846502ca398c3c4813b0db20c5c169869c806f006c00986730ce200f410881e91d7a0944733803700ae019c7bd8e651d323dbc6ad843f07ee3e041f88039080e3dca033c03d03d2399c02b80370ce608441288ebd0022006c338806704623d147498f3b1e9a356c21f860907e2101c79e4067803600f475e81e91cce015c01b86730422094401086711cf63934737863d1ab610fc7408e8507e2174c739403d8022008a013ce7307be059473b4023804e008c72c82311e19008e1198022804f004c7328f13045e3cba010c01b0ce219cc3008fd900263e0431e86331fc5004600986730ce200443008f311d023e0406180130ce61adc35a81e701ed0046008801b007a019c0138011003619cc10880210baa030a010c67304220082033c0110036176c2f38fd90c7a3f8a013c0110036009c01ece810baa3a1431e8e7a804f004400d80271f863f242ea863d1f95009e008801b004e1754a3b8039081e019c061402784a200442e2801b0ce6195432886710bd618241f78027007a02547de81650f064c846ad82331d52075c79340958c7a004201ec01328e619c47ed8fb5051611cc73180d902763e4c18b82eb05de3e9c0cc8ee8804f019c010c02104663c7a010c63d04663c9a008c5c50036004c35b86b51f023dec73285db0baa03447b98f8507ea033c0698e99002209ec0f78f67004e0bbc7b58ed9052e066406c8021017e3dba008c013003617147328f810bb63dcc2ea8f851ef6034c74c80cf1e26472c339867100862d3c02580951ece10cc01e80bd1ede519c7bb92fd05be1e0c7a89315002102f602e80d1002619c40b28e63261204ec18b82eb05de189c7b58ed9033202f201ec0131cca00f400d8f7b1ee60fd401c85c508163dbc1c481650f061b6c10183b281a7004c7c08f7b019e3c4c1fa80390ce61adc33886b5010e0a0c0218b4f0096102c22f40cf802619cc33880670552075c1088f6f006e3a6412881da817f519c7bb406780ae0aa200dc01b1d021034a35401b8026006c05f840d00cd02fe00d946b017d006e00d86730ce245f479240cb9926381a061c2331e4902fe009806784663e0200dc01b017e100c05f83ef01a6004c35b86af0d6a032c06b8f8101e6019c0678eef0186004c33986b70d6a079c17781ef01ef26cc10840f380263e043398e710185) (ReplayFast.packedGroup 6 0x4c0c77f90eb12aa3c84157819d08ce0a12069c4bf10a63b1c1dc83cb074a18d4069859e81cb36d4a24910681b30054068c4fb002502366258945178901e60468df909f2023403c8b2c811b0344624808d1ad6391468c8a3501822f0c0468d6b18920ce48e2408d81b2071c046404d89f6144408d804c81b32f0c6248e41128a3462068d36501a238b206bc62106be4a843b787730c8e1f34370864281a7161456e40d19bae153427c8dfc80f3153c6fe40378d321fc43f486e1242e00dc2788dd8806f1a643f492170fe21b843f587cd271a1a3c2b6807901a214fc27880150a9600444ce8b2f178a12fc3538ee7014e40d401b8e3f189607e441f832901fe055450283fe81a31a643f492170fe21b842788d1a80f315b403c407f8c3601fa041d385273207ec04140cf8f9a1ef42c48441117d0016002815e805b001401640c3800a21c2048c005012102fe0028f74817b00149eb40b7800a4d5a055c0051df9029e002928c8147001441240a1800a4f4204fc00511a90276002865e812b0014600407f800a234203dc0051e4501de0028c6a80eb00149264073800a19ba02fc0050b06051c2db8ab880bb00e42dd8af71be6164c2c88bae80a31414017c03d00a2004c348803901620c5c0dc805d005e017c03a852100e6185c2dc87dd15ee37cc41793d480e707ec03940758d22004c028803d062e0174017805f037202c40fd85b50a4201ce002854f1dfa40944de405f800a06e401c8071020a419c80285ab0c0e1a2c078402f800a01443488317037200e4058803d03f6004c02f802f0d3201c42da87f105ba148411c80731dfa0a9408e89b9200901760288691062e06e401c803d03f6004c02e87f105ba01d402f802f00e216d411c8073054a2d1203ac691007a00e402e87f105ba014418b81b9016207ec009807500e208e483385b50a42071c08e9005020201cc1528a8480eb40945014073800a07ec01c9067047214842db86070962051c2c185d320c618f4834406989fe02da01ec4f900d200f402881fb207501a627f803d00a2004c34880390c2e0f243da80010e26136418b81b90132181ca138df280ab00147b2820f0c0e07ac419403d803213fc01e80b100d21a0c34c87f10dc2050c02a8fe12609015634c87f10dc243ac0e3805480d3004c07e803d0072004c02881fb0d22490c07f84f9094e078c47285b7154e0c5c55c403d800a004c30b805103f61a4401c80b1007a14444518efc807b23e41e4872f01f600f408480e3204a2f8465a403d879214fc00881150d06125c982803c80a3004c015805100d203242e188f913ad01a602889530029017693e81290d290146009802b00a24ef45f385c280a3004c015805d00a201a4058854f002a081c0a2949714f901a6009805100ba005401586990fd64a0c05881450a9e01a45198aaa80d3525c3838a7e80a3004c015805d016201446519497002a05145ac4051802600ac02e867d0d2a1fac94180b100d230c4028823680d300aca4b8707002a05145b2405d816200ac34192470d2a1fac941805d194249bc0288ba480bb491c34a87eb250602c4015854f157a49bc0a48051828a005201ecb3b16a21c1c59e4037800a44d43ef4013816200dc028803d001601743f592830026019e0e380148027253c009926d10b500f627c800b007a329c005803d002201743f5853f271a38bc07188e726ed00f6005803700ba1fac941803d27321f9c632403d8016017401e87ea80bb49f4a51403d806e00f400580ff00a213e4941938d00ba0cb434c87f10fd21b840338bc51a36390c1948155034e063a033d2170016019c07184f11a2d019e005817916ba27f465b405d80d201743f4927c80bb1a4402e8a0702f201a202ec15b0319014627f80a2807b0144005803d006e00e402e806924fa019c3f592830fed01a665c8b2f0a6a29ba033c00b24fa1fc4370854b092e43ac59540618a7e0042028c03d00a2017627f803d0029014634880190a4100f60e38037001600f465c8b2f057a19f49cf8101136e1444537403d800a00dc01e832b00a2186c7ba805b8a8a0042028c00b027e07ec8128c94807b002c55d8b2b057a49f43f587e9242e1e44002938d0cf20cac30d8f75159e004444a8f6d067e50f4305852e806f1a44304802f037e002c55280370a9e30aa01bc6910c1213fc017c0390d220c5c41e805e802730ac9368c9e802301b401b80130d321fd43b380111faa3562008c02f00a2016c009801101f600ac0fd803701621a643f492170fe21b843f5928305a619e498190ed12aa43ac02e9385007a0a240ce890b0692086405d405d802600dc09b8bf880b700dc009802f00b6355c4148e1680b7004c017867900b61a643f886e10fd61f3402e80610aae3062030c05b0d050176009802f0cf2016c02886990fd61f343de801118ce1a0a02dc013014200dc009802f00b620a4665405b802600bc33c80370022014434c87f10dc21fac3e6938d25064e149cc90c503f603fc6ab8d5900b6155c69c405180ba00bc00986990fd64a0c02893851a0e4c0c01b806880bb014401b8069002600bc981820117610146009803717f21a0c5a382a7260600ba01ec2ab2766004a01dc6990fd61ef47aa8025177d00de009803b005e00f434c87eb0f7a167449d8f55006e065201ec03b005e004401e8683004a)))) (q (q (ReplayFast.packedGroup 6 0x2772041c59109f21e145ce86170d4e3a4405f80a10da50206341949709f221e202fc20105a205f4130401d974a00745b6405b80be1e12026c04b008e133c2a7805b0165012e005804b028a186419580bf008e371400580470c32012c0a2927d065602fc0089303053229ac11d85248097002c023927d0fea1d9c0588083099e153c2a08081009a004402588290846164442481330139020e0238083011213e482a40838106022641484f9000d020e93e87f50ece1fac941800b0d0600748e380068097020c2a7804b055620a40708b308107012464c811281033ffc4148ad6808f002c02385010072071c040802b03f649f43f886e110522d4c5fa88a1198d020601581fb0d062284668915d24f9011e0ba927d0fd64a0c00584f901f6011c0088081292e1a0c9f387a6810305d400580fb008e13e40e38011010220a40b440818a822e9201ec4fb0079016e023803700b6017ea4b8ffe80b749f43f886e1151e2a0c5a985010071011e00586a724fa1fa490b87eb2506185c02380b10156016c33c8955292e3fc453f405b951e1a0c9f38ad0808f14040058691008e305c53983cd00b216a47a3809c80b3002c30b85bd243e19a432e942907f6142a023c505008d012e571841915c1011e00586170d4e1a4402380ab063639f40fd800b0c2e1a9c93e87f10dc21fac94184c50d1e393c03a820f1062369402e848d0b56027c15d82cb21d61a0a023c4c50016185c73e81fb0d4e49f43f592830d1e393c03a8831041e013c22f848d0296361415d82cb260a29ea01bc00b005a13ec01e868f13b200ec022402d89f6021401e4013a7921372005c02d006e002c0098a8b165e525c595402d805a002c2a5804b005a004c00584f9008d012e27c8e2e808f38aca4b8bb6805b004c01680370026002c7d0854f1656525c545402d80162e846ff94971bf5004e0098037005a002c7d04013806e002c0098e95005b00340684013805a49f43f492170fe21b8433c800b0a0200e400982d3008e23bc876930312aa20a431182ad053a041a023c037005a140401c927d0fe21b84005869110522d4c0238afd15be31cc03f4047801600dc0168501007212c42a7854500221a9c02380bf00fe059c0e48b0b1e0e033404440478d4e4c0c14c882924fa1fc437090eb0fd2485c3f587cd0016017c63e80491142186c4b1838f03f608ec359402d818e00dc005897900b62c84195802d00260fbc06d402da4fa1fa490b93030016106471482990fd61f3434685450aa200446e580150d4e186c4b184bf047600b201bc04b00b2011c00580370d06020c68b40378096011c02c8081038e49f43f886e100160234041803701c5023693e87f10dc2002c004803785c200da041d27d0fd64e3494188a101062efa025c04700b2071c93e87e9242e1fc437087eb2506012c0b184f100161a0c9f38bc08103011c0e380d880b3011c00581c71c5e002c7218c4b0ada1a643f58d1b25064e3404680832281012e0058d17292e2daa023c6910086011c34c87eb271a4a0c005804b00b2017e005868310522ff202cc0470d321fac9c6928301060162025cc4b0106346a023c6990fe21b8400580471bb235b40758161007238bc2868c9c808f011c34c87f50ece0aac1a18058808f19e405886990fd2485c3f886e10fd64a0c169800b1ad2243c69e8bfd2606106417090eb12aa43b414e8b531ace35740ce80bb0072146c10c8a2d0692011c02593991a9603fc12e405b801638ac4148d5c80b3002c68b8829199d012e00580110d321fa490b87eb271a150c0728d3d1bb203cc60e40458d22061409f403b810200ac9de885300b100769c281fb0039008607d802b0416186419786df041a132c35386910b22043c051850500720fa418d805e803b0084015400b80b600ec34c87eb0f7a0074022804b019e167c268800b0b4215343f492170fe21b843e6825119e619e432781dd19de23840788cc6819f153400e858919dd012e01d854d003a012c00e86990fd61ef402281fb0ced011601d801d008a033c2a680df0d321fac33c87e9242e1f348538955063a3c8206fc6990fea1d9c8e38d40819f007401d80cf0a9a3782067c01d0d321fac3de803b250622fca3c84d327323092022c01d0d321fac94187bd008a07ec9c28194808b019c09f403b8d321fac3de801d0016033c6de8ce71b723d5431081fb008a04fc01d8006819f512434c87eb0fe21b8461880cf0d05034e8328eba80b7002c00681b6803b512400e404d966e2b448e38ae2803b013400e86990fd61ef40ca81fb0f9a1a0c0058589117e0e94866861b216a2aac06980bf00b5034e34c868300161fac3de88bf074a06540fd87cd0b1243349e6404d803a1a643f587bd032a07ec3e686830016162445f83a5219a186c026810d216a523a026c01d036e1a643f587bd032a07ec3e686830016162445f83a5219a1fc430d87bd0dc2167416c8b23155631442a785450d1a30c400880d3009a511200ec6990fd61ef434188bf074a06540fd87cd00161624866816a8017007400586990fd2485c3f587cd0f7a0b4c1ae80df113a16247aa8d5f0cf2188477f8f2112aa4e1c2a9819d03ca104432784b30a5a03f629b801081bf037c34c87eb21f61ef40ca86990fd643ec2f98d5e81ef1b8498840f3a80a42bc0aa85530a4e12dc00840f18cf2) (q (ReplayFast.packedGroup 6 0x200bc0cf0c6617fc9044003807e000400b80d1000603643538023003a01fc022854f00560aac3f68339004d01160a882ab019a1fb200ec003003a153c02d82a526221f6439f928300be022200ec0a101ba0072011c0450a9e008a001c06f0a9e000a01fc4f9002f012400a80c709f6032425f8ebf01fe0f240718017180e0b4200bc0490192031c00a8001007e188427d84bf0a4600e475f80ff01c6013400b808501be03dc3a6404d8c420af4340926d0e9a1d1c370921724e2188c87586410d821afc172849709360a241a380c4809301e407080e3291a000201fc0470a96008a00bc04d0a96005a01bc1d50099008615f82bd006d007e024854d0089000600f80010032007c04f854b09f2020200fc01f010600060288001010e008401f8339000202d4043408381061a0c0108001010e00fc19c80c10a9a0292001c003019501e60018078815b000c05640ef8006053a06ec00301b9023e001808e8173000c05c406f800601ba018c0030061026e001809a801f000c00740a9800602a2075c003024903a60018b4e81cf000c47f40e58006139a071c00322c9038600189cc81bf000c70240db8006301206cc003132903560018ec281a3000c58140cf80062c9a066c00325e5032600191d6818f000c8ad40c3800622ba05dc00319a502ce0018d628163000c6dd40af80062e62055c003184502960018dde8147000c6a140a180062a4204fc003166902760018c028123000c5f7408d80062f7a044c003185d021e0018d728107000c7034081800638da02dc003174d01660018bbc80af000c5c0405180062f2a027c003110501360018cb28097000c6bb40498006378a023c0031c7501160018e0a807f000c691403d800633c201dc00316dd00de0018c68805f000c67e402d8006315a015c00315c9009e0018ad28047000c59c40218006392a00ec0031551005e0018abe8003000c0008011003a000c0008011038e005a000c0030002383c0338001800200640018e3500062cd400086a700fe15446ef40018002008427c80030002383a010c0031c69000600186831796000403c82091a460a94556802301ce1f6432281c707ee009c00a40018042071c0004021800638dc00080150a7e152427d84bd0022377c81a8ebf0d4e022c514811100aa18c2000c0031c1e000400185111c6900060018b35003e15446ef84fb00020f2460f877b14e5007e0018e0e803b151459a40178a7e38da005c00327362f2a002c0030be6315a001c003003a002c0028591019207ec00f80850d1a1a643f5928313b201840ac4005803a00dc008800b003a005c01d81fb00061a643f592830009005e00f801d0016021400e80170016011400e88530d4e007c0058e7d252a03a200bc0170d321fac941801d0006002c02281fb0a96056200bc0110d321fa490b80030042005c34c87eb250614fc0ac82010011008600f801d010a002a00fc03d003b000c00a4017951e2a4c54491e91519001629f81588007002c00e861700420f0438d8087000a379400180170d321fac3f8873f0dc2007c01581c7015d00ae025820104c1008600e800b000a005c001861700423694967848d0d4e02ac05787be8043002c00284f9002e000c02886990fd64a0c0108c17005600442a08ba918624f9c67f402b9e8e3adc01740218d321fd43b3801d0016001427c801700061a447b292951cfa083c3dc863503ce027400881c7014a15041998ba92592012200fcb510d060a9406a400589f2005c00180050fd61a62002c73f250600142a78ba9054a017c2ee4005a5062a4c2ee93e715a9000e001801d00160514058802d002e03ec6e687d08007007400581450162000c016801701f6185c2c8813301420cc436f80050fa1007600b800b003a1a9c00f80471fde00ac0108085160900ae005801d0d4e011c7f786990fe21b8401581fb002e00fc280803901d6124c6ba852b1ae1012e5e686a31791011e00b800b005607ec023804d009602bc34c87eb0e7e1fc43708fab0c89013600580170d321fac941802b03f62d449c28b708097002c00b802b0d321fac39f81fb009604e4341404b803e1a643f59283003a002c01581fb002e4a7416882bb0d92141427c809f138a16bc0484047805607ec01f401d802e004400e80b1038e25ea01fc6990fd64a0c612938519e50076005801d002e0214893401d8022005c00e85431735007e2808050803b005c34c80110a864e8c45b80f91a89005e00e8047002e004427c8541000e20a40da40178a0a011c00b813f00161a442808a73079a305c022804b003a0ad4058831b023a01647c3803f0b52181c11188150185005e00e804b0162007c00580170b563d9494a809c803f002c00b85ab0b6e16d400e80b10096011c348913b009e016c38d86070a0a1594748809f06360a7c0d48e5705f9005e026801f00ae005c00e800b0d2200e42828e4f06362bdc02e844520e1013600e80b10096002c7b292951cfa00be31a87b9013d00760e4804b008e49f43f886e10fd64a0c39f800b010200741529497040219147d5826105a21234043873302fa03bc580401d8016011c025808124fa1fac941802f151e153c00e402f8016011c0258081039206ec93e87f30e321fa490b87eb25064c0c20c90ed0aa60224041802f009a0fbc286886f01b62a12044ca8d0282) (ReplayFast.packedGroup 5 0x34227844509f2078c00085d702223f4c23c847d00724aa42ff803f002d008627e800f0032010a00ac033002313fc27e800d062e00448f54013801200dc02c401189fa45b4007c4ff09fa003418b84fd002213ec00784f92226036c25391ea802313fc27e800d062e13f400784ff006212f426e85a909f613e488980db094e00347ca86dd017a03d45f4400f89fa13fc27d800d0022185c1e4800f062e0172007c4ff001e004c38984fd09f6003425e8317037202643034013802213f427f800f00a613ec00684bd00320444045831703720152008c4fd09f613e406d84a7097a00540888013001e014c00891eb1f2a015200ac00f00d2004e27e84ff001e13ec00684bd0c32006438983170372026430384db00b9003e00784fd09f6006400684f90026449406d80ff01360144010874d0a921b8402c92130165004e08b81110032003440c84fd09f613e48a584a701b6136c0118011002a00d425e80130d1601ec94f805e802b13f40069495016e004e06791ec802313f400682e2801f13f4001400d89fa13fc026800d097a00c4030800f09f20f241de83c3002a036c37f80110b220254954830d041e030c02780e70402457a008c0db0c0e00ac843400f801e13e4030804d097a004c30b84dd023204d4076805b0e560042009c04d097a0034030800f002613ec80d40238d560c0a007c4f9001a12f4030868f001e07ec1078075004614fc02c82a501dd003e27c800d09f6013400084bd09ba0444347901b14e61aac25380db0092029c00785a70c0e01cc0fc8941006a018c1f48411005a0ba490085530a9200a40234063822200d41f483b4801f003c41b4061809a12f41e78e9b0005017e01691b320ca10ec05c405b897a10ac069402da3b6418c01691de809b13f40264051815e02ac01e80a3054e3c5a026c4fb09fe00c400680e9042218240159036809302bc05589450079011618b808e80830aac051402180420b3201fcb4d005a37da01cc68b097a11ec23c84ff1f3500561e18ae6800b001400a402d87e600e2015c0710071009e24b8038802314f400840238d4e004200ec003003a00e40208003000200b4011807909f202242a68026803b0004016802300f20074013c0250155008e01180ab004e1534044402789f2002401185490155008e07d8002802b009c016800101220224015809d012e153403c80ab0c2e000c00a8541065a008a013c4f90212018401380008057019419c86490359009e0728109005a00140488027011a152405584fb0072125c31f87d90f9a3c84852861100f203ac2c2868d00c5009e161833f0215008e05f8010803b124c01683a91f82))) (q (ReplayFast.packedGroup 3 0x940254005801e035400280570152002c3f6400580022514002400f8176003c01d80ad02564bc2007c0fb00f2024401780bb001e00443ec80ad267d00463de92831225003e07d8079040a0242006c54d0145002627e800d001e084427e8009001b0064001400989fa13ec008800d001e005c010800900f212f400983a509ba03fc00a91ba8043009c02c4009804e002200bc5110c120112009c027002500562c48000802313f40018015002213f427d800d097a006401080170046071c22884431fa61c4499780fd255201ac4908077070214fc03e80588047005c27d84f903c6024c0c48938802f006400784fb09fa) (q (ReplayFast.packedGroup 1 0x7c0008007000a002c05880cd0556035a005c621000e00142a6803d067201043f64007800e0034002c00f0002001400e80fb057e01e499581fb0036) (ReplayFast.packedGroup 0 0x6d0012000c0338003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39154 : (runProg 6 (evenMask 217) (s39154,get4 s39154 0) p39154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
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
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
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
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h56 h64 h68 h80 h84 h87 h90 h93 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s39154 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R Z6735 u68 68),(R u1 Z4 1)⟩,⟨(R u20 Z875 20),Z4801,Z7809,(R u20 Z875 20)⟩,⟨Z1847,(R (R Z5348 u90 90) u117 117),Z1847,Z1847⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5779 u117 117),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4247,(R (R Z6867 u52 52) u68 68),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1127,Z4925,Z1127,Z1127⟩,⟨(R u71 Z2018 71),Z5444,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3031 57),(R (R Z6022 u52 52) u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z452,(R (R Z4419 u93 93) u127 127),Z7145,Z452⟩,⟨Z1390,(R Z5008 u117 117),Z1390,Z1390⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5559 u93 93),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3386,Z6268,Z3386,Z3386⟩⟩,⟨⟨(R u80 Z679 80),Z4655,(R Z7566 u52 52),(R u80 Z679 80)⟩,⟨(R u80 Z1651 80),Z5245,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u108 (R u80 Z2499 80) 108),(R Z5662 u127 127),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,⟨Z3642,(R Z6526 u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3995 u93 93),(R Z6757 u68 68),(R u65 Z24 65)⟩,⟨Z943,(R Z4824 u93 93),Z943,Z943⟩,⟨Z1899,(R (R Z5369 u90 90) u117 117),Z1899,Z1899⟩,⟨(R u56 Z2827 56),(R Z5831 u127 127),(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨Z295,(R Z4292 u90 90),Z6894,Z295⟩,⟨(R u20 Z1193 20),(R Z4944 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2058,(R Z5469 u117 117),Z2058,Z2058⟩,⟨(R u108 Z3116 108),Z6076,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z491 u90 90),Z4482,(R Z7238 u28 28),(R Z491 u90 90)⟩,⟨Z1464,Z5036,Z1464,Z1464⟩,⟨(R u108 Z2294 108),(R (R Z5580 u93 93) u127 127),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3446,Z6384,Z3446,Z3446⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4696 u117 117),Z7607,(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1704 65),Z5271,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5696,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3691,Z6572,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4064,(R Z6813 u68 68),(R u1 Z40 1)⟩,⟨Z1044,Z4847,Z1044,Z1044⟩,⟨(R u46 Z1939 46),(R (R Z5399 u90 90) u117 117),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z5858 u117 117),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4340,Z6973,(R u71 Z329 71)⟩,⟨(R u57 Z1244 57),(R Z4965 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2117 121),(R (R Z5505 u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6142,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4528,Z7309,(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1568,(R Z5196 u90 90),Z1568,Z1568⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5604 u117 117),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3530,Z6426,Z3530,Z3530⟩⟩,⟨⟨(R u80 Z797 80),Z4738,(R Z7696 u28 28),(R u80 Z797 80)⟩,⟨Z1750,(R Z5299 u117 117),Z1750,Z1750⟩,⟨Z2611,Z5726,Z2611,Z2611⟩,⟨Z3780,Z6632,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4116,(R (R Z6842 u28 28) u68 68),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4882 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1977,(R Z5423 u93 93),Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R Z5982 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R Z4377 u93 93),Z7096,Z387⟩,⟨(R Z1363 u28 28),Z4986,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R (R Z5528 u93 93) u117 117),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3335,Z6202,Z3335,Z3335⟩⟩,⟨⟨Z621,(R Z4587 u127 127),(R Z7510 u52 52),Z621⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5221 u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2426 u43 43),(R Z5634 u117 117),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3606,Z6484,Z3606,Z3606⟩⟩,⟨⟨(R u1 Z825 1),Z4782,(R Z7751 u28 28),(R u1 Z825 1)⟩,⟨(R Z1790 u43 43),(R (R Z5326 u90 90) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2655,(R (R Z5749 u117 117) u127 127),Z2655,Z2655⟩,⟨Z3832,Z6708,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3895,(R Z6740 u68 68),(R u1 Z12 1)⟩,⟨Z882,(R Z4809 u117 117),(R Z7832 u52 52),Z882⟩,⟨(R u108 Z1855 108),(R Z5353 u90 90),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z5785 u117 117) u127 127),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z267,(R (R Z4260 u90 90) u93 93),(R Z6877 u68 68),Z267⟩,⟨(R u7 Z1137 7),Z4930,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R Z5450 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),Z6030,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z461,Z4432,Z7153,Z461⟩,⟨Z1426,Z5014,Z1426,Z1426⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z5564 u93 93),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3413,(R Z6288 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u80 Z689 80),(R Z4660 u117 117),Z7583,(R u80 Z689 80)⟩,⟨(R u1 Z1663 1),(R Z5254 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),(R Z5668 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,(R Z6534 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4010,(R Z6776 u68 68),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),Z4828,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1919,(R Z5375 u90 90),Z1919,Z1919⟩,⟨Z2836,Z5838,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4300 u90 90) u117 117),(R Z6899 u52 52),(R u7 Z304 7)⟩,⟨(R u20 Z1199 20),(R Z4950 u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2078,Z5483,Z2078,Z2078⟩,⟨(R u126 Z3195 126),Z6098,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z514,Z4494,(R Z7252 u28 28),Z514⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5041 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2300 46),Z5587,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3498,Z6400,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z745 71),(R Z4707 u127 127),(R Z7632 u52 52),(R u71 Z745 71)⟩,⟨Z1724,(R Z5276 u127 127),Z1724,Z1724⟩,⟨Z2589,(R Z5701 u127 127),Z2589,Z2589⟩,⟨Z3735,Z6584,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4072,(R (R Z6819 u28 28) u68 68),(R u1 Z44 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z4855 u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1956,(R Z5406 u90 90),Z1956,Z1956⟩,⟨(R u57 Z2941 57),(R Z5868 u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4352,(R Z6990 u52 52),(R u7 Z335 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z4969 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5511 u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3306 126),(R Z6162 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u108 (R u80 Z579 80) 108),Z4557,Z7370,(R u108 (R u80 Z579 80) 108)⟩,⟨Z1574,(R Z5201 u90 90),Z1574,Z1574⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5610,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3564,Z6438,Z3564,Z3564⟩⟩,⟨⟨(R u80 Z803 80),Z4744,(R Z7716 u52 52),(R u80 Z803 80)⟩,⟨Z1755,(R Z5306 u127 127),Z1755,Z1755⟩,⟨(R Z2634 u52 52),(R Z5731 u127 127),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3789,(R Z6646 u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4196,(R (R Z6847 u28 28) u68 68),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,Z4887,Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R Z5429 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R (R Z5990 u28 28) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4390 u93 93),Z7102,(R u1 Z398 1)⟩,⟨Z1370,Z4991,Z1370,Z1370⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5534 u93 93),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3352,Z6214,Z3352,Z3352⟩⟩,⟨⟨Z632,Z4630,Z7517,Z632⟩,⟨(R u80 Z1635 80),(R Z5228 u93 93),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u107 Z2440 107),(R Z5639 u117 117),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3611,(R Z6496 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z843 65),(R Z4787 u90 90),(R Z7760 u28 28),(R u65 Z843 65)⟩,⟨(R u107 Z1805 107),(R (R Z5332 u90 90) u93 93),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2659,Z5763,Z2659,Z2659⟩,⟨Z3858,(R Z6715 u68 68),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3947,(R Z6745 u68 68),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4814 u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,(R (R Z5359 u90 90) u117 117),Z1871,Z1871⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5819 u117 117),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z287,(R Z4266 u90 90),Z6885,Z287⟩,⟨(R u7 Z1145 7),Z4935,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,Z5456,Z2041,Z2041⟩,⟨Z3071,Z6048,Z3071,Z3071⟩⟩,⟨⟨Z473,Z4450,(R Z7170 u52 52),Z473⟩,⟨(R (R Z1441 u84 84) u90 90),Z5019,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u108 Z2281 108),(R (R Z5568 u93 93) u117 117),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3427,Z6356,Z3427,Z3427⟩⟩,⟨⟨Z705,(R Z4670 u127 127),(R Z7589 u28 28),Z705⟩,⟨(R u1 Z1675 1),Z5260,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2535 121),(R Z5683 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3661,(R Z6548 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4030,(R Z6797 u68 68),(R u65 Z32 65)⟩,⟨(R u20 Z976 20),Z4836,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1923 u117 117),(R (R Z5381 u90 90) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z5843 u117 117),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4311 u90 90) u127 127),Z6920,(R u7 Z317 7)⟩,⟨Z1222,Z4954,Z1222,Z1222⟩,⟨(R Z2082 u120 120),(R Z5490 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3201 126),Z6114,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4506,Z7265,(R u107 Z523 107)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5047 u117 117),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2310,(R Z5594 u117 117),Z2310,Z2310⟩,⟨Z3506,Z6408,Z3506,Z3506⟩⟩,⟨⟨(R u80 Z785 80),(R (R Z4720 u117 117) u127 127),(R Z7646 u28 28),(R u80 Z785 80)⟩,⟨Z1734,(R Z5288 u117 117),Z1734,Z1734⟩,⟨Z2596,Z5709,Z2596,Z2596⟩,⟨Z3756,Z6602,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,(R (R Z6829 u28 28) u68 68),(R u65 Z68 65)⟩,⟨Z1076,Z4862,Z1076,Z1076⟩,⟨Z1963,(R (R Z5411 u90 90) u127 127),Z1963,Z1963⟩,⟨(R u121 Z2949 121),(R Z5958 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4356 u117 117),Z7045,(R u7 Z341 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z4975 u93 93) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2141 46),(R (R Z5517 u93 93) u117 117),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3321,Z6180,Z3321,Z3321⟩⟩,⟨⟨(R u108 Z588 108),Z4566,Z7492,(R u108 Z588 108)⟩,⟨Z1585,(R (R Z5207 u90 90) u127 127),Z1585,Z1585⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5615,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3570,Z6450,Z3570,Z3570⟩⟩,⟨⟨(R u80 Z808 80),(R Z4750 u127 127),(R Z7734 u28 28),(R u80 Z808 80)⟩,⟨Z1760,(R Z5314 u90 90),Z1760,Z1760⟩,⟨Z2643,Z5736,Z2643,Z2643⟩,⟨Z3806,Z6664,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4214,(R Z6856 u68 68),(R u20 Z161 20)⟩,⟨Z1116,Z4896,Z1116,Z1116⟩,⟨(R u7 Z1995 7),Z5433,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6000 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4402 u93 93),Z7121,(R u65 Z422 65)⟩,⟨Z1376,(R Z4998 u117 117),Z1376,Z1376⟩,⟨(R u107 Z2226 107),(R Z5540 u93 93),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3372,Z6232,Z3372,Z3372⟩⟩,⟨⟨(R Z650 u93 93),Z4643,(R Z7524 u28 28),(R Z650 u93 93)⟩,⟨(R u80 Z1640 80),(R (R Z5234 u93 93) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z5646 u127 127),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3616,Z6504,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z851 65),(R Z4792 u90 90),(R (R Z7768 u28 28) u52 52),(R u65 Z851 65)⟩,⟨Z1819,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1819,Z1819⟩,⟨Z2663,Z5768,Z2663,Z2663⟩,⟨Z3862,(R Z6720 u68 68),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3988 u90 90),(R Z6751 u68 68),(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4819 u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1893,(R Z5365 u90 90),Z1893,Z1893⟩,⟨(R u126 Z2816 126),Z5826,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z291,(R Z4276 u90 90),Z6890,Z291⟩,⟨Z1182,(R Z4939 u90 90),Z1182,Z1182⟩,⟨Z2048,(R Z5463 u127 127),Z2048,Z2048⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6058,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z487 u90 90),Z4470,Z7210,(R Z487 u90 90)⟩,⟨(R Z1445 u84 84),Z5031,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u108 Z2285 108),(R Z5575 u93 93),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3437,Z6368,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z722 7),Z4687,(R Z7594 u28 28),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),Z5266,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R Z5689 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3668,(R (R Z6562 u28 28) u52 52),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4046 u127 127),(R (R Z6808 u28 28) u68 68),(R u1 Z36 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z4842,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1928,(R Z5395 u90 90),Z1928,Z1928⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R Z5849 u117 117) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4322,(R Z6957 u52 52),(R u71 Z322 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z4959,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2100 57),(R Z5498 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3208 126),Z6124,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z540,Z4524,(R Z7285 u52 52),Z540⟩,⟨Z1557,(R Z5056 u127 127),Z1557,Z1557⟩,⟨(R Z2344 u110 110),Z5600,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3522,Z6416,Z3522,Z3522⟩⟩,⟨⟨(R u80 Z791 80),Z4734,(R Z7665 u52 52),(R u80 Z791 80)⟩,⟨Z1743,Z5293,Z1743,Z1743⟩,⟨Z2605,(R Z5713 u117 117),Z2605,Z2605⟩,⟨Z3763,Z6620,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4107 u117 117),(R (R Z6837 u52 52) u68 68),(R Z87 u68 68)⟩,⟨Z1088,Z4876,Z1088,Z1088⟩,⟨(R Z1972 u110 110),(R Z5418 u93 93),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2953 121),(R Z5974 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4370 u93 93),Z7088,(R u71 Z364 71)⟩,⟨Z1358,Z4981,Z1358,Z1358⟩,⟨(R u108 Z2166 108),(R Z5524 u93 93),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3326,Z6190,Z3326,Z3326⟩⟩,⟨⟨Z606,Z4582,(R Z7502 u28 28),Z606⟩,⟨(R (R Z1604 u87 87) u127 127),Z5212,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2411,(R Z5628 u117 117),Z2411,Z2411⟩,⟨Z3591,Z6464,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z814 1),Z4777,(R Z7742 u28 28),(R u1 Z814 1)⟩,⟨Z1765,(R Z5319 u90 90),Z1765,Z1765⟩,⟨Z2648,(R Z5742 u127 127),Z2648,Z2648⟩,⟨Z3827,(R Z6682 u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4228,(R (R Z6861 u52 52) u68 68),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1123,(R Z4903 u127 127),Z1123,Z1123⟩,⟨(R u71 Z2010 71),(R Z5439 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3019 57),(R Z6008 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4408 u93 93) u117 117),(R Z7130 u28 28),(R u65 Z430 65)⟩,⟨Z1384,Z5004,Z1384,Z1384⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5545 u93 93),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3380,Z6252,Z3380,Z3380⟩⟩,⟨⟨(R u46 Z659 46),Z4649,Z7541,(R u46 Z659 46)⟩,⟨(R u80 Z1644 80),Z5239,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2489 80),Z5653,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3632,Z6512,Z3632,Z3632⟩⟩,⟨⟨Z859,(R Z4797 u90 90),Z7798,Z859⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5344 u90 90),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2695,(R Z5773 u127 127),Z2695,Z2695⟩,⟨Z3868,(R Z6726 u68 68),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R Z6737 u68 68),(R u1 Z5 1)⟩,⟨(R u20 Z877 20),Z4803,(R Z7810 u52 52),(R u20 Z877 20)⟩,⟨(R u108 Z1849 108),(R Z5350 u90 90),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2715 u84 84) u120 120),Z5781,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4248,(R (R Z6872 u52 52) u68 68),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1128,Z4926,Z1128,Z1128⟩,⟨(R u71 Z2019 71),Z5446,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),(R (R Z6024 u52 52) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z453,Z4422,Z7147,Z453⟩,⟨Z1391,Z5010,Z1391,Z1391⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5560 u93 93),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3388,Z6272,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z680 80),Z4656,(R Z7568 u28 28),(R u80 Z680 80)⟩,⟨(R u80 Z1652 80),(R Z5246 u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2500 80),Z5664,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3644,(R Z6528 u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4001,(R Z6759 u68 68),(R u65 Z25 65)⟩,⟨Z958,(R (R Z4825 u93 93) u127 127),Z958,Z958⟩,⟨Z1902,(R Z5371 u90 90),Z1902,Z1902⟩,⟨(R u56 Z2828 56),(R Z5833 u117 117),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z296,(R Z4295 u90 90),Z6895,Z296⟩,⟨(R u20 Z1194 20),(R Z4945 u90 90),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2067,(R Z5472 u127 127),Z2067,Z2067⟩,⟨(R u108 Z3117 108),Z6080,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z492 u90 90),Z4484,Z7243,(R Z492 u90 90)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5037,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2295,(R (R Z5582 u93 93) u117 117),Z2295,Z2295⟩,⟨Z3447,Z6392,Z3447,Z3447⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4702,Z7613,(R u80 (R u71 Z739 71) 80)⟩,⟨Z1706,Z5272,Z1706,Z1706⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5697 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3696,Z6576,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4067 u93 93),(R (R Z6816 u52 52) u68 68),(R u1 Z41 1)⟩,⟨Z1046,(R Z4848 u127 127),Z1046,Z1046⟩,⟨Z1951,(R Z5401 u90 90),Z1951,Z1951⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R Z5859 u117 117) u127 127),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4342,Z6976,(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R Z4966 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),(R Z5508 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6144,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z573 80),Z4530,(R Z7322 u28 28),(R u80 Z573 80)⟩,⟨Z1569,(R Z5197 u90 90),Z1569,Z1569⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5606,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3531,Z6428,Z3531,Z3531⟩⟩,⟨⟨(R u80 Z798 80),Z4739,Z7705,(R u80 Z798 80)⟩,⟨Z1752,Z5301,Z1752,Z1752⟩,⟨Z2612,Z5727,Z2612,Z2612⟩,⟨Z3783,Z6634,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4119 u127 127),(R (R Z6843 u28 28) u68 68),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,Z4883,Z1103,Z1103⟩,⟨(R u7 Z1981 7),(R Z5424 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),(R Z5984 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4380 u93 93),(R Z7097 u28 28),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R Z4987 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5530 u93 93),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3337,Z6204,Z3337,Z3337⟩⟩,⟨⟨Z623,(R Z4588 u127 127),(R Z7512 u28 28),Z623⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5224 u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2427 u43 43),Z5636,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3608,(R Z6488 u52 52),Z3608,Z3608⟩⟩,⟨⟨(R u1 Z827 1),(R Z4783 u127 127),(R (R Z7752 u28 28) u52 52),(R u1 Z827 1)⟩,⟨(R Z1791 u43 43),(R (R Z5327 u90 90) u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2656,(R Z5752 u127 127),Z2656,Z2656⟩,⟨Z3833,(R Z6710 u52 52),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3907,(R Z6741 u68 68),(R u1 Z13 1)⟩,⟨Z897,Z4811,(R Z7848 u52 52),Z897⟩,⟨(R u108 Z1858 108),(R Z5355 u90 90),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2732,(R Z5788 u127 127),Z2732,Z2732⟩⟩,⟨⟨Z268,(R Z4262 u90 90),(R (R Z6881 u52 52) u68 68),Z268⟩,⟨(R u7 Z1139 7),Z4931,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2024,Z5452,Z2024,Z2024⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6032,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z462,Z4437,Z7155,Z462⟩,⟨Z1427,Z5015,Z1427,Z1427⟩,⟨(R u108 (R u107 Z2278 107) 108),(R (R Z5565 u93 93) u127 127),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3422,Z6292,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z690 80),Z4666,(R Z7586 u52 52),(R u80 Z690 80)⟩,⟨(R u1 Z1666 1),Z5256,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),Z5670,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3651,(R Z6536 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4012,(R Z6794 u68 68),(R u65 Z29 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z4831,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z1920 u117 117),(R Z5376 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2838,(R Z5839 u117 117),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z306 7),(R Z4306 u90 90),Z6900,(R u7 Z306 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z4951 u90 90) u127 127),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2079 u120 120),(R Z5484 u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3197 126),Z6100,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4495,(R (R Z7255 u28 28) u52 52),(R Z515 u43 43)⟩,⟨(R u126 Z1541 126),(R Z5043 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 Z2304 46),Z5588,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3501,Z6402,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z746 71),(R Z4715 u117 117),(R Z7633 u28 28),(R u71 Z746 71)⟩,⟨Z1726,Z5285,Z1726,Z1726⟩,⟨Z2590,(R Z5703 u117 117),Z2590,Z2590⟩,⟨Z3752,Z6592,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4073,(R Z6821 u68 68),(R u1 Z45 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z4857,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1957,(R (R Z5407 u90 90) u127 127),Z1957,Z1957⟩,⟨(R u57 Z2946 57),(R (R Z5871 u117 117) u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4353 u117 117),(R Z6993 u28 28),(R u7 Z337 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4971 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),(R Z5513 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6164 u52 52),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u108 Z582 108),Z4560,Z7489,(R u108 Z582 108)⟩,⟨Z1577,(R Z5203 u90 90),Z1577,Z1577⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5611,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3566,Z6440,Z3566,Z3566⟩⟩,⟨⟨(R u80 Z805 80),Z4745,Z7717,(R u80 Z805 80)⟩,⟨Z1756,(R Z5308 u117 117),Z1756,Z1756⟩,⟨(R Z2635 u52 52),Z5732,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3801,Z6650,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4206,(R Z6848 u68 68),(R u20 Z158 20)⟩,⟨Z1112,(R Z4888 u127 127),Z1112,Z1112⟩,⟨(R u7 Z1990 7),(R (R Z5430 u93 93) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R (R Z5992 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4392 u93 93),Z7104,(R u65 Z415 65)⟩,⟨Z1372,Z4992,Z1372,Z1372⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5535 u93 93),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3353,Z6216,Z3353,Z3353⟩⟩,⟨⟨(R Z646 u93 93),Z4631,(R Z7520 u52 52),(R Z646 u93 93)⟩,⟨Z1637,(R Z5229 u93 93),Z1637,Z1637⟩,⟨(R Z2451 u127 127),Z5641,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3613,Z6498,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z845 65),(R Z4788 u90 90),(R (R Z7761 u28 28) u52 52),(R u65 Z845 65)⟩,⟨(R u107 Z1808 107),(R (R Z5333 u90 90) u93 93),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2660,(R Z5764 u117 117),Z2660,Z2660⟩,⟨Z3859,(R Z6717 u68 68),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3974,(R (R Z6746 u52 52) u68 68),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),(R Z4815 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1876,(R Z5361 u90 90),Z1876,Z1876⟩,⟨(R (R Z2743 u54 54) u61 61),Z5821,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z288,(R Z4268 u90 90),Z6887,Z288⟩,⟨(R u7 Z1146 7),(R Z4936 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2042 56),Z5457,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6050,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z479,Z4451,Z7174,Z479⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5020 u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 Z2282 108),(R Z5570 u93 93),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3428,Z6358,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R Z4671 u127 127),(R Z7590 u28 28),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),Z5261,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z5685,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,(R Z6550 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4034 u117 117),(R Z6798 u68 68),(R u65 Z33 65)⟩,⟨(R u20 Z982 20),(R Z4837 u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1924,(R Z5390 u90 90),Z1924,Z1924⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z5845,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4316 u93 93),(R Z6949 u28 28),(R u71 Z318 71)⟩,⟨(R (R Z1229 u84 84) u87 87),Z4955,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2083,Z5492,Z2083,Z2083⟩,⟨(R u126 Z3203 126),Z6116,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4510 u127 127),Z7267,(R u107 Z529 107)⟩,⟨Z1553,Z5049,Z1553,Z1553⟩,⟨(R Z2321 u61 61),Z5596,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3512,(R Z6410 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u80 Z787 80),(R Z4730 u127 127),(R Z7647 u28 28),(R u80 Z787 80)⟩,⟨Z1735,Z5290,Z1735,Z1735⟩,⟨Z2598,Z5710,Z2598,Z2598⟩,⟨Z3757,Z6604,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4084,(R Z6831 u68 68),(R u65 Z69 65)⟩,⟨Z1077,(R Z4864 u117 117),Z1077,Z1077⟩,⟨Z1966,(R (R Z5413 u90 90) u117 117),Z1966,Z1966⟩,⟨(R u121 Z2950 121),(R Z5960 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4362,Z7082,(R u7 Z344 7)⟩,⟨Z1341,(R Z4977 u93 93),Z1341,Z1341⟩,⟨(R u46 Z2154 46),(R Z5519 u93 93),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3322,Z6182,Z3322,Z3322⟩⟩,⟨⟨(R u108 (R u80 Z591 80) 108),Z4570,Z7494,(R u108 (R u80 Z591 80) 108)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5209,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2401,(R Z5616 u127 127),Z2401,Z2401⟩,⟨Z3572,Z6452,Z3572,Z3572⟩⟩,⟨⟨(R u80 Z809 80),(R Z4768 u90 90),(R Z7736 u28 28),(R u80 Z809 80)⟩,⟨Z1761,(R Z5315 u90 90),Z1761,Z1761⟩,⟨Z2645,(R Z5737 u127 127),Z2645,Z2645⟩,⟨Z3809,(R Z6668 u52 52),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z163,Z4216,(R Z6857 u68 68),Z163⟩,⟨Z1118,(R Z4897 u127 127),Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z5435,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6002 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4403 u93 93),Z7123,(R u65 Z424 65)⟩,⟨Z1378,Z5000,Z1378,Z1378⟩,⟨(R u107 Z2230 107),(R (R Z5541 u93 93) u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3373,Z6240,Z3373,Z3373⟩⟩,⟨⟨(R Z651 u93 93),Z4644,(R Z7526 u28 28),(R Z651 u93 93)⟩,⟨Z1641,Z5235,Z1641,Z1641⟩,⟨(R u108 Z2485 108),(R Z5648 u117 117),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3617,Z6506,Z3617,Z3617⟩⟩,⟨⟨(R u65 Z853 65),(R Z4793 u90 90),Z7769,(R u65 Z853 65)⟩,⟨Z1822,(R Z5340 u90 90),Z1822,Z1822⟩,⟨Z2664,Z5769,Z2664,Z2664⟩,⟨Z3863,(R (R Z6721 u28 28) u68 68),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3990,(R Z6753 u68 68),(R u65 Z21 65)⟩,⟨Z917,(R Z4820 u93 93),Z917,Z917⟩,⟨Z1894,(R Z5366 u90 90),Z1894,Z1894⟩,⟨(R u126 Z2818 126),(R Z5827 u127 127),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z292,(R Z4284 u90 90),(R Z6891 u28 28),Z292⟩,⟨(R u20 Z1183 20),(R Z4940 u90 90),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u56 Z2049 56),Z5465,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u108 Z3103 108),Z6060,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z488,Z4472,(R Z7217 u28 28),Z488⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5032 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u108 Z2286 108),(R (R Z5576 u93 93) u127 127),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3441,Z6376,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),Z4688,(R (R Z7595 u28 28) u52 52),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R Z5267 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2556 u117 117),Z5691,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3670,(R (R Z6564 u28 28) u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4056,(R Z6809 u68 68),(R u1 Z37 1)⟩,⟨Z1023,Z4843,Z1023,Z1023⟩,⟨Z1931,(R (R Z5396 u90 90) u127 127),Z1931,Z1931⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z5852 u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4324,Z6959,(R u71 Z324 71)⟩,⟨Z1235,Z4960,Z1235,Z1235⟩,⟨(R u57 Z2102 57),Z5501,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6128,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z546,Z4525,(R Z7290 u52 52),Z546⟩,⟨Z1560,(R Z5193 u90 90),Z1560,Z1560⟩,⟨(R Z2345 u110 110),Z5601,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3524,Z6418,Z3524,Z3524⟩⟩,⟨⟨(R u80 Z794 80),(R Z4735 u90 90),(R Z7688 u28 28),(R u80 Z794 80)⟩,⟨Z1744,(R Z5294 u117 117),Z1744,Z1744⟩,⟨Z2607,Z5715,Z2607,Z2607⟩,⟨Z3775,(R Z6622 u52 52),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z88,(R Z4108 u117 117),(R (R Z6839 u28 28) u68 68),Z88⟩,⟨(R (R Z1098 u30 30) u54 54),Z4877,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1974 u110 110),(R Z5419 u93 93),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2954 121),(R Z5976 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4371 u93 93),Z7090,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1359,Z4983,Z1359,Z1359⟩,⟨(R u108 Z2177 108),(R Z5525 u93 93),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3327,Z6192,Z3327,Z3327⟩⟩,⟨⟨Z609,Z4583,Z7503,Z609⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5215,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2415,(R Z5631 u127 127),Z2415,Z2415⟩,⟨Z3593,Z6468,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z817 1),Z4778,(R Z7743 u28 28),(R u1 Z817 1)⟩,⟨Z1768,(R Z5320 u90 90),Z1768,Z1768⟩,⟨Z2649,Z5745,Z2649,Z2649⟩,⟨Z3828,Z6686,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4235,(R Z6862 u68 68),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1124,(R Z4921 u90 90),Z1124,Z1124⟩,⟨(R u71 Z2012 71),Z5441,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),(R Z6010 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4414 u93 93),(R Z7132 u28 28),(R u65 Z431 65)⟩,⟨Z1386,Z5005,Z1386,Z1386⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R Z5547 u93 93) u117 117),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3382,(R Z6256 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u46 Z661 46),Z4650,Z7547,(R u46 Z661 46)⟩,⟨(R u80 Z1646 80),Z5240,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2490 80),Z5656,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3633,Z6514,Z3633,Z3633⟩⟩,⟨⟨Z864,(R (R Z4798 u90 90) u127 127),Z7800,Z864⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5345 u90 90),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2700,(R Z5775 u117 117),Z2700,Z2700⟩,⟨Z3875,(R (R Z6729 u52 52) u68 68),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R (R Z6738 u28 28) u68 68),(R u1 Z7 1)⟩,⟨(R u20 Z879 20),Z4806,(R Z7817 u52 52),(R u20 Z879 20)⟩,⟨Z1850,(R (R Z5351 u90 90) u127 127),Z1850,Z1850⟩,⟨(R Z2716 u84 84),(R Z5782 u127 127),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4256 u90 90),(R Z6875 u68 68),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),Z4927,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z5447,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),(R Z6026 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z456,Z4429,Z7149,Z456⟩,⟨Z1392,(R Z5011 u127 127),Z1392,Z1392⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z5561 u93 93),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3390,Z6276,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z681 80),(R Z4658 u117 117),(R Z7578 u28 28),(R u80 Z681 80)⟩,⟨Z1654,Z5251,Z1654,Z1654⟩,⟨Z2507,Z5665,Z2507,Z2507⟩,⟨Z3645,Z6530,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4002,(R (R Z6762 u52 52) u68 68),(R u65 Z26 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z4826,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1908,(R (R Z5372 u90 90) u127 127),Z1908,Z1908⟩,⟨(R u56 Z2830 56),(R (R Z5834 u117 117) u127 127),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z297,(R Z4296 u90 90),Z6896,Z297⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z4946 u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2069,Z5481,Z2069,Z2069⟩,⟨Z3119,Z6084,Z3119,Z3119⟩⟩,⟨⟨Z493,Z4486,(R Z7248 u28 28),Z493⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5038 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2297 46),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3449,(R Z6394 u52 52),Z3449,Z3449⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4703,(R Z7616 u52 52),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1712,(R Z5273 u117 117),Z1712,Z1712⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5698 u117 117),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3708,Z6580,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4068 u93 93),(R Z6817 u68 68),(R u1 Z42 1)⟩,⟨Z1047,Z4852,Z1047,Z1047⟩,⟨Z1953,(R (R Z5402 u90 90) u127 127),Z1953,Z1953⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z5862 u127 127),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4344,(R Z6980 u52 52),(R (R u71 Z333 71) u87 87)⟩,⟨(R u121 Z1276 121),(R Z4967 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5509 u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3302 126),Z6148,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z575,Z4535,(R Z7333 u28 28),Z575⟩,⟨Z1571,(R Z5198 u90 90),Z1571,Z1571⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5607 u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3534,Z6430,Z3534,Z3534⟩⟩,⟨⟨(R u80 Z799 80),Z4741,Z7707,(R u80 Z799 80)⟩,⟨Z1753,(R Z5302 u127 127),Z1753,Z1753⟩,⟨Z2613,(R Z5728 u117 117),Z2613,Z2613⟩,⟨Z3784,Z6636,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4120 u127 127),(R (R Z6845 u28 28) u68 68),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z4884,Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R Z5425 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2959 121),(R Z5986 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4382 u93 93),Z7098,(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),Z4989,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R (R Z5531 u93 93) u127 127),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3341,Z6208,Z3341,Z3341⟩⟩,⟨⟨Z625,Z4624,Z7513,Z625⟩,⟨Z1633,(R Z5225 u93 93),Z1633,Z1633⟩,⟨(R u107 Z2428 107),(R Z5637 u127 127),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3609,Z6492,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4785 u90 90) u93 93),(R Z7754 u28 28),(R u1 Z828 1)⟩,⟨(R u107 Z1799 107),(R (R Z5328 u90 90) u93 93),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2657,Z5761,Z2657,Z2657⟩,⟨Z3835,(R Z6712 u52 52),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3927,(R Z6742 u68 68),(R u1 Z14 1)⟩,⟨Z909,(R Z4812 u127 127),Z909,Z909⟩,⟨(R u108 Z1861 108),(R Z5356 u90 90),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2735,Z5817,Z2735,Z2735⟩⟩,⟨⟨Z269,(R Z4263 u90 90),(R (R Z6883 u52 52) u68 68),Z269⟩,⟨(R u7 Z1141 7),Z4932,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R Z5453 u127 127),Z2030,Z2030⟩,⟨(R u121 Z3059 121),Z6036,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z467,Z4442,(R Z7156 u52 52),Z467⟩,⟨Z1430,Z5016,Z1430,Z1430⟩,⟨(R u108 Z2279 108),(R Z5566 u93 93),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3424,Z6350,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z692 80),Z4667,Z7587,(R u80 Z692 80)⟩,⟨(R u1 Z1672 1),(R Z5257 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2516 57),(R Z5671 u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3656,(R Z6542 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4022,(R Z6795 u68 68),(R u65 Z30 65)⟩,⟨(R u20 Z971 20),Z4832,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1921 u117 117),(R (R Z5378 u90 90) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2839,Z5841,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z309 7),(R Z4307 u90 90),Z6905,(R u7 Z309 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z4952 u93 93),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R Z2080 u120 120),(R Z5487 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3199 126),Z6104,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4498 u117 117),Z7258,(R Z517 u43 43)⟩,⟨(R u126 Z1542 126),Z5045,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2306,Z5592,Z2306,Z2306⟩,⟨Z3503,Z6404,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z748 71),(R Z4716 u117 117),Z7638,(R u71 Z748 71)⟩,⟨Z1729,Z5286,Z1729,Z1729⟩,⟨Z2592,(R (R Z5704 u117 117) u127 127),Z2592,Z2592⟩,⟨Z3753,(R Z6596 u52 52),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4074,(R Z6822 u68 68),(R u65 Z66 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4858 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1960,(R (R Z5408 u90 90) u117 117),Z1960,Z1960⟩,⟨(R u57 Z2947 57),(R Z5954 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4354 u117 117),(R Z6995 u28 28),(R u7 Z338 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4972 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R Z5514 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,Z6168,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z584 80),Z4562,Z7490,(R u80 Z584 80)⟩,⟨Z1578,(R (R Z5204 u90 90) u117 117),Z1578,Z1578⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5612,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3568,(R Z6442 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R u80 Z806 80),(R Z4747 u117 117),(R Z7732 u52 52),(R u80 Z806 80)⟩,⟨Z1757,(R (R Z5309 u117 117) u127 127),Z1757,Z1757⟩,⟨Z2640,Z5733,Z2640,Z2640⟩,⟨Z3803,Z6652,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z159,Z4208,(R Z6849 u68 68),Z159⟩,⟨Z1114,Z4892,Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z5431,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z5996 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4396 u93 93),(R Z7105 u52 52),(R u65 Z418 65)⟩,⟨Z1373,Z4995,Z1373,Z1373⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5537 u93 93),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3355,Z6224,Z3355,Z3355⟩⟩,⟨⟨Z647,Z4632,(R Z7522 u28 28),Z647⟩,⟨(R u80 Z1638 80),(R (R Z5231 u93 93) u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2454,(R Z5642 u127 127),Z2454,Z2454⟩,⟨Z3614,Z6500,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z847 65),(R Z4789 u90 90),(R Z7762 u28 28),(R u65 Z847 65)⟩,⟨Z1814,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1814,Z1814⟩,⟨Z2661,Z5766,Z2661,Z2661⟩,⟨Z3860,(R Z6718 u68 68),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3976,(R Z6747 u68 68),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4816 u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1879,(R (R Z5362 u90 90) u127 127),Z1879,Z1879⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5822 u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z289,(R Z4272 u90 90),Z6888,Z289⟩,⟨(R u7 Z1148 7),(R Z4937 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2044 56),Z5458,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6052,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z481,Z4462,Z7203,Z481⟩,⟨(R Z1443 u90 90),Z5029,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u108 Z2283 108),(R (R Z5571 u93 93) u127 127),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3430,Z6360,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),Z4674,(R Z7591 u28 28),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z5263,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),(R Z5686 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,(R Z6552 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4035 u117 117),(R Z6801 u68 68),(R u65 Z34 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z4838,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1925,(R Z5391 u90 90),Z1925,Z1925⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z5846 u127 127),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4317,Z6950,(R u71 Z319 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z4956,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2089 57),(R Z5493 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),Z6118,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4514,(R Z7270 u52 52),(R u107 Z535 107)⟩,⟨Z1554,(R Z5052 u117 117),Z1554,Z1554⟩,⟨Z2336,(R Z5597 u127 127),Z2336,Z2336⟩,⟨Z3519,(R Z6412 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u80 Z788 80),(R Z4731 u127 127),(R (R Z7650 u28 28) u52 52),(R u80 Z788 80)⟩,⟨Z1740,(R Z5291 u127 127),Z1740,Z1740⟩,⟨Z2599,Z5711,Z2599,Z2599⟩,⟨Z3760,Z6610,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4092,(R Z6832 u68 68),(R u65 Z70 65)⟩,⟨Z1079,Z4866,Z1079,Z1079⟩,⟨Z1969,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1969,Z1969⟩,⟨(R u121 Z2951 121),(R Z5964 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4364,Z7084,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1352,(R (R Z4978 u93 93) u127 127),Z1352,Z1352⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5521 u93 93),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3323,Z6184,Z3323,Z3323⟩⟩,⟨⟨Z599,Z4571,Z7496,Z599⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5210,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2403,Z5625,Z2403,Z2403⟩,⟨Z3575,(R Z6456 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u80 Z810 80),Z4772,(R (R Z7739 u28 28) u52 52),(R u80 Z810 80)⟩,⟨Z1762,(R Z5316 u90 90),Z1762,Z1762⟩,⟨Z2646,(R Z5739 u117 117),Z2646,Z2646⟩,⟨Z3823,Z6672,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z194,Z4224,(R Z6858 u68 68),Z194⟩,⟨Z1119,(R Z4899 u117 117),Z1119,Z1119⟩,⟨(R u7 Z1997 7),Z5436,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6004 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4406 u93 93) u117 117),(R Z7126 u52 52),(R u65 Z427 65)⟩,⟨Z1379,(R Z5001 u127 127),Z1379,Z1379⟩,⟨(R u107 Z2233 107),(R Z5543 u93 93),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3375,Z6244,Z3375,Z3375⟩⟩,⟨⟨Z652,(R Z4646 u127 127),(R (R Z7529 u28 28) u52 52),Z652⟩,⟨(R u80 Z1642 80),Z5236,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u108 Z2486 108),(R (R Z5649 u117 117) u127 127),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3619,Z6508,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z854 65),(R Z4794 u90 90),Z7771,(R u65 Z854 65)⟩,⟨Z1825,(R Z5341 u90 90),Z1825,Z1825⟩,⟨Z2665,(R Z5770 u117 117),Z2665,Z2665⟩,⟨Z3864,(R Z6723 u68 68),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3993 u93 93),(R (R Z6754 u28 28) u68 68),(R u65 Z22 65)⟩,⟨(R u20 Z919 20),(R Z4821 u93 93),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1895,(R Z5367 u90 90),Z1895,Z1895⟩,⟨Z2825,(R Z5828 u117 117),Z2825,Z2825⟩⟩,⟨⟨Z293,(R Z4286 u90 90),Z6892,Z293⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z4941 u90 90),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2052,Z5466,Z2052,Z2052⟩,⟨(R u108 Z3107 108),(R Z6064 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z489 u90 90),Z4473,Z7218,(R Z489 u90 90)⟩,⟨Z1458,Z5034,Z1458,Z1458⟩,⟨(R u108 Z2287 108),(R (R Z5577 u93 93) u117 117),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3443,Z6380,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),(R Z4692 u127 127),(R Z7596 u28 28),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),Z5269,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R Z5692 u127 127),Z2560,Z2560⟩,⟨Z3689,(R Z6566 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4058 u90 90),(R Z6810 u68 68),(R u1 Z38 1)⟩,⟨Z1027,Z4844,Z1027,Z1027⟩,⟨(R u46 Z1935 46),(R Z5397 u90 90),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u56 Z2888 56),Z5855,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z326 71),Z4330,(R Z6961 u28 28),(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),(R Z4962 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5502 u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3231,(R Z6132 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z548,Z4526,Z7307,Z548⟩,⟨Z1563,(R (R Z5194 u90 90) u93 93),Z1563,Z1563⟩,⟨(R Z2346 u110 110),Z5602,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3527,Z6422,Z3527,Z3527⟩⟩,⟨⟨(R u80 Z795 80),Z4736,(R Z7690 u28 28),(R u80 Z795 80)⟩,⟨Z1746,Z5296,Z1746,Z1746⟩,⟨Z2608,(R Z5716 u127 127),Z2608,Z2608⟩,⟨Z3776,Z6626,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4114,(R (R Z6840 u28 28) u68 68),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4879 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1975 u110 110),(R Z5420 u93 93),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2955 121),(R Z5978 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4374 u93 93),Z7092,(R u80 (R u71 Z369 71) 80)⟩,⟨Z1360,Z4984,Z1360,Z1360⟩,⟨(R Z2187 u110 110),(R Z5526 u93 93),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3328,(R Z6196 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z615,Z4584,Z7506,Z615⟩,⟨Z1606,Z5216,Z1606,Z1606⟩,⟨(R Z2423 u43 43),Z5632,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3594,Z6472,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z819 1),Z4779,(R (R Z7746 u28 28) u52 52),(R u1 Z819 1)⟩,⟨(R Z1787 u43 43),(R (R Z5323 u90 90) u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2651,(R Z5746 u127 127),Z2651,Z2651⟩,⟨Z3829,Z6688,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4239 u117 117),(R Z6864 u68 68),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1125,Z4922,Z1125,Z1125⟩,⟨(R u71 Z2013 71),(R Z5442 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3022 57),(R Z6012 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,(R Z4415 u93 93),(R (R Z7135 u28 28) u52 52),Z436⟩,⟨Z1388,Z5006,Z1388,Z1388⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5549 u93 93),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3384,Z6260,Z3384,Z3384⟩⟩,⟨⟨(R u46 Z670 46),Z4652,(R Z7550 u52 52),(R u46 Z670 46)⟩,⟨(R u80 Z1649 80),Z5241,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u108 Z2497 108),Z5657,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3635,Z6516,Z3635,Z3635⟩⟩,⟨⟨(R u20 Z866 20),(R Z4799 u93 93),(R Z7801 u52 52),(R u20 Z866 20)⟩,⟨Z1845,(R Z5346 u90 90),Z1845,Z1845⟩,⟨Z2706,Z5777,Z2706,Z2706⟩,⟨Z3880,(R Z6731 u68 68),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3886,(R Z6739 u68 68),(R u1 Z11 1)⟩,⟨Z881,Z4807,(R Z7825 u52 52),Z881⟩,⟨(R u108 Z1852 108),(R Z5352 u90 90),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z5784 u117 117),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z247,(R (R Z4259 u90 90) u93 93),(R (R Z6876 u52 52) u68 68),Z247⟩,⟨(R u7 Z1135 7),Z4929,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z5448,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6028 u68 68),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z459,Z4431,(R Z7150 u52 52),Z459⟩,⟨Z1393,Z5013,Z1393,Z1393⟩,⟨(R u108 (R u107 Z2276 107) 108),(R (R Z5562 u93 93) u117 117),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3412,Z6284,Z3412,Z3412⟩⟩,⟨⟨Z683,(R Z4659 u117 117),Z7581,Z683⟩,⟨Z1659,Z5252,Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z5666,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,Z6532,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4003,(R Z6772 u68 68),(R u65 Z27 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z4827,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1918 u117 117),(R Z5374 u90 90),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u56 Z2834 56),(R Z5837 u127 127),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z298,(R (R Z4298 u90 90) u117 117),Z6898,Z298⟩,⟨(R u56 Z1197 56),(R (R Z4948 u90 90) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2077 u120 120),Z5482,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6092,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z496,Z4490,(R Z7249 u28 28),Z496⟩,⟨(R (R Z1471 u30 30) u61 61),Z5040,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2299 46),(R (R Z5586 u93 93) u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3458,Z6398,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z742 71),Z4704,(R Z7625 u52 52),(R u71 Z742 71)⟩,⟨Z1723,Z5275,Z1723,Z1723⟩,⟨Z2587,Z5700,Z2587,Z2587⟩,⟨Z3713,Z6582,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4071,(R Z6818 u68 68),(R u1 Z43 1)⟩,⟨Z1049,Z4854,Z1049,Z1049⟩,⟨Z1954,(R (R Z5404 u90 90) u117 117),Z1954,Z1954⟩,⟨(R u57 Z2939 57),(R Z5864 u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,Z4346,(R Z6982 u28 28),Z334⟩,⟨(R u121 Z1277 121),(R Z4968 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5510 u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3303 126),Z6152,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 Z578 80),Z4547,(R (R Z7360 u28 28) u52 52),(R u80 Z578 80)⟩,⟨Z1572,(R Z5200 u90 90),Z1572,Z1572⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5609,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3563,Z6432,Z3563,Z3563⟩⟩,⟨⟨(R u80 Z800 80),Z4743,Z7713,(R u80 Z800 80)⟩,⟨Z1754,Z5305,Z1754,Z1754⟩,⟨Z2632,Z5730,Z2632,Z2632⟩,⟨Z3787,Z6644,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4192 u90 90),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1106,(R Z4885 u117 117),Z1106,Z1106⟩,⟨(R u7 Z1986 7),(R (R Z5427 u93 93) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),(R Z5988 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4384 u93 93),Z7100,(R u1 Z395 1)⟩,⟨Z1369,(R Z4990 u127 127),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5532 u93 93),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3351,Z6212,Z3351,Z3351⟩⟩,⟨⟨Z629,Z4628,Z7515,Z629⟩,⟨Z1634,(R Z5227 u93 93),Z1634,Z1634⟩,⟨(R u107 Z2438 107),Z5638,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3610,(R Z6494 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z840 65),(R Z4786 u90 90),(R (R Z7757 u28 28) u52 52),(R u65 Z840 65)⟩,⟨(R u107 Z1802 107),(R (R Z5330 u90 90) u93 93),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2658,Z5762,Z2658,Z2658⟩,⟨Z3854,(R Z6713 u68 68),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3931,(R Z6743 u68 68),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4813 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1867 u68 68),(R Z5357 u90 90),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5818,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z270,(R Z4265 u90 90),Z6884,Z270⟩,⟨(R u7 Z1143 7),(R Z4933 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2036 56),Z5454,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6040,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z470,Z4445,(R Z7165 u52 52),Z470⟩,⟨Z1439,(R Z5017 u117 117),Z1439,Z1439⟩,⟨(R u108 Z2280 108),(R Z5567 u93 93),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3425,Z6352,Z3425,Z3425⟩⟩,⟨⟨(R Z703 u110 110),Z4668,(R Z7588 u28 28),(R Z703 u110 110)⟩,⟨(R u1 Z1674 1),Z5258,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2518 57),Z5681,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3658,(R Z6544 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4026,(R (R Z6796 u28 28) u68 68),(R u65 Z31 65)⟩,⟨(R u20 Z973 20),(R Z4834 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1922 u117 117),(R Z5380 u90 90),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2842,(R Z5842 u127 127),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z315 7),(R Z4308 u90 90),Z6918,(R u7 Z315 7)⟩,⟨(R u56 Z1202 56),Z4953,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2081 u120 120),Z5488,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3200 126),Z6108,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4500 u117 117),Z7264,(R Z519 u43 43)⟩,⟨(R u126 Z1546 126),(R Z5046 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2308,Z5593,Z2308,Z2308⟩,⟨Z3505,Z6406,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4718 u117 117) u127 127),(R Z7641 u52 52),(R u71 Z751 71)⟩,⟨Z1732,Z5287,Z1732,Z1732⟩,⟨Z2593,(R Z5707 u127 127),Z2593,Z2593⟩,⟨Z3754,Z6600,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4076,(R (R Z6827 u52 52) u68 68),(R u65 Z67 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z4860,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1962,(R Z5410 u90 90),Z1962,Z1962⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5956 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4355 u117 117),(R Z6996 u28 28),(R u7 Z340 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4973 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2136,(R Z5515 u93 93),Z2136,Z2136⟩,⟨Z3320,Z6172,Z3320,Z3320⟩⟩,⟨⟨(R u108 (R u80 Z585 80) 108),Z4564,(R Z7491 u28 28),(R u108 (R u80 Z585 80) 108)⟩,⟨Z1579,(R Z5206 u90 90),Z1579,Z1579⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5613 u117 117),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3569,Z6448,Z3569,Z3569⟩⟩,⟨⟨(R u80 Z807 80),Z4749,(R Z7733 u28 28),(R u80 Z807 80)⟩,⟨Z1758,(R Z5312 u127 127),Z1758,Z1758⟩,⟨Z2642,(R Z5734 u117 117),Z2642,Z2642⟩,⟨Z3805,Z6656,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4213,(R Z6851 u68 68),(R u20 Z160 20)⟩,⟨Z1115,(R Z4893 u127 127),Z1115,Z1115⟩,⟨(R u7 Z1993 7),Z5432,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2964 121),(R Z5998 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4397 u93 93),(R Z7118 u28 28),(R u65 Z421 65)⟩,⟨Z1375,Z4996,Z1375,Z1375⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R Z5538 u93 93) u117 117),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3359,(R Z6226 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R Z649 u93 93),(R Z4636 u117 117),(R Z7523 u28 28),(R Z649 u93 93)⟩,⟨Z1639,(R Z5233 u93 93),Z1639,Z1639⟩,⟨(R u46 Z2456 46),Z5645,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3615,Z6502,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z849 65),(R Z4791 u90 90),(R (R Z7766 u28 28) u52 52),(R u65 Z849 65)⟩,⟨Z1818,(R (R Z5338 u90 90) u93 93),Z1818,Z1818⟩,⟨Z2662,(R Z5767 u127 127),Z2662,Z2662⟩,⟨Z3861,(R Z6719 u68 68),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3986 u90 90),(R Z6750 u68 68),(R u65 Z19 65)⟩,⟨(R Z915 u90 90),(R Z4818 u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1888,(R Z5363 u90 90),Z1888,Z1888⟩,⟨(R u126 Z2815 126),(R Z5824 u117 117),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z290,(R Z4274 u90 90),Z6889,Z290⟩,⟨(R u7 Z1149 7),(R (R Z4938 u90 90) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2047 56),(R Z5460 u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6056,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z484,Z4463,(R Z7205 u28 28),Z484⟩,⟨(R (R Z1444 u84 84) u90 90),Z5030,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 Z2284 108),(R (R Z5573 u93 93) u117 117),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3434,(R Z6364 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z720 7),Z4675,(R Z7592 u28 28),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R Z5264 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z5687,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3666,(R Z6560 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z35,Z4042,(R (R Z6804 u52 52) u68 68),Z35⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z4839,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u46 Z1926 46),(R (R Z5393 u90 90) u117 117),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z5848 u117 117),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4319,Z6954,(R u71 Z320 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z4958,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2093 57),(R Z5495 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3206 126),Z6120,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4516,Z7273,(R u107 Z538 107)⟩,⟨Z1556,(R (R Z5053 u117 117) u127 127),Z1556,Z1556⟩,⟨(R Z2342 u110 110),Z5598,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3521,Z6414,Z3521,Z3521⟩⟩,⟨⟨(R u80 Z790 80),(R Z4732 u127 127),Z7659,(R u80 Z790 80)⟩,⟨Z1741,Z5292,Z1741,Z1741⟩,⟨Z2602,Z5712,Z2602,Z2602⟩,⟨Z3762,Z6612,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4103,(R Z6834 u68 68),(R u65 Z71 65)⟩,⟨Z1082,(R Z4867 u127 127),Z1082,Z1082⟩,⟨(R Z1971 u110 110),(R (R Z5417 u90 90) u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2952 121),(R Z5968 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4367 u127 127),(R Z7085 u28 28),(R u71 Z363 71)⟩,⟨Z1355,Z4980,Z1355,Z1355⟩,⟨(R u108 Z2164 108),(R Z5522 u93 93),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3324,Z6188,Z3324,Z3324⟩⟩,⟨⟨Z602,(R Z4576 u117 117),(R Z7499 u52 52),Z602⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5211,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2404,Z5626,Z2404,Z2404⟩,⟨Z3589,Z6460,Z3589,Z3589⟩⟩,⟨⟨Z811,Z4774,(R Z7741 u28 28),Z811⟩,⟨Z1763,(R Z5317 u90 90),Z1763,Z1763⟩,⟨Z2647,Z5741,Z2647,Z2647⟩,⟨Z3826,Z6680,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4226,(R Z6860 u68 68),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R (R Z4900 u117 117) u127 127),Z1121,Z1121⟩,⟨(R u71 Z2007 71),Z5437,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,(R Z6006 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4407 u93 93) u117 117),(R Z7128 u28 28),(R u65 Z428 65)⟩,⟨Z1381,Z5002,Z1381,Z1381⟩,⟨(R u107 Z2241 107),(R Z5544 u93 93),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3376,Z6248,Z3376,Z3376⟩⟩,⟨⟨Z657,(R Z4648 u127 127),Z7539,Z657⟩,⟨Z1643,Z5237,Z1643,Z1643⟩,⟨(R u108 (R u80 Z2487 80) 108),(R Z5652 u127 127),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3620,Z6510,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4795 u90 90) u117 117),Z7777,(R u65 Z856 65)⟩,⟨Z1831,(R Z5342 u90 90),Z1831,Z1831⟩,⟨Z2694,Z5772,Z2694,Z2694⟩,⟨Z3866,(R Z6724 u68 68),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3994 u93 93),(R Z6756 u68 68),(R u65 Z23 65)⟩,⟨(R u20 Z926 20),(R (R Z4822 u93 93) u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1897,(R Z5368 u90 90),Z1897,Z1897⟩,⟨(R u56 Z2826 56),Z5830,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z294,(R Z4288 u90 90),Z6893,Z294⟩,⟨(R u56 Z1191 56),(R Z4942 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2057,Z5467,Z2057,Z2057⟩,⟨(R u108 Z3114 108),Z6068,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z490 u90 90),Z4474,Z7222,(R Z490 u90 90)⟩,⟨Z1461,(R Z5035 u127 127),Z1461,Z1461⟩,⟨(R u108 Z2288 108),(R Z5579 u93 93),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3445,Z6382,Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4695 u117 117),Z7605,(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1701 65),Z5270,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5694 u117 117),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3690,(R Z6568 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4060 u90 90),(R Z6811 u68 68),(R u1 Z39 1)⟩,⟨Z1032,(R Z4845 u117 117),Z1032,Z1032⟩,⟨Z1937,(R Z5398 u90 90),Z1937,Z1937⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z5856 u127 127),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4332,(R Z6972 u28 28),(R u71 Z327 71)⟩,⟨(R u57 Z1242 57),Z4964,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),(R Z5504 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6136,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4527,Z7308,(R (R Z570 u28 28) u44 44)⟩,⟨Z1566,(R Z5195 u90 90),Z1566,Z1566⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5603,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3528,Z6424,Z3528,Z3528⟩⟩,⟨⟨(R u80 Z796 80),(R Z4737 u93 93),(R (R Z7695 u28 28) u52 52),(R u80 Z796 80)⟩,⟨Z1749,(R Z5297 u127 127),Z1749,Z1749⟩,⟨Z2610,Z5725,Z2610,Z2610⟩,⟨Z3778,Z6628,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4115,(R (R Z6841 u28 28) u68 68),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4881,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1976 u110 110),(R Z5421 u93 93),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2956 121),(R Z5980 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4376 u93 93),(R Z7093 u52 52),(R u71 Z370 71)⟩,⟨Z1361,Z4985,Z1361,Z1361⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5527 u93 93),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3333,Z6200,Z3333,Z3333⟩⟩,⟨⟨Z620,(R Z4586 u127 127),Z7507,Z620⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5218 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2425,Z5633,Z2425,Z2425⟩,⟨Z3596,Z6476,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z823 1),(R Z4780 u117 117),(R Z7749 u28 28),(R u1 Z823 1)⟩,⟨Z1788,(R Z5325 u90 90),Z1788,Z1788⟩,⟨Z2652,(R Z5748 u117 117),Z2652,Z2652⟩,⟨Z3830,(R Z6702 u52 52),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4240 u117 117),(R Z6866 u68 68),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1126,(R Z4923 u93 93),Z1126,Z1126⟩,⟨(R u71 Z2016 71),Z5443,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3029 57),(R Z6020 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z440,(R Z4416 u93 93),Z7138,Z440⟩,⟨Z1389,Z5007,Z1389,Z1389⟩,⟨(R u108 (R u107 Z2272 107) 108),(R (R Z5550 u93 93) u127 127),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3385,Z6264,Z3385,Z3385⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4654,(R Z7559 u52 52),(R (R Z673 u16 16) u30 30)⟩,⟨Z1650,(R Z5243 u117 117),Z1650,Z1650⟩,⟨(R u108 (R u80 Z2498 80) 108),Z5661,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3641,Z6524,Z3641,Z3641⟩⟩,⟨⟨Z873,Z4800,(R Z7806 u52 52),Z873⟩,⟨(R u108 Z1846 108),(R Z5347 u90 90),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2713 u120 120),(R Z5778 u127 127),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3881,(R Z6734 u68 68),Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39154 ok39154)
