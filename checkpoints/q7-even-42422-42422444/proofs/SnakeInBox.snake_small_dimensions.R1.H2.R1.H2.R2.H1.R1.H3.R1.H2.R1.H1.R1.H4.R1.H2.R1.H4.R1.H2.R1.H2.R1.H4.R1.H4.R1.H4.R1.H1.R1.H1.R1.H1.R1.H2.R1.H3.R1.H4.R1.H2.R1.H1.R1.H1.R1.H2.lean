import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s28935 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109960223342664) (lf 90117) (lf 90117)) (node (lf 26940786647049) (lf 9371981927318366765128) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198023) (lf 6051207673089068548108) (lf 13893198023) (lf 13893198023)) (lf 1153061708850118878)) (node (node (lf 79791760605869320014209030) (lf 9371864807339775852568) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12953460909) (lf 134700107022356) (lf 12953460909) (lf 12953460909)) (node (lf 761941) (lf 7305649325995941199894) (lf 761941) (lf 761941)) (lf 3309863)) (node (node (lf 5570224147) (lf 9371864818334892130348) (lf 5570224147) (lf 5570224147)) (node (lf 69823216672815) (lf 134703463465030) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007367) (lf 891803990382592038) (lf 15504007367) (lf 15504007367)) (lf 3375461)) (node (node (lf 1302559) (lf 136354475212896) (lf 1302559) (lf 1302559)) (node (lf 56629748359235) (lf 738678308946083848) (lf 56629748359235) (lf 56629748359235)) (lf 974931) (lf 1105960))) (node (node (node (lf 1204359) (lf 1144030862645379156) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 1144026463994724428) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 828759097855049740) (lf 1744981) (lf 1744981)) (lf 3195139)) (node (node (lf 5167751181) (lf 14227767336) (lf 5167751181) (lf 5167751181)) (node (lf 65424633159703) (lf 134701181567012) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101321375) (lf 101165808435226) (lf 15101321375) (lf 15101321375)) (lf 3522871)) (node (node (lf 116558232961156) (lf 123157516910646) (lf 116558232961156) (lf 116558232961156)) (node (lf 1153027620096901280) (lf 134703731048522) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 16711999689) (lf 999907981276201030) (lf 16711999689) (lf 16711999689)) (lf 3260783)) (node (node (lf 123708011454617) (lf 9150422830154240180278) (lf 123708011454617) (lf 123708011454617)) (node (lf 1477224663142137864) (lf 7305649318299359805448) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 2040053) (lf 837764098019508268))) (node (node (node (lf 2483134469) (lf 10200875032) (lf 2483134469) (lf 2483134469)) (node (lf 103915460010125) (lf 87970057986056) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966907031) (lf 7231862348601457147924) (lf 14966907031) (lf 14966907031)) (lf 3195149)) (node (node (lf 1302673) (lf 1117004865827602472) (lf 1302673) (lf 1302673)) (node (lf 105565532897432) (lf 134702523777060) (lf 105565532897432) (lf 105565532897432)) (node (lf 17248821409) (lf 107764488863812) (lf 17248821409) (lf 17248821409)) (lf 3260743)) (node (node (lf 6715326495144419672198) (lf 112163071557696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 15235375299) (lf 5534689829625983565832) (lf 15235375299) (lf 15235375299)) (lf 7315693645) (lf 3219847)) (node (node (lf 12013854883) (lf 9371846811632964010042) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 8781442887394336833544) (lf 1679437) (lf 1679437)) (lf 16577781943) (lf 15301640199))) (node (node (node (lf 73735) (lf 136349643374616) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 87970326421516) (lf 4228243495) (lf 4228243495)) (node (lf 14295834777) (lf 891794094777942036) (lf 14295834777) (lf 14295834777)) (lf 3490073)) (node (node (lf 5435957261) (lf 136350985551916) (lf 5435957261) (lf 5435957261)) (node (lf 103366643826858) (lf 1103512761730449446) (lf 103366643826858) (lf 103366643826858)) (node (lf 107598678076771388835266596) (lf 792723699739787300) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342673)) (node (node (lf 10805780617) (lf 116561923440716) (lf 10805780617) (lf 10805780617)) (node (lf 125908377182403) (lf 6124994647185017716744) (lf 125908377182403) (lf 125908377182403)) (lf 16040911055) (lf 100064618266635)) (node (node (lf 125355869642884) (lf 8265096213702441074752) (lf 125355869642884) (lf 125355869642884)) (node (lf 990904631520952460) (lf 8781650052977196253192) (lf 990904631520952460) (lf 990904631520952460)) (lf 2105581) (lf 1008906381149601846)))) (node (node (node (node (lf 155659) (lf 954875280517398604) (lf 155659) (lf 155659)) (node (lf 90067113590792198824411146) (lf 954875278302806092) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 7453178237092054122508) (lf 16040714439) (lf 16040714439)) (lf 140204243271902)) (node (node (lf 900803497552822404) (lf 11543085096) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466419) (lf 134700913049622) (lf 1466419) (lf 1466419)) (node (lf 1810637) (lf 7305703369191469744150) (lf 1810637) (lf 1810637)) (lf 3195179)) (node (node (lf 10403111059) (lf 9150593961442522431532) (lf 10403111059) (lf 10403111059)) (node (lf 1581121) (lf 134703328297022) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 101166881423408) (lf 16040911015) (lf 16040911015)) (lf 3506533)) (node (node (lf 4228112407) (lf 136354743648356) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106405347334) (lf 87970057535496) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 811059) (lf 109960223064104))) (node (node (node (lf 1335435) (lf 1117015861950873696) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786292772) (lf 9371954912317672259668) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544308438262509764628) (lf 7305586274501646270484) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3318163)) (node (node (lf 112711552835717) (lf 868392) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957911) (lf 16443179168) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 101166076919844) (lf 1827023) (lf 1827023)) (lf 3277119)) (node (node (lf 30238650343447) (lf 136351656640566) (lf 30238650343447) (lf 30238650343447)) (node (lf 1597507) (lf 1103512765488545886) (lf 1597507) (lf 1597507)) (lf 2040009) (lf 3482023)) (node (node (lf 1008911880453079192) (lf 8486403093894271664182) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13490512009) (lf 828753600028393480) (lf 13490512009) (lf 13490512009)) (lf 8523817079) (lf 12214919222))) (node (node (node (lf 9463472261) (lf 1143997876691861528) (lf 9463472261) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 1103473177297993736) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1745097) (lf 7305658332095684329492) (lf 1745097) (lf 1745097)) (lf 3162383)) (node (node (lf 1433739) (lf 136347495776296) (lf 1433739) (lf 1433739)) (node (lf 1116998273120780440) (lf 1103492970386636836) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7181475939) (lf 122058140024926) (lf 7181475939) (lf 7181475939)) (lf 3457353)) (node (node (lf 153933305790472) (lf 126456722931776) (lf 153933305790472) (lf 153933305790472)) (node (lf 55530505150531) (lf 6493920521460625080328) (lf 55530505150531) (lf 55530505150531)) (lf 1941709) (lf 3441021)) (node (node (lf 1351717) (lf 8265096210403906191418) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 909828288926007304) (lf 44535388872717) (lf 44535388872717)) (lf 206716307161204) (lf 15435874315))) (node (node (node (lf 1122439) (lf 7527091320773662916632) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 792710508083281932) (lf 11879702695) (lf 11879702695)) (node (lf 14832722075) (lf 891794095449096212) (lf 14832722075) (lf 14832722075)) (lf 3293467)) (node (node (lf 9731940489) (lf 9371765739143089799212) (lf 9731940489) (lf 9731940489)) (node (lf 102816283967642) (lf 134701583564842) (lf 102816283967642) (lf 102816283967642)) (node (lf 125909316706469) (lf 101166076264484) (lf 125909316706469) (lf 125909316706469)) (lf 3473749)) (node (node (lf 1269787) (lf 13691076684) (lf 1269787) (lf 1269787)) (node (lf 125908377215173) (lf 7231799291609604079624) (lf 125908377215173) (lf 125908377215173)) (lf 1144045712428351662) (lf 10201653272)) (node (node (lf 56628540203047) (lf 1116998268758081600) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062970472097415308) (lf 6051198665889813790732) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2007261) (lf 100064887128118)))) (node (node (node (node (lf 548883) (lf 112159515033676) (lf 548883) (lf 548883)) (node (lf 102816082665643) (lf 8486511192379956658252) (lf 102816082665643) (lf 102816082665643)) (node (lf 53331750395977) (lf 891800696545394700) (lf 53331750395977) (lf 53331750395977)) (lf 17249067201)) (node (node (lf 221195) (lf 1008900880973791272) (lf 221195) (lf 221195)) (node (lf 12282388627) (lf 134702523662358) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 999900282413105174) (lf 1826911) (lf 1826911)) (lf 3457325)) (node (node (lf 1220629) (lf 1116987273641803820) (lf 1220629) (lf 1220629)) (node (lf 106115557171377) (lf 1103490773510832196) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526567) (lf 107764488110142) (lf 131407143526567) (lf 131407143526567)) (lf 3424615)) (node (node (lf 10805829783) (lf 139653412798566) (lf 10805829783) (lf 10805829783)) (node (lf 15503843527) (lf 87970057682952) (lf 15503843527) (lf 15503843527)) (lf 2007219) (lf 123154362794024))) (node (node (node (lf 1597603) (lf 125351439925259) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 1144037459111002208) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098999269653250196) (lf 101165808386068) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3383707)) (node (node (lf 918828891648401546) (lf 1008906378532012072) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 828762948696850582) (lf 134703463268422) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 17114587295) (lf 891803996422455334) (lf 17114587295) (lf 17114587295)) (lf 3408193)) (node (node (lf 10256632915856673923078) (lf 112162668904506) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 5033746499) (lf 6272523563778688778248) (lf 5033746499) (lf 5033746499)) (lf 109412288176133265261609034) (lf 3375481)) (node (node (lf 2617548835) (lf 9150503894947532996662) (lf 2617548835) (lf 2617548835)) (node (lf 13490495625) (lf 8781397851398063046664) (lf 13490495625) (lf 13490495625)) (lf 8523800631) (lf 12885426183))) (node (node (node (lf 10000375941) (lf 105563317338136) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 134699301715976) (lf 1433647) (lf 1433647)) (node (lf 2040033) (lf 828759098391920660) (lf 2040033) (lf 2040033)) (lf 3293455)) (node (node (lf 1695879) (lf 105564659515436) (lf 1695879) (lf 1695879)) (node (lf 11585104751532957909034) (lf 1103478676869480486) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15369789603) (lf 107762877595716) (lf 15369789603) (lf 15369789603)) (lf 3293515)) (node (node (lf 101715631349911) (lf 112163608428616) (lf 101715631349911) (lf 101715631349911)) (node (lf 55531042054213) (lf 7305577260705321746440) (lf 55531042054213) (lf 55531042054213)) (lf 15906480301) (lf 3359103)) (node (node (lf 88255274378863047984037892) (lf 9371972912422530613306) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114897932) (lf 891787497708175368) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2039993) (lf 16644104312))) (node (node (node (lf 1122313) (lf 7527136356769936703512) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 1103492968776024076) (lf 16040452263) (lf 16040452263)) (node (lf 122060556288154) (lf 999880487445594132) (lf 122060556288154) (lf 122060556288154)) (lf 3522845)) (node (node (lf 11879456905) (lf 7527136367765052981292) (lf 11879456905) (lf 11879456905)) (node (lf 105565801365676) (lf 1103490772168654896) (lf 105565801365676) (lf 105565801365676)) (node (lf 1892455) (lf 7305703377987562766374) (lf 1892455) (lf 1892455)) (lf 3277151)) (node (node (lf 12550660251) (lf 125358553464916) (lf 12550660251) (lf 12550660251)) (node (lf 125908377182341) (lf 8781325793804024987656) (lf 125908377182341) (lf 125908377182341)) (lf 17248936113) (lf 954846692946640920)) (node (node (lf 819750800901554310) (lf 918844282260521032) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6376005711) (lf 828743704692031500) (lf 6376005711) (lf 6376005711)) (lf 1810621) (lf 1026922976333217803)))) (node (node (node (node (lf 1138821) (lf 1026937269984591883) (lf 1138821) (lf 1138821)) (node (lf 837765199746654346) (lf 1026932872340865100) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12396644407632502292496) (lf 828753600296828940) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2105537)) (node (node (lf 1269899) (lf 12482723880) (lf 1269899) (lf 1269899)) (node (lf 1499191) (lf 1103512760656707606) (lf 1499191) (lf 1499191)) (node (lf 1576329145188204574) (lf 891795194960723990) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3244337)) (node (node (lf 83572884127876) (lf 105565330604086) (lf 83572884127876) (lf 83572884127876)) (node (lf 141300197695665) (lf 1103512763743715396) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870067985174806694) (lf 891820490707484740) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441003)) (node (node (lf 14966579351) (lf 7379535399074901999670) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 6272631650169745866760) (lf 40136939708425) (lf 40136939708425)) (lf 135256306630834) (lf 136348502523944))) (node (node (node (lf 1409359877) (lf 1117019160485757030) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511141) (lf 666607519493423112) (lf 103915728511141) (lf 103915728511141)) (node (lf 2023623) (lf 6125057704176870785044) (lf 2023623) (lf 2023623)) (lf 3260681)) (node (node (lf 647199) (lf 1116998268757737512) (lf 647199) (lf 647199)) (node (lf 1107986675685179542) (lf 134706147623022) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 193520556802128) (lf 101166882226224) (lf 193520556802128) (lf 193520556802128)) (lf 3195205)) (node (node (lf 10268893331) (lf 12483117114) (lf 10268893331) (lf 10268893331)) (node (lf 13624713411) (lf 7305541231908302716936) (lf 13624713411) (lf 13624713411)) (lf 1941613) (lf 3473785)) (node (node (lf 11476967587) (lf 9372062982216054931510) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 765686708812726280) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 17114783975) (lf 13690830855))) (node (node (node (lf 13221666949) (lf 123155503644696) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 134699301863432) (lf 7449485359) (lf 7449485359)) (node (lf 2039961) (lf 882806691967041556) (lf 2039961) (lf 2039961)) (lf 3227927)) (node (node (lf 7600842271574581133446) (lf 123156845821996) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103916399648939) (lf 1103490771497566246) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 7305658340891777351716) (lf 1876069) (lf 1876069)) (lf 3490125)) (node (node (lf 10805780629) (lf 126457259802696) (lf 10805780629) (lf 10805780629)) (node (lf 112713432342723) (lf 8781316786604770230280) (lf 112713432342723) (lf 112713432342723)) (lf 13503516619794991923246) (lf 3506559)) (node (node (lf 125355869642914) (lf 8265060184905422045248) (lf 125355869642914) (lf 125355869642914)) (node (lf 121509793849485) (lf 891787498379329544) (lf 121509793849485) (lf 121509793849485)) (lf 1007725) (lf 17046757502))) (node (node (node (lf 40134926082057) (lf 8412634115505134338072) (lf 40134926082057) (lf 40134926082057)) (node (lf 11215841098488869093392) (lf 134700913033236) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510321749) (lf 87970997207062) (lf 6510321749) (lf 6510321749)) (lf 3162407)) (node (node (lf 1543675923) (lf 9150485875051465343020) (lf 1543675923) (lf 1543675923)) (node (lf 35738356211743) (lf 12348989502) (lf 35738356211743) (lf 35738356211743)) (node (lf 13208400242012121219142) (lf 909828290939273254) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3440993)) (node (node (lf 156136825372692) (lf 139652204838996) (lf 156136825372692) (lf 156136825372692)) (node (lf 8412670170696942895236) (lf 693629113566707720) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 974965) (lf 83571944275992)) (node (node (lf 8486322024707295297670) (lf 9150539933640156676168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 7453151215494289850380) (lf 7449731147) (lf 7449731147)) (lf 14093884496544902529118) (lf 954868683179196480))))) (node (node (node (node (node (lf 155653) (lf 109960491778120) (lf 155653) (lf 155653)) (node (lf 1333088032240467976) (lf 9372062992111659581512) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14966972619) (lf 6272568601973985820684) (lf 14966972619) (lf 14966972619)) (lf 140754603131118)) (node (node (lf 684626317392527492) (lf 9371900836136794882072) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879686289) (lf 1103489670777962516) (lf 11879686289) (lf 11879686289)) (node (lf 761933) (lf 828753600967917590) (lf 761933) (lf 761933)) (lf 3326247)) (node (node (lf 10134659219) (lf 8265096202707324796972) (lf 10134659219) (lf 10134659219)) (node (lf 96111964126363120197550110) (lf 16443179088) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007335) (lf 7453376409769309945894) (lf 15504007335) (lf 15504007335)) (lf 3391845)) (node (node (lf 2080595991) (lf 139653010145376) (lf 2080595991) (lf 2080595991)) (node (lf 56630151028807) (lf 747685508200841224) (lf 56630151028807) (lf 56630151028807)) (lf 1007715) (lf 327691))) (node (node (node (lf 1335431) (lf 1144030862913814612) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 8412724220483030745172) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 882806691430170636) (lf 46734814781461) (lf 46734814781461)) (lf 3227907)) (node (node (lf 81000834017446539126980612) (lf 15033172008) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544503578662) (lf 134701315784742) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321423) (lf 891800697484918810) (lf 15101321423) (lf 15101321423)) (lf 3359035)) (node (node (lf 116558434312324) (lf 125356540198966) (lf 116558434312324) (lf 116558434312324)) (node (lf 1153027620096835744) (lf 1103512764146368586) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 2040037) (lf 111063023091786) (lf 2040037) (lf 2040037)) (lf 3285391)) (node (node (lf 123708011454609) (lf 7379562420672666271798) (lf 123708011454609) (lf 123708011454609)) (node (lf 13490512069) (lf 738665111048454152) (lf 13490512069) (lf 13490512069)) (lf 2007269) (lf 1035922481355735084))) (node (node (node (lf 4630618117) (lf 819738698689347608) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 134700912934920) (lf 130303739076749) (lf 130303739076749)) (node (lf 16577716375) (lf 7305649324896429572116) (lf 16577716375) (lf 16577716375)) (lf 3244301)) (node (node (lf 1433745) (lf 1117009263874179112) (lf 1433745) (lf 1433745)) (node (lf 136352328261814) (lf 134701180764196) (lf 136352328261814) (lf 136352328261814)) (node (lf 1153045214564941984) (lf 108864000491590) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293511)) (node (node (lf 1253401) (lf 116561118134336) (lf 1253401) (lf 1253401)) (node (lf 1017924579749298371) (lf 720657313366704136) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 7315693613) (lf 3375485)) (node (node (lf 15235080355) (lf 8265060181606887161914) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 101164197068808) (lf 44535388921925) (lf 44535388921925)) (lf 2023607) (lf 15301927012))) (node (node (node (lf 188423) (lf 139648178307096) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 134700912967692) (lf 7449468967) (lf 7449468967)) (node (lf 15101141145) (lf 7305793440084505690132) (lf 15101141145) (lf 15101141145)) (lf 3522841)) (node (node (lf 3288473609) (lf 139649520484396) (lf 3288473609) (lf 3288473609)) (node (lf 103366643826842) (lf 1103478677137915946) (lf 103366643826842) (lf 103366643826842)) (node (lf 13134604257418382180388) (lf 101166076117028) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3277139)) (node (node (lf 12416458905) (lf 123158993305676) (lf 12416458905) (lf 12416458905)) (node (lf 117111747322053) (lf 6493929528659879837704) (lf 117111747322053) (lf 117111747322053)) (lf 16040911023) (lf 112159246352395)) (node (node (lf 1368103) (lf 9150593972437638709312) (lf 1368103) (lf 1368103)) (node (lf 1062962225558880396) (lf 5534689831825006821388) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2105565) (lf 1008906381418037302)))) (node (node (node (node (lf 286731) (lf 1008918476045942860) (lf 286731) (lf 286731)) (node (lf 90068884478223274941366282) (lf 9150539935839179931724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 738678309214519308) (lf 16040845519) (lf 16040845519)) (lf 17249067257)) (node (node (lf 900803498022609030) (lf 819749693805658152) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3959873587) (lf 1103472078725873686) (lf 3959873587) (lf 3959873587)) (node (lf 15101305045) (lf 101165136592918) (lf 15101305045) (lf 15101305045)) (lf 3244331)) (node (node (lf 12013723795) (lf 1026915280154820652) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028272) (lf 134703462531134) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577781959) (lf 101166881570864) (lf 16577781959) (lf 16577781959)) (lf 3539301)) (node (node (lf 6375596055) (lf 139653278580836) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106338197510) (lf 882793497022201864) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 111830139851395718072385586) (lf 112159246352424))) (node (node (node (lf 1597579) (lf 1117015862219309152) (lf 1597579) (lf 1597579)) (node (lf 11068532859376786243596) (lf 9150611997831264501844) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14832804037) (lf 675621313334919188) (lf 14832804037) (lf 14832804037)) (lf 3350935)) (node (node (lf 774698310208405636) (lf 16643981352) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101717107859607) (lf 10738376766) (lf 101717107859607) (lf 101717107859607)) (node (lf 2089183) (lf 891802896910827556) (lf 2089183) (lf 2089183)) (lf 3309887)) (node (node (lf 84022336846697872777953286) (lf 139650191573046) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4765294659) (lf 5460866824533992112136) (lf 4765294659) (lf 4765294659)) (lf 136354878750920) (lf 3359091)) (node (node (lf 1008911880453079184) (lf 9150485880549023481910) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490512009) (lf 7231871349203642138632) (lf 13490512009) (lf 13490512009)) (lf 8121147495) (lf 12214255627))) (node (node (node (lf 10000343173) (lf 94568200896536) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 1103475376321282056) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 2040021) (lf 747678907372978196) (lf 2040021) (lf 2040021)) (lf 3211535)) (node (node (lf 1695883) (lf 1144050653250650152) (lf 1695883) (lf 1695883)) (node (lf 136352328261784) (lf 134701180911652) (lf 136352328261784) (lf 136352328261784)) (node (lf 7181492323) (lf 130854233047150) (lf 7181492323) (lf 7181492323)) (lf 3490121)) (node (node (lf 153933305774088) (lf 12885770304) (lf 153933305774088) (lf 153933305774088)) (node (lf 55531042021443) (lf 828743704423596040) (lf 55531042021443) (lf 55531042021443)) (lf 1941677) (lf 3473789)) (node (node (lf 55528088969251) (lf 8486511182484352008250) (lf 55528088969251) (lf 55528088969251)) (node (lf 59928820162573) (lf 101164197216264) (lf 59928820162573) (lf 59928820162573)) (lf 206716307161204) (lf 1106026))) (node (node (node (lf 1237127) (lf 9371765728147973521432) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 134702523580428) (lf 16040468655) (lf 16040468655)) (node (lf 14966939803) (lf 8191246162823429537812) (lf 14966939803) (lf 14966939803)) (lf 3391773)) (node (node (lf 10805715085) (lf 8264979109117012951084) (lf 10805715085) (lf 10805715085)) (node (lf 12953559227) (lf 134702523875376) (lf 12953559227) (lf 12953559227)) (node (lf 15906676933) (lf 1071957877390688292) (lf 15906676933) (lf 15906676933)) (lf 3490133)) (node (node (lf 3959644179) (lf 136353133035596) (lf 3959644179) (lf 3959644179)) (node (lf 125908377247941) (lf 7305586267904576503816) (lf 125908377247941) (lf 125908377247941)) (lf 16040960177) (lf 10201686040)) (node (node (lf 88858040197222780681601030) (lf 9372062987713613070400) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 6124985642184786214924) (lf 1695823) (lf 1695823)) (lf 2007229) (lf 1144014370239397942)))) (node (node (node (node (lf 548899) (lf 1117004867103031372) (lf 548899) (lf 548899)) (node (lf 102815948431523) (lf 1008918473831350348) (lf 102815948431523) (lf 102815948431523)) (node (lf 53331750363153) (lf 87970326118412) (lf 53331750363153) (lf 53331750363153)) (lf 2105593)) (node (node (lf 352267) (lf 1026915279751708712) (lf 352267) (lf 352267)) (node (lf 12550824099) (lf 1103489670912180246) (lf 12550824099) (lf 12550824099)) (node (lf 69825498701855) (lf 891795194289569814) (lf 69825498701855) (lf 69825498701855)) (lf 3522861)) (node (node (lf 5704458261) (lf 1144008871808679980) (lf 5704458261) (lf 5704458261)) (node (lf 106115557171361) (lf 1103492972534120516) (lf 106115557171361) (lf 106115557171361)) (node (lf 127008828350631) (lf 108863999754302) (lf 127008828350631) (lf 127008828350631)) (lf 3457383)) (node (node (lf 14966595743) (lf 16643981418) (lf 14966595743) (lf 14966595743)) (node (lf 8486430125394151096454) (lf 999887087334047752) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2023651) (lf 126452897726504))) (node (node (node (lf 7158066364012550996100) (lf 1144039658738401380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 1144039658134257764) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827015) (lf 87970862841876) (lf 1827015) (lf 1827015)) (lf 3178761)) (node (node (lf 918828891447050372) (lf 1116992771199516712) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1107986675685277862) (lf 134703731703882) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1843297) (lf 91270203179046) (lf 1843297) (lf 1843297)) (lf 3440961)) (node (node (lf 10256632915856606773254) (lf 116560715481146) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5570617411) (lf 6493884492663606050824) (lf 5570617411) (lf 5570617411)) (lf 109412288176133265261609002) (lf 3408249)) (node (node (lf 2885984291) (lf 9150593966940080570422) (lf 2885984291) (lf 2885984291)) (node (lf 1646729) (lf 6494019600652427411464) (lf 1646729) (lf 1646729)) (lf 7986798647) (lf 12886007872))) (node (node (node (lf 11074117765) (lf 109961363914776) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 1103489669972656136) (lf 3288719403) (lf 3288719403)) (node (lf 1843353) (lf 7305703368091958116372) (lf 1843353) (lf 1843353)) (lf 3326223)) (node (node (lf 1433759) (lf 109962706092076) (lf 1433759) (lf 1433759)) (node (lf 11585104751532957909018) (lf 134702523793446) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504007363) (lf 108862389223494) (lf 15504007363) (lf 15504007363)) (lf 3391821)) (node (node (lf 10805780631) (lf 116561655005256) (lf 10805780631) (lf 10805780631)) (node (lf 55531042086981) (lf 7453151213295266594824) (lf 55531042086981) (lf 55531042086981)) (lf 1957999) (lf 3383707)) (node (node (lf 125905692565667) (lf 9372062984415078187066) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793849541) (lf 999873890375680008) (lf 121509793849541) (lf 121509793849541)) (lf 1040507) (lf 16643981323))) (node (node (node (lf 40133852209157) (lf 9371810764144247308312) (lf 40133852209157) (lf 40133852209157)) (node (lf 1450033) (lf 134699570298892) (lf 1450033) (lf 1450033)) (node (lf 14765605018) (lf 1071938082557263892) (lf 14765605018) (lf 14765605018)) (lf 3178789)) (node (node (lf 11879587985) (lf 864785693569187884) (lf 11879587985) (lf 11879587985)) (node (lf 35738356244535) (lf 1103492971191943216) (lf 35738356244535) (lf 35738356244535)) (node (lf 56631493189671) (lf 101166210334758) (lf 56631493189671) (lf 56631493189671)) (lf 3318163)) (node (node (lf 12550627475) (lf 126458065109076) (lf 12550627475) (lf 12550627475)) (node (lf 8412670172896167502018) (lf 720660611901636616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1941681) (lf 1008889888475185176)) (node (node (lf 1035923583015338118) (lf 9150503904843137646664) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449747535) (lf 666609714825691148) (lf 7449747535) (lf 7449747535)) (lf 1153055660864929980) (lf 1026922978950807610)))) (node (node (node (node (lf 1204357) (lf 1035944471588290644) (lf 1204357) (lf 1204357)) (node (lf 837764100167843978) (lf 9150611993433217990732) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12396644407632502259728) (lf 7305658327697637818380) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17248821441)) (node (node (lf 1400971) (lf 12885426216) (lf 1400971) (lf 1400971)) (node (lf 34638307680279) (lf 1103472078994309146) (lf 34638307680279) (lf 34638307680279)) (node (lf 1843423) (lf 8191246163922941165590) (lf 1843423) (lf 1843423)) (lf 3309873)) (node (node (lf 954846693886673028) (lf 109963377180726) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 141300197630113) (lf 134703462613062) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892581) (lf 909834889216999492) (lf 1892581) (lf 1892581)) (lf 3457387)) (node (node (lf 123708011454623) (lf 7527109351664846848054) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120453641) (lf 6493992579054663139336) (lf 44535120453641) (lf 44535120453641)) (lf 991349) (lf 136348770959400))) (node (node (node (lf 2483101701) (lf 136348770959466) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 1103463281693196296) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630359) (lf 6272631656766815633428) (lf 1630359) (lf 1630359)) (lf 3293449)) (node (node (lf 81605370723245044590002182) (lf 1117002666804314152) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1107986125593821334) (lf 1103473179177041956) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17248821471) (lf 891809493980594224) (lf 17248821471) (lf 17248821471)) (lf 3162439)) (node (node (lf 12282175639) (lf 136351925076026) (lf 12282175639) (lf 12282175639)) (node (lf 15235326147) (lf 7453115184498247565320) (lf 15235326147) (lf 15235326147)) (lf 7315742821) (lf 3506553)) (node (node (lf 12013838499) (lf 7379562422871689527354) (lf 12013838499) (lf 12013838499)) (node (lf 13893214411) (lf 828759097586614280) (lf 13893214411) (lf 13893214411)) (lf 2089207) (lf 14228185172))) (node (node (node (lf 13221798021) (lf 125354526933016) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 1103503963624030216) (lf 3154468903) (lf 3154468903)) (node (lf 15101239497) (lf 891813891221798932) (lf 15101239497) (lf 15101239497)) (lf 3277079)) (node (node (lf 1187857) (lf 125355869110316) (lf 1187857) (lf 1187857)) (node (lf 103916399648923) (lf 1103492970520854566) (lf 103916399648923) (lf 103916399648923)) (node (lf 13134604257418382426180) (lf 828755800930730020) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3178833)) (node (node (lf 101715094446217) (lf 13422641224) (lf 101715094446217) (lf 101715094446217)) (node (lf 125907571876035) (lf 5682272789415183171592) (lf 125907571876035) (lf 125907571876035)) (lf 13503584176538449985582) (lf 3539327)) (node (node (lf 1026915284114751620) (lf 8486421113790339317824) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793800333) (lf 8191246156226359771144) (lf 121509793800333) (lf 121509793800333)) (lf 893021) (lf 17046683659))) (node (node (node (lf 79790579942186610048679940) (lf 8486421091800106762264) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11215908654132681310224) (lf 1103472078591655956) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6510321741) (lf 6272631657866327261206) (lf 6510321741) (lf 6510321741)) (lf 3211559)) (node (node (lf 1812111379) (lf 8265060173910305767468) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956087) (lf 16443179070) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400242012121219110) (lf 101166210482214) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490145)) (node (node (lf 156136825372684) (lf 125359358771296) (lf 156136825372684) (lf 156136825372684)) (node (lf 8412670172895966150788) (lf 7231817306008113594376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 958515) (lf 1116976279532273688)) (node (node (lf 26940786663461) (lf 8486511190180933402696) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989319) (lf 666609716033650700) (lf 6375989319) (lf 6375989319)) (lf 14093884496544902529086) (lf 918844284206678088))))) (node (node (node (node (node (lf 286725) (lf 1117002667811340360) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 8265096220299510841420) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 6493929530858903093260) (lf 16040714443) (lf 16040714443)) (lf 140754603131102)) (node (node (lf 7379382255801213173892) (lf 9150593950447406153752) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12953460881) (lf 81371712847892) (lf 12953460881) (lf 12953460881)) (node (lf 1843421) (lf 7305658333195195957270) (lf 1843421) (lf 1843421)) (lf 3408169)) (node (node (lf 10403094675) (lf 8486511174787770613804) (lf 10403094675) (lf 10403094675)) (node (lf 96114251527134608856825886) (lf 134705074077790) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 16577847527) (lf 891803991053746214) (lf 16577847527) (lf 16577847527)) (lf 3424613)) (node (node (lf 4228112411) (lf 126459138850916) (lf 4228112411) (lf 4228112411)) (node (lf 12027628456416746422278) (lf 792721504474628104) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1007699) (lf 100059182333963))) (node (node (node (lf 1597575) (lf 1035951068658057312) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 1008922871877861460) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308438262509879364) (lf 909828289194442764) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3252619)) (node (node (lf 112709673787525) (lf 15301640232) (lf 112709673787525) (lf 112709673787525)) (node (lf 11437512784544503578646) (lf 134701584220202) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17114603743) (lf 828752501724708890) (lf 17114603743) (lf 17114603743)) (lf 3391803)) (node (node (lf 1237015) (lf 126456051843126) (lf 1237015) (lf 1237015)) (node (lf 1153027619828400288) (lf 134705073340496) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1876169) (lf 3309935)) (node (node (lf 864779649745617040) (lf 8412580088802280210486) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13490512069) (lf 6272640657369000624136) (lf 13490512069) (lf 13490512069)) (lf 2007253) (lf 1116987274916986924))) (node (node (node (lf 2483200005) (lf 837753097467265048) (lf 2483200005) (lf 2483200005)) (node (lf 6936768500368374268044) (lf 87970058035208) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 135254830006422) (lf 738671708118220820) (lf 135254830006422) (lf 135254830006422)) (lf 3293453)) (node (node (lf 1695889) (lf 1117015860944044072) (lf 1695889) (lf 1695889)) (node (lf 1116998273120780440) (lf 1103489671851704356) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1859683) (lf 111063023747146) (lf 1859683) (lf 1859683)) (lf 3342663)) (node (node (lf 13745439023113) (lf 123158187999296) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 6051198663690790535176) (lf 1613893) (lf 1613893)) (lf 7315497005) (lf 3391869)) (node (node (lf 12013887651) (lf 8486421110491804434490) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 882806691161735176) (lf 44535388921869) (lf 44535388921869)) (lf 2039929) (lf 15301640203))) (node (node (node (lf 319495) (lf 6863008534118911098904) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 1103472078054785036) (lf 7449600047) (lf 7449600047)) (node (lf 1117015867118911640) (lf 882786896194338836) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3195163)) (node (node (lf 5435957257) (lf 6863008545114027376684) (lf 5435957257) (lf 5435957257)) (node (lf 103366643761306) (lf 134702523826218) (lf 103366643761306) (lf 103366643761306)) (node (lf 15369789637) (lf 882806693040783396) (lf 15369789637) (lf 15369789637)) (lf 3391829)) (node (node (lf 12416393353) (lf 125358016593996) (lf 12416393353) (lf 12416393353)) (node (lf 125907840344261) (lf 828744803935240200) (lf 125907840344261) (lf 125907840344261)) (lf 17114718415) (lf 123154362793995)) (node (node (lf 56628540153895) (lf 9150611986836148224064) (lf 56628540153895) (lf 56628540153895)) (node (lf 1062970472097464460) (lf 5682263784414951669772) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2105533) (lf 1026920777309929483)))) (node (node (node (node (lf 548875) (lf 1026932874287022156) (lf 548875) (lf 548875)) (node (lf 90068884532267569981440010) (lf 9371900864724097204300) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535523156041) (lf 765699906978791436) (lf 44535523156041) (lf 44535523156041)) (lf 2105599)) (node (node (lf 1138699) (lf 837764092583575592) (lf 1138699) (lf 1138699)) (node (lf 12550856883) (lf 1103473178237517846) (lf 12550856883) (lf 12550856883)) (node (lf 15101305037) (lf 891813891356016662) (lf 15101305037) (lf 15101305037)) (lf 3309867)) (node (node (lf 12013756563) (lf 9150611975841031946284) (lf 12013756563) (lf 12013756563)) (node (lf 21475369022) (lf 16442327102) (lf 21475369022) (lf 21475369022)) (node (lf 16577781927) (lf 891809487940730928) (lf 16577781927) (lf 16577781927)) (lf 3359079)) (node (node (lf 6375858207) (lf 15435907174) (lf 6375858207) (lf 6375858207)) (node (lf 13893181639) (lf 891800696276959240) (lf 13893181639) (lf 13893181639)) (lf 2023669) (lf 116557292929064))) (node (node (node (lf 1335443) (lf 1144037459110920203) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 9150621011627589025888) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832803989) (lf 738678309751390228) (lf 14832803989) (lf 14832803989)) (lf 3514795)) (node (node (lf 918813498284261508) (lf 17046683688) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135802102669479) (lf 16442982462) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826975) (lf 90170691551268) (lf 1826975) (lf 1826975)) (lf 3350935)) (node (node (lf 10256524826167014998022) (lf 105565599039546) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033730115) (lf 720652915320127496) (lf 5033730115) (lf 5033730115)) (lf 61030211084331) (lf 3391859)) (node (node (lf 8265006124671624741008) (lf 9371846809433940754486) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1646789) (lf 7305658325498614562824) (lf 1646789) (lf 1646789)) (lf 8121147447) (lf 12482723851))) (node (node (node (lf 11074084997) (lf 100065759117336) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 1103478674856214536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1745049) (lf 6494019607249497178132) (lf 1745049) (lf 1745049)) (lf 3244303)) (node (node (lf 1302663) (lf 100067101294636) (lf 1302663) (lf 1302663)) (node (lf 1531963) (lf 1103503965503078436) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 108862389141566) (lf 15504023779) (lf 15504023779)) (lf 3162443)) (node (node (lf 88520954929301) (lf 136352327729216) (lf 88520954929301) (lf 88520954929301)) (node (lf 46734412161093) (lf 666607515802435592) (lf 46734412161093) (lf 46734412161093)) (lf 15906676941) (lf 3506557)) (node (node (lf 55528357437477) (lf 1008908578226700346) (lf 55528357437477) (lf 55528357437477)) (node (lf 100344827939109294114947140) (lf 999900281473581064) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 25233924212) (lf 868363))) (node (node (node (lf 1368199) (lf 7084387477402337886232) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 1103489670241091596) (lf 11745452199) (lf 11745452199)) (node (lf 14899970250) (lf 8781541973183208931348) (lf 14899970250) (lf 14899970250)) (lf 3473693)) (node (node (lf 11879456909) (lf 837764095804915756) (lf 11879456909) (lf 11879456909)) (node (lf 12685107373) (lf 134701986070576) (lf 12685107373) (lf 12685107373)) (node (lf 15369543845) (lf 828755801064947750) (lf 15369543845) (lf 15369543845)) (lf 3539285)) (node (node (lf 10404224882845061103626) (lf 139651667968076) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 117111747289221) (lf 675614716265152520) (lf 117111747289221) (lf 117111747289221)) (lf 2105583) (lf 900803497418096664)) (node (node (lf 88859811084653856798556166) (lf 7822338331533634011208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465227) (lf 6272559594774731063308) (lf 5436465227) (lf 5436465227)) (lf 1941725) (lf 918836587625283642)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008922873824018516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 9150593979034708475980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101553310987325458780586000) (lf 828752500785184780) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17249018049)) (node (node (lf 614411) (lf 1116987273641295912) (lf 614411) (lf 614411)) (node (lf 12550824083) (lf 1103490770423824406) (lf 12550824083) (lf 12550824083)) (node (lf 1576312652513787934) (lf 7305793441184017317910) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3178801)) (node (node (lf 117108257235091) (lf 9372062976718496792620) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115557105825) (lf 134703328395332) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143297191) (lf 111063023042622) (lf 131407143297191) (lf 131407143297191)) (lf 3359083)) (node (node (lf 10671579287) (lf 17046683754) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 1071944681372106760) (lf 1646665) (lf 1646665)) (lf 2023603) (lf 126453166161960))) (node (node (node (lf 1089541) (lf 1144039658134208523) (lf 1089541) (lf 1089541)) (node (lf 103915460059277) (lf 1144050653250650218) (lf 103915460059277) (lf 103915460059277)) (node (lf 2023647) (lf 891800697082265620) (lf 2023647) (lf 2023647)) (lf 3211529)) (node (node (lf 253969) (lf 102261695397928) (lf 253969) (lf 253969)) (node (lf 1107986675685277846) (lf 16442982480) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1585320401457348688) (lf 101166479573034) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522881)) (node (node (lf 87421443301523) (lf 123157785346106) (lf 87421443301523) (lf 87421443301523)) (node (lf 6644359235) (lf 828739306377019400) (lf 6644359235) (lf 6644359235)) (lf 109412288167125515646877738) (lf 3424633)) (node (node (lf 2886000675) (lf 9371972910223507357750) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 828755799051681800) (lf 1663051) (lf 1663051)) (lf 17114800375) (lf 12885426187))) (node (node (node (lf 13221601413) (lf 112160387203096) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 1103490769484300296) (lf 3288719399) (lf 3288719399)) (node (lf 2040009) (lf 792714903646765076) (lf 2040009) (lf 2040009)) (lf 3162391)) (node (node (lf 1695903) (lf 112161729380396) (lf 1695903) (lf 1695903)) (node (lf 11585104751532957843482) (lf 134701314981926) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15504007331) (lf 111061412479050) (lf 15504007331) (lf 15504007331)) (lf 3440973)) (node (node (lf 101715094462601) (lf 123158724870216) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926090784102505085681668) (lf 666607517010395144) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 69826438324327) (lf 3408255)) (node (node (lf 125905692565637) (lf 9150485886046581620800) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886871749) (lf 7453367386077380771848) (lf 130305886871749) (lf 130305886871749)) (lf 1007723) (lf 16644137080))) (node (node (node (lf 40133852274697) (lf 8265042148516679974936) (lf 40133852274697) (lf 40133852274697)) (node (lf 35737416605737) (lf 1103503963892465676) (lf 35737416605737) (lf 35737416605737)) (node (lf 14899822746) (lf 101165808402454) (lf 14899822746) (lf 14899822746)) (lf 3195173)) (node (node (lf 792721505079361672) (lf 7527172396562072010796) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 69823350956091) (lf 134701986218032) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029808136231) (lf 882806693175001126) (lf 61029808136231) (lf 61029808136231)) (lf 3342687)) (node (node (lf 837756402512576650) (lf 14227947604) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7822338331541218279556) (lf 6125012661583527231496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2105521) (lf 1026904286984699928)) (node (node (lf 1035927981061849222) (lf 8265096218100487585864) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 7231790286609372577804) (lf 5302214727) (lf 5302214727)) (lf 2089087) (lf 1035930178205564986)))) (node (node (node (node (lf 1335429) (lf 116557561544788) (lf 1335429) (lf 1335429)) (node (lf 837765199679471754) (lf 9371972922318135263308) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5704933395) (lf 828755799320117260) (lf 5704933395) (lf 5704933395)) (lf 3162371)) (node (node (lf 1663115) (lf 13422362664) (lf 1663115) (lf 1663115)) (node (lf 30239992635415) (lf 765696606900404250) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101321423) (lf 738678310154043418) (lf 15101321423) (lf 15101321423)) (lf 3359031)) (node (node (lf 116558434312338) (lf 112162400469046) (lf 116558434312338) (lf 116558434312338)) (node (lf 869298094524989600) (lf 1103503967784779846) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 2040039) (lf 107764488208452) (lf 2040039) (lf 2040039)) (lf 3162479)) (node (node (lf 106113677861009) (lf 8264979114614571089974) (lf 106113677861009) (lf 106113677861009)) (node (lf 44535120437257) (lf 828752500516749320) (lf 44535120437257) (lf 44535120437257)) (lf 958565) (lf 11543085063))) (node (node (node (lf 4630585349) (lf 139646433312779) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511117) (lf 666607519896076296) (lf 103915728511117) (lf 103915728511117)) (node (lf 2023575) (lf 6493992585651732906004) (lf 2023575) (lf 2023575)) (lf 3326217)) (node (node (lf 1187979) (lf 1008918473160097832) (lf 1187979) (lf 1187979)) (node (lf 106115288719513) (lf 1103475378200330276) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101321377) (lf 96767761317936) (lf 15101321377) (lf 15101321377)) (lf 3211591)) (node (node (lf 12282159251) (lf 139650460008506) (lf 12282159251) (lf 12282159251)) (node (lf 13624729795) (lf 630578719991365640) (lf 13624729795) (lf 13624729795)) (lf 7315742797) (lf 3539321)) (node (node (lf 15235063971) (lf 8412580091001303466042) (lf 15235063971) (lf 15235063971)) (node (lf 13758980291) (lf 7305703361494888349704) (lf 13758980291) (lf 13758980291)) (lf 17114783927) (lf 15033491552))) (node (node (node (lf 7231862348606289805445) (lf 126454038577176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228243499) (lf 1103512759717183496) (lf 4228243499) (lf 4228243499)) (node (lf 16711950549) (lf 101165002522644) (lf 16711950549) (lf 16711950549)) (lf 3293463)) (node (node (lf 1140957193) (lf 126455380754476) (lf 1140957193) (lf 1140957193)) (node (lf 103916399583387) (lf 134701315129382) (lf 103916399583387) (lf 103916399583387)) (node (lf 13134604257418382426148) (lf 828759099465662500) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3211601)) (node (node (lf 10268876937) (lf 136352864600136) (lf 10268876937) (lf 10268876937)) (node (lf 117111747289283) (lf 720658412878348296) (lf 117111747289283) (lf 117111747289283)) (lf 13503584176538181550126) (lf 83571943604235)) (node (node (lf 125355399856260) (lf 918839884214009920) (lf 125355399856260) (lf 125355399856260)) (node (lf 130305886822541) (lf 909801896888844296) (lf 130305886822541) (lf 130305886822541)) (lf 1711434936395595868) (lf 837769595577647158))) (node (node (node (lf 79791760533807327459983364) (lf 918817893981454360) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702701) (lf 134702523645972) (lf 11879702701) (lf 11879702701)) (node (lf 794717) (lf 6493992586751244533782) (lf 794717) (lf 794717)) (lf 3227943)) (node (node (lf 1812127763) (lf 8412634126500250615852) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956079) (lf 12349038654) (lf 69823350956079) (lf 69823350956079)) (node (lf 13208400238163494748198) (lf 999900283486847014) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3514795)) (node (node (lf 1279072873453092876) (lf 126458870415456) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 8412670172896167501956) (lf 7305604282303086018568) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1007735) (lf 1143997877296545816)) (node (node (lf 22542605918217) (lf 1026930673317609544) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 8191020978444014092300) (lf 7449731143) (lf 7449731143)) (lf 14093884496544902398014) (lf 954873081225707592))))) (node (node (node (node (node (lf 548869) (lf 1144024265575612488) (lf 548869) (lf 548869)) (node (lf 58827831877675) (lf 8412670172889455689804) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 7305586270103599759372) (lf 14966972615) (lf 14966972615)) (lf 140754603065566)) (node (node (lf 900799099506311300) (lf 9150611964845915668504) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 864788446912544912) (lf 81372115501076) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1810645) (lf 6494019608349008805910) (lf 1810645) (lf 1810645)) (lf 3162411)) (node (node (lf 12013707411) (lf 1008900881645305900) (lf 12013707411) (lf 12013707411)) (node (lf 96114251522628260181950494) (lf 134706147819630) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16040911047) (lf 828759099868315690) (lf 16040911047) (lf 16040911047)) (lf 3457381)) (node (node (lf 6375596059) (lf 15301689444) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 101165808287752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 811091) (lf 102263909990440))) (node (node (node (lf 1204363) (lf 123152416636939) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 9150593983432754987092) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308438262509879316) (lf 101164465651724) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3260675)) (node (node (lf 112711552868493) (lf 15435874344) (lf 112711552868493) (lf 112711552868493)) (node (lf 101717107957927) (lf 12349341813) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321375) (lf 828753601236353050) (lf 15101321375) (lf 15101321375)) (lf 3522875)) (node (node (lf 30238247673875) (lf 12214681654) (lf 30238247673875) (lf 30238247673875)) (node (lf 9445602263833815416992) (lf 134706147213392) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16711983305) (lf 3342703)) (node (node (lf 1008894837821472912) (lf 9150449851752004452406) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1646791) (lf 6494001586253917896712) (lf 1646791) (lf 1646791)) (lf 2023543) (lf 12214255623))) (node (node (node (lf 4630814725) (lf 1116976278524985368) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 1103472077786349576) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1843413) (lf 828753600833699860) (lf 1843413) (lf 1843413)) (lf 3326221)) (node (node (lf 1302667) (lf 1117018059967332392) (lf 1302667) (lf 1302667)) (node (lf 136351858475160) (lf 1103490771363348516) (lf 136351858475160) (lf 136351858475160)) (node (lf 6913040483) (lf 12349341776) (lf 6913040483) (lf 6913040483)) (lf 3424585)) (node (node (lf 153933305790484) (lf 125357211287616) (lf 153933305790484) (lf 153933305790484)) (node (lf 42336097181763) (lf 6124985639985762959368) (lf 42336097181763) (lf 42336097181763)) (lf 1941733) (lf 3416479)) (node (node (lf 15235113123) (lf 918836585679126586) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 891813890416492552) (lf 42336231399437) (lf 42336231399437)) (lf 206716307161204) (lf 15436144742))) (node (node (node (lf 581639) (lf 7084369463003828371480) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 1103473177566429196) (lf 11879702699) (lf 11879702699)) (node (lf 14967087307) (lf 7453376399873705295892) (lf 14967087307) (lf 14967087307)) (lf 3277083)) (node (node (lf 5436219409) (lf 8264961094718503436332) (lf 5436219409) (lf 5436219409)) (node (lf 846779546229620890) (lf 1103489672254357546) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15369789605) (lf 891813892295540772) (lf 15369789605) (lf 15369789605)) (lf 3424597)) (node (node (lf 6789122479188201341064) (lf 126457528238156) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 112713432342661) (lf 675614715057192968) (lf 112713432342661) (lf 112713432342661)) (lf 17114718383) (lf 83571943735320)) (node (node (lf 56628540137507) (lf 9371972915721065496640) (lf 56628540137507) (lf 56628540137507)) (node (lf 8707854107422429315212) (lf 720657313635139596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007277) (lf 1035927978913873974)))) (node (node (node (node (lf 286739) (lf 1026932871938015243) (lf 286739) (lf 286739)) (node (lf 96218878664867) (lf 8412724216084984234060) (lf 96218878664867) (lf 96218878664867)) (node (lf 53331750412361) (lf 101165808320524) (lf 53331750412361) (lf 53331750412361)) (lf 17249067233)) (node (node (lf 106507) (lf 918828887084204072) (lf 106507) (lf 106507)) (node (lf 12282388643) (lf 1103478675795738646) (lf 12282388643) (lf 12282388643)) (node (lf 14832804045) (lf 101165136740374) (lf 14832804045) (lf 14832804045)) (lf 3326251)) (node (node (lf 801725406134829203) (lf 9371972904725949218860) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 21475369008) (lf 134706147213374) (lf 21475369008) (lf 21475369008)) (node (lf 15503777959) (lf 891809488611885104) (lf 15503777959) (lf 15503777959)) (lf 3408231)) (node (node (lf 10805829787) (lf 136354877866086) (lf 10805829787) (lf 10805829787)) (node (lf 13893165251) (lf 909815094786473992) (lf 13893165251) (lf 13893165251)) (lf 2007267) (lf 116553870016523))) (node (node (node (lf 1597587) (lf 1144037459983581280) (lf 1597587) (lf 1597587)) (node (lf 103915728511147) (lf 9371981940512506298464) (lf 103915728511147) (lf 103915728511147)) (node (lf 14295802005) (lf 765699907515662356) (lf 14295802005) (lf 14295802005)) (lf 3547567)) (node (node (lf 7527046280383705464964) (lf 954863182198259752) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 100617327796375) (lf 134703329050692) (lf 100617327796375) (lf 100617327796375)) (node (lf 17114587343) (lf 101166211137574) (lf 17114587343) (lf 17114587343)) (lf 3375425)) (node (node (lf 10256632912558071889926) (lf 109963645616186) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 5570601027) (lf 6051162634893771505672) (lf 5570601027) (lf 5570601027)) (lf 61030076604459) (lf 3252619)) (node (node (lf 1008911880453030032) (lf 8265060179407863906358) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490495625) (lf 747672310303211528) (lf 13490495625) (lf 13490495625)) (lf 8523800679) (lf 12483387450))) (node (node (node (lf 13221568645) (lf 102264782405656) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 134702523547656) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1843401) (lf 828755799856988180) (lf 1843401) (lf 1843401)) (lf 3260687)) (node (node (lf 1433735) (lf 102266124582956) (lf 1433735) (lf 1433735)) (node (lf 34638576050203) (lf 1103512761596231716) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 891820489096872004) (lf 15369789635) (lf 15369789635)) (lf 3195211)) (node (node (lf 88520954929289) (lf 139650862661696) (lf 88520954929289) (lf 88520954929289)) (node (lf 55530505183301) (lf 7231790284410349322248) (lf 55530505183301) (lf 55530505183301)) (lf 15906676909) (lf 3539325)) (node (node (lf 10773096719422698307588) (lf 9371954898024021098554) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 100344827939107644646129676) (lf 1071957875511640072) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2040055) (lf 1138794))) (node (node (node (lf 1630343) (lf 9371783742546483036184) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 1103490769752735756) (lf 16040452267) (lf 16040452267)) (node (lf 14899970202) (lf 909808493958610964) (lf 14899970202) (lf 14899970202)) (lf 3490077)) (node (node (lf 10805715081) (lf 9371783753541599313964) (lf 10805715081) (lf 10805715081)) (node (lf 12953559213) (lf 1103489672657010736) (lf 12953559213) (lf 12953559213)) (node (lf 9003074083391570215076) (lf 828759099599880230) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162463)) (node (node (lf 10671579283) (lf 123159530176596) (lf 10671579283) (lf 10671579283)) (node (lf 125907840311429) (lf 8191029983444245594120) (lf 125907840311429) (lf 125907840311429)) (lf 1958065) (lf 918817895927611416)) (node (node (lf 88859811120685952352403462) (lf 8265060189303468556360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 6493920523659648335884) (lf 5436465223) (lf 5436465223)) (lf 1941693) (lf 918836587893719098)))) (node (node (node (node (lf 1106053) (lf 1008922874092453972) (lf 1106053) (lf 1106053)) (node (lf 783720904639398026) (lf 9371954907919625748556) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12396576851988690042896) (lf 7231862344203410636812) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2105569)) (node (node (lf 1155211) (lf 12214255656) (lf 1155211) (lf 1155211)) (node (lf 837769598262853778) (lf 134700241387542) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12913288357932668928030) (lf 882787995705966614) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3211569)) (node (node (lf 117108257235077) (lf 102266795671606) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288670369) (lf 1103503967650562116) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805189808295) (lf 12348686398) (lf 135805189808295) (lf 135805189808295)) (lf 3391851)) (node (node (lf 14966579355) (lf 139654620758136) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 6125057697579801018376) (lf 44535120453701) (lf 44535120453701)) (lf 1859763) (lf 9329000488))) (node (node (node (lf 872488965) (lf 126452897759334) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 1103458883646619656) (lf 130303739125901) (lf 130303739125901)) (node (lf 1826967) (lf 87970862989332) (lf 1826967) (lf 1826967)) (lf 3227913)) (node (node (lf 385055) (lf 1116994970222805032) (lf 385055) (lf 385055)) (node (lf 9076626847213796245654) (lf 134705073881182) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556818524) (lf 891806195445710890) (lf 193520556818524) (lf 193520556818524)) (lf 3547567)) (node (node (lf 100615582834835) (lf 125356808634426) (lf 100615582834835) (lf 100615582834835)) (node (lf 13356277955) (lf 7231754255613330292744) (lf 13356277955) (lf 13356277955)) (lf 109412288176132714901618730) (lf 3449251)) (node (node (lf 11208532131) (lf 9371981917422762115126) (lf 11208532131) (lf 11208532131)) (node (lf 12175202411205714526218) (lf 7231889363602151653384) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2040055) (lf 13422878792))) (node (node (node (lf 11074183301) (lf 116558433779736) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 1103492968507588616) (lf 4228259887) (lf 4228259887)) (node (lf 1646745) (lf 101165002375188) (lf 1646745) (lf 1646745)) (lf 3211543)) (node (node (lf 1695919) (lf 116559775957036) (lf 1695919) (lf 1695919)) (node (lf 11585104749883086422042) (lf 1103489671985922086) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1035953273856082082) (lf 828753601907441700) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3457357)) (node (node (lf 12416393367) (lf 125357748158536) (lf 12416393367) (lf 12416393367)) (node (lf 97926681115943860034904068) (lf 8191020976244990836744) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 61030076833839) (lf 3441023)) (node (node (lf 94569074278532) (lf 9371846814931498893376) (lf 94569074278532) (lf 94569074278532)) (node (lf 112713566560397) (lf 882780299124572168) (lf 112713566560397) (lf 112713566560397)) (lf 1007675) (lf 17046683655))) (node (node (node (lf 40134926016521) (lf 9371846792941266337816) (lf 40134926016521) (lf 40134926016521)) (node (lf 91880723694654925561987088) (lf 1103512759985618956) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1810525) (lf 891800697216483350) (lf 1810525) (lf 1810525)) (lf 3227941)) (node (node (lf 1204243) (lf 900814490588217388) (lf 1204243) (lf 1204243)) (node (lf 35738356211759) (lf 1103503966308384816) (lf 35738356211759) (lf 35738356211759)) (node (lf 65427854647335) (lf 891813892429758502) (lf 65427854647335) (lf 65427854647335)) (lf 3408225)) (node (node (lf 1812111373) (lf 136353669906516) (lf 1812111373) (lf 1812111373)) (node (lf 8412634141899923931268) (lf 828747002958528520) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 140753462198448) (lf 1035911486239457304)) (node (node (lf 1035927981531652230) (lf 8412670170690432434248) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989323) (lf 7305577262904345001996) (lf 6375989323) (lf 6375989323)) (lf 69826438225983) (lf 900825487650652224)))) (node (node (node (node (lf 1597573) (lf 1117009264881107028) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 9371981929517390020684) (lf 1417261) (lf 1417261)) (node (lf 1522262859110170642) (lf 7453250294686092181516) (lf 1522262859110170642) (lf 1522262859110170642)) (lf 3187075)) (node (node (lf 1155085) (lf 13690830888) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 134702523695130) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114603743) (lf 765699907918315546) (lf 17114603743) (lf 17114603743)) (lf 3424567)) (node (node (lf 954846693886673028) (lf 116560447045686) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1153027620096901296) (lf 1103512763877933126) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892553) (lf 108863999836230) (lf 1892553) (lf 1892553)) (lf 3244399)) (node (node (lf 123705863905425) (lf 8412553067204515938358) (lf 123705863905425) (lf 123705863905425)) (node (lf 1477224663142154308) (lf 7231862342004387381256) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 958549) (lf 11543863340))) (node (node (node (lf 1409392645) (lf 139647305891946) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577741) (lf 1103464381204840456) (lf 130304007577741) (lf 130304007577741)) (node (lf 16577716423) (lf 828752501322055700) (lf 16577716423) (lf 16577716423)) (lf 3178765)) (node (node (lf 1187975) (lf 1026932871938015272) (lf 1187975) (lf 1187975)) (node (lf 136902151184567) (lf 1103478676735262756) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304993) (lf 12349341758) (lf 15101304993) (lf 15101304993)) (lf 3227975)) (node (node (lf 12282224791) (lf 109964048269376) (lf 12282224791) (lf 12282224791)) (node (lf 15235342531) (lf 8781280757807751200776) (lf 15235342531) (lf 15235342531)) (lf 7315742765) (lf 3187075)) (node (node (lf 11476983971) (lf 9150449853951027707962) (lf 11476983971) (lf 11476983971)) (node (lf 927853687049044106) (lf 792708306576998408) (lf 927853687049044106) (lf 927853687049044106)) (lf 2023655) (lf 15033524320))) (node (node (node (lf 1105927) (lf 10201415704) (lf 1105927) (lf 1105927)) (node (lf 7449468971) (lf 1103463281961631756) (lf 7449468971) (lf 7449468971)) (node (lf 15101239449) (lf 999900282278887444) (lf 15101239449) (lf 15101239449)) (lf 3326231)) (node (node (lf 3288473613) (lf 11543593004) (lf 3288473613) (lf 3288473613)) (node (lf 102816351084699) (lf 1103503965637296166) (lf 102816351084699) (lf 102816351084699)) (node (lf 13134604253569890156580) (lf 7305703376888051138596) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3244369)) (node (node (lf 12416393365) (lf 139651399532616) (lf 12416393365) (lf 12416393365)) (node (lf 125907840311491) (lf 6051207670890045292552) (lf 125907840311491) (lf 125907840311491)) (lf 17114718439) (lf 9060024331)) (node (node (lf 1026915284114751620) (lf 9371864829330008408128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472097464516) (lf 1071931485487497224) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2105589) (lf 900819990092513334))) (node (node (node (lf 79791760605864921497911300) (lf 9150503878454858579992) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12953460911) (lf 101165002874900) (lf 12953460911) (lf 12953460911)) (node (lf 6241820749) (lf 828752501456273430) (lf 6241820749) (lf 6241820749)) (lf 3260711)) (node (node (lf 3422740499) (lf 918828889097732140) (lf 3422740499) (lf 3422740499)) (node (lf 69823216705591) (lf 134703329247300) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040911075) (lf 1071957877524906022) (lf 16040911075) (lf 16040911075)) (lf 3539297)) (node (node (lf 156136825323532) (lf 15033253984) (lf 156136825323532) (lf 156136825323532)) (node (lf 1630279) (lf 8781343808202534502408) (lf 1630279) (lf 1630279)) (lf 974947) (lf 327687)) (node (node (lf 26940786663433) (lf 9150611991234194735176) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 8781316788803793485836) (lf 7449862223) (lf 7449862223)) (lf 140204310388959) (lf 1026930675263766600))))))
set_option maxRecDepth 524288 in
private def p28935 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17723a2c74d0bb91cae3a285dc8dc71d2c2ee46278e9217722c5c72b0b15107e371841e802b189c00a46238c460052310c6210029187630e80149b5703f40318daa9c8303a402480829bb701b46ed4d69813635a26b3c09b1acd02ce04b80b2815f025c05741f180da07c21dfc09d077d07e603681f883eb01b40fa41f380da07ca0fbc06d03ed087604d821c842b026c10a42178136085a10cc09b0431086e04d821a872701bc1c9414180d60502042c0690109022e034808a815b025c05640ab812e02aa058c097016113be2d184ee88631694218408780d2021a0bac09902e934e60268d389a83013c6a04d2580da349271fc60f0be538f62a685f29c7701ac0c8815102811a8e07186a29c730bbc1234e3780d606440a781409c6b15441234e338aa20f7a6f4c18500ca0a7c6f44e3189da0dda717c193097a069a716c42d02451aae37986aa864b178c2f8831e863b0c942f2831c9c5701b40c882ab028138a60db82711c4f01b428481f28c9f064406c40bb8176193c39186f1092934d604d8d349c4b09bc2b44e2380d201340434e218c9e02ea1d5c3ab010d36b66d680a28d7f024c312464d8176193439786bf1c01380e35d86328c9302ec70186488c53018404a86291c09387e35e86cf8e821b3a70ec09b04ce036270dc0610176192439f863300fe00140f04e198506036270bc0f3034d385618b81a49c2701b413480d89c230e7420a4e0f830a02447074681853e1a02707c0fd053e1892706c0370145382e0a881a48ca302ec32886f30e4a1572704c2670aed38161f6806106623812703c0611c0b0e6c1c34dff9bfe02ea701c73f0db6105a700c06107360e226ffc64d0c6e01fa329c653017537f62fb84989bf7146c0ee4df98c6e1b7a6fbc649017537d610f827883c307840f6472d8e8e1cb42c54df382be04626f8c06103fa00ec03d4db985020c8a6ccc6370d311a060308db90de61a040f5800f000a36626dcc0610c7619746dc46a98e461aa26d0c01501763684310468d8de61a326d3c09b1b4d1b1635686c49b5b36b405d4def80a608cc0dc81d68c97192c05d4ded9bba0c3a6f5c6370c8537a607e812a84130b3c1044d8b80da362a6f3c093041137562cd8dd49bcb09d418747558eaa1a963a386a49bc7015c0db828103ad378637086ad0c8d377e076823b050d366e04b80ed0476366a6eec7350d65376e13481f08b9317246ecc5dd0e661d1c3a24d8b84d2362a6ebcd61096d37562d485c89ba714744c647358e6e1cd26e8c65101751b963a386e49b9f0a2c17f82d29b9b03ac6c647518ea61d446bc4dcb87f636ea315c0e90c5537262b4850708891a2605d8da10d111a1e39f86869ab301346ac467d8e5e19f231bc72f0c6d1a8e03281ff1b9104b6031812c8c4b018c31246978ea61a8a320c6410d2e09e26e4c03900f5371e3a086409b771a5413c46318b3618c46bc4db180ca36ea6d6c6490e7e18fa33cc0df044e09e2315c0971b5918a636280bb0c56194a30fc6790d02187c31486330d8636c26e2c64d017536c66d8807e9b870cac6e0c0bb070e19346dfc72f0d7d36f634086f30d8536ee0da81ec9b7301ec001812a9b6f190434bc7410d2d36d66da80ba9b6736cc05d46598e5e19626dac6590e5e19326d9c64f1a9e04aa312c0bb0c9a189432c81328d3718a434d4db1800e0e1a6d7c55511b9363604b8d8c8cab1cfc32a4dad809202aa6cfc0631b3d363e03d80bb1b1e18ca333c7230ccd365e6cb86789b57060c0954da98e7e19e2041c069010519963a086649b4f06e410e46bb8e7e1aea6d2c0bb0c9a189435f83849b4702ec3328da18e82192a6cfc0fd1b3b02ec32686250cb204b26cdc0530155196e32d87230cfd3666095807b0caa365e39f86329b2b18a43404d938eaa1c5e3a3871683c31a0405d86290ca107660ec801d03c1364613b869581761a546c7c73f0c91363602880aa9b1706dc0f8408980d202226c4c5a91afe17ea6c3c01f0062075a6c2c5af1b0717ec318c7510c621d0e3a185dc9a5b16a469646a18c1a157c301462f8c5e1a826c0c1c1038616626bfc7510c621cc42e34d7d88fa12da6bdc5ab0b8d35e62d48d729aef06e402981da8bfb16c42fe469d8ea61a726bac6e50e8e1bda6b9c5d30bf91b9e39b86e68cc316d4301462d8c5a19826b8c0f3050d35be17182e50526085a6b5cd6b0b3135b6142827f01b135ae016802f09ad35a60e3826f042d359e13682169acb123c2a6836b07bd358e25a8d618e6a1cdc37c4d5f837606e41734d5d8882043a6adc06901e2020a6acc069076602220a6c14d020604626abc119005a07726aac2ed05cd354e17785f29aa3031406a81a69a9f1c8c32d450b80de1004280c3930a02142c2cc4d4d819603440194d4b8b3a138c6a4c5dd0e0a1cdc3a441bd837606f42cc4d478ba2058c2324d45891a0f926a1c0ef0322053c0d34d4181de01a40b083af010934fe0ac8464892f0fc420c84970db61bbe39f86ee9a7b12341f441af817e03340d541a9835e03040d44d3b81a606aa69cc06901e2021a69bc0690762021a69ac26f043134ce2cd85c909ba34c639987038e8e1c0a348c5dd0d221ca43a54d2f891a17ca696c5c90bf634ae3988d298ea61d422e6c59b0b99172e2cd85ad0b95349e2eb828b05e60b42692c1bf04da07e22e3c59b0b8d) (q (ReplayFast.packedGroup 6 0x27404c8f3c993f026c04c8c9e9e831c6c2994f3f8fd20bfc41f4f3d886e11d279dc4cd0b313ce61268f37803200a40ee4e9f9d3e14ca79ac09d013212ac23a4f338bae1c72798c79f0a7e1f3a78dc5d71e350a962d682a49e5f0cc477642a5854a171c317c62f0e793cb6013801902413cae29f87e89e53027404c84729e4f00dc03e8deb0e4d3c961778281064d1b9e37386269e473b1c2124f218b36171c39987030e3a160c26e4f1f84da06fc0f94f1d84d23c4a6c2c5d30a7e15546c24f1b8a7e081c3a1869705a13c662ef8f17838a071c2cc4f158126094c6e84f13836e07ca30ec0650362187272cc3371cb13c460798317050d3c3e1fc833109ea0e2a786c4f507113c2e1df8f09891211ba783c09507ee1bf2782c261031a37120e7c1fd0362073a670c0e301ca3382781c48d07aa17ca780c0f3032603623a8c7510e613bfe69885c6901b132427047fb9dfe1fec1a8880c9dff0d4c1a687fe9dfb0f141e18bf49df737642e54ef981d62fea77bc6ad0d1d3bd602b811e9de71bec3a24ef18a5e156a777c0f901fa2f92776c6210c6936760318d9c9dd7016c774c4ed03b93b9e02d80329dcb06cc1128de69dc703bc0b080849dc3134c2e085988c83089c32080a29da310047684db59b6a04c2755c4791d5612d276fc533040a0b8276ec447089e0dd276dc28d05c134ae17f85cb1a5635ca76cc4c709b93b5e37d87589dab18542f94ed3891617ca091c10502e90476091801b02393b4619e83929d9f136c766c7050e310df62a385f286e70dcc00f837c9d97184c2f94ec980aa0f5c19c83749d8f1bac3a24e998a763a62762c6e50e06136c2c3842485ab0bd416a4ec386d610c2369c6d30ded3b0609d8ebf8b86111275ec5c305693aee371871b0a693ae61b584ee9d6f170c09d82b49d6b12442374eb39ac2171a758c73b0b8d1b9e37384269d5f1ccc2e34ead8c3217ca755c6f70df21b9439a84270b02171a754c4d1099e00ca70cc27d1c313a9e17685f29d4b159c06c4ea39bba0c32750c5bb0c093a7e38d86e29d3b12ac3024e9b8372085a74cc09501263a4274bc7350e313a5623e8091011e05ea749c7350b8d3a4626485348c1316ec3044e8f80ca1b0c6df8d951b8a002c0f64e8d812e03ac06c4e8b8036075a744c5ef0be20f7a5bcc48908e52d9e02a80ac860f0b3c1834b5b96f22d9c0c28b5a96f3060c0c48b789d0f0e1c701807e9d0b168c0ee404381be0f1c02180a29d0700f41cc83871c0601f2740c049015938de0848e369cff12a42364e7d832a04240ba4d3781e2013c69b4e7b83120a7c0954e79890a126c2364e77820a39d60c781749ce7038402183c9014539c61d980869cdf18cc03f4e0b81e6382a2b5c56b0be539b601d807e9cd703cc6e68051047e02b4091848f0b4a0c6a734c0f30349399e06981a49ccb08f42f9433f867e1662731c6c50709398624683de9bd3365c0f6465b853e37a432d81ea86370c6c18a85f29cbf15943004e5d8322069272dc3a9010939661d283929b1b03b46c64e57862217ca72ac5bb0c1f183c25286049c1706447054e5383320502728c5750be5382e18b8e0a9c9f08f4055464f80d6193a726c6110c05392e24785f29c9317442324e47851a0b9a722c32b0709390e2738598875f0ebc0444e2b80620772121c1bd03b9090612182410be5384634b87429c1f00c41bb4e0d8dfa194c31986c500fe001c1c24e078046075a6fec1bd03bd37de31b807e9b9f0cac1c34dbd82060502124c18301fa04b2122c2490bde09126d6c337074a0de26c4c05301d609040554d5789da0de2696c33706f11d4e2ee86b506191d3e19d85988e9b183c2dd84a50c0119fe33f8d4f02651d2e2e182ba8573170c15942b18562165415c47499b7a0e1a3a3c08f1b59078603281e08a0301bc280462987ea18a230fc0670c3d142e19e850a8413024c104474181ca384239fc3ff1bf91cde1308e0e8c63174c318472f8ba634b2395c0571aad0eae03783aa8e530fbc7034727811e3832392c5d71b9d1c8e2e98d888bfb174c2fe407f80c201fa03dc06100f501f6030807c8103018404045378baa14da29ac5d50a6914ce2ea85328a63175429844df8b3a137a270c59d09c107ae03281ea8147023c051420b8126082a0b6c09102d90e1e0338386877302541dc438580ce0e121c5c06707150e26033838883df01940f741ed80ca07b2099c063026504be031812e8263018c098412b80c604aa1dbc095076d10a62cf8428884f167c213420d812608322fcc5d30bf10b462eb82d085af175c16b42d58bae0b52169c5d705a510962cf84248bf7174c2fd44e38b3a138a26dc59d09b513762ce84dc82a3054471547118e6e1c42363c7370d8d1a7e39b869e8e0b1cdc382471d8e8e1caa369c7470da519ae3a3866a8c471cbc31146778e5e19da37ec73f1bed187639f861c8d9b1cfc38e46b78e7e1b3235ac6b70d691a9e35b86a68d271adc34946718d6e19c2331c6b70cc51bee37e86fa8dd71bf437546d98dfa1b62365c6fd0d9519be37e866e8e371ca438d47138e521c4a36bc7290dad1b2639486c88e0f1ca4383458b8ea6162a38ac7530e291c363a9870c8d5b1ab439346f58d5a1bd2370c6ad0dc11bce3798724883f1c8c20f46f18e461bc2310c7410c411ae63a086b88ceb1d0433a45dd8e9e) (ReplayFast.packedGroup 6 0x2ec45d38091030609646cf479380d21e4c27a8bc1167e2dfc12a808f1f491e8e41b881b10721e8c2ea859f08f2173429f8dd8852f0e5c1cd8069052e2f145bb8021002e121c6f984309f4703440128fa29f5b008400b811896ef01a41cb839b072a351c5c54b5b86620eda14bc39b081e1044209839500d22ddc14b8b5b09562f327d2c1831b3d2d6e5bb839508261044207839b052e351c2558b5a9b6b1cdc5c44b5b80d22e4a14bc069052e2f346a38b92852f1db4012801706f213942d183751f5210d42cc84890be611940a18025002e0de4276851b00d22d6c6a3829717012d6e036806b00d2017c5d48b650ec62f0c7cf8189053e36d214bc0d108ca050c012801706ea033c036806b00d2351c14b8299051a3e942358b5b0ad22e0c035806903622d74098865d1b2a2e5413184f503dd3e96066802102ea2de214bc02100460a5c17582c29d0f1cec37d8e8696ef0e547d4842b085e2ddc1cd8fa50eda3eae22682ca9f4b16942f980cd017e01a40108017183a0c4c17780ab02ea2d0c596817716e52dde1cb839b0b4a0e5406680bf00d2008400b8bc5085e10ac5a58fa50c323ea460e85f305de02ac0ba8b3502ee2dda7d4c025002e152427583769f4f033405f8143035a3e327d2c069019a02fc22681ad170d3e8e2a483be8ec701a404780950ec62cd41eb8bc89f433674226875c9f3f098c12a8bcf0ade2eea7cdcf99178d3a1e23c84b6992b004c0028e868edb1744225876c9013150c4044789873a32523b6cf9b08b23e7c3c4845500de009400b876d07360e7429183791a313e6e22a87b71f3e01a4012801708b21dc429183791f361dd27cfc0cd017e008400b81430ba2112c7cec11f034e3e325a7c06f169e0e6c1ce8c62969f01bc0348b51072e2d3a7cdc3511789368609481271b413e661cd839d1a313e5e31986bb07093e56012801709d60de27c9c54f0be53a0e1958e829f2301bc0368069175a3e3e66c820119e12dc66cc82788f2701bc035806916d62d7c5b88b6309ea07ec3c94f8d80d63e247c5c069170d3e26618814518e919fe33f81ee9f0f008400b811e992305146474bd3819a02fc0d34b6f80d601a45b7829f17a5317e5e68c91028a317a25ac6fb08fa12d23adc6b50eb53e162a881de8f1317443c44f83845a0a1a7c0c2eb0645354e6a987689eff0a3415d478988aa112c3c44f7d80f22e1a7bdc06f19851e26037806d00d2009400b80230a460de40ee8d1f19f62f2c68e8ce9073207f43c44f7983fe07f466e4f7780260e2a7bac1ff0ecd3dce00b802303b93d1e2f58f469ee30ecc0454f6f8c721b041cd83851edb001c03e4f6b84aa078230fc61f03d93da61468f6785da0b8a7b2c1b11ec7098c0f64df79bee1b7a7b0c04901d202121d7c04f075d3d7e20483929ebb143c7894e5f8c1a397a7adc0d5018a054c0d64f598b7a180a7a9cd8103e11b461dc85590de61b427a8c0630316374279fc0eb01553cf612d81ee9e6b06240994f3189120eec73f4f2d81d2021a347c20b0d1e1ab42ac4f2b9e5a156278dcea30b993b3e371871b0a6137a61758eda9b0b216c08989709aa7044c3dd4c4f80da07cc01480d8985f1ccc38184da983b0bac2f94a9d8abe16e4300483f8b8616622c3c5410b0d20ee30d8d52905f012c044482386a2207626484da902f04ec2e184570fe51fd62de8f4a8fe711b476884448b0f0d3c26d44238b0e108c27047dd8a8a028437186d707a11ebe76785308f4b0bec18647a1975233d41cc8cf68f0f37a403f46158b3611f42e444718f5e11c43d087dd1e7a032400c802903e21e1c30a81e50fea146c3f981db039a31fc3ee829f19c518563d0809d012e006404d802919da306467c8223044a33bc66b857303b613b41f18cfb19ea0f0c3f744718c2a114430a84710f5e1e9431888130142205c103883a902f025c04d8c1c8c2b11c430a87d48d4316e4350481185160bfc78d480b844e3072404c1cd09c51fa62cf8d848c2b18543d780c7017a3ca422c85f1034e0c823f1cef3096d11c604e87e908e239e43f1479f814205ea318c48d1eb111c67a7879f0fd21ebc405859b08e218c440b881109063d64404481185163c6c17f8c2f104518c6103853f0516025c01380190136120454e8631183a05dc65a8c4f0342046a318c28b0902166c78d82ff1e6a20ba238c7e90f7e20743cf880b013a02642408f59102215146178471107e3cfc318480b8f3e1fa424284890f5e202c050809701363d4c60e44258dd61092318c4910c611fa63f4879e9c9b1c743f5c7330b991fa623e859b0bae3cc479587e90e861c7410387150e66171c2bf85a70b5214cc3f585531c993cc62cd85d70b961ccc798871c8f5f1ebc7a84f598a92327a7abc5ad1eab166c2e44f51981a1e7a7a2c0970032026c01481dd04993036177809701360a047a247af981a1eba796c6f31ba130367948f551e5a3d446064f2d82c6031c05e8487090a3cb40d38c0c8e5f166c17f872e9eab3ca42e887d51ea7081c23b85d70b361fa42d68489102215142e44f519e9e3cb264fc09d012e0f92617c09d0132127c2384c0d8136327c6068177185d303604b809b18193d3e04e8099090e11ca7a6c03700f53d2e30886049e9313fc2cc4a9d8bae026c04c82d7153a38427a3ce8504993d162a5824a9e871b8c38384da9e7b))) (q (q (ReplayFast.packedGroup 6 0x15cc5a08b4306330c6472b4b4380da312c06780bf00be0a1c2b7821f18e6098c3a34b418856351c61b482581ba00dc0368c4b00be005c01181ff04aa0e0c3a38c45043e13b40ed433380d22d52150c29d01760fec51c839500d20e6c412836b066612cc150433380d22d4c199806b1682062c1e080cd017e017c5a880e716862d240b18e1496a7023c04a8b2b07ae2d4a412c0bb073628e41ca8025002e0de40348b4302c6111c5e940bb94720a74037882518d202ec2598bab186930a61e0841896a3194c3708418817701bc0348b51189201ac614818b07e2039402f8c53017531b618981a498cf06c40f54c53817e01bc00b808f012a2fdc63383d701593126036806f189209541318c530ade31b2412c8251471328e1038d2696eb01bc0358593088928e60378069147210bc5a58c5b0736317251ccb7518ba28e46634b75994601a41cd8b751695328e0378b7518b528e60ac8a388007038c0ff82550dfa3674319800300f531c658d8c6b873a2c4260dc1b503c12f8612d8db097bb2d64071806f00da336460d803b044e1c9c6f5807a96b309cc0ff8f908ea31d446ea4b57891a0dd25a6c0bf002e02b21c1c2550362089c1c14b47817e005c05543838e8e028c1c186430cfa07b259ec1fb1ed5085606780690046087c10a8b3d165e08845984b3d8446089c5cc4829804a005c2d285a306f112d65ee83c716790a7625a8829053928f62238f869477333c1cd8cd0947310bc7c34825885e2092414c44716e920960af8f86823710bc0af811a8f23146c1bc476583fa33a22c5c5c31efd12d625a87bc853b162c14e806f00d22d4425a8791096a0a740378c690b161134037806916a22d3c0368c49072a2ddc3b28c428b170a740378c6b097a30d214ec29d096a162c1cc839b104a31923c8c77300f21e42412c82516de3112412c06d18961d960fe87908b170a741cd8c71097a30da14ec29d066b11443b6429d896a01a45ab829d08a62d2c1ca844d0543351c5a1429d80d210d414e84bd16850a760348a3d00da2d1c0358b4114722d2c1ca805f0eca20a45aa8b4f07de0cd42c5829d16b20a84278856f169201a40368b470f2214ac0fd84ed16890a863b282a11049162e06680bf00d2039c5a18b49062e06b219ac06b00d22d040c48b4c854301a41998a3d00da2d1c0358b41147228ec02f829d05422d641448f48866701a40368b4704c609545ac856f16910a866e28dbf0716004419a83330c4a0a842c5429d89ea098c6e28dbf0716004419a83330c4a0a8414e858b8b8e162c39844b580d212cc26f84b517c22d52630c6c11b7e353c6e2800902592f862598fad09be12d4034815f17952f3e264853b09b92f062e6877a89e715cc080c5750be60c4416540ff84aa017c3258dd11ed618846ca84f709e603fc08081eb0b16368439885c70ef52dee06680bf034e334225ac4b516f62ec60af8fac8f1b0bbc756478b8c32307225ac4df096a01bc63444b589be0e64632878d0f1612d47b98c44896b01b462581fd0eda12d43cc478b80da312c3b6836b09da31140fe87990f16173423d8d628f1b0e541cc8c6500da312c3b68b77188a07f43c64bab82c62f4a5bdc4df18ba2dec0ac8bd296f70e543b68b7b02863dec1cc8465085e33025bdc4df0eda2dec3bd84b58b9a12d439d4ba79a3e2dfe1cc8d1c96f711345ba4b77804a005c6ab478d8f323aac3c64b758042005c09044df872a1db40378069052e137c5e38f9916ea316c2178d3f19852dd626f806f052e01a45e38f9900d632340368cf70826051407c8b750c66195473d8d1296eb01a40378bc700d632340a2806d19ee37c46738b6f89da3dca59fc4ed0476076a3c9cca302ee304226fc7e7073a0a5c1ca876d00de137c0a18b3f17a61e4c667437d8b460df259fc4df02861f9c14b80cd017e069c3bcc06f00d631dc0a28c3489bf1f9c1ce829708260e540378025002e2cfc26f844d0ef20de45b747798ef20e740378b6f82c6333a3bcc06f00da058c3bc8cb08efb0f6c732477982c613b4037806b18ee058c3bc806f0efa18cc6f88caa8efb01bc32a812d026203e414f8c608ef3058c03781891999137e1ce829708220e543b6877b0ede173439987390e621c0c3898d2909be1dd42328767891e3b0a26fc4df0eee1de42a9855f0efa13f62d485f889bf16ac26384fd09be07f43b3477980de01b42df8519098a136c29d8778967f1db40af877b1073173439d881b8df635f23f3c29700d201bc3f3816317191f9e037829700d2033405f81a717191e8e0b181a68f27057c2178464852f1044207839b052e18642b683950f26206c3f387a29037033405f806d00d22ea45c1816303591f9e3f3846b10351f9e037806b00d22f8422284f50b8616fc5b787e690371db40128017167e11341bc851b00d2206c27a8bcf02c62e5240dc83910363a1c2e64b3f819a02fc03481ad172a2e3c1988f0f1c3e0eda41bc2f51af11e8e1cb839b019a02fc0348bc516ee11340d68b8a8f270e54209840f07360e5c14b85e10bc6179430c856d0aea1db406680bf00da01ac03484730f262f145d58b6916f62ddc22681ad106d1e4e06680bf00d601a43c9844d035a2d743d1806916e620de0348db48f4701b40348b828f2701b40358069004a005c1bc84651d92146c2768143049e1e8c3c98b6116ea) (ReplayFast.packedGroup 6 0x6bc0b18a38852f01d400181af02c6050c14b8215872a0e641cd8215007203e4037806d147632cc3228c1316de137c65646458c8a2dbc656464580da32cc01c805f03622d341ee83d71692335465e809506623bb435144df836207f404780dd1be218cc32a8da90c3a04b41c080b703d90a5e0018075035e0e6c1cc803902c6050c07c839500de01b402f8025002e28ec659842b0b162ddc1ba8c13195a0f4c04780dd1be206c47978cd4842b20a458a41df88fa12e20e7c60d0be506be00181af00d201d403581cf16ca0e6c64841cf800606bc0a28825035e000c0888f8d0286033405f81a503be0c2403481af000605141ca814302223e345278bcb039e2e7403a83ef00da2ea419984c1097a2f34355818b166a0a5c18d8c1d177607ec10a4297888e3e520efc1af0286000c0888bd31f19073e0d7800302220e545bb81cf088e3e9a0e7c017072a0094276837716ee10ac0118f8500d206bc0018145149e04447c6814317a6005c011883b03bd06be03a8003072a01ac03480170046137c5b280f917960e5c1f78bc5039e062c14b8bbb035e00fc0228b35167e2e720d7c1af0eba01a426f8395000601ac5b280f9179601d41f78397178a073c0c5865d0cae19140368ba900be1d8c5bb8b9d036218841988bc907ae2cd40708f9f1b391d8e06680bf088e11340d341af80d2137c1ca800300d62d9407c8bcb00ea0fbc1cb8bc5039e062c14b8bbb0c8a293c06680bf004a005c1ba8377085613ac18d81af0ec3117c0d2475d89be01a403a8bcb072e2f140478763166a0f045a6429780d201ac5b2806d1752009400b825501ce36747d0876307820dd20e7c64509be01a403a8bcb00da01ac5e684bd052e073c034806b16ca01b45d4829f1785197626f8069000601ac5b280f900da2ea473d8bc28c8b3e2c26fc4df01c601d41cd8d0b09be037403a839b072a02fc0378017174e2c0c613858b0ae615d472785f28b17009400b83db169d137e03a839b00de01b426f8ba719f637c45b78ce889bf18cc32a80750736000c036806b191e33ec07c8e7b1a2d0c0e07c812c80f7062c096407580ea162c001806b00de32340a280f90606347c072807b097a137a03dc0750b16000c035806f191a051407c8d1f01ca01ec26fcd2103160fc4035806f191a01b467b805f0562344c130829f0ec236ca03dc07500de01ac6468d1f00da33dc24884df00f60a7c0e7c2b10fc101ee0378d1280eb0e5432e88290006162c181864500de01ac0b18b6f00f6051403a8c991912320464981cf0d56301a0e7c06b00de01b40a28c8502c600e405f805f011e089c71781cf193619dc1f88f048d57033405f8017034a069c05580ad097e0f7441d407b8b16000c181864500de19745b78b4102c600e403586ab01ca01ec31986550eba3dd464480f91cf634323aec06f16de191401c806d19e201ac037806d190a03940b1875d00be2d0403d86331a02095c0c486fd081a0fb43b78bdd07ae340a355c58b060601bc0b1864500da34147ba8d0e8cbb0c0c06680bf02c6069c2c5806f0606058c63880cd017e12fc260865d0d0331b42f9465d8606162c00185d102c619740a2877b0d02111c3b846818b9a1ccc29c83950a92151c3fd876f0eea11fc762465d80de01ac3c48c988c8b0c5c2e8834782c60b2a181c58b000601bc6618b5519760c0c5a68b47047e01bc5588b4907b60d1a311c57316910d1e667839d19a50c0e0378c1101ba01ac63b80f900da32c408887790072033c06680bf00421e4c0ba82cd199a0624130829f1cf61a0432e81fd0d5632ac1818309050e087c1168cb700da01bc65881b504b60374047839500be009400b8de70d161a3431b86230c8a37c43938cab07820d1c7188cce96ab000c037806b18ee03e40368cb10222162c3bc86a30c66195473d8ccc96a715cc7284b51804a005c2448b4f88560dd25a1c48907c92d065ac806f1f222a1e0fe8cde950b01bc00b80231d0a2b1a51ec0171c0d162e034806f00062f1c5c6806f00d201ac5b580f902c601b40378069175a01ac5b580cd017e008471781a517b60c5c0c58bbd17a22f6412a80e7053e0fc439b862516fa1d842c581748667009400b848b16ad046e2328073891e10c2001c073000601bc0348333000601cc5d8811a947301bc0348b8b17220e5c5c64215811e017c12a80df042a3642412c06f00d20cce5e38bc5072e2f2a150c06b00d22da41cb8b6c823701a45a78b5480e7046c1ce807300de347c5d88c68853b16fc22241e7844e028a08dc06f000601cc68c8bb118c502ee24a86f50cbd01ce1cd8399000601bc632807302be2e9a039c39b0732000c51e8b7a80070e54012801700060dd42268a390ba20a74248806f00d611142e182c6800728e4010801702360a840348b551472174414e80bb054201cc0f3818b091a0f041fd8395105201b4199882517f60f5c6258a87150a315463780950662000a412c39510520fec1e0848d03ce062c199882518a90cce2b98b4906322fec01b80dd1685079e0358c2a80e70a8414e80bb07f628e41ca882900da01ac19985d11856312c5438a8503162d045fd83db07ae0f7463783311692315404a800384aa07fc071805f000637140a180731b7e03fc1c5800f03ce18925a4c0cf017e0c6414385751cc92d061ca8829078200dc06e882518aa)) (q (ReplayFast.packedGroup 6 0x1dda5a6c5d70baa24e211ac23504de02742b685f30b1a18142b485070eba03640ca84449693174c2ea8994968f18644a6894b128e253c6ea84c91d2e14d25a0c7c30a761f2a368c3f90da11f7624187dc967f16c46954b3d880a3c2a59ac5e71e8d2cb60728f6e950f039c13d46a380ca3c12183c25d060d196e130865a8c53039431446238b2e1a8a0f3c53b0c45010602081e6948b061c0b648238a76208a520c5a5107d28e61fe8f0c84130974104473f831a1cfa2c5c05b0b150f4e0b083d290531864792480d8a762032412c2fb0bf91c9e06e87268ff70bac17147e78c223d621c0c50307011f863068a9c8093012479646618c1619823c4c0ad00aa1e223e3c3bf0f330ce42184793803a007c3c8c21701ae0efa30fc4f50c3d1e2602884308f03030c062821700620efa3bdc40b04de03623bbc5dd0ce205ea3bac59505c11dce0db81f08edf0a341594763839a150c76c468584d207da101c1cd0a86080c76c87030d091b26016801b03b91a8e17182e905da35a2340c1b703e919ee74b85c68cef038c30fcc950c3d19ce0da8f3c8cbb0bcc6194641895611ba311c353101903a60748e808b1708b427681b903b513de0cb812289e716643a784d589aa00ca057c5a9015d13ae30c857689bf141c7af44bb837e359a1eecf1704390f567c781ff150d0f4e0778f708763152c1434383803e04621c0c5930b1e3604199c26903e50a8602a80aa852f0cac1f78e730c8608566df838483db013c1d88084835f069c41d81a481a303c47b840758a82136a034c5ab098e30bc2e3404589ea3d8a001c06b00d2000c0d78075019a02fc02280d10f462d72068c39b00d6033405f87a318f1011600180d100d601a403a804503da2dbc5af41ed80d6000c03480d1072a06bc03a804510520ccc2e8845309e62d8c0368b6103f61e02068c39500ea000c022806b035e0e6c63c8333105213047d4816303d9011603582a107320e6c64b4003808a0a5c0d78003072a0344724811101ff121c21840d1852e111c0684045872a009400b82150f22111c00181af052e01141c180ff0ba20e021c1c215035e17440228395052e000c1c1814507a6111c1c0c3811ac22f021e9c025002e1e421c1c1af16de08542e88045068a0a5c037806d00d20e845d78ba30d921ce45e984bd0b7e2dd428c856f0b9a2efc0fd8798842b08540228345000605141d086c90e7201b40d78069175e174403a87c709ee171c3e84215872a06bc41482150ba2011414b80cd017e1dec3bb85ab0b8e1cec37d83810666111c2608f950d0108560d785d1008a0d1414b807500060e5407f877b0eee16ac2e387390e761b2437d83a107020ccc10a438183be1dca07fc069028a2e42068cd53000502be6bf85f880bf06c459e404580ea0e6c1ca8829052e000c0d7811100d2034402f8bd3165a17442c5862308ca2e1407380af07820f5c3b38b8f012a0cc40228f731701011603a839b00d201b45c180e7035e17445208a4507de0a5c00180f9008a06c40fd861d01fe1b6c0c587e7083102be034806d1706095405f8025002e0ddc05784d909da087c5c08045036207ec0e886730cee36a434c81eb04ee0a6418482c480bf034403a8395052e06bc001833300be13044148fa903db033405f868080bf009400b8edd073601a402f80450ec5017e034839b165a0f5c5c78331012a0f741e0806d17060e5441483330c462e1412a80e707de03e402f81ed1aca13b45c081b103f61dd43108da10cf607aa0f6c09500d2188c5c280e70966185c20c85f30dba3dcc32e40d180ea0a5c00180f9035e00fc1c180d1088e10ac1ca8025002e17441c0837709d607b21c0c09f072a3ea41f240d1800601d40d78297070610ac070803f07360e54414806d00d20f4c068838107820dac5e98b830ba204047b98b85170209540fd864087030e5406883d3004a000c03a81af052e0e0c215803f01f2005c1bb844b03db1364047839b072a20a4036806917a62e0c276810117022e140d8825503f6089c0e886731b5218741c081ec81a3034401283d5077d0f4e0018075035e0a5c223838381c200fc04f839b072a20a4036806900be009400b83750782137c1e986a316ee1dbc5c18b810f12179425d8b5317262e140c581fb07051e261e987798936130a3b7c0cd017e13046368f028d470e5472444df872a3e54012801706ea35147244297872a137c5a886a309be0a5c04f8395089a009400b83751f2a0f9214bc1af052e1dbc034806d02c62e0a3b7c075000606bc14b84df0d461dbc0b18143089a1dd61ca8f9507de20a407c8069171e2cb404a858b16922e1407382551b3a06245c447719de612e23b7c16300d22e42351c4df072a009400b86a3089a0dd2351c4df052e06bc0b1806907820f4c1ea83d70ede1dc45c88003072a137c4148297035e058c0a180e1007e0c6406780cd017e01a401085d11ca20a1c10f82ed01460b0c0ba8643053219643514771852e06bc0b1806916591dbe26f83d707820a5c0d7816300ea000c0348b91170a2cb41f780e70ede062c0c18b9308d62dca3b7c03f00d201b45c1825500be1d1c113876396de2e023aec06f00d61aae2c684448d4736ac5b9465d80da01a402f86210cba1a8c0da81b3172d1a8e0368069174a06c45cc465d819e008c11a82168c8b075c27744df852e) (ReplayFast.packedGroup 6 0x185c2428ea696c71154102823516c52dbe202857696c70ed45b1853d0b3e304428d8b6f131d2d8e1da896d12d62d8c666c51b12cd32f60b9846e996f18645df860508d21fee2ca87fa88ab081411a83b508aa182c65b4cbb86a601a265bc7e11702324c2cf8c9516fa25a44c68353196715040344cad8b7a181264ac965130e2614608c53d1821301e763842888ab081411a82ed076a2d245c0859f195a2f242428455180e11645c0859f192a25fc4c389690a8232c62088770992b167c64a8b5f0e8a25946c286eb069a10a2656c3b5046a08146498b810b3e326c655c987132a32ac4b44c9b8b3e326a61acc35132932ae2a08b54993732545af8c9996aa262a64bc33d08020efa64ac53d16fa2592603cc0712b5324e4c48b7d1325324620285688eeb1dd43024c8d8a761c72644c5531745321670c8c6d03a6091a640c5d5099214ec63ccd4909b92eae17686170f5330dc753478d82c60ada11ac23505da02741de83bb09122f24237817302e22eac3c687a905c131de29d8b5498e3253c5a88b5512991ea61768293051a1ea4636ce19006602a4125478d89120bb43c68c378b220b825d5c2ed09122efa5d1c5d5099214ec76747cd8f9a2df43e24b7b899a16fc2cc4b75804608d25b7c59b0baa2dec313857f1d252d5e2e987708f33027401981190f311fde75984b68f77113408c45cf85de2eaa2d3c7190e0a20722c4c59b0b3a26220b7c48f06c631b408284308047123c23787f707762dbc0118589005a05bc082821d1c3a10c4137836b07ae15dc2f287ba8b13123c23787f716ea0ef42d2809d17463c5c0dc81c71d721e3461b8169040a0ed42e785a7169a31c45be89890b362d5c2c44c719326170c6384c37891e11bc3fb83bd16ea31dc0168c3698ef169404e8ba30b763c5a639c60d1d4131c64a588339272249c403c2f317251fde1dd83bd040a02741da817318d231c43fb47ff8006201a3fbc01718da112c036806b091e16943c687ff09b20dac218811902be0ac43fb8805000620cc63787de900b000c40247f780061fda3d4c7d90f661f443d48c6f85f62e4a3ffcc6f10022d7c00187fe9003000c4004c6d891e0d8c6364c71891e169417681ce98df166c3e84c6d8862118408c4c6982e6084c2478b590066029c1b683e898cb00bc00f811e98c735ec4c84c558a763a42629c2cb1581312e2d882fb0bf531262df8518986f0874137860896bb099c5ae460b8c162dca5c6c48d10751d5e5c6875685fb0bf43a34c3585f6249a617c5a90cf530ae39a85cc9827116408e4c1189962dea603cb5f12ad2f7609e810e97b718142ca8f6697b30bb430b8baf0be52f4e073864897a32e5c1874bc98b423b2a5e3c01f03b92f0630b84c2977f1834302858d0be52ec62828e24975f16447b340cf880a13aa011c023019e08725d5c5a11da92e9e6b085cc846b122411a846e8a6f132c2aa8536974b06e42774ba3843a033c0194b979d261aca419c8070a4a20ca5c9cea30b952e461b78b8f83aa13ba5c6c7351ba92d8605f80a716c12e2e2cd859f12ed2e260c781a4970b063c06c4b83850213aa3aec55506cb146c4be4235846a0d943ae4b7b8baa3aea5b1c5a90aaa132c33d8536956f1ccc6ea45898bba1b8c353871b0b111ff62d48d3286cb0d9424483e90ffa17944e7c57509da093a3fecb750bca15d45b147bb8d92093a1b2c48907d20eec1de809d02e6084c1b287bb0ffa2dea1b2c21302e612241f483bd013a273c1b2836f00661ede00187b6939f12241f485e507760ef404e89cf0b3e084c0b9848907d20ef4102809d076a0d9c55b80328ffb0dbc01980030ff92e064b8897516fb16745af47bb813a0d9c3dd4b7b8bca02744e7c379002e016c4e78b58956f1f0c5af87ca8ebb1d745b78b75156d2dde0df826d04392dd600e801b043a034c0ba4b6f8186030410e802d02e92ade24483bb156e168c2f9822f16dd2dce2da860496df3a845b6c57704de2da628d8568956f0eec11a848907d21d741de83c106f22adc1178ea116d12dae0c781aa96d315dc28f8e2496c7093c0dc81dc956f02742f98e7d043e2adc1338b62956f39f410e8023005a06fc06c81210302063c53c8a63007e2ad455b8aad15122a8c07083f100c609843a3475d846a12241dd83bd013a0bb40b982130be61d745ac8b6180660fa402d89cf8506093a11ac48907760ef41eb80a9014e08d24e5c9cb0aaa273a5aec26f0aed2d66108817101b108d6119823516c239f45ac84ef0b2613345ae475585fe1c943aa85fa96b308141da8b5896c71634302857704de37225acc97112ea2d342ce8b5896c302740b982130f771eec0194b5f8baa2d6629d8b58846b08cc11a84ef099a071c2c9809d16ea00cc0848b5d8a4a1fca5acc4c91d752d562e98b418b52172211ac23102d208141da8235005a05cc084810d043a09bc1368b410aed2d1e2d485ad12552d065a6859f0c3218343098b41168e1d0c34b871516aa162629a858909920b5c49b4b4196a62d5c2d485ad0b4e0aec49542358462027c11a85770c122d242ef859f02d2081404e83b50c32184c5a080331e2e084c2d38b57168e1d0c38e86970e2a1ccc5aa85c70a6a13244c44b5796a22d4c2e387330d4a2d5429d893705aa262a5aac93905aa26525a9c9890a76264a5a8c94b169f14ec4a34b419682)))) (q (q (q (ReplayFast.packedGroup 6 0x2f664c8876311592eae6d788e296c714ec240859f0c4e1c145b1851f16aa208c4af4b638b3e120429d86270e6a2d546314a098902167c5aa48ff8902167c1da898b11b614fc371871b144a261447f85c50902167c4c5898911b616a429f85c8838f08d40e38bab0c1a20545048cad0fc20ed446b896112ea25c44b9891f0a7e120c2ea859d177e2d8c4bb4bbf8b6616742e4481586822052504c1c7046a1f841da8a090da92eae1758cb68dab12044b488df1042261c4c683530142131c1e78a070da928263f083b516c21dc4240859f0fc218345c08a09171b17544c2898909961b8c2da871b0c02154c2984b8192d625945b1c5b5191218025b0c7710baa12042cf871d0e662d7c5048d7b13092d7e6bd8966941b236c46a8cbb11b9071e0e3879389021e4a40ac815077d071e0e38975038e08d41da8a0d0a36148c4bc87df8baa28644b98b8b0fbd28360e3823514192d662a98576941b0ed4506897912e225dc2ce8b419746155428e8972945317547aa4a238b362d02506c59b0ee217544b0897912e213245d186270aaa1c144b9881f8b0e147c4a941e786a614f42cf87450c4e2d7c36c8705079e08940f341c7846a071c2cf83b5169225a446f8545014219143a286d9079e0d34292895a8fbf1b8c3c8c71b14491dc629d87de838f167c0e38235141a0d041df8a23143217543b880c50b461e2c2ee881f0ce225ac470846f01421e42511ca190baa167c51187450db22d545144a2394461dc62f88770868300c400f8340902b035c062881494530ed44b680a1079e0d34292895e944728642ea859f192e177438e86710e66288a512c4cb0aaa14c2511c46f02d205e42e58113119a3b044254a198a7e14f446a4a0d941a08d466f85d5076a28642648cdf0baa167c3138705144601d61a98074944725b44b5851d16c528662cf83b51312259446d80a10e8a1b641e7834d0a52255a506c3b519be28342cf8c98941b2824485ccdf0baa242a504c353099217542cf8627140f1c1403a490b8b3e25b45b186270e0a147c41189508f2305a40bd41c7838e1e443c9c48312c11e4624081c7876a08d41028791038e1e4c5c048ff8a3a262247ec2eb051a0b8a410c8210a86150447f48219216151450c47df8a7e14f447e4793846a1e4c3c881c7040a0ed43ef481f8c26035c40ac28716dd1f7e2cf8b49192619145af851d19291e4e11a8791038e0ed410287928c8b167c3224791805a00bc3c847939692167c64d864591be261c4b4854506a602843a286d9079d071e3c981c700620d061a083390c89071e1df8d4d038e06e422ac4ef0a4a0dd211ac2ed046a11dc5df845507760ef411a8477197a0bb45e485db0fbe11bc0b88bab090211f4176809d145220545128a270b52321470c8a230ff3091c26481c91a651f7e11a847d140e115404e823508ee0bb465e83bd04262d841dd87f912de1f7c5c68b830b1a113c23784df16b201ac22247f985da2f2440f8a2716b22f623efca0708aa027411a847705da32f41de821316c20eec4b78ccf178216442c6846f02e22d640d2806b10421fe42318163056a31bc00187de940f120411a4455846a11dc1768bbf08a92816240847d0906281222ac23508aa1204176847d0906340c50247a980a602b222ac235076a08141768477179212043d484550906282a3d4c4831411115623e8483140a283466785a3140e30bc62a423585da115411a8bc90ee311a4172423585da11543d4877112ea08d43b882ed08aa33c46084d0585f61d4a608c5d512862e2c4b089790a7a177435a8cd1051a1e9448f477185da11543b887a98c1a1dd23b8c2350ee21ea44bf8ccf0b4630423d4c2ed08aa1ea4681cc37199d337e29e853b12c91ea63b882350baa167c4c0898312c614f45a0477185da08d422a8cf109661ea43b882ed19e2252c4c982ed0b46265466f8c6f1d4e249c2348e468ee30bb422a823519e212cc3b84d018186035c13e83bf0496007c0564cf18c320a045b7824704960efc0298031015a030c5c18dfb0ad11dc622a87a9046a1dc44a6894f128214f42d485d50b3e17225b6c55512911dc62cf8c970ee217544cb896b0a7a1d0c6688d29051a146c494898f0aaa312a3b8c5d50b3e2db429e871d0ee21ccc20885cb19a20a34292891a99a30bb41704b6d92da16a4637891d051a35540b48eb10cde05e40898ec110a91ea622a8235076a1ea44bf82ed0baa167c4bd89630a762db23d4c2350f5230464c9859f19551ea622a8235076a1ea417685d50b3e26245a9896b16db1d1437183530db21c1c1e78c1110191ea622a8b6d05da0b9423487a896db08d42f1846f02d22db2638c0751a623752375c6eb085130460e4809f04992db65b68c110b3e31c2608c5d50b3e304466885a918de336448e4cd18baa25b4495853d1df5304664b85c1088a04ec28f846496db0ed45b64bdb9d8a2ada5b6c5d50b3e2f6c2d48b6c97b725b44c589910a7a32ea5b6ccd916c725944b385551745115622a85a316c61834753846917b52d8e22a82350a462d8c4ba851b0a4608141da8b8b12c230444b94b6388aa08d45b1899319be33444a5828116d933464ca85a919a22db65b78b6c99bf26542d485a3199e25fc4b48b490b3e178c237816919b317242e387330e7619ac37d817b079612e266acb6f077d33461398bd0999f) (ReplayFast.packedGroup 6 0x1c160e387d90f32121c65e846f02e21c123bbc76114291c160b485d5076a16245a988e113121ddc3d78b510e091ebe2a484c90f5d1c164c48b530b121754313874519261c14337817902f604441128431068a20323bbc1690ec228544b580a10eed1e663ec8799038e121c2378cbd02e22e8c2ed847d0f8e1324243846f0a9205c41da8bbf0f5f185c5e0845f034a03cc07585771a7a154c1a287ae977f23645df8c7313052efe2648dd50e661c0c26e81cd11452e8e3b08d0285fb0fc424980e105f91f0e3a280a10cde1b641e747998fb21bb40e3848708de0b343e1879882df15241b1816f086201441f447c7888e25ea3e1c59b0baa1d1433786270e0a1cd4243846f02d232f42d2809d02f20444218834506da172c40e87c3124635ec1468bbf13091e66376859b02d217541da86270e8a1cd4382866f02f605e43fc811117462df421887c704be0d141f58d7b16aa20342ae8ef71dc91d863b083bf0062009400f845f0f311d86062876117812db605083cf879e05f41a2811108611fe64b280a111b51f660e385a50a96333c3ec87f916a311f44c047f98fb22db41dd83bd0a96071c243846f02e232f404e802305da152c3e88c6c8fb32db40e3848708de1f642ed83bb077a027423e854b090e1694753860d199e0bb40b887bd130625ec63487f88fb32db42a581c7090e11bc0b88cbd00460eec2a584870b4a3a9c30682ed013a1f643d98b51129e251c3fcce190b521fe23ecc59b07760ef42a584870b4a3a9c306809d0fb231c45aa853b18de248a638c2ed1db51f66176854b0fb231b6636829319a12856241847d1429221e2268886941f11f450749d988fa120c4ec4a0f8906283a5dfc5c109e5285e23e8483142d2db664b854b038e121c2d28ea70c1a333c17683b50b12340c5df8c93131208145d18d0119a2154c5b685950b2e0a4c1468b40977f071c2d2854b090e3a9c3068bbf0b1216a42d2854b199e340c66f8c709a0711f4241896299e3120c4b24cbb890e016c02b8430977f337c2c48c9705da152c2ea83b512da265c4c5848317462df42a982051a0233442ca859705260a345a0892b177e264264dc547068128365068216993314fc38e4b838a962e0a617cc2f144931c62ea85c898c70a341744ba58a763bfc40e46098aa618225c6cded1ba92e061a78c7096e728946c985f896c3150c38e4425884a1c225afcd4910392d060f88518941b13445d246b38e0a1aca485c05b06f117e62aa85af0bf1207e0e68d328fbf044c43146d59baa318a322c51f12bd079e4b68965144a33320e3c1c70a7217842a3854903ce19146568b7312ea1f842ea896112e225cc48f897709062efa322c1c70a9615240f385470a720ed45a4896112ea25e44b884830c8a25dc2a389710b3a25d41da8b408c8b13242ce8961090617143ef86270e0a207a0f3c1c70a92151c2a583b50c8a1f840f386d4902f15247d1854b0bde178404e86070eea10142b3878101b1079e0e38645076a12042ea85e10fc2167c2a485470a9614e440b871d0e66242c0f38b5f1701242e240859f16c22e3240bc4810fc2167c2a3854b0bc214e448588e10b6a18042a988169217152c2a385490fc214e45064645838e0ed448585490a8e152c2408b490c891bae375870896d300746ed4a07913e0734640490b9932281c2ea81c7076a326c5b485490a8e0ed4240890a993715242a38965014215242a3896508fe14e41da8cbb0dae0f3c1a6851f12ad326664c8a07940e071a64cc5d5038e15242a383b519360ed40e38c990baa15242a38539099614c438c871b0e0a32ec3b18b69113d32ee2cf896508fe1b8a64cc5490a8e175464c85551937259c5b48984993317544b6898b16d311fc0f34a078a92151c2a583b511b6235447184c906a6281c1a9851d18e22382503c54b0a8e236c264854911aa14e45d58531140e1c620e3cc73038d249626385ab1a65205e5d18b8c8ddb14ec29f88da846b16ac49241c7838e12241dd8b690b461e2c40b8b690a461bb411a88d7169225d44bc896f12ee14fc2d4861496d31bb411a83b51932235c4ba897912e22da429f8bcf0e02147438a8a2512e532664bc88d712ea25c44bb8dd50e661c0c5e78b69839a228247fc54308fa2d5240bc61711fe2f02376c1c70912205c5e086170dda168c3c583bb11ff23fc237845302e2069247fc0c301e62da42bb4817846a205c37688ff193632621b2ca2506c9326e64d8cb78a46264a64dcb490902167c1da853f0dc61c6c51285230a36263a64cc52311c123fe2918996902f08d40e384890dda149424085a30f16167c5a48cb7193232ec40b8c9b12fd205e11a81c70912149465d85c518de23fc40b892691ff14fc47f4cbb8b8a122463788cd102f0a3440b4c999692167c47189950a7e189c39a8c98996f12042cf894f11a2252c64dc53f16a923fe2d4859f11fd32666bd851b1321205e2d18465102e32562e18f3a991303cc73382869823167c79148ff88f21722376c23511fd198e3768663029523fe5a488ff11be26544c385430902167c31387051412264c45487631ba52f666bd85cb12492db64cb8555131d23fe5a488fe96c72db44a748ff876a23fc5b1853b0902167c5d186270e0a2f6428f859f1902208c60881cd11393046470852911a52f665d58bd90aaa263c294882312b1)) (q (ReplayFast.packedGroup 6 0x336a6d8c5451961358e04e8d6291cb0bec17a88e49b5f0bd41694dab88f212e26d0c2b30e960b2a6cfc2f31255364e687883e8433099c10c4d7f99360efa6bcc0d7018a0a1a6b3c195021205026b2c02d1d15358e19c80329ac316a47594455803a00c422a4d578502093a6a9cd0109d5353630c8db89a3334644704d4b8a5e082a698c2b302ae0aea695c407072528d651a89149373274c17989b89a4f0bd41864d21877a0f7a462c8bb118a104446049a78b82343c2cc49a19342269a4ccc2f513311b4629786d0996311ec6584bbb97762e747bc8cd69a3324ec1038992946b28d410389d29a2710d40de45c98b361fec2e44d0f851e343a64ac06d19290aa615485989a03030c0628568977734045dd4d0f852200ca686c27103e526fe23d8b62934f26fc17f89a696c7104425c49cd96c6252a4e5c9cb1399340610081fb1751337e2e182910b31336609d82b0999f3b04232486f85e621ba5ddccef1ef22eea666c059023d268617d82f5134132f60838598995712b42374a2d918a07945164c9580d60ac2649c3511421321649f84c90b0d14c6264853086170bec1854c6d86a631b2640c4a50fc131de0e68d4a8bf71d6c2fd4c6d86a227ca404c34f101131a62b3860298ab132c2994c2f8b7e166426ac4d309a92efe1ae8430903f132429d881e974715241f44b8181ce105a35bc6b70c7d2dd6306860296db18347ac45a78b4e284a5afc717076a3152512c8091151286614a82e2942b15245e44a13899214ca508c5d516bd1c260e688408da71b8c2648f408d97079427d43cd8da60f321d0c7090d960e82410c0ef01151dc63b88820940f167464049e38aa619824e7c59b16a926de1da834507bd244e20183be920f06e43d748ff857a3ada47dc4910c091fe650c87f911bd1d2e09d874a86eb00740188374902f160460848158b463252406c80d0a7a14fc47d480d94261514483480185260b823fdc5a90b5a16ac4db47f98a8a25a23ecc2e305ca026c14947c38132026c172429385260a5401947b38ff63d2a3d7c267042d1e661708d690b31073e2d18547039d1e461b5878986720efa3bbc7770a7a14fc48047779226151451047058996155476f466d8b861dba0b7c4bb05c901a60e384470cda071c243846f02e205a401185a5076a05bc034878b0a72152c2a3881712d2340c46f858916921f0a034c16f038e121c23781690046264c4bf89691a061c144c385410eee1f844c68d7b00d21ccc1a2866b0862044436b47778b3632aa382c023038e25a4243846f02d21694382860d169226542d4859b19b11d862a58ea68e0b151c753881482df31cc0b746d788fa05e20b7c023038e121c237816f10020eec1de8cbd013a1c144bf86d707ae1d8446f8995130e264c2c488fe8ec315240b882ed1c3231a412546d7838e121c65e85490dad1c16243854906d61b5e3cc84308cdb112c0e34023838e112c011460980f2052a1e7c59b1c990d062d28549091e1e2a17ec59b18ed008e2ea81c70b4a0ed4243846f02d2008c3c585390a96151c2a482fd0b1225ac47084830f850bf601182fd038e121c23781710b4a1e2c40b85490a8e152c29c81690baa0ed41a083cf0c12071c2d284870f16152c2a38549076a175423781690a720bf41a084c9089223545c088d28c130ed40e385d5090e11bc0b485a50f1614e42a585470a920bf41a0859b0dc6177436b867116da281a1e7c54b11c6166c64081cd11590d062cd87f912ca1b8c2ee86d70ce20f3a17ec483038e121c23781710b4a1e2c2a4854719e2132440b854b0a7225b446a85a90b8e1ccc38184dd039a227a0f3c05906ed008e0e3848708de05c40b48cbd0b4a0ed4382854700460bf43b0877712d614f40f3834105da3a9c28d860d0f5e263c4cb87910cd90d064b58547068223841df80a1018a1e245b58a6085fb008c3828547038e121c2378169197a02741da83bd07760dac218851b02221f444c787d909960bf44708b510a7e05e4336871b144a14c430489968f330fa402887ba82fb11f44f140238e0a071c011817d090e0dac28d843108de0eec1de85db0a8e32f404e83b50f320bf423e897d0f66132c3998717144a14c430489828f33151c2d28ccf0fb211f43de417d838e121c2378171197a1d842a383b50f3205f440a47998a8e121c2d283b51d4e05f628d860d142e176c241847d185e2842011c705038e1e6401185d50b361d14337836b090e10c4088846f0a8e05a40be809f07d11f662a3817105da31a464247b39af625f2011c7050f3214fc01183bb077a151c0e3848708de05c465e809d0f6623445ba82ed1909008e3cc80230e091e76306860485fb2f046e68d3c8047071c1b5851b090e10c4088846f0a8e05a40118c730a7e238c3ce83c111ba2eac6bd873305fa19ac46c817d013e34f2011c1c7090e11bc0b783bb077a151c0b88cbd013a0bb401187b719091f1e2d485ab143d1e660e38487197a11bc0b887610b361c140b4879903cd1ee628d894883cf151c26c85d5076a1d143a1866f0e2a1ee440a860d02f6079c28d80a111ba289447147b98a8e16941768ea70f5f151c0bd8179013e04444e784308f33151c2d2853d0a7e28644a089631d4e18344b685a90f721e642e382fd8b521ccc398873b0cd634a437d817b02f213f42fd84b9007e0bf23ccc5551999) (ReplayFast.packedGroup 6 0x18cc7868df11cae0e6c56b850f162104ae2d085a30a5613c41f586550d9a0d2433a839109e2163c2c68b41053204ac05b818b031215743a8878f073631aa3c7c5a112b919d62788b1915c23a0c2878b1e869336a432a81fd1cf63d94587402989e22a6454980291cae143c3198a8d1b5207f47b241d1825e00ec1f580f7005e006c01685a30b4a09f410f8395074e01f431986350c7a19546d486e1082e0f041bd856f0a3e07cc0e88a99152a2a3427a802883a3074456b807b07862b7c2018ada83a319d401d80610b4a07f40d881d116462c441a983490f1e1882591c07b008a2c6459483c308062c8a30ec12f007603dc13e8021004e38643608143005e006c0168a971ce218cc32a8f07074e2c6c03d8b250806147c59081f3012a0cc430e8adc9e0f0fac03085a30b4216941bc8b150ade14ac59384f11d062c6c20084070a1e2c845928add0316098c7834e71825e00bc00d85a30b4216947868df1072a2b741bc852b0a1e2c543c6c39916351b060728ab502c62c0a1c3c5a1059629f2097c01b050639c452c801b005e168c2d2812f026f0eb41bc412f9f9a290c140828304fa294c00d8fc91f9604dc016858d0b2215bc52e83f3025e147c0f9878c825f006c7e48fcb026e28fc14c814301ee168c2d0852b09e23f3c52a832b070e1b046a7812e9f9f04dc2c685910a1e0aea7e6ca4305020a0c00d8fc91f9604dc01785a30b1a16442d085a5072a0de42958a53072e2954287878c9f9716841618a4e9f93020c7df4fc79bc2105a559c3c515653f162d185eb0b4a093459a890a9f873c7c78e824c9f830b2c75e4fbf8b420b2c5274b358062007c59a4d2d80aa34b27dec5e90b4616941b9805b07ca0ce41bc4fbb87d229b45888c970e4e0f145894fb9828606947dbc2cb15513bc612f8ef09f6b36741f1886780220e12432c86510cd267617a82fb13393ece086817493330bec4cc4fb181e23ebe02780869c6303c404542e5813a026c04c82e50be211ca412c54d091e0dac718475b8eb620926aac25d18c1341e112822318790f4605083d0993b11f43a94c2d828a315a605cc0b193a05dc6164b9b8c8636fc7564b33851a341a598c09b01320a346aa4b2f96622e6c597822116652e6e111822517353ea621783789733026c04c8b989767026c04c82ed05c92e6617582e496632cc45cc822717652f262a58bc89f4f175429e84830e39272623e848113913e960178b79150f2a1c23649e188fa27827d1c2ed0fb2084c40047d9806605cc3ec4b8f8a9e0dc45c74fa189a2074c73245fb85ea17ec6934f9f88fa1c727cac35310393e466f5872688e30e6c5634029952e2a5454980e51d0500662c885eb0052026c00c80971a0e2cd42384f8f81ca038c57a4f8d87ae2d9a7c5c989115607344704f89914625ec0e688d89c57016c71583789c07380c7564f8787ae0dea7c2c18906053dfe2638f429ef7039472b4f7980d211b2508c53b1421397e727874c895f12bc72f4d2d8b461694696469581ce1a527bac5c105751b2e2d986ca9ee7063c70b4f6f8326063c3d9479985be1e627b5c4f708d93d8e78b82169eb3154c3014e0f803a383a7a3c05101653d0607781a69c93102c7244f3d8b7612c4302462f85fe16b474b862f1ba92f6e1a6847f0a822f6a74bc1e51d2d3cee2d284870be50b4617f828b05a13cbe2cf88569e5b0414237461f87fa187a792c0dd00fd3c8e137821c9d0f16cc0f28e868eb71d6c3d24f218b3e120438e4f0f9246073446648038a5e200a786c03b00f93c166b281189e0707dc0f982ad1b0132f665e81189b3306fc71342779b3209da77fc5030b313bee13086fc9def00dc03e4ef380363bca169c28b05a52a1e0cb81748d2b096434a8a869de700bc1bb4d918126094c1108d909ddb06fc13681f09dcb003400981e09dbf0e0478e84ee9dbb0ce44894e398a9638e276ac485093e11ba767c27103ed3b2e2408f548c83121c3204b7181c62dc403f4ec987da105a763c4811d8b044c2144ec38b3a3c842bf857d18f1198e33184289d77154c5c14e858b36120c5aa44dd89921c1c38d8e8509b935361778d4c9c9b166c2418e4c9d73016c6b146d38b3a1b4a33bc2550ced37fe0308dfe9d67143c72c4eb183160c0a756c3f506620e12755c18b02653a9e243846e9d4b038c03f4ea38d4a1ac469341e983d213ea3a4c3fd03621d2274bc28b05453a4e0b487249d23375c6bd4e8b88f21fda737c03b0c3a39ba743c28b05e60a8a742ca13039208141234e818b2e0aea733c5151a192cb61f78b2c950f09645434307830a0c1a634c60d18d114c629d8530942714ec5094b918aa22e4240ec53b103939962a68eb88083037c0204dd3890a374a6d9c5d31b6931860318db287c7018c63043e187c617b41f0474989ea1d240224e57873a00f403e4b618b3a2d82603c59f180d394602580849c9f15947524e4984d63c02723c04f011138c604b809d07cd385609e82b69c0f0bd4497486585ea21926f6c1f3056127ae2a385a31bda15d475349b9937227aa6f9ccf303fa2f0a22ac4d108a937b62a3824d049e13bc13e84d10439379e68085769bb70934127827d043908a610382289ba7126c2374dc99f122e1a6dcc36b07d136d62eb893c93bb151429f89dc9337364c4cd4d078132026c17344558a8e1152405cd071016))) (q (q (ReplayFast.packedGroup 6 0x64c54f8b0515f60fc412e8689041104e625984bd160a0fc40e886330db630a409c41d1960a062c32a83028273168c2d28f0d1cae0e541b98afe82570a040958a6b0d0e058c531412b8272039409581350076074403e86351b8e087c7938e7307820d24140828303a204ac10f813901ca04d401d807d0c6a371c7398f27005208ec1e085e90b4a058c5598aaf06720e421a4c5a30b4a19d457f423b8b421694165811d070e05dc5548b89153d074614182810b42050c16585a51f7204741c381451552064454841398b420a0409c412b8b420a04095813996060b2c0b18ab4825716842d183950a5615bc09a80290b4a0a04072839d073604e409581d102860b2c2388b01199a0e1c21d8145152107462d085a30a5637c40e8850f16020b2c0b18ab083a3168456982cb02c62a8a095c39b073a0e542d185a5043e18cc31a86ef1b8e1c9c1e08411081a0f141b98b1316221004037843302562c5c0c08494827313c43438a7714de050c2878a6703fa37c46cb8f64826b168c2d0854b03a208ec09a8139072a0e742b783490a5504e609a80e503a208ec1168b350b463cdc09c827d0502106c34381430c8e1b445368e570c7a1b8420b83eb07e20fbc53a8a851e011b460e8823b045a2cd409a841b05021a1c323814301ca168c2d2805b03ba06dc533856f14ee0fcc6d6841714de1b7c27a8dbf0c6e3db439446478b4616941e086470c9f016c1bd46478782050c0728a6d0786395c53886330ade1aec53b8c9707e63914537441b826a074411d822d166a168c79b8139005217a42d2828304fa0a042a5821f0c9e0fa420d83c507920e4458944718b4211c220dc0e50b42169479387270286191c1658ef50835193e07285a30b42169402d837b07823c9c39381430c8e0b2c666841b870e1b840a2841715220fac327413583a208ec1168b350b461694140854b043e1b4409a8fc500b60e541bd83c114e603747934135883608ec11681d10bd2168c2d0854b072a14ac2b784f1069229cc57483e9164e0e6412f81351635106e0e88a7305021b4410f80dd08363c9a368c5a102860b2c581441b83a2106c53946878b420b2c535441b8782074411d822d166a00a420d8b21078e2c52238c2cb15fd106e2f485a507230efc48980d5038e05d4237423b9596074453280370476037414083b9028601f431e86e1043e3c9c1e081390b46169414183c507922b24562833907220dec563805907de29ec20d817709662dac54d43b98b42314a1c8c3a50476074453280dd0b46169410f83730ade0f04567872707e63f1a11dc1d114ca0374047854b0bd6093403085e90b4616842d28283043e0e54295856f15962b3c1ce839b07e62b145638a8506e6143c1e083e515761c9c20082630c7e38740c086fc83a308ec238839103a20e541ce8d2d158907461c8847103a208ec11883b901520154562856f157a2b3c64b83f315920cb6196868687730e44037847103a208ec1188abd012604e403085e90b461694141827d0a9602b41e0856f1b5a2b3c1ef83f304be100432481811d190e462b7847104762b1c1cd83ef03a208c455e8283159e0e443668ac90a5e0cc45b383c10772105a366c0550b4616943664391847608c455e8acf04be11c4563839b07de0744049809702721684141827d05022b1401e832b0d0e2b241c8806d019a2aec27a8fb91d050e461c884031e011a1e1e1861d0a5e0ee636e86cf07710e465668ac300c216840c686fd0c660e42238c23b1595074611d80e5159504e613e8281027203745508ddf14c504e62d185a10a96074409c83950ade14ac343823b158a2b2c69684708d0f2a841a4c3950bd2087c1168fbd162a0fa45738b190736097c5888fbb0a1e325c31f8ad716261a1c0da8d4a82732ad40e8834915422abc1168b350b4616842d28281043e016c1bd83c114c604e4793434983a2168c2d2823b158a01541a486cd86723e1a1a4c1d104762b1402a8281069200a42d28ac90d9a01f401c812114f51b361f685a30b4a18f43708417078219d61d6837283a309f4140821f03a10d262d083488cb70144090461d87863b2209acc97026a2c821c8c07d0693050c62941d1807a16845508ab51bbe0e745318e730c8618dc03e813982863eda09ac32d078e1b42095c5a30bd60a0c2a58e191c3a025c79c40298b420a04014812b02be0b2a095c0290b4a04ac097c143023904ae0148103020a2a7c2d186c9158204bc016827d152216342c882b515f607c456981fd0362196a014c02d0b1a16442d0827d050200a4165812b026a2a4415a8afb03e2213414f8ad2826b1684140802905962aa40c8828100520a0c0d2412b825e0a042d0802905960e1c141814515223974554402984fa00b40148591026a043c2c682810b4204bc038818f02ce0b0c15d81f3032e17a42ef85a50986143c667827d005a00a42c88135021e163414085a1025e01c40c7816705860aec28f81f2805304e407b85a30d9204bc01080271c321b041f58143005e006c2d28029159629ec545803902560e5403e86330c7a1954370807b082e2b341e0840306f62b241e18ac482570fac2d1858d0b4a0de4562839d1cae18f4370841707862b242018401088900a607b85a3025e09f401080271c321b040a1802f003600b42d2861d03a20de41f585a30b4215bc29580290256) (ReplayFast.packedGroup 6 0x145e21b8bfc830b04245f281850216145c33380f7005a2b3c5378bec8e431e1c5fb4517963204245f281850a2e2fac0328091154a1c847104b19961e2fea589c10b02120ffc1fe8bfd1aba2fda567c21d1ece085a28bc8e5159d144e28985170b312ba652f85bf1dfd2b3e01681f0954b2a945678bfe90cb0e6c4328b2a954b2ba4128802d1c4d2a167b384bb05d129de1f982651b891b065f981890d822f8a433c1ff1d49097e12f864d831a2fca12fc39b161e0ff4033825f0126388437e86531a9e18cc3628a850c9a13d45f58f1d0d0a2fa414c803b00fe29dc5f188671d551936049825f07fa019c587864c950b019c58786530d8a2a121f1c3971b850e2612f8d4a860f0f8c1c2407793ce0c1c1ca8bfb161e0e245fb807717d603541ce8bf51cb210cc278850708762ff45ff8be3154a098c0f7430797f60c1c1f88bfd07122b962198bf6860f0c1c5f341ef83de2fca183cbfb161e2b9403b8beb03020f4c0c78b2b17ca2fcc04882611c3607fc18389d117dd2c3e07289e695cb13c41c48bf717f601dc5f58065030203545878ae507263b4419b8bf9012a3bf43244b0f80ee2ba65f5826117e52b9e72c8bf495cb0e24566c3a717ed0e26566838895c30e5c7224acd97ce2fec1f7807717d60f4c0c78b2b17ca2fcc0728736954b0fec5fb83ff07ee2ffc5fc833d09bd29d621d8be294cb038c4f3cbe707a62caa03bc40d00ed070628781f280ef01dc5ff8307165501de56681b7037e2fb40e0807717ce063c5f282e917e60b3c2b7815597da2fa45f782450442223203bc0c101a629945f18a7500ee279c0f8801d0107055404149e794ca279a53aca6517c60304069814314ea2cac041801d11ca07c253aca6517c6034c1838bff17e229d4155877294cb034c5328299081a2cac03b830700f22ffc5f38a75031e064c0db8f131dde2ff473384f117ee3aac1fd8aa494cb030406981f1003a06dc532814301062cac1838a7517fd299603b840d87a62f9a03bc18101a62cac03b8f1303e63c7c0fb8be914ea2fb414c8a6517fe024c12f8be317f62f9c20680e5031e3bbc630407780ee0e265f1819117cd01de2848bff0a1e2fdc1fe8b2b00ee034c0f881b717d22fc41c4851d05850e265958bf104022fbc098c31717cd01de5fb8bff09e2060414c81310cbe1b141c4838b00ee00340088c61159f09945f94acd81a6389a53acbe9040229d2552c65f0d8a0e22183cbe714da06440c78be317ca2fcc1838beb154a1cda559c43b17ed0c1e5f38063060e2a960728bfa860f2fcc132819317fa17dc1ff818f17ca02440c080d31c42194c35486ad0aba13c40fb8f1f05320c1c5f64a9f87362fea54dc00d17da0e2c2788f1e95333bb40498bec952b0a640f84a9181ca37fa542c4f11c0129de1348f1d03ee29945f446898d12157253ac56f17dd29be167816c8cff2ffc1f980e709e2094421d8be300c606240f78beb04da2fb478a86f30aba17dc53541ef8312018c14f80091b8a189433e800f03dd0026004800b0cfd29b61fe83ff17ee29ae2198bfc84f3094c11082788e432fec1f783f10e422fda21fc1c10386297c21f440d94be0fbc1f88bf7081a2ff2533c09304ba3712532c1fd17e20aac5f5474f8e9e3b9a531c18913cf2fc41558be293a315bc5ff49bd84a2094c12a825917da2fac6cc8bfe90cb0e5c5fa804f072a2194044418783f606c412a80e7081610145fe8bf917ce02541f7806711de3ab43618dbf1b2a37140f5818b030e0a645f18e3717c926d64778bef01ce080401d807f0c661aec4da8beb0f1e26f24dac8ef17de039c100803b00fe18ec34d86330d7626d427889b9137b2ffc2028ead17f126e65f7820101ce096478f827904422fb24dace0517f210144418bfe934b03bc77c8b2b11de080401d8900933f006c771490181ca01fa477c39b072e2cac6a08bf491d309bc2028569077e18340188469043a1d8410b471f8d0e2fac0db80e70e3e36fc37983fd00ce220c2788f1f17da3c545f9818917c607d4472c2ab17e1220e1cd83fd071121ce5b480868d1f097c347486f8126306a435c1fb17d22fec343c78f16561a1c5f8486582ca2fc23c7c0e704c607fc30fc39b0c3d1e1e1f78bfa8e4311045fe40018002002c3c346d188d61b42377c6ef17e11bc60ab8bf08ddf2f9c71d86dd82121b465f2818517e51b067058be68d131bc4390415582aa2fc2343c1651ab119d62828f48874b0e9426f465b8c1a393c2bb46478a8615044804495936a279c17989d088e311c44d282ff137911c617d82f5133d10fe21c85988837239447482f311dd103621f8d8087230e1c4378872870f21944354349934226e21a3c347044a088460243479802088c63e423b8fbe220a118cd0f1d790746425811311ad054e3068f3c827303946fb861c80530a0401481391f7e290c0b18029149e04e6140813907a62aa209cc5a102ca0b2a095c01f072500a609c80290b420a0416581571512057c53c80f9155a062409582c30532050c2b78ab50d822ae41f98134825704e40958231154904e614085a1068e00a209ac0931aa900a609581350052169414182811552196c0a983871cba2a440d481451606039409c41539552054c2d2802902562aa432d823115ca04d4141828114fa2a440d980930286018410f8b030d8204e40d58b6b0302)) (q (ReplayFast.packedGroup 6 0x99e015840d1656096c31486c117e1097e0138077013a384c5f58bfb17ee1034595856f17fe098c18281fd17d2097c1408a3d1ad9097e2068b2b0ade2ffc5fd8263060a07f45f485730aea297c1178bed04be2ff413385f3047207646c384ed07d2244a133c40d1656098c18281fd17d208bc5f6825f08ce2ff2117c2671f05009e5fb802b14be08bc2f685f1050e15bc5ff8bfb053a2fac1c08fc3055214340138598853b087c1f5840d1656098c18281fd17d208b45f6825f036a0a72182c40d16562c3c30f42a99dda362c12642879af204c45f8422f97ee297c1178d790ae60a1a117c573043e00ac1f5840d1656297c2b78bff17f615d42f9822f04722fb45f481b304be0a763478bfd0a5e2b3a143c31917e108261cd890080572fec015856f17fe08245f584f517ee13c41d38ed117f20fe404a806f04c61034595806100ee297c587829d04ce38741d88287080e08b4117857517fa2fa42f981fd00760aa46c781431cd22f9a154c18b17ce2f8c25f8f5a853b2c3c015856f17fe08245f584f517ee13c41d38ed117f20fe404a8263081a2cac5f681b504322fd419b8e591a5635e45fe821f07121a347a88a7484330fe41ce832c805708245f584f10ade09fc1408bff17f6098c27a8bf7074e2c3c03b8a6d06121034595806100563b442038bf917fa02545f985f7031a388432986a90d5a0c1477882cd04322fb210ece0300fd00ae03780d900560e4a104c4f104d2297c7818bf0830f09a4022412987de0e5c6e7400597ee2fac0028be9030e2ffc3c789e6800b09540338b0f07d61a1c5ff840508162fe45fe8095066221946d2800900ee062c5f38be307a62cac75686c30d8a365431e8081000a050c094418784e6061c59589b517cd06fe5ff840517f2102c5fe8865066202540338b0f07d606fc5f682530c9a36920f7cb0f04da09c45f98bed17fe06240498a7682530a640a0410b82ae050421e82a881ef09c42848c4e81070cdc1d240458a1e10fc0f94027854e2fc2004c20917ee020c5f2800907f60fd45fe846b17f100265fd8be7053a03dc0f78bff043a00245fe8b1902162fac1048bf7008a2f8c0318aa50042009c1e98e4911de2cac5f78e0d07161b0c3628d950c7a06140948080871708245fb88ef00122ff414e83d3165601145f18aa500c603dc58c821d1c1a3ab43688bf8853b07bc5ff810b17d600245fe8021004e2f9c1e98e49165607fc5f741ef808a2f8c0858beb16322a9410481ef17ed03de0858beb04122fdc0228be3154a2c6407b8bff03df13d40f740f782162fac0228be3154a03dc1378bf317da062414f86be8217042c0418be5021a2ba2085c29d04d22fbc532804517c62fcc0c4826d17da024c085429d805e006c0108027005a297c0f881f30a06269a0aac4b3082900265f9820917ee03dc0228be302aa3aac32f86c50cb200245f5818b00c62a9458c862514ce2a6a0aac00917d60a640228209092200b414e81f4801301145f183ab04122fdc0aa8bff09ea01145f1818b154a03dc58c80090c4905561c58bef008a2f8c0c58aa501ee09ac58c8155043b020c5f2802d012608745f6438b93ce29940228be3031608245fb808317ca2a9401681ff021213d45ff838b01262fb4137821d82e608721c5c04517c62a940c580f702ab0eac31241099d1e3b941c5408397e604240418bee821304245ff8021004e01dc1358b1902aa03640fcc0f317cd05560848bff008a2f8c0c1809104122fdc0318aa507d610143298bf917f61b1419888650709020e532808317d601145f1873704121c82084cb19008a2f8c0418beb075608242208bf6810700b40aa808314ca0ccc5f7408382d20554041802d02120fda041c20917ee011401683fd17fe09c404181f882ab2c645f9850902aa08245fb8bff08830ff41fbc04517c602440c180f7154a18920aac20917ee2ffc1fe804517c6060c0488063154a03dc14c815517de2994776864b17da19945374209841201145f183f70a1e1102221cbfb07e22ff2220c02f08820e9c1c9444184120a640228be3005a035c0fc83f797d60eae14f8bf2841301145f18aa501ee08241f5840708022ff45fc8bfb03160254587862484132fec5358b0f005e0e9c1c984f1008a2f8c55280f714be062c1f88625012200245f28beb021a144a002c00500fd06160ff8867000b00140f5415584d200b454a410b954a03dc016862502130a640fa40838522043a022caa501ee00bc0848be50122061436e804517fe09ac137827117de2fcc5f68beb14ca0b3c032808317ee11045fe8b3d17f229141fb8da2810706140228bff04e22fac1378bed036a2a9400d80c304d62fbc041806502122f945f982cf14ca042c17486dd012203dc0168a5f02aa05b433486670d1a388410483fb043e2ff40ed84431c85020e0ff8083165501160c2804517de09a45f580650dba04245f28091154a0eac5898b190c950eae0848be5030a01145f78bf304ce2fb416786dd01ee19940b64045808a2fac5f8810b005a0aac57481f4808b0614061801b008a07fc4358b2b07562fda022ca65086e2ff41ff89e70dba01940848be501222a946e28dbf1ba236545738bf709ea3ddc0224ae78dba04245f28091154a061406b810b005e297c57383950a012b9e70d8dff09e200f45734185830a2fca567c40317f1) (ReplayFast.packedGroup 6 0xb0a000cbe7000a000407989bd17dd001600080050f0e2fdc00480071df10026206800901ea0002004c00514da2742003c3f114d500160008027000e10345958005040207fc03b8be9036e2faa002c00101b610345958061000a2f8c5f981890012371433e865900162fac14f810b001e3cd2005c007000a2f8c5f98189081a2cac030800101b6002437e8633006a2fd40618be70ee600ac5f44009800e2fcc0028be30002030c05f8009012602540058bed17f2004c5f481b91d722fd403b80350c6636a4085877317d5042e14f81ea80ef0004061840d165607fc0f88bea806b00042068b2b026200d2009c007000a2f8c5f9840d165608040098beb053e1e12009ca99000f2fcc003801317d500ae00080c50055009e0fc8bee8027004c049802717d900d677c8be6804f297c78f8bf10a0617040c34013800a2f8c0c4800101b6030c2068b2b00c21bf46e286331b7e2fec009802717de2fd4098820117d23d747898bf709e204a2013c00517c606242068b2b00c2000406d86fd0c66031405f80bd0012297c0098bef01ea2fc415382ad004e2fa4015c9a51d662fda013c1b70e9d004e0fc8000800f00040028be303c62fcc06d800900ee170c39b82bb17ca0a340ba4005800207e455980070c661aec0138bef000a2fac12a840d165600040ff8da900122fec07a83ef070a004c0f582991c762fc2013c40d153e2caa003c00900ee001c3788140800f2fbc0028beb0532145c12a840d165607fc00083fb17ce3be44778209030a001c7318682800b002403b86f111ca0502000c001000a2fdc0858005156500065fd8035000a2fdc013802b17d609542068b2b03fe2994004807702722fd401e839d026237fc0008633012a002c2788da917f23b440f5829917e60a7c5f18457028104e60d68bed01362fec01a800517ee01bc013802b17d609542068b2b14ca018403b83370272371404a8bf9080203645f9826f0cfe00145fb809517f2100472c4139835a2fb404d8bfb000a2fdc037802700ee04e40df839301b22fcc137867e837f009c0158beb04aa29942068b2b00c200d40028bf708022fe404a81ff1b76087c06b81ad17da297c21c8f62835b2fec01a800517ee009c0158beb04aa103459581ff14ca018404981b510de3c546e284f10d1a1bcc31b813117ea0cdc09c8ed11ebe2fe45ff852f0d2a08342ad82f517e504e62068b2b004e00ac5f581ff17f618dc0988bf5000a0e8c5fb4131807a0e74480410b88662f8c0c58bfc806b110c572800597f60dfc013802b17d609542068b2b03fe299403b878f000a0e6c1f78bff006a2fb404d826f01b201ac5f1810b0ebe0112085c18917e500d601a8bf2808b0184706403580562fac0da809307de1034595839b004e09540ff8a6500c238341f7840d16560e6c013802b17d609540ff803503d61a0c6d4863310ce001c73140358312099a015c02714ca1034595806100560944138826d17fe2fb45f9809317f60fcc0228bf70736076c5f481b70e3e00d4278855d0ab217dc2978bfd17f23bac36883e317e900d6013802b04e209cc01a807717ce2fc42e881630a56151c2758577098206b2022c03517f600ac1368bed04e22ffc06b802714ca10345958eb30a1e2fd4768821917f100d6015827117fe009c5fd826d17da024c5f98251019229942068b2b072a076c5f4810b159a0e541f98a65081a2cac09884f10d0201140db806d081a2cac0048035007a00cc5fa835b03b904c609881388217009c1d38bf7037e2fd42068b2b004e2fc4532802b04e22ffc1368bed072a076c5f48bfb07e60184195810b0d020aac5f1821503dd042e2068b2b00c2002403b8a5f09e2140c394810b1b7e07bc5f141db8076080403f863b0d3609e20dfc40d165608045f481b71dd501165318dfe80572fec013840d1656297c0228bf7005613c4284850d0a062ffc12c8131027208045f48bf10ee6061e1538598827329942068b2b041200d4003803d00761ca45fa8be90d8613b40db869b1bea076a098c40d165618cc35d8882805701145fb802704e6103459580771e262fa401d8201041218ec34d89b903e606fc627402797de009c015818717d500ae5fd8bef004e01bc03b813900560fcc1f68bff17f209ac04e80d880572fbc015813117da096c5fd8b0f081a2cac03081e10126371433e867305322fc4004807717e60a7c5f18157028107865f886c117dd04e60988bed04b610345958bfb161e2fbc013802b00c20fac203840108122ff45fc8bff0c9a14bc0498f2a82631034595813917e207f45f48bef026208ba09ccbfb161e2fbc013806f005601dc12f8e1d02720fac203840108122fa45fe8bf917fe06c404a82630c9a078212fcbf117f62c3c5f7802700de00ac2068b2b00c201dc5f6809304b62f8433e8d95050e097c06c83eb080e37443268bfc84bf2fb404e879504be2fe2143cbed01262c3c2068b2b00c209ac5ff8bf30d8229da12fc50717fe14bc3cb413997f62fbc013806f081a2cac03b8e1d0b1610045fa8bf901ef00f41ce8138804f009c5fb802b081a2cac03b8bfb161e0e6c1f7825f17f238146df86df01ee2fb404d8e1317d615bc20b8bff1dfa098c182858b03fa2fa2133c2990dde2f8a07bc25f17f22fdc2068b2b17f60e6c013807704ce2fac1348c4f01ee384c28f880317fd))))) (q (q (q (ReplayFast.packedGroup 6 0x148c4c985b512b6128c0d0897f0b7218044b48411040618641568b6312ea333c37c834d06fe1b1c1cf45b5843216d2300c4a30432261c29189930406151c2d186190912307429cc5250b8611bc73e851b0fe50e0610c89870a8e168c30c85390a3615dc13f860103e60e04147883e8c03128c4ca8219130e14e429189930b72166c5aa85a30f961f3c14087f90c0213941b7835f1b25180625189950b7208644c385231326166c5aa82810ff214e424485470b460c641f48d9b004e13ba29cc219130e146c10c8987131a32dc4548927094626542dc859b0c5e2d5449c8219130e168c2a3878b09122e0c3fc44a38432261c65b8219130e146c4c68619034225fc6bd873b0df616ec1d0c8fb1af9086610c89930742128c49385ad0b7606844bf86190b7214e430084910fed14e610c8993074216ec0d0897f0c3216e42af898d1af61cec37d88fb096d128e0d0897f0432264c2dc87f50fce12442af84b7131a1be439a8d7a874308644c9859d0c3216e45a48995040616a42e387330e6a3d545b085390a82237c4b482ef091211bc23685f300d20ef42c68e7d088a2e0c15fc3a709bd086622c88a90a3a263426382190b7206844bf885f0a52256c03c83a112d20d0415f89748433147410c44298a52112c4ad897500f20afa10cc98d169a16e4294895b043216044b44219969a08644ba842909450866454859d0b72086417788df0a8635243b144298a9214a44ad88a90b720d44089842909121ba42e787070ec6237a1d0c411074118a62af87e68743161c1a783a08c3f11f43134203892226542d482028ae73c7c17042bf86a2044c3314203932a15cc4c6861f132614a42db8523130e22a4314845910be080c15f894b05ea24e4146864d11be0bb41708f1f0cbf10dc15d464d8ec61acc6f242bf8a52256c0d0897f16920afc225813912ea237c23c83510a8631da101c1a112fe256c03c84c7132a249c61a82ff03ca252c49c820305d6237c5e48477096e1be43888ebb0d9518a64ca8d730eb21bec0d08d7d12fd189645485c5131a26544a58dd50ea21ccc61a82f50e06170c49c8763051a237c17682e11e3e1d2c165876e830b061466c461f834225fc4c68e910b73068423e897e8ae706844bf851d132611f46eb8dd48947116442f41c78b463e4a0d0c573034211444c941a1834225a423f844f12b60d34229885f0946071c3f0898d0b56171c39986e51d89071e2dc81c7132516e60d0896909062d24227895b0a4614744c385811319162e29189868b03167426385411a92161a0d0c4511326071c22889930342185c251894b0c0a16342de88330ae212342a486170ec201a473083e5094f015479f41c7932a071c0d0894b094e128c30b858112d215c42298c6f034a249c07980eb0aee35146e98d010a0e01a473e8ebe8b0315cc2c58483089e256c1a685808b1726543728ab6834312142c581a11329162e24287cf0f96162c2518bc08b17068c0cd8e5e8343129c2cd84a30ba6375439987350cd6162c4b485710342111c42f8975022612040bc81691ba5162e1e084830c4e1fe42a0883b0b46261a253c44f12b6151c2a4854b130e25a446f834f0b16129c39987031449162e2a389870a9225a4227895b09461f844c684c70b0e1c1c39c8d7a8a7314e42a489690906189a106c5a50419071e2b989950b52128c210858b068a16e44b485490ae239840cd81c7129624e45cb8d268b730d341a9895b0b6b14944c3458b890226542d485c70e661b942c0c4290226114c42f45718c2e123426144a79baa2652252c95b069a264c2cd8b490fb9128e25184a7115211444c986170b0212942b8873d0d6a15dc3e587cf1ada38644a58de511bd12962a984511326124425280af1329160625289950a8e261c2a48969089e256c2288993088e2f6c4ba4573888e25d22b8cdd5094a26522b5ccbb1bf904e6177861902711576244854d077a0d7c1f3455b851a043473a422b8142120c348822a8ab316742cf89f68a5f15147cf4517885e0eaa1d2c0591f510d1e1d28347180513d61f98bd289b710b408e4075898e01d2221c28d1d6d0f361e68f4a888312ac7a5443f87de105a0a4c06300c2052221ecdd50e7a103635a8d268813155462a440799ae338c14f8c7e87f315c42b543f78a76324a1f5c5a31722364a1f1c1531c9d0f4e2848ece879b1844190831f1c92180a1d8cbd7078a2f521d5c05918ca0de21d2c09f068e31ec1138c868747027c111880a872325441a98952871725cc089885c871303ac058438789120fa21c1c2f305fe275a1adc20907de3e5a196c6270b06136a182ce2505c10ab6177854b1e750aa67b58472853b03ac02880ac850f16ec5ba42798a32154c057426d88f610441e68b6284d716e42da852a84cf0134044425f8bae3d52117c4851c7d08662478a14842b152430b8d2e841b185c76941f98a761b4a0f8c36d00e507be2c18d3283d7178c1f441e38b0215f424086e683c300bc1c141db874e143c76841bf8bc217bc18f41ad991e31740a28bca830f063c7a0418584fe07ca09cc281063d04c62d48431068a2e92094cd930585042e2a784ee80ef081c1684035890211f4513402b8bc617841ef40278b2e164c159401387e2063437e400f80a63cfa005c143023a3722004c38707220bec17f886c800f012c72d40058ba2) (q (ReplayFast.packedGroup 6 0x30c6f64003800600942e2852a800700942f882ed0d22125424882610a26170c35482ef0bca01b400185970a060aea036c94100da1b44042853b144101b649b853b138d000e24a8433092209842e185f10bca17bc00180af04f2154c03684f70aed000e2f882ed0cfe00242e284950936119434884ad095209842898f290bd617bc4af80030252269c70c82a78de202a4122805b07d104a62f882ed0cfe09842f5883f092a10cc25684a91e520bbc0b28163054e31242b1856f0252036405480f4804b125421985f105da126c24882610a26170c3548f2905de148c2ae80250cba17ec3448815099a0a9c1f582790ffd1a26344894f139a02ba344c6891072260a344c751015e375417a873b0df635f44e545fb8be20bbc17686a904c2144c24a80250cba3ca440283eb099a14e60bd893b129a265c4c785af0aaa17ea012c26105da17c42f58031004a00bc00f84cf0d1a358c29c883e8cbb124428a455d892a148c2f882ed0d2212b424882610a26170c3548f2905de325415a85971f6611cc29c833907d6145229cc597092a124417682610a261aa42f88f2905de17ac2f285ef09de09040ea8d0f0aba14564a0893112da1b444b54495892a17c413082ed0a71125624a826105da17c42378e7d08da3afc0edc1db05611256130851505da116417785130d2a24dc24a89888a2b174437345138b86179474e42618bca1b0c34482ef05da0024130865d12560bd428a851308b210f449446d396d632ac0d54513923e0474289884c8a2b247c2288453023a0b1428a884c8cbb1a2417782ed001209841798b930d120bbc176800904c21b4c4bc899708b2114408e87df03521972369c68905de0bb40048261051617c43ad849108de05a47518dae8d130bbc176800904c2253c48c894305fe1a244a6845908a2047442885138352144a344c2ef1232253c176800904c219062d882ff0be21d442e384910e6611bc3528e928a2b044c62b4261925a098449e8933122e0bec5c9893b08b204740d4884f0a27044c619426188a2245c49e8c6f127502163618a1c8013112c00482ed0dd232542f882610cfe3ca404281f10d2208c2042c6ef0dd217c41768009089a0214177872b0a2a1bca15bc513056d145632084f10d2210cc3698cc905621b7428a8ccb0bee1cfc1ff82650d111bce130800905da1ba464a85f10cfe3cc479486911d7e12b470c86f1048a02a411846f196ee0ac2377c449010a14aa374c44d0dcf0bbc16546d38d2a216a004c2ef05860bb417785e50d86021400486d30dbb050c22381a9197d002622680088da711c434ac53b02f5002617782ed0bca1b0c0044641835239dc6e94009888e06a40048cbe8a173bcc21844f79e5212a42568e1884c309842198c970b7109862f882ef05da1aa4320844b12d62504130844d0d223afc27b84310552078448944f78be20bb4042844909ee3bcc34644f78be20bbc17686a90d221904225896b1282098476e8ebe84c325b448e893105ea2e4a042c44d01090976130825d19d9021617786a909ee0dac2f882ed08961124320836106e23ca42f584470d2210bc04284910a1625b44b5875112820bd417d87ed1335142e248836b06e21334044850b10fa220443f887b0aaa02ba285c2ef03520b2c6e440858be216e4176869109ee0dac34a85f10b720bbc22381a909ee10bc176869108920dac320837108961aa42e182c50f2203140428dc910e221a44408c6f10fd13de2f88431089a13dc2c984350da513de2f8844905da112c2188447089a1a441548f290bd61b742cb84cd0a161fcc25484ad09ed1b762f58b8f197913de177859709a2133427384f705960ad227bc2ed09ee0bbc16281a91f5a20bc0fa8e1919522eec6608cb918ea32846618b87195e0cac1cc80e3012203f473746d3971e3cb408c46d185ea1d42363c3a708891b0e2558ea08d831a443f946bf926a251441b89828d2310dc73e846e892b1a444c5447188e21252359c5bf0b6e14aa356c1691d691aa629e817a8c8312ac32085bb0b7239f434acc9708891a4621e89468d1f16542c883dc8d1b2a1c23946878f8635ba33fc3bd1f4908a629f82288cfb0fcc5c0467387ea2d6a156c619055919a61f78ae08ccf08cc6bb415d81e221ca003c15d000d19462478bbe8c9b037477b4601850238e22fac0371e4912962a584a48b73121c23644af8b7612ba2dac5d31a090a5e1cb82968b4f152c6ed458b89123482252c2ef1aad128e29d85a6819f152406740bb81760c0a23ac0eb16cd10a61378e9a879706342fb865084333e6c68f42039bba37520bdc17b132a06862dd860d1d3905ee2148993034225fc10c894b0ba617d42d482031baa1ccc39d866b0df6128c17a893900d211b423a8477091205a425c8f5512d20f2c0bd44a38432252c2148f1b132511e623c88171ea9103620686fe8853162c22c88a910be06844bf847d08510e7e76b8d7c870316cc74b42198432261c65b8219130e14940d0897f0946265410c89870a8e168c30c85b912b60e0446f82ef0be612244b48d6116c50e0625182030b8a0e044ad81a112fe1224243896912ea10442524381894626541cf89270b620e042a98219130e151c2d18619183a11bc49c81690ea90e7e0d0897f09462d2410c89870a46264c2cd860112d216d44ad839f1b62237a1cfc219130e) (ReplayFast.packedGroup 6 0x32b44d446e98392281a220c5bb08811b9e2a0853b13e11b762dd86c08d8712ac3fa45cf8aa2173a35fcf230c051abe2a1853b11ed08a63b181cd04ea08a438546938b563d52344c0030be518be4fc8c6d13fd182e2ea817a845f3d2c2c68611153a181c17587750f661214236822f0a9223a21d8c4ab0c150cd62a48d3c819b0ec459b4017866a005a05fc32b06a901be195874880d715242ae4021890a0df200bc7b708ae1da400b8143058e113c037806a802f113c06680bf0042005c317814308923e7233cc1fb149101be24887bd10721f42035c06f00d63afa33bc39919a519c61f783848cbb126c3f94641974a05ea317c4570ed10f3617587c30799189614589208c1f3c7c3b743e387c60a1a2fdc3c50e4d172676685308b7f02645c245b78b6e309c0738c208b6f037c0708d0a84531a4c114422184423052183c003049d06de02685b7010e030c78981b71bf500367da800d060d16e6047809518110ff6195806707fa37022dbc04d036e14940ee4135831204d22cfc3db16cd014e02981dc8417174c2eb89d2836b06d412d820a8b0f30b45e1457b81361dea2bcc39b0ced15762d28e4a8ab70bac170452780d216e2290c8ad0a2b073447145138ba61602280cd07000113de04982531b8912a63398e1f1d590a861f282a107bd12562638586881b16f4307439f8b3a28421c3c0411b6e19e219fc99913810bf630286fb092235f2162c0ef1c45002e070800a856f132c365420384060c32153c7df12f10a26223811c83c70bf40bd41db8b2e2f72036c0c9046100d606e8f4c80170f141f6874680070bbc001806d001600d42238075129e076c240894283b7273c4a640358016114c176844700ea000c01a81e30512044c0ed897883c700d4005806d05da111c5c580750006078a144c8631412215a0f1c44703b624f44bc85d703c63b2a0edc5d3087a16a47658932806b01b42f882ed0016111c229844f1ba639f424d82ef00ea265c01a85c31d7e1fcc16581da84772184089897683b7047473e82b71f66156c060808b1b92218201ac11d058a26844308c571cfa322c65f81451cea267c5e1400b85de0bb403680030016170c01a81db04760a9c11d82ef05da000c036800b0b8600d40ed85bf12fa24d4490862f114508ee03a898305de01d44a782ef05da000c03680750016170c01a81db0476367c49e423b8b36253c64e817915f9076e03a8997130226842e981db193a25320edcaf902f3113416240358016170c2df806d05de0bb4001817900ea00d42e98b8b03b6327415389a083b70a9c4a6417985de0bb4001806d00ea002c2df85c3006a174c5c5894512de26742408752806b260c4cb8db508fa1722005c0350be2002c237806d05da000c0bc80750b3612444c1893d08fa175c3f1417980ea265a01ac00b00da0bbc01a894d0be211bc248806d05da000c49d82f503b605e40368b5083b715e46b9839f130105e62e987e3130100d62f8800b08de124417782ed00ea076c2f8800b08de1244001859b0ba611f43f1400b8006002c248803502f2273c23e82ef05da01d40edc7570d7d05e603a817908fa260a0bcc2ed00ea24f400180350b3601d42eb871d0dee002c2488d7d130500d60368075132e0bb4005849100da0bbc49d894d130210346be400b85da01b41778003006a112422b800b00ea265c2e9893b02f225da005c2ed1cfa111401a84570752112417781a900da01d400181db05960474005823b1861076e4e789c9087a009201ac33f0be211b41768e7d088a0cf4200816905de01d400185eb0a02076c14480350b9a0e1c39943eb88fa270a1c3c6a50b360e1c4c1893d08fa3cca1c3c2a7126a36bc4a2403585de0bb42f5850100ea156c0368003006a25344cb893b05ea174c5558752806b01b41778fab00690ade2f582b683b739f40ed433f85da39f422283a705da01d46d985f11cfa05a403680030fe6146c2c4833f070e260c490864112690e1e0018278867f24a44cb898112761c9423e8e10854f11f44e7427988fa0f3a03ac5e50d8501b62f285b708a23a74176806d0896000c1778075139224c449e8933126a174c1308529125d01d62f8844b1a06175c03a852904f23c843588d2712da257c130898284f3175c4bc82f51a4e1d4c35886af0af215ec3528d291ae61ab46d74075928225144a1859f0dc61c1c130893f0a4e14844a380751291098679086f716c505e62cf8f210d621bdc24085dd0ce205e44c18d27128905e60bc88631a4e21420bcc4810be2044c6be86ad02f101b617782ed000601b2094c597056901b622884590352112c08e85d10be21a4429485b70bd6148c28e81290fe6372424884ad00da11cc1da817b10c62dcc42e406d9f6635ac0ba402589022782001c0030a52125424882ed04c2144c35482ef0a2a000c28f8003004a125424882610a260bbc036853b0c4901b629284910bca17bc03685530aee08f41d6838680db02bc4c54025800614945a94009867e1402001c003004a002422c8b52801317c4176806d092a1a4425684a9093609842e180091e5211943b68e190eda17c4176867f1e5217bc2e882b5054e343a094c5f10bde02167b08e4707d101b60018025092a17c41768691093609842e180090d5225ac22c851d023a0bbc0d485d1056a0a3c036808b1b9221f429d887880db))) (q (q (ReplayFast.packedGroup 6 0x8630b8003004103ee001820c80d716b42e3873d0d6a1ce4389873300d603ec1518de518de146c46e88e309960a1c36542a38baa166c4448557114503ee2ea894511a214fc13c406b8352151c2d185ad0b8e1cf435a873b0df61714164821f00d6099c07d8b870a3611943408003195e072c3b382a303fe0c3a151c8a3113a26fc44f40fb80d6099c2e282c9113606a44288f7d127d01ae2e284650352151c2d685c70e7a1ad42e282c900d603ec001830f195209cc0fd82471dda32ba07dc21f0b5a171c39e86b50e761bec45187830efe3c6c07d830e80d7171416485ad0b8e000c44d873b0df601ac4a2893f137e2502035c51b0ece01ac7d0882f0aea07d45dd429b8a4a005212fc8891946226212cc6851d9e15da0e5c42d085e17cc6608575198e00f465c839d028f07fc30341278a96030c141868f048d00562d685d50b8a0b242cd85c70e66072c00a8127023a361453e89710f860a6c403893718de12240a341278b5a171c39e86b50e66166c2d288a50f86123c40389371bca31bc0a388da802b072c2d685c70e6617542e282c90a7600547908126802b16b42e387330e062f3c40e8047068a1ce42108447002a06a410f854b00061124395807300d620bc2ba8cc7170e32e41c1839d04b208045b841cb8b5a171c39987170dca1c0c2e282c9128e3a645e7881d008e097c08e889b10a21ec44a181cb0226208c240834b084e24fc20e83a70c42317462d86bd0ce1097e2d685c70e661c0c1978947103a0d1429d854b088e251441c847d0922097c224892d081e01a4151440f990a2502197c947179e0a7e44d81cd11a103ee12b8d7d08fa03ec0c6840e850f154c143429b8b5a171c39986af1e41051e0a3898a82930ed43c241478c1a1d82093c5d50b5a171c399859b1f3e31bc3f640158b5a171c39d862d0e661c5c38185d50b3614ec2648e99103a2f3c7ab834508ee111c21881a902223c6c00a8f9f10b1005602381470292049c14f829b195e1cb425d832f083e32d40d980148fdb25e472a896e8f873e9c4b2472b8a7617542cd8d030e391c8629d8f208c3f187c49045578a7e3e7a0f4c4cb0aae07a2250c48509411b9e2a486e6855f1654157416b8b8a05aa33fc6170aed07be2be81ee8b73122433f44db812216e20acc15909b517662ea8e9e865b167419644f584b213d21adc39b06b507e62ea81f883df17640f743a384e60e8a172c2e50e411c465d9872a88071f0c38843bf85520efc06a812308051f86794873e8fbf36cc1e747dd88fa239a3ecc5e10bca091a303c25516e112c625886068fa305c423947cf8bae175445a42358b5a08d23e5c17314311ef623e8483135d1ede241847d117912860cd84a087970ffc1e547b38a7e28ca3cfc0eb04951e5e3cb88f50a7a23da3cbc53f0a8a27c22aec5510ab9103e25c8413081e36ea3cac44d058d1e4608e80008c97192c12347759e3e1dd23c7c48108fa25ba3c3c56716d91e16255846c8ef7153c41d477583e609a412344a18942130a3b9c2cb0571199648980688c971ea4125416d8df2290207dc5c70e7a1ad439d86fb0e6619ac23e8d7d09722f4418683f101ce063412b8dbb0c92192c2a280a10f3e199412f817f01f605b23b6c1691e111bb614686ec8e4b12142f946ed8ae61d2a201cea708060aa624382a8888b16942cc42af855e1112357c6ed02f51a5e3fa840b0fcd08ae2a2822a8ad716942b5468b84ae004a2fec5d31b050a962e985d514650a8e24783de84071be42cc41b58902120c4f6416b8b36182c101891b09ba05ac0da892f12ae0ab416986af0eb21d0a0dac44702d7137448d85ad1baa1ccc39886a50d3a24bc17f828b167e1c8c15282a30e4a0b440b585fd0d2e06d4240847d13e906d60c585ad0c16097c5b0853b036a1a2c32c812d0286119234bc6a505a2182c4fb8f210a5a27f22fecdd50e661a943928169167e1244179c48508dd080e1d882f309ba080c49f44dd8762257a1c1c53b09b90cfe102860085a70bfc69486970bfa124416981691d4d0bce17989a305e60e0c4dd42f3867e0bcc4cc89ac80a7092c0de80528e9f3c5c10d4749851a06640cb8a8505750ec61d8844b0e91181617585bd0c0a1f9a373c2850aed18163cc8de880eb25743a7860d076218143ab854900ea1572302c74f0762255c306876d0a9616ec00186050aba1b9a3b6c5bb0d5e18162cd860d0c161c743998d7b0d4218144fd84910fc5127e24f85268ed3081c509475f8e021c54509475988fa2552087c10f03e200ca3abc48308fa27ba36ec4ab0db91d460618d3a896b1d4425a83c50786308a25acd1b07923092066c0cd096a0f0c1e48b3a8ea3309c69183c71a391d3e22383b08e931a84295422f893e08ba1d8c3b112a515ee07680b08ab312247bc43b18762156200bc0170af516fe00b85be879b005c1e6406d802e01b226ac01709a91cfe00b8c2e87c7005c1f14737802e3ae2118c0170461196e00b865a8e57005c7d14729802e269a390c0170fb11c7e00b8ea88e23005c400470b802e393a37fc0171c911bf600b8d628df3005c6874293802e0a4a279c01709e51bde00b8f008de7005c70c46f1802e3a32377c0171ad9036600b80d88067005c019455992ba39542ac895709021a5430586270e3a1cd437b85cb1af61bbc2488d7d0d4227ea377c60d0fc2) (ReplayFast.packedGroup 6 0xcbc6a884f88eff111c360475d8a8e2dbc6bf46c18b8a1bd4360877f08ca11542a3875d19b11dfe2e286c10dea1d7e15e84648cbb121432e46c18dea168c2a386c08ebb343427546c18b861ab4242849b05d61b02395c28d107d0a2e14582d68deb1cac28d86f508aa07d400a85c50ff205ec14084a50a7a03a444f8bbb0e5f0b1c396c1631a991cae37a87930e411bd629286f48e5303c412746f58e52005437a85c5094a180414080491dda1e545dd4729888e228c44e8115113d1c8630583ce8deb166c22387f90b9a1ccc681860b0e391bae3058f548a5f14bc44f43a183360e82372c54f049d0efe0f083be8dbb166c38e89cf0baa288201acf9100691b5e3058757079d1af673e82ba8d5b185c392457b816234042bd45b5942e16d234ec5410a86223a344c8930a8a22fa33fcdf319c502ee0c580ba87d7120c1f546778e3e1662338ce4107c1191e2e683cf0e76206c40643e9875e17c42f78e4107d118be46080a1112907ee1ea8bad03f62ef230fc75f179d12e60e684b88af715ec2bb44c1898218ba285c4490a15181e488839f1219172e69a8602841300ec10445c98a0230ea2dac59b139e3d542d587c7140232c451745578c8e155a2c5c09d017a0a822c3c48708921b722adcd010cfd155e50e8545121d14c62ce8f7e8a5b275450185b5135513f651d839d0ced0d1e1a38145165d13e62b4857689ab359c21b8ea68687164c1a144238dc6301c6088707084513062608a2b069a0d4450d44c1869e0d4450544b98b3a31e217ec2fd170d127e2dc84891e5200ca24cc54709dd122e2c38c8a887b09a47a94427805e0de220fc54709a213ba20dc41b17511076423884510861cbc424441b99ee0e6c67d43f784fe085c2ad43a183461c2a17ec2fd198d0cbe06180d3034d08b61168906865b17245e7430b807200dc000421984320c2c5bf8bca861f120408983510dd6208a186c551035d0c2e7cc839717890bf61ce8cc085f316741fb416d8e3e05b2151c7030e2e20744db8530850f0a342dc86f883d33b8426a8728822f16f43ce4115974e26fa00ac17b065e0052011c8250ece399408a81170e3d0056011801508fa2482011c01512420c2c14381e9002a173439d873d0df61ad448c87a70f56247c6be85251b563c6c18783f11236104c12b818d0ca61bd42488499091211b46938023122d0a1e00a85d5050e0f3a0f4c0150f7a00542ea83cf0a7a247200ac01502f5046e2e387330e6a1c0c19640258bae3d5a00ac025002a07a4226811b0546114c17e82f908362e4a17cc5ad0b8e1cc434e85bb0a36183417c88eb120a3a1c44842fd8b5a171c39986a50baa14fc65189c91ead0be62d685c705a30bf439d411b804a0054151845305a2046c29f8c6f11c50b462d685c70e761bec2ea85bb0c1a0b447aa853f07422362168c4770f0a12ac01142a3854607a42d185ad004a171c3988d290006085416882f913061d7462542f98b46000c10a85490b5a171c39c87130a3618342578153114625f43df84cb0de62d6436542d1802a0a8c01281e905a2176c2d685c70e7a1ad439d86fb0e6619ac17c8e951afa0c3418787a50972063417b87d701ce0fc432986f509310be62d685c70e761bec2dd860d0741093604d809704990b462d18003042a046a0f4c01503d2114c2d685d5089a1e3c3578f5483d300542298015054600942d685c70e7a1ad4226878f083a046c29d82d100060d2c10f85490b5a171c39e86b50e721c4c2dd860d095e054c63486f301b215dc06d85530abe1f043e2897b130a0c341878e8b09961b2c0f484f905f2372a08dc44d0f1e046a20ec5d51eae14ec4b842d18f4a262a012c01505a2113422980250baa234429f83ce85a30054229841d00060a8c24481cf002a16b422680250baa171c7aa87330e621a94694894f083e0b44397892c85a314b4168892c883f1224213841f09f9109e2aa87b8883f1244011846c883b0054229830b004a17542d68b4f1ea9103e26585550d950a8e00a845305450d2e2a58f44865f114c00a42a38b5a0a8c2e5873b0df61cf435a85d5061628147aa853d12c635f43d2849118e625b2185c44d00290a8e4ec85d50b5a3d5429e89408537165435f425f8be210c2106cd7d0d5a1b5a0e5c5d50aad052e2ea859b1919046e2d68a2881f7149442d4015802a05ea035c54d06be162a00ac015109a01ac00a80fb0236173439e86b51bca233208dc5cd0e661754445853f041a111c08d40fb802a1714164854b01f604740a585a3123e044c61881a9097e1304344414b8b9a1ccc2ea89230e42247a08dcf21115d03ee08d854b01f5046e12f80150b9a1cec31685d50b8a0b240d4811b079e14f42928897123a246c3b381110c11046e2d2854b043e1ef47d0836b0a4a146c08d81f50222000c65781cb0295097e2d2801500d6097c30b848b0ec2245c21e892b0d42171422d852a84bf005412f82878a76248a12fc5cd0e6a17542cd861e841b09e4458406b9232005600a85ad0b8e1cf435a87330baa0a6c03582870546097c197884b0a7e09d4790830b10ae0834431432f8b5a171c399825f0e7a1ad439d862d1bca31bc46988e300f2052c0e8820d8a8e083424f82f084bf1a942ea888904be14fc7908c6f1142127c45642a3850e01ac2d685c70e661754468853f088e3c844a1428780d6)) (q (ReplayFast.packedGroup 6 0x5ea28ac205094513e61638138897300c45e342d383b2009213cc543097105ae0b58014845f000c2ae416b82d605ec29d85d505a611044c18b470c2905ae223817b0baa14ec13c816b05a613e4117897889f305ec28a84810a7628a21f5c553054505ae0b5817b0a76175413cc78f1eae09e4490434186821ce42e3416b9caa05ec16984d912f2114c431844f061e05aa169cdd502f60b4c17784f90aa2155c39c434185de15442ab42d387d613e416983410c1e375439985d30b3a1e3c38e42d39baa1ccc39885d30b3a15fc302860f1e421c743ee82d308fa240a307c4d90d5d18166ea87330d4a174c2ce85431f3e05ec03b89208aff375439985d30b3a15fc47688eb0a763e7a2bfcdd50e66174c2ce85431f3e24d21f5c4f907d6154c1e543eb89f212342a48dd50e660a8c0bd43cb87d618c42468549079613ac15083bb0ddd13e627c891d0b5a01d40e485c70afb1ccc3818579979e05ea28ace55168d13e6241854100ea072476144639a063d5203ac40d004e01d44b2440d80ea009c14d817b0baa393203ac69500ea046e681872080eb111c03a811b02f6258c0f1c5d50a7609e208dc46300ea046c206896c82371e4c0f14075890613e401385c50a82046c1a7807508921e4c27c8541023605ec2ea8f550b561a8432344f98906009c27c8541139e046c1a2834f09ba0f3c2be85c7090e03fc399873b08b6044433586fb041a260a27cc5410f26273c28a811a894313c42954463804a0052230c46112dd046e2cd811b0afe15f47a1429b8d5225920dfc1bf09d507160e2829a86eb07fc1ba43eb8c3612821e5c6190dcd043e328810e84c311fc13043a184ca0f2a098c48702610e0e30288fc86eb0fbc2bc4025804a0fac25283750fea1a5c3c384f91a990dd601383eb004a180425285c507420a041ba854b05de118c2a9855f02f60e0c39c8bd888c72e0c01243759a060dd449b89651246175c2d686a91ea90e866068b830abe0e8441482c708c614aa1bac2111a9a3dbc3788565170500961f580270c8a009430786290ee20dd432e87b70f9e1a4c453465d8ee218a46818b4d0d121a4c46e43758fea1f9c2de82eb166637a447e87490e161e643c085e90f0900961f580270c1e1844681865d06ea226401288968cbb183c1f58d030c8a18441ea865d0d130734761465d919a16b47aa8ec30bae0734467464587d6009c30786450c52283c3b886eb0b562612322c60f07d618440138a0f11b6259449189370a8a0092308c5c5079b2e6417586110b7612bc1f18153079a1bbc163819d0645183e1f58c81004e1714227852a8b0f0af409c451586a625e21f5c515004e262c1f582ef0b9a1ce42c3817a8b6b2e0c2a983828a2b0fac28a8dd50e7205ec17785878a96155e30c828116b20e0a28ac02712ca1aa474243eb804e161c1f588ad0a2a07bc4b688e30aae166c2418d491db22024322899087d7161c1f5860f088e16d21f5c8d50a820faa2dac5b50b0d191e4b3835312e5161e013898b004e236c2d485d30b0e33c47aa460f9baa1ccc2e98d0316c116d61ea8793139d161e2a2896487d7273c24188d487ab150c2a088d486eb1a7434442af939e262a0edc50f055d009e28d80218042009c0c2c5870956149a013c0210a4a151c0c286f50b8a111c1ba84d1089a1734399873b0df6009c0ed800305960f520edca170eee1b5c2da86dd0baa26fc51840278dea0084226837509a2151c0c281db00061dd42e282cb004d076e37a818506ea008429284470b86171432e8f4f03b61134307831d086e149a0edc3710b861c7c09e842b085e076c2e981730fe6124432386d107d519766ea87330b3627644e789dd11e63e9c478460f859604a21bac6f50042151c277837106c229047a786f8864316f4176860f1db50ae62e184850d221972010c3750042171415c402180420c821eac775004d0dd619086f508aa000c2a7810b8eea1d2c3768597024e169c5b3810a86430c842a385a3030a1ab424d8e7900d20bc2190c7f9140a1c8215cc52508c907ee1ea81fb17410ac62f1846c84bf2ddc34782b8830b14940c2423186e20d840b641858a36097c140825f0dea0dd412f86190a8e06142d182b1064211dc18d823086431fe43ef423184be1bd40c286190a8e1d7415886c106420dc41b085f11e9e1a44118475d8c32151c1888f3a88870af422142b185d63cea0c2c6f504be0614158854708aa09fc27781f3004d1b0619085ef09de3b7c01342b18b8a1bd415e86c108c906162e282b1030a11921bac56f0fcd06163ae837504be061437a475d85621bd42e2875e85630ac412f83bf862a0efa158c6c106ea097c37a827f03e61d742f882b1086e2f023aec61b06411b0612f8311077f168c2a386ac84bf146c12f431d877e03fa12fc6c10dea097c2a782ef048e093c18e86110fce1fd434b832304de13e60c986f0863b111c09c82bd0a9e186427c8d4c84bf1b0437a825f0eba1dfc3fa831d088e0cbc21b87839d7a0ac414781f28eff097c30c875d0efe151c27c831c8ebb1134360425f8dea0af436085a30a8e18643ae877f0f061e7412f87f50b7a1e1c2d186191e061e5421b8e8109311e762a3877f0b461bd415e87831b661fe468183ce8daf1e5c36b425f8be2168c1df868d04be139466f479588560df23c1c61905d623f4191860509f3) (ReplayFast.packedGroup 6 0xde67d8143008200dc7208ba8806f00dc6578143001202d425f81a6816b00dc0208caf028606440828c83035205141928e6b188d00de0638cf707de0104657814300122b4c07784b3020a069408180eb083602d401b8143001232bc0778105034a03ac05a80b70c360c2456980410206031c67b821f035e090411f8cef177609dc10441058082050c7208caf0322320c0a18ba9028a0a2462340eb81de12cc0638cf707de0104657814300122b4c0cd81031752106c07280eb006f0e2479f83c100aa105467a80370dbd03ae5698009028632bc02080ef0336040c5d480e50c360c240638cf707de019c12081af19ae08dc11f80ea820703a4186862a81df01040a18e41195e00240a181a70322320c0d480411752051462381391b9903ae6778bbb1b2233b2063c041028639040208caf028600245698ba901d6031c623829d1b9a154471780ef067a0f6420081af031e3c2a077cdcd00a20a747168e32818f031c5d440eb81de311c063c1450876320a020c0eb018e320c0208cf51752051462380ef885e04ba075c04119ea050c00481ec818f306465781910286031c6de8c471ace0032063cc19018e311c2c18caf0cda39d400640c7808233d402c814d195d01060a1800900820e541ce808b1751010660c83c9068a32bc0a180ef008203ac06381031cd103ae65780eb07920384082821f1f8e39ca082c143195e33cc0758ba900c20f240708c89082e1b6c370810503360c54070808f15a61bbc0838cff04ca004c24e8cfc820f12fc1fc4105995e050c644831515a633cc5d48061011e385c7b98181194e194c0bb8265188e33fc0ac83f8820733cc04c809b013a2e646538ced07c20b3c3f7404181de2ea46778c1902060f2432186df0e4e010433e821f0446335c2148cfe820733bc5d483c9011e050c6df86370bea2eec0838c4700ae04646238061005e040c0828c83194e060c27a8cff057e19a467b4107828a320c334843b19ed03be0a180091ee103ae1f983f119fe1bfc67e40db801207b467a843b076635640688cf71ec2335c6778c19044e0a5a05ece41183100de6df8e44801b05dc6534009801a33ec01b8ca708de17b42f8848901d630640bb8caf188e03bc0798cef0012015c02c8bbb19ae093c67a82270792223a004c009006e329c0758c1902ee311c083800d1d4e048201bc7710eee002408680c102ea0b7c676809319e609740068cfd031a09cc111875f19f6003467e83f10012165c2ca83a101b62b4c0388061006e2a440058747177633e41e486c119e900360068cf519f610cc67b80c50182030c65786f118320f241d2400d99f600341f983ef0e4233fa006ccf3017a03140618caf0dee33bc12b80eb183203bc5d4803700c2023c00483a101b610cc21b8cf71906062400686531bfe05143628bbb188e3ab40dd81070e6e33e2004c72901d6306467d843919ee00241d080c5018602f45698caf0dee17ec1bb83a519ea043c2548cf8874b33ec06d843f0dbe36fc334437799de335c1048deb0081043e19c83ad00b613b448583a506ee11ac21b8d13021d17ee1e0800901d6306467d83c519f20f2476e8cf4887310cc004c0c515a617ec67b83a7087200222fdc0c10186031467e8caf0de230642fd8cf90e82030406180c5195e1bc460c80f319de1d7406080c3018a33ec65786f1183203bc5d483f10742036c7e387268bf733ec65780f319de030406180c50de230640778ba907421dbc5cd85fa8edf030c3aec21f044e088c66b8e9b19d91d0667d80c507820f243c48cf484132ea45dd820919ad19de0098cf287431d0406283a10a0e1ca433b43a18e8203143ae876f19ea3964278843b0742320a3bbccef01e632ba1d0c3a10ee33064075c0eb195d0e8667f8cfd00c6036c04783a119e51dbe67d839d0ebf1ca45d4475d88661d0620d872981de32ba390c08319ed10a62148cec8dd710dc6414677975233ec20d839d1cb233d22e5c1d50ced0716108824a833318645bb8787038a1a5c3fa86bf0b960aec0cc81b91a9a1bc425245c98a460ec21a3c59b0a4a146c37587971bb100061a380010b911486290898a8e231ecc4874709839200920cec19d02710e0617f83808df316744ab46f583aa1c42375c5c71baa16ac500419d858e0b0c0ce8d4c8dcf381c49f46dd83aa074c01946d78ba60a9c53f430b861601f2368c29305d11b062cc81bd021a1cda322cd4d05de191221ec6850a1a10f2354cde1087d07ae2f081ea853f0a7c4a3412b8256022234ec05b00aa376a2bfcb330afd0fae30b848d0a920fac2bb469387da0f0c3a0443f872e10fa179c4bd1cea0bca347c3d30aed1a262a58688884f006c21346899c821ca4045465d9d9e1982010c7670041194667b83fb19f908ae47c8275045501b609e858300da07ca323c54f09a2074c27746458f3e192a2e7c4890b9d160e2e185828407168c27282028bdf151c2d1831a8a031914178436189961762011c023004d0d7e1af836f0df1080e1b8836104050c863508320884716741a8842280030004280822718991616384884a86eb30f45a28c43188a0dd461c458385223852193c5e10bde0c9a270c35112c11096378824a8847108c2c18585084a1382322c5bd0edd033e2a480d9019e0a82307c39f02f5181624088568aff0a340f440d381a603542b4455d940e)))) (q (q (q (ReplayFast.packedGroup 6 0x142038ca519d2338c66d8ceb18fe2e7461f80fd01ca0fcc0a2813482eb394c22986d3181503b609b806902aa10dc0764155826e0274034846b18c503b600b8549013a18ac09b8155091201a4235810f0f1605f40768d8d02ea00142038dc902ce21320bac46b02e905f600b8549013a18ac09b8155091201a41de846b021e1e2c0a786d1014a01440ac81759ba606aa0acc005080e2eec6e481671085055609b84ad00d104de00b8137029f1524244858a829b161442d413789121e142a4848907ca0f7c02a809d002e0a840768577025e2de40b98505026e17ac16d84f2826f30dc2f9412f8a920f94150812d81da379a090c9e913ca05f41cf410f8bd61644173409d82420b642f5809d002e043c224812d0f5e1acc78b412d8776112406e8d690cea16641358e24821f027403484ad0a9204842f5809d00d2005c1de83bb16ba026c10b801d1e2e043c2ff8bb0821f03642a48489021d04862448549013a04342f9859105c5043e2bb80ed026e2e8a086c46b00d102762a48489013a17cc16e8472813b15245a18017091211b42a482a107be030c06280ed014a15242bb85a5042e00c41bc851f0956389200bc54909120bb42ac809d0fa204342f98029021e093c12380a7002e15da087c09d0a921224176810d0be6043c1198b42821f1644668410d89120bb404e87d11e522de40b9810f02421bcc71a810d00d61b72086c48905da043c2ef809d1e5204343e8855902421bcc71a80a91a260772090c489013a39fa087c09d09123ca408687d1014e084473f80d8813b15641768549091211ac5d785f30776156404e810f095a1bca087c10f077a1564235809d09120bb42a481211abe00cc39b80a917450486176824f0fb202a41098032821f0ef4176802d00360b92086c5491685041e11d8790820b044c48f41038b461dea077c2d10b99036e077847d01b62162077c0ef10c214ec4e780c710c503be077855d00061612077c60508fa117442c40db888e1812063c0c702f603ac2a980db0a46216c2448a15000616140a4832c81b7031c075855f10ba21842d580da81d7183406ec5490aed036e06d8787018e15243b581530cb6218406e85c70e66395442c859b02f6072c4258003014e092c165832104bd037636180db818e036c430816b10b6146c06e885d109a210416381e5000e3b3c0df40dd81b6005443040db909a152428e885d0b66031c29488530a46210432e885b03ca131c00382c101b6154c27d817b0e1e1c0c1518823091e215a06dc54909d5031e2b78661018e2134430816b10b6146c4208685058e21740f28006818f15bc5b640bf82f6207c42040bd813e14cc42780bb840a31c205cc52310b502d62748430813f0bd4391407d8502152c17786970fea16f43c38d4d03260664212407b891a01d2020cc3f18a208045a5403780061b92004c4b5118207944d8400780fa33f403d8cf500122ea400380370082353c31c8f7b19f501f6219800680f700245d48061000e003467c8095010633fc67d80e5086610ec67e8c830082062c32c8a7719e500260038009195d001e03d8cf7195e003467c8007188e00dc67d807d1a862ea420d803901ca02d203eccfb195e01ec259807d029e036a03eccfb001a33e467b83f51752106c657800d19f2001c62380370072039405f807d19ea18f4370841507820f1423a8c1880f701ec0068cf919ee027c32b86cf0ce5027e6418007188e00dc7c28cf280f733ec1e0800d19f232bc1e283c3183211d467a40118d6e0eda006ccaf19f6003467a803700f618cc7bd8ba902c2004203dc00d19ea1aec32a866900f633da008c0bd001a33d40038c470022058404f8cf719f603841e4866907de0e5c0bb8dbf194e1b7c0aa8186813f0044004c009018d004604f808f000e311c01b8009175203740bb8ca70022100419e8433087616fc67e8c8304a203e40c58d9d07fe0afc67f40119752003467a8007188e00dc67b87a1061618cc35d86551c8a02e432883030dd50036008800d183102d6701807c80f710cc67e8041800e311c01b843b01d500460048f8c801b001c6238037001a0104219843b19fa320c0c583031a9e18e43268010801b33ec0068011816a2ea2006c007188e003467b80bb01c200dc0038c47007e01f41f786330d760e14008807b1906065421b8cfd00ce023c04e800901de101406c82510ced03be67b8037000e311c01f80e100fa18cc033808f19fe33cc132801280f700dc5968d4f049201ec653846b19f902ee20d80b59a8232ba020c43319fa03bc200804119f6001c623803700120fc421d8c830176104c08180b480830e54200800907ae33ec60c80e107e2040c6418faf0081040e0478007188e00dc00480f90316367412885bf195d03be2198395000e311c65380ef07ae05dc60c40ef9da23a9c28d837281d73ac464140c78752058404540bf9ef637e43494007800e114c14440418876106a003c04108ae001c08e40418082001c6094041800e010205bc16b12b902d65b38c18808334fc6574007889233ec003844d0081001e2268cfb085e33d40038421006e002443a8e51175200f47bd86330c6a195435c80bf06aa0d5c67b801109b20ec42198877087633f4249812d1905001e0048397073a33dc0038ba8808310bc67a8037079230647b08ba9073a214a01ac2270069) (ReplayFast.packedGroup 6 0x2c443080a510b211ec29480bf10a502e642a800110b2148c4308525022a214a035c06b017a033c42d8001020602e4067c0b110c2034c058845110c102f6035886310aa02f429180f3019e217205ec06b10c603ec42980db02f501ae05e885501f601aa05ec44b10c202c442d8001020501ae035886310a60f0405e885b01fa148c43040fd8b8a218442980b110b6000442c8dd50e761bec4df810310a9036e43080b110b6000442b88590ba6040c07e40d381a6036c43140fd90aa14f413040d3817205ec06388550a7a1e3c42b8f2f0baa0d4c0698f7f10b9036e0bd88590a46216c06d80fc820721640bd80db10b6040c07d84648207031c4318767091e112c08888610b52171c399873b0cd61bec10640db8162218406d8489142903f642d80fb017a214a07dc52910c202c407d40bd90aa11ec26c85d3017a03ce42d80b10a3a2182067c85b01622184294885310ae11fc28940b18b8a02c2052c0cf0149034e2af8660819f033c4298529019e214c42a886119660d4c22d8856819f215424a87070e7211446bd8860817f0d3c30740bd8b022172058c0bd10c602c442e855f0fd602fc065c14b02f502fe23e874d10b102f643080b110ba05ec29d85d50b52190428f885306a2215c223861510b102c60bd84c90a7621840b580bf10a235ec39987170196218c05885550179032e0bd84c90a7616ac69981c9018e01d205fc8610b5605ec264853b02d634cc6bd81c90e661c5c05f88630fce154c29982051bd2213c3b48601109502fe4308d7b0e661c5c0bd84c90a7616ac69981c90162155419f8532816321842d480bf1095029628e885c80d7111c42c40018002185c0354009931e0024003407b8a7e273a007c17b0aaa265a000c5470b46185c00084ed001e123419a8d890be5003e25f86170a8e003c2f780010206361c66a8e78801f000428d85470b46185c0588577001e1d840e98f2300f6156c001864a80f7003c2d18547000638fa007c0010c2e151c05885771c52149416284ed0a46168c00785651c7e361c6bf8d8909be01ec16580a5096a27cc280801480f7159c2b2819f0b7e3b52007c6170a8e02c42bb80010a4a0b14276851b0a460724069800f1b0e137c065860b08be01ea065c163043101ee292807b01e502c6000861706fa08e42298c8880f706d41a340018a46114c0004041801a0bc2000c0410002322400185470b46185c25f85f280830efc000c5470b4603f40588041004e01ec3c5813900020cd479f801b05e5000607e85250162185c020802706d6047428d85470aee154c2d1807b0f1618c41e08e550346022c0cd84b30272033c69a84a704e22eec2db869109360ae420e81ad18be0004245818d092e223417f888a8163151c2d183130d5901062a386170aee03f429281a301160104138810c808303f428d8e550a8e149425f85690c2e2dbc0d1808b020604bc0588447051208ec08380410c5d032606480cb0ad103f630b854701fa15da086cbbb115503f628d8e5501a7151c2ad80d3034903ce45d860b13e623e44ea80a104ea29a411540a589da0b2c10c406b890a1de2006c0fd0bca003414682e3021a00ae244806b0a920f7a00bc5c31b41003600b806b0912152401580a5054203f430b806b0c26186400a80170bca01a423582e30b2e00340ec86870ea23e2c1618ca8814b02945d1400d8a92146c00684ee805701ac07e80f3005501ae24480fd1e5201ac1b6835d0bca0dac1b187cb0526184c2ef87e10a5503ce07e85e5026d01ae079848908da03f42a480f3168601542f2806b08060b9421a8f1881e703f42b680f306fe005c30985e5026e0dbc1b3852b00d211ac17185950b2e05bc28c40f381fa185c3c78345002e186430985e50a9212242ba810f06de016c02a83e500d211ac171828d002a03cc1618f8b0c0e048413a8cdc821f043c034848908da043e08780fd0aea005c30b860d0c32184c2a4814f00d703f424485e5002e177c09a8549054211cc0b980c30ada184c018806b066e0d6419d852b0d6615fc5a0414f891217942ef81350542031423981730f1e3ca414980330e7e396420184bb03723c640fd85c3002a263c45c88cb112a232446188b305f61fa2087c0fd002e122479485e50a9218ac1f2810f00d104de034813589123ca4087c3bd08d60a4c17140fd8912001400b81d906fa03f42768e8881fb122400280170a9207642d1878b09ce146c291872b001b005434080f30586263c07e81e5001902762d18b7a800b12242a480050b461e2c04e851b002a148c4c782c30a9203cc07e81e504b2001a07ec015125103ce00a88aa813b001404e828d0b46139441f409d800a15242448c9f06fa005c74484ef083e0eec034846b0b261d2404e80c3042e318a04ec0d90c4638246314005813a04dc034846b000a318c0878549087a1a3a002c13700d212ac00b809d000a12242a4813700d211ac087878b02aa0a7c29084910eb603b67878896800b027409b806908d6318c07684890a92027409b8069077a11ac087878b0776005c0a78ba3000a0ba4368829500b2013c07980fd0586329460a8177187d03f628e84ab0ad2374c3a840f38ade056407a8174800b152424480ed174615dc04e813700d20ef4235810f0f16005c0a782e90da20a5402c800501e6302a002c54909122e8c2bb8d3702ea)) (q (ReplayFast.packedGroup 6 0x28e4e289db1a4e287a04ec543013a07340e4804f00ea0f3c2eb800d113102762a18ec3009f11f4063403f865e3e02008c5a508c9002e00584470309002e01982c3001602b404e844900662a9c223803f12ae1d5c008816b0a8214b201fc449181e087c663803f19860a5c660844d0a2d00fe66380e1011e00fc66082fd1ce618fc226843b0866034463a8cc9197232fc031868a807f0cdc0f3401192ae05ac4f9400b815a00cc10f8447089a06a41648c31181e00fc0058cc3009e33141fa8331198e03841e280110145013e0198449076a111c22682c90352121c26a80ff0a160d1470786fd0e6e013c03a8dc912ba221c442887f0a8209b2005c447089a06a404e821f087610cc64b8cc518ea33240c58c3101f2018c607803f198e038400583c50146190c32c8133197e0c0417b89de815b03a42248033015a0a7405a842f016102d60198178815b00cc0bc8447089200cc22680e9035202b4058c2fd016e255a056c1a901d23bcc5b380c1028205a2029c053048d0276001854b0c1a3cea004c2c3001101ce2a582810c8900ce0198cbb0b4a01642e182430065016e2e1813d057500ce2a5807300b6170c01985a5148201646c0850309ad016e02d85c300660aea039c0331482016c01884d30b8600cc001807280b7121c21b85270d2101662258033000616942a78a41099e0164226805b049a027409e816d015a014401b8487020102b6226805b0a9e000c126809d027a08c407f409d80660274520844d00b6000c2a784d10b8601ce3ba82ba80b700cc52084e901fe016422582cb000610b430c81c680b3121c2e18033056a04f4520854f0006016421880b5049a08c202cc003038e170c01982b5027a3adc08c805700b100ce039803305220a3c146805a80e71134019828d0639016e0c3844d023201ca019c05b051e0a440588097006608c425c835d051a000c09380ac8163000c02d828f051a3ba42d3405b851e0a34001805b0161061e0018551015207c402b8dda830b11340d44183847630c20bec13d05223f0208bc4ab022d05de0f98f13083d05d60b3816882df28342de86470d7e0a3432f8cac82d33724035415982f614fc46941558de600da0a9c4c704f1053e0a68d8503a20734087406580ca3bea082c105109902ae05580ad000638d20a5c28103b105263648ef4826f0a341fb41358e16180a01ac201006904c63b28bca825f07841c9412988fe1c72090c53b1445043e08988a0821b0d3c2704107801a1992081c593025103f61d7867081f7120c2a283d081e700044ab40db945a26ca067c4ed0b3e1292063c005008202f4063814309f2032e05e898100820014065897d0b56036c4bd80cf068205ea06dc52501b503ae2aa817a81b702f4063814308ca001415680408197146c05e8981008218a44c18dd50e720014140854b05de25ec2da817a818f001402088590e5a04e205cc2670d1101f6089896e808301f44be8041019602e44c080c702f5032e05c8981019625540bd807d12fa036c28d897b091e17343998703103a0d14218844d105e06a416582fc81b725543c7896f05f2010205cc07d0171032e03e851f12f901f605e8981002a02f403e898113062514065817b0aaa14f404f8963001a24d2065c00509e202f403e89810daa1ccc38b8983128a05ec26585550a66027c1028c71126902f6294852312f605ec22589550f1e0be44b7407d817a148c0bd80bd12f6032c03e896f08b20c3c03540cb89e2061205ec9810b3616ac05e878f0b8e1ccc065896302f6175429e871c81971efc4c080bd0f1e16ac2e38733019625ec2d180050a96005406d80eb0006054c32d80a7006e092c0e984e70e563c8a06dc0050f7e0a0c1f140d382f6175464640bd9302166c6bd8733017a258c7d3817a817b0014306822e8083146c4bd4005800a260402080b98a3a25f203ec52912a9010602080050a462602020c17b12f63e240208a0701b624d2020c8d9040e136426580051302228c7c487630452187c38089450aa61554386898301721f9c490400591b203cc4be80d3008225ec2a1817b017a175430685ab124a3d540e480051a05010606980f312fa16ac46c817b0baa14fc07d807d1eaa11dc02081ce80fb03ec0bd80d301e625f42d588d901fa01f475740fd8b46034c2e28383079901f638b86a5099614fc49a807d0c4a081c16b853502d20ed45bc40fb91b205ec29f85d501e625f42d5846281a7260c2e988d902f6034c29f80db144503ce350851b114623644bd89830b52207c0bd40bd81a6166c46c817b126a081c29f85d512f605ac2de80f316fa1b8c1da871b017a178c3c240f38f1e034c4bd817b0992236449a82070a7e121c6158719029214d2069c8d902f624d4103898301a616a43c780f312f604c42e382a916be1cca079c8d901a61e3c681898302f614fc3b382a9076a3754399871706c9036e0068d0281a705ec29f89cf130501f649a807d11b21f9c2a985ab02f6081c265867b0a65033e4b1898102f6034c3f386290aa625f40678345069e0d4c4aa896f081a072430f82051bd2118418e40d392c605ec26485411302260c38487fc819f26042d58640818f258c68186e9081902fe176827d038901662f285e30bc2016402889eb049d02f67ac87688173278c36540b180aa169a035c06b018e029642a80b910b6) (ReplayFast.packedGroup 6 0x34c7c580f281a700a42d181d904fe034c079cac11e222a82069c029010e03ac07985a30a42042c043858d0b22034c1598029053209fc043858d0b223c4415d813f154600a42d182d303fa044c05784910ae20274444411383fa00ec1318c670d0636a436286330bd2168c2d085e70a56327c1ca86ef147224041c68b1a81a700a413f80d2821700a413f80d3005209fc043810b1e22044c0fe8aa28227168c452410b8b1a164415940f38b42168c0ec82c7149e2b040038f8b03fa05ac45240ef81de0292078cb0301df0e6c58040eb8b46168405dc4570a55021e01480871e3a09a42d281f703e6007401680b708ae047c05d80d3949e3c4452140bb889e115c01480bb013e15bc06d83a701a5036e2d182ab086e2b045838afb160a17dc29040d38d5612442d2878f0126031a05dc0290b4616847c5806b07722b0453d8145062e0aac54440b78b4616842954087866603c400e808708ae356a053c2f50ea5029605280a712b1029605280ef0176173c052852302f602ec06d855501de02dc4ab81f9040a01ca05dc17b01a6227438780bb01b6103c48d40d3814a148c4ab859d016e034a05dc0db0b5e03bc05b80a50a46255c37c84c701d605ec29d85d9017603ca075c0eb01b503ce37385fc81df029429180b70c16255c44e815311a5036e05285c912bd02de05284810896254a053c51d014b257405280a70c1605ec07984d902421372053c95d014a182c2ed85cd0e66111c7908952814b1d644ae80a50b36182c2e6873302b21c72052c0a5006e255a052c95d0b36182c2e687350eb21a54313409f9caa16ec04f80cb0c1a03ba051c78f079d028603a81c90b9a1ccc38185790535027e2208014812f202c05b8221184100160bd8005056e233204ac53f02f5024e5d384b680b702940898960806f024c013c523019e009c28d8037012a0004067852300b6149428d80330f1e2e2c29c8db30daa1ccc39e871d0d6a01040bd80970a7a028c4b689410aaa027a034c57700d20ac204bc931022a24ba02dc02700b6025427381d303aa168c66f849e812b016c01384e70b461caa049c11700b7148c06780270a3600de34082c3000e00540b74027804e0034013851b0a9e168c01b805b012602542ba80030141025612782450bca17c4107857719220f92049c05b0006169a02dc0950126009c054809709321c7c2cb86470a36153c001877500b50256001802707b6024c04b835f019e148c28d837d0aea1f6478f80168127148c01b80cf002a0d242928049004e146c2a785a301261a142ba823d0efa17cc1ec82c31a2a345c33f8d1101ee2f0a049c51b0a9e024c78f87d904b1024e2918037019e0054013851b131e0b0c5dd88cb116622e446488b70eb6155404a84910ed900de30680270a9e000c2dd824d006e029c79e8134806f153c001824d095e183401b81550ade12c2013c0db004e148c28d80cf0002153c00180330126115408540db8a46033c161854f0a361494098817901b63ec4024803682633c7c1e986850fb215da06dc5250002009c291851b000e036c4558007131e07944d589b1082204c20bcc51b0c8e07d429180cf0586009c003816f931e050645581e51251033e0a085250a46000409c82bd019d05b6397813882d3058c16341418272148c397412d84de2dbc2b4400582f6237429f800502f617547aa8a23046a045c4c84005800211f40024009802a002205ec00d017904a62a68db8811b32ec0b64065811a0192093c08d07f90116046804480270234009410d811a37fa02fc08d00bd041e04686a28203023432440e9811a1882070c08d1b89033e0198464817f04341c840bd83b201d2056c821015902de40583a3044a3372056ce4105de38c41338327049d02862448e3c812b16c43aa4093859604740d48182812325ac05088e0811f14fc204408d811a02b40bd8e9918561c62046c0ad011a023c41e8dd50e6619ac41880011d2a209a046c08f015a023438c87351baa171c41a85ab017d0236056808d0612005404780b70f9217042ea859b0122025404980bd0a3620d44078dd50a7a1ccc29a86a5098a0b543f8828d088a04a440c40bd815a023c05b87c90a3620d455b808d0122024c35282d5001a1fc205bc0ad012a024c2d585370b8e20d439980010cd63a54416408f815a023418481170029023605b80ad017a02343da80ad1baa1f6c314808e816f023405b80ac817f146c3e440bd82d602343f285ad0b8e02b205bc51b011f35ec3e4408d8f6a023439987170f8a3a640bd408d816e02b42e280bd011e0f3400680ad004e151c30c808d0f52146c096408d8b46151c30c8c1d017e023426d40bf88ce01a2046c54705020bac12580bf015a003401386190b4630742e2808d08d20b7c0b881730dea06742e580d9019e0e3c1a1408f81c202b42a3861901d2023c0068027045a3a6c13784ea811f151c04a808f0126307c28d800d0af503a664d810681c3184405640bd815a186400080bd018303040068026818337a4175822d1d360c7c15e803e817b000447e85470c3237a414682eb050208446a68587031e354437884eb094a146c71484ed02de0c1205bc733016e000439980cb0cd63a5205bc6a50122024c3d5828b0f5902b605684510fa502d6089806a815b02b43e940b188b201aa056c0bd0a4611f404a80930f99))) (q (q (ReplayFast.packedGroup 6 0x15dc7c7855300fe18f43708045043e00f401d821d00aa2b1a01ec043005600f40378031001201c4014839500323e3c03f863d0dc2011400981970bbe179c2bb826f0816154c378821f0026124402a8aa0801300f40378013005610dc00c85df0bce15dc20585e91bde0f9c2c680310a3e16442d08e2505761104004403b806201c4015839500322bcc56d8ac914e2095401d822716e1010e01e8031040a00ac28f8013003217a42d185df0b4a179c02183450aee154c2058e25013e012403884b91bde0f9432740498b46168446484a3118d010e01585a1006a00c428f8a57072a004c2f485e714a6010c038804914ba102c71283df14b2027c1e188c0808700d452a8019149a168c6f781d9146e087c06f8043078e1aa452c403d8bd2168c2c885eb00ce154c170803d00c2004c24880190bd6179c523824700a900f601e806f875a00aa030c6c90d1900f603085eb0b2200ac01a80310026019c1708553032e0e5400c803d1f1e01bc0418ad915ae2b7456a8adb07de095c1e18101031210dc5464083806200ac1ca80130922168c2c685910b4207fc12a814710ce087c31d81d90d3609ec18488ab00aa005469883b880df00ac01a803100260e5400c8af515e22bbc5768ae315e62b441f7825b078604040c48437151d00f601c803d02462a0a033c0190bbe179c2bb40658b4616840764031806a00ac1ca8013092200642d185eb0bbe16942f385770a3e38a42a98d0d04b23c7c123801d006201545238acb157e2b1c6708abd158201841f7825305562a2c561818909ee04046df83c106f619a456240558b4616847c5809f00a9017e1618afa80ab02bc290404580560e5400c804515de051c56b404580323e3c015839501a2051c56d861d15b900ae015803514aa02940228a53072e2962022c0b70b4616941b9802b00aa011471580190bbe01c428480dc80ab13c42d185a50032293400985df0bce0154366857714b20de452b840b0ac6142404383ed09722924523805f03021bc452140458b4a168c1b983c1005638ac51b8019149a17ac2f38a47049e0e1c12a8253149212ec52540358866004a015c013086602940158045014a168c2d2837301b500ae052802b006a01161ce878c806b036c052402b805600d42d28b1b01de351c5584035802612f4558402b814a004c1cd802b097a2ad2015c5a50b4602941cd83c100321684232814315ea00ac59083390d9a242c5398035159500ae2d185a5084e0ed42f4802b0d19004e0098a4f0026028c51f843b14aa019c52c8a5b07e2021c2d08157008a294c3348dbf058e0aac0708a50808b004c0518a3f02ae296452d83f1010e17a42d185df0b4216941d6846506e6109c25984c3078210640a88a510db629240c680648027028c00c85df0bce15dc2d185a10b4a01847c780e500de03ac022839507360e74073837301060f0458e8af108ca0fc42598b0b00261062022c0a5074e029400c83ad008a2c0457f8aeb065600f41ad820103fe2b047148006808b00642d082c7055603cc5888aef162e2c2456b83ef04ae06340ff804481e7006401e80f3163a2bc45858ad907e2063412b81ff021903ce01e806100320fbc334832b1b7e0d6c07880e115ee07fc56f40f180322b540ff8aec81c300640c6810701c2095c56840eb80323e3c2d08b25160610ec58d83fb01d602941d682c7162a0aac7228b0d15ba36fc08340eb964a0fec581801915ea3e3c2f485a30bbe16842d283950732119458a84c3084e054456e8b0d03fe09540c684a1021101be00c85df0bce15dc05180e508ae10ec0ab806e81cf10ec06d40e58b1a2a5c36386ab014a020c1ce8a9280271b6c12b801281b72c4458a839b14a5034600c8af5149a03dc57940a3824a00642ef85e70aee168c2c685a10d8e1aac283852a810f00647c780e7149901c60388087148e07fc55d4087840219e2038c019149a2afc0fe8ad080df03c4052404994a62954523806f149100a60148a53008e291a014c03d00762b1200cc0870b1e00a400c843b0ade312200cc0290032021c2c88f7480530064075808709e21644284850f0052050c02480f300e22ac455c8a89155a0514132818914f2028c1ca83ad155e2ad407281268147168c2d280a5075613f2038c14301a2290a024c01901d6168c155804902962b02024c01901d6021c28487e703920a0406d4029803200a409d806a8053006407585a300e2028c0248029149d01262f485a30b4234dc1d9828100923e2c5d182d281470064075806b057a115c5608d39149d01c62c880eb003203cc03880a300d60af40b38de31581028e2c880eb0032028c079c3171d79028e00c80eb0b462aa4014c2bd0502053200cc0eb0b461684014828503b200641f180f3062e0b1c2298aa10a42168c2d08f8b0ba6168c2d286af014503ce043851f014a15bc07580190b1e16345838b0301e61464580815d0736293a079c0eb0b4600a40ec8ac1050a0f8c2908433160a17dc57d40ed869205ac23840eb81d600a42d082c30b4607645608f8b053e03b404f852105f62bea075c58d0b22168407582691b4103ae0148d710b46076413985a115423e2c14f809f171a1482043c0870b4616841d9852a81a73e2c53d4087810e03ac06985a10052168c0ec83b905963e2c2c6859105660052069c4410b42168c01481d904fe) (ReplayFast.packedGroup 6 0x1ac403d40a1872e029204fc39b014902761ce80a480f301e40524095891e04a2049c61701b9024608e86d6811b0684005c00b005a019c004802f003600342e980370b12029a043c1df1aea3b1a03dcde5002100360bd853f0a7601ec00a400b8012019c01b800502f6162429d85d50dc61c1c017800d0072002c7ca802680cf021c2238066810f120401340838a360014037855c80ff1044052407b806e001201dc07300f6001a007c00f06c1002603f8083019e001417782810c32152c01d80610aee154c295850502f614540044083806605b203fc07f00770bbc30c854b091200ea03fc07f17050206007807280ff147c03f84411a0101fe09c8d4d0c32152c28f82ef00fe035401d84bf0f4501fe140854b05de192c2208e248017003401b800a800b00144c44031800a00c203dc005028101d60028090801f00140074073800a263a037c0051f1501b600288c480d3001468c4067800a2d42030c0050981017e002820a80b3001411d4055800a28d2027c0051025013600287d4808300144154039800a25aa017c005129900b6002893a805700144944027800a25da012c0050f35008e00289088043001448a401b800a265a00ac00511c1004645580058022146c00280150022016400a85cd0e7618b4008802b003614940108023014a0444304806a803700547a78005002235946c3808c802b0054002c0050021005e016801b005e01b200ac0170022033c2e687311a521ccc00a878f013e17142cd8b4902f6009c012807b0e3a0b340bd87f90a4a16e4798851b11ba0e4c2fc8491199d009e0bd8b491932238a012c17b018e186406785cd0e66166c0e580c1119d005e008809f0b9a1cf435a8017004a009c0bd853f0102233a012c017002200dc00687f8802f005408d809f0b9a1ccc2cd80170e3a00346d94017809e00560008011804a0054008809f002d009600a80110d5e273a00ac47d002a111c06340178b9a1cd401282a50b361c443134015813e005401c8481002d00e60128970802f009415740158022009404a88da8023027c00880251315004600180110a9601ba008c0c70022005c00a82ef0c32152c01d848900ea01cc6d3826f1705005e008804108fa273c2e280a10b72013402a8017038600e426b404d8a96000c1a5828f139e000c0508489050e00ec34e80a903d501062e180030a960a046a6800900fe0cbc030401180820044006807510721244146854b19a208b40344041813e0044020828d05da0154026828d0dda14443a5404d851a334400680750cce08b41088f6902e605c459882ed013e17140d4804d01b215842b98772809b03d4680804d00cd010614688fd0b0e35340c781a71706340427f8054802300542e2801109f100ae04f88ad00be00dc2e980410b3600ac2e687330a5e2222015c00d11320094452809f115a01042cd8dd50e661cf435a8d271136033c015817a80bf00944524041818e009400088a4800b1494002400b8612002a012c041004a01d2020c1c90afa1732012c5cd0e7200942a8817b00be155c041804103c605ea041c05f004a1544037405f800600960bd805f0b9a1ccc381844109b22f3c29085a900be17343998703179e0724012853b0baa185406383eb0ade0f2a040c8d11a4e238a02fc05f0966027404088cf00be12cc04e809f11c6017c259809d0b9a1cf435a8d2711a1017e063808301020bc402f40838b9a1ccc3818075039207bc043854109c60d4c041879316c2235a043c16b00ea07240f785cd0e661c0c26c83d51db223544b38b610b8215ac3c94083869e116c052408189b202f203fc4530106058c040844d002223fc66c807f0922076a041c163089a004409d85c30ea20ad466c828f03823b04248807e8103171405d407f8f1e024c065401188ae004203bc5490c3200ea038c5d30fc500e6281850d0071014e087884080130024029406f80121ab2033c00903d10196004874e80c300241ee405f8012085202ac009107d0126004878a808b002418c404380120c6a01ec009037900ee00485f2807300242cc403182f6262468c8b5116f90016008851b002200dc04f80010b361fec2e387330e721c4c063817b0056072c5d580048057072c444401182d600ac008892280570294004816b124600ac220898b1baa1ccc352803105a6236c2a4848d0f1624dc01ac07702f500c6004861905de152c392402b80121864220898b0ba6031c01582ef0a960ab42f98971091225941a6829b08f100ae220898b018e174c2d686af0c2900a610c80a48033108c052401386a20292008c299002900260338013001200440b2802b0022002400c85a30bd616842d285e704ce3d84127823b0052034a015c0110012004c0b280090bd2179c133808500e900a600485a502b60472008c01100270ecc0044011802600242d0801102c22aa2009c0090bd2177c1d9801316020afc219801f1dc6130a009c00907660294581839715fe35045544009801200c42c885a10026005c02f401380320024576803115aa095452880e301e200ac1ca85a30b4a0c2413d86990c6e219c736808100722b0c0a181491501002600484ab002500262c680310026164432f8591001217ac17180190bbe1684032832302d20c7a004c00908d6004a004c013006200d40158395092200642ef85e7008601bc00480710052)) (q (ReplayFast.packedGroup 6 0x540078005053204bc1c9801f065202245e28b65179a2d2c0238063031603e4099865701d206c40d980071e3e2ed200acb9d001e04aa001c4b9001e0e4a000c01d0042002c00082670051000600e80190042002c0008003029a339c67280a10035000e010800b000602e40144001803a002c00080290042006c0058017105e005403e807f002e008402d4001803a0004010800b002e15240118f611c6220bc07e83070aee0054096809703a1008e0058028803b003401083af003a2e1a006c00b004601e400640238042005c012400f800a035c3c1400d804201aa002c0170042002c0098011004a0684007838b020a00340f2800700461a143408004801f009408e800f00d5009608e801d00a630c2011cf611a4a06dc0ae8097048a0742006c2a7020a0bec05a800c8003184c000400d801a250a010c4590001006e0008459003601aa00ec00d0351006e0068143198e00440d440198a460002007c00f002b391c045808918b23174062801f01420e4c62d40138a3a0002008c4510001003e03c8b4a801b003c2a4800108a2031c294800d00fe005c3c7852312ca05ec05f839e801f000422880c70a52003403f80b1002e1e3c22c8523001e227c4b0896500f2004c02d8662801f003c2448076801f00040078523034200340588451002e1e3c22c852900060fa4004851d0122004403c809d1112229c2a185308023076400b811d1696053c5ce400f8002116400b811d0a4602c429488a51b0a01e4244808500122d2a006c001001a0004058852900f217445e5800108b214a400b8e41105e38c41338821015a30c405281d0801b005c4508451018e02c42948523114a004c043400b8a520002004c5d1000100165e18ce304023422000c017003a0024000878f000a2e2c0d0800d0016016400a801b057a174c01585dd0d4e00d4010802c8017002c00e800900021e3c5c581a1001a008c06387450cde1bec244820c8017007400480010f1e00145c581a10042002c02c801500360af4016802b102205ea005c1a1003a002401180010f1e2e2c00687450cde01d40bf4001889e000400e8009000a076403780a700161524246800f008a024c29585070a1213c41ba81650109003e0af811c8017000400e800903b201bc053806106e631047a38075182d0016033801d00120084005800f0022072400c851b0009003e5c5801d00120684006800f00e5004600e8009001614940ec400f82f601a4007400b8342002c3c7801b0ba60074004802500220054002815300e6009c28f8018804b00440d0801b0ba6002c063804d003a002400a878f171600342a3851b00e600943a28627005a1b6434f8381005614942e184650276040c15a84ef068a0d7c01c807f01f5009e00e800900de146c03981a10036174c00580150f1e2e2c00686e30e3600940bd8069011d009600e80090041002e0d080010016029c61f845302390066013800d0031007600e802e8047017c010c1a10036174c00b8027001a2e2c03386e30e0e0084012851f0a3600140378022804b06840404021801a019c00b8b8b0342006c2e987430e2a1c3401082eb02f6009400880730e0a0a3415b802a804b019c04140238026138a010c02f002e00765c5807a802f112c01080090896113422380230892005c16481a91ab22e1c00e809f013a330c660843b0145008601081d9004711342258017058e112c0118009004201ac224806f195220840468b9c8047112c00b82c9088e06a4654844b004206840054021889a005c22584490042111c2a3851b004613b426a8e47058e028c0ba842b065e010c0fb8bbb0021008e07f8021889a008402b80371e090086226842f0896005c163841f0a3607d401d401d859206a466340178062148c226804b006200cc035801706d20dac7238447003a068404c809b0a3601040278025019223f4039807f00f2015200ec0310b86080a00bc0310a8e121c01880330b86007401184ef099a01cc268859702f601ac02584490862022408c81a10c3201241be813d002e01940088311062601e415d81771a1a030c0558b2f004215545ca4023807a075a00ec0310a4a111c0188371003a012c2e180330c3200fc65d802300a203fa011c371003a086c01184990b2e146c03985470342007c035809500da0174038856f00aa023603c801080ab05ec5ef8bb90aaa0152038c61909d6335468686bd085a11ca036c1a100e1008e28d8547034201ac04a806d00f2008c038ce311aa6022a011c071173e2edc59b8039044a01fc0114071814201d459c8039192e0332025c031011a111c226806b015e012c02881a900e202a404a82cb00da01e45c340a9835202a2057c031089a111c2248767035202bc054c2cb198d023601880a90ece111c22680710066019c0d480b3034202bc00a8039018e006c2a2808d16ad02be01c807f018d02a63dd844d02f901c62928030807f110c6f48137007e085a018c4870066111c22580050b1202a42a1803100ce0684063801b00e212447bc403180ce00142a181a10b12031c00d8071092211b41da80308153112c0198014814f114c223845100b102966138d0b044e33a2051c1a9059210bc0ba400b801601ba046c07514c101ee051808d002a019c0d08001003600142e98b6100f5028e05185d30342006a051c08d002a031c0068f9f00f7) (ReplayFast.packedGroup 0 0x1206840088013001a00840058019003a000421d84330006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28935 : (runProg 6 (evenMask 217) (s28935,get4 s28935 0) p28935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h90 h95 h104 h107 h108 h109 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s28935 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4498 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z982,Z5701,Z982,Z982⟩,⟨(R u71 Z2016 71),Z6903,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3258 u125 125)⟩,⟨⟨Z166,Z4858,Z166,Z166⟩,⟨(R u120 Z1223 120),(R Z6134 u95 95),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z7208,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3505⟩,⟨⟨(R u1 Z402 1),Z5267,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1571,(R Z6542 u28 28),Z1571,Z1571⟩,⟨(R u116 Z2642 116),(R Z7598 u95 95),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3775⟩,⟨⟨Z705,(R (R Z5401 u26 26) u90 90),Z705,Z705⟩,⟨Z1768,(R Z6779 u16 16),Z1768,Z1768⟩,(R u57 Z2940 57),(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4586,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1077,(R Z5749 u117 117),Z1077,Z1077⟩,⟨Z2136,(R Z6982 u28 28),Z2136,Z2136⟩,Z3319⟩,⟨⟨(R u14 Z267 14),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1361,(R Z6294 u16 16),Z1361,Z1361⟩,⟨(R u109 Z2431 109),(R (R Z7297 u16 16) u28 28),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3579⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5320 u26 26) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1655 u95 95),(R Z6654 u104 104),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u116 Z2700 116),(R Z7751 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3822⟩,⟨⟨Z803,Z5429,Z803,Z803⟩,⟨(R (R Z1844 u44 44) u52 52),Z6799,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u126 (R u121 Z2992 121) 126),Z4200⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1119,(R Z5969 u16 16),Z1119,Z1119⟩,⟨(R u107 Z2233 107),Z7087,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3373⟩,⟨⟨(R u71 Z320 71),(R Z5146 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z6362 u28 28),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u108 Z2499 108),(R (R Z7445 u16 16) u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3647⟩,⟨⟨Z540,(R (R Z5341 u26 26) u90 90),Z540,Z540⟩,⟨(R u65 Z1704 65),Z6731,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 Z2789 62),Z3868⟩,⟨⟨(R u65 Z851 65),Z5531,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,Z6838,Z1924,Z1924⟩,(R u121 Z3059 121),(R (R Z4289 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4797 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R Z6041 u16 16),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2283 108),(R Z7138 u95 95),(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3437⟩,⟨⟨(R u7 Z338 7),(R (R Z5206 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1495 u95 95) u125 125),Z6446,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2585,(R Z7517 u104 104),Z2585,Z2585⟩,Z3696⟩,⟨⟨(R u108 Z590 108),(R (R Z5363 u26 26) u90 90),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1746,Z6751,Z1746,Z1746⟩,(R u120 Z2857 120),Z3915⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5610,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1972 u104 104),Z6882,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 Z3201 126),Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4516,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1044,(R Z5713 u117 117),Z1044,Z1044⟩,⟨(R u71 Z2022 71),Z6926,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3263 u95 95) u125 125)⟩,⟨⟨(R Z191 u84 84),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1235,(R Z6174 u16 16),Z1235,Z1235⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7241,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3519⟩,⟨⟨(R u65 Z424 65),Z5296,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1606,(R Z6570 u95 95),Z1606,Z1606⟩,⟨(R u116 Z2646 116),(R (R Z7688 u28 28) u95 95),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3782⟩,⟨⟨(R u7 Z722 7),(R (R Z5406 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1790 u43 43),(R (R Z6784 u16 16) u95 95),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u57 Z2946 57),(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4666,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1098 u30 30),Z5773,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2162 u44 44),Z7046,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3326⟩,⟨⟨Z292,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z292,Z292⟩,⟨Z1370,(R (R Z6310 u16 16) u28 28),Z1370,Z1370⟩,⟨(R u109 (R u107 Z2438 107) 109),(R (R Z7401 u16 16) u28 28),(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,Z3610⟩,⟨⟨Z499,(R (R Z5325 u26 26) u90 90),Z499,Z499⟩,⟨Z1659,Z6706,Z1659,Z1659⟩,(R u120 (R u116 Z2709 116) 120),Z3830⟩,⟨⟨(R Z807 u78 78),Z5449,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u108 Z1853 108),(R Z6808 u28 28),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z3019 57),(R (R Z4254 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4767 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1125,Z5978,Z1125,Z1125⟩,⟨(R u108 (R u107 Z2270 107) 108),Z7100,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3382⟩,⟨⟨(R u71 Z325 71),(R (R Z5188 u84 84) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1445 u84 84),Z6378,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u57 Z2512 57),(R (R Z7450 u16 16) u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3656⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R (R Z5347 u26 26) u90 90),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1718,Z6737,Z1718,Z1718⟩,(R u126 (R u120 Z2812 120) 126),Z3876⟩,⟨⟨Z864,Z5544,Z864,Z864⟩,⟨Z1937,(R Z6842 u28 28),Z1937,Z1937⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4295 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4802,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),Z6057,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u109 Z2330 109),(R Z7153 u104 104),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3447⟩,⟨⟨(R u71 Z361 71),Z5221,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z6474 u104 104),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2596,(R (R Z7526 u28 28) u104 104),Z2596,Z2596⟩,Z3712⟩,⟨⟨Z599,(R (R (R Z5369 u26 26) u90 90) u117 117),Z599,Z599⟩,⟨Z1752,Z6756,Z1752,Z1752⟩,(R Z2877 u117 117),(R (R Z3986 u26 26) u90 90)⟩,⟨⟨Z935,(R Z5648 u117 117),Z935,Z935⟩,⟨(R Z1976 u104 104),Z6887,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u126 Z3205 126),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4540 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1051,Z5733,Z1051,Z1051⟩,⟨Z2041,(R Z6939 u16 16),Z2041,Z2041⟩,(R u126 Z3294 126)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5066 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1277 121),(R Z6194 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,(R Z7254 u28 28),Z2401,Z2401⟩,Z3531⟩,⟨⟨Z440,(R Z5308 u117 117),Z440,Z440⟩,⟨Z1643,Z6602,Z1643,Z1643⟩,⟨Z2652,(R (R Z7733 u28 28) u95 95),Z2652,Z2652⟩,Z3787⟩,⟨⟨(R u71 Z736 71),(R (R Z5411 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u107 Z1808 107),(R (R Z6788 u16 16) u104 104),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u121 Z2953 121),(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4679 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,(R Z5849 u117 117),Z1105,Z1105⟩,⟨(R Z2187 u105 105),(R (R Z7072 u16 16) u28 28),(R Z2187 u105 105),(R Z2187 u105 105)⟩,Z3341⟩,⟨⟨(R Z297 u78 78),(R Z5095 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1388 u95 95),(R Z6322 u16 16),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u107 Z2446 107),(R Z7416 u16 16),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3615⟩,⟨⟨(R Z518 u43 43),(R (R Z5329 u26 26) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u1 Z1672 1),Z6719,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2740,Z3858⟩,⟨⟨(R u1 Z814 1),Z5462,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1860 116),Z6817,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z3031 57),(R (R Z4261 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4786 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,(R Z5994 u95 95),Z1129,Z1129⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z7118 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3388⟩,⟨⟨(R u71 Z329 71),(R (R Z5195 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1469 u30 30),Z6406,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2542 121),(R (R Z7463 u16 16) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3668⟩,⟨⟨Z578,(R (R Z5352 u26 26) u90 90),Z578,Z578⟩,⟨Z1726,Z6741,Z1726,Z1726⟩,(R u126 Z2818 126),Z3880⟩,⟨⟨Z887,Z5576,Z887,Z887⟩,⟨Z1950,(R Z6849 u95 95),Z1950,Z1950⟩,(R u116 (R u108 Z3117 108) 116),(R (R Z4306 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,Z4827,Z141,Z141⟩,⟨(R u71 Z1174 71),Z6078,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7164 u104 104),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3458⟩,⟨⟨(R u71 Z366 71),Z5236,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1547 u78 78) u90 90),Z6506,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2613,Z7581,Z2613,Z2613⟩,Z3754⟩,⟨⟨(R u109 Z641 109),(R (R Z5376 u26 26) u90 90),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1758,Z6763,Z1758,Z1758⟩,(R u120 Z2913 120),Z4010⟩,⟨⟨(R Z964 u84 84),(R Z5659 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1986 7),(R Z6891 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3209 126),Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4567,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1073 u117 117),(R Z5739 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2054 u56 56),(R Z6961 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1341,Z6230,Z1341,Z1341⟩,⟨(R (R Z2427 u43 43) u45 45),(R Z7273 u104 104),(R (R Z2427 u43 43) u45 45),(R (R Z2427 u43 43) u45 45)⟩,Z3547⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5314 u26 26) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1650,Z6626,Z1650,Z1650⟩,⟨Z2665,(R Z7741 u28 28),Z2665,Z2665⟩,Z3805⟩,⟨⟨(R u71 Z749 71),Z5419,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,Z6794,Z1822,Z1822⟩,(R (R u121 (R Z2964 u105 105) 121) u125 125),(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4702,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1113,Z5957,Z1113,Z1113⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7082,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3355⟩,⟨⟨(R u7 Z315 7),(R Z5125 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1392 u95 95),(R Z6346 u16 16),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R Z7434 u16 16) u28 28),(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,Z3633⟩,⟨⟨(R u107 Z523 107),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u65 Z1692 65),Z6724,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2772,Z3862⟩,⟨⟨(R u65 Z843 65),Z5508,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,(R Z6824 u104 104),Z1894,Z1894⟩,(R u121 Z3055 121),(R (R Z4269 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4792 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),(R Z6010 u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z7129 u28 28),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3425⟩,⟨⟨(R u71 Z333 71),(R (R Z5201 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1478,Z6422,Z1478,Z1478⟩,⟨Z2560,Z7494,Z2560,Z2560⟩,Z3677⟩,⟨⟨(R u108 Z585 108),(R (R Z5358 u26 26) u90 90),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1739,Z6747,Z1739,Z1739⟩,(R Z2848 u56 56),Z3885⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5601,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1959,(R Z6864 u104 104),Z1959,Z1959⟩,(R u62 Z3181 62),(R (R Z4310 u26 26) u90 90)⟩⟩,⟨⟨⟨Z161,Z4853,Z161,Z161⟩,⟨(R Z1205 u56 56),(R Z6110 u16 16),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u62 Z2360 62),(R (R Z7197 u16 16) u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3498⟩,⟨⟨(R u1 Z389 1),Z5256,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1559,(R (R Z6533 u28 28) u95 95),Z1559,Z1559⟩,⟨(R Z2634 u52 52),(R Z7591 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3760⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R (R Z5381 u26 26) u90 90),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1762,(R Z6770 u95 95),Z1762,Z1762⟩,(R u57 Z2933 57),(R Z4034 u117 117)⟩,⟨⟨Z969,Z5670,Z969,Z969⟩,⟨(R u7 Z1993 7),Z6895,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3232 u64 64),Z4430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4500 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5707,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z6905,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3259 u95 95) u125 125)⟩,⟨⟨(R Z188 u84 84),Z4867,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u120 Z1224 120),Z6138,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z7217 u28 28),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3506⟩,⟨⟨(R u65 Z415 65),Z5270,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1574,(R (R Z6550 u28 28) u104 104),Z1574,Z1574⟩,⟨(R u116 Z2643 116),Z7612,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3776⟩,⟨⟨(R u7 Z716 7),(R (R Z5402 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1771,(R Z6780 u16 16),Z1771,Z1771⟩,(R u57 Z2942 57),(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4588,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1079,Z5768,Z1079,Z1079⟩,⟨Z2145,(R Z6993 u28 28),Z2145,Z2145⟩,Z3321⟩,⟨⟨Z270,(R (R (R Z5081 u26 26) u84 84) u90 90),Z270,Z270⟩,⟨(R Z1363 u28 28),(R Z6298 u16 16),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2432 107),(R Z7300 u16 16),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3589⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5321 u26 26) u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1656 u95 95),Z6670,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z7754 u28 28) u104 104),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3823⟩,⟨⟨Z804,Z5431,Z804,Z804⟩,⟨(R u108 Z1846 108),(R Z6801 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u126 (R u121 Z2996 121) 126),Z4234⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4753 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1121,(R Z5970 u16 16),Z1121,Z1121⟩,⟨(R u107 Z2234 107),Z7088,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3375⟩,⟨⟨(R u71 Z321 71),(R Z5155 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6366 u95 95),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2504 u104 104),(R (R Z7446 u16 16) u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3649⟩,⟨⟨Z546,(R (R Z5342 u26 26) u90 90),Z546,Z546⟩,⟨(R Z1706 u105 105),(R Z6733 u16 16),(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R u62 Z2790 62),Z3873⟩,⟨⟨(R u65 Z853 65),Z5535,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,(R (R Z6839 u28 28) u95 95),Z1925,Z1925⟩,(R u121 (R u107 Z3060 107) 121),(R (R Z4290 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4798 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R Z6042 u16 16),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2286 108),Z7145,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3439⟩,⟨⟨(R u7 Z340 7),(R (R Z5207 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1496 u95 95) u125 125),Z6450,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R Z2586 u52 52),(R (R Z7522 u28 28) u95 95),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3703⟩,⟨⟨(R u108 Z591 108),(R (R Z5366 u26 26) u90 90),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1749,Z6753,Z1749,Z1749⟩,(R u120 Z2858 120),Z3931⟩,⟨⟨Z917,Z5636,Z917,Z917⟩,⟨(R Z1973 u104 104),Z6884,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u126 Z3202 126),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4528,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1046,Z5715,Z1046,Z1046⟩,⟨(R u71 Z2023 71),(R Z6932 u16 16),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3291 126)⟩,⟨⟨(R Z192 u84 84),(R Z5058 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u57 Z1248 57),Z6178,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2386 126),(R (R Z7248 u28 28) u95 95),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3521⟩,⟨⟨(R u65 Z427 65),(R Z5299 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6574 u95 95),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2647 116),(R (R Z7692 u28 28) u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3783⟩,⟨⟨(R u7 Z723 7),(R (R Z5407 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1791 u43 43),(R Z6785 u16 16),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u57 Z2948 57),(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4668,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1102 u30 30),Z5777,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 Z2173 108),(R Z7048 u104 104),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3328⟩,⟨⟨(R Z294 u78 78),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1375,(R (R Z6313 u16 16) u95 95),Z1375,Z1375⟩,⟨(R u109 (R u107 Z2439 107) 109),(R Z7404 u16 16),(R u109 (R u107 Z2439 107) 109),(R u109 (R u107 Z2439 107) 109)⟩,Z3611⟩,⟨⟨Z514,(R (R Z5326 u26 26) u90 90),Z514,Z514⟩,⟨(R u1 Z1663 1),Z6713,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 (R Z2716 u84 84) 116),Z3833⟩,⟨⟨(R Z808 u78 78),Z5452,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u116 Z1854 116),Z6810,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 Z3020 57),(R (R Z4255 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4768 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1126,Z5982,Z1126,Z1126⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z7102 u104 104),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3384⟩,⟨⟨(R u71 Z326 71),(R Z5192 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6382 u104 104),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u57 Z2518 57),(R (R Z7452 u16 16) u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3658⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z5348 u26 26) u90 90) u117 117),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1720,(R Z6738 u28 28),Z1720,Z1720⟩,(R u126 (R u120 Z2813 120) 126),Z3877⟩,⟨⟨Z868,Z5567,Z868,Z868⟩,⟨Z1940,(R (R Z6843 u28 28) u104 104),Z1940,Z1940⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z4298 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4812,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),(R Z6062 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u109 Z2336 109),Z7155,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3452⟩,⟨⟨(R u71 Z362 71),Z5228,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 Z1530 126),(R Z6494 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u116 Z2598 116),(R Z7530 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3713⟩,⟨⟨(R u14 Z605 14),(R (R Z5371 u26 26) u90 90),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1755,Z6757,Z1755,Z1755⟩,(R u120 Z2908 120),(R (R Z3988 u26 26) u90 90)⟩,⟨⟨Z938,Z5652,Z938,Z938⟩,⟨Z1977,Z6888,Z1977,Z1977⟩,(R u126 Z3206 126),Z4368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4548,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1054,(R Z5734 u117 117),Z1054,Z1054⟩,⟨Z2048,(R (R Z6941 u16 16) u104 104),Z2048,Z2048⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5067 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1279 121),Z6202,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2411,(R Z7258 u95 95),Z2411,Z2411⟩,Z3534⟩,⟨⟨(R u14 Z453 14),(R Z5309 u117 117),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1644,Z6606,Z1644,Z1644⟩,⟨Z2655,(R (R Z7734 u28 28) u95 95),Z2655,Z2655⟩,Z3789⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1814,(R Z6790 u16 16),Z1814,Z1814⟩,(R u121 Z2955 121),(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4690,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R Z5859 u117 117),Z1108,Z1108⟩,⟨(R u108 (R u107 Z2220 107) 108),(R (R Z7073 u16 16) u95 95),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3351⟩,⟨⟨(R Z298 u78 78),(R Z5100 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1389 u95 95),(R Z6326 u16 16),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2454,(R (R Z7418 u16 16) u104 104),Z2454,Z2454⟩,Z3616⟩,⟨⟨(R Z519 u43 43),(R (R Z5330 u26 26) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1674 1),Z6720,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2741,Z3859⟩,⟨⟨(R u1 Z817 1),Z5492,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6818,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u57 Z3033 57),(R (R Z4262 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4787 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),Z5998,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z7121,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3390⟩,⟨⟨(R u71 Z330 71),(R (R Z5196 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1470 u30 30),(R Z6410 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2547 121),(R (R Z7469 u16 16) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3672⟩,⟨⟨(R u108 Z579 108),(R (R Z5353 u26 26) u90 90),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1729,Z6742,Z1729,Z1729⟩,Z2825,Z3881⟩,⟨⟨Z897,Z5586,Z897,Z897⟩,⟨Z1955,(R Z6853 u95 95),Z1955,Z1955⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4307 u26 26) u90 90)⟩⟩,⟨⟨⟨Z156,Z4837,Z156,Z156⟩,⟨Z1182,(R Z6082 u104 104),Z1182,Z1182⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z7166 u104 104),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3488⟩,⟨⟨(R u71 Z368 71),(R Z5243 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1554,Z6510,Z1554,Z1554⟩,⟨Z2629,(R (R Z7588 u28 28) u95 95),Z2629,Z2629⟩,Z3756⟩,⟨⟨(R u109 Z644 109),(R (R Z5377 u26 26) u90 90),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1759,(R Z6764 u16 16),Z1759,Z1759⟩,(R u120 (R u116 Z2917 116) 120),Z4022⟩,⟨⟨(R Z966 u84 84),Z5661,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1987 7),(R Z6892 u95 95),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R Z3210 u125 125) 126),Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1074 u117 117),Z5741,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2055 u56 56),Z6964,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1353,Z6238,Z1353,Z1353⟩,⟨(R u109 (R u107 Z2428 107) 109),Z7275,(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,Z3550⟩,⟨⟨(R Z488 u78 78),(R (R Z5315 u26 26) u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1652,(R Z6634 u104 104),Z1652,Z1652⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7742 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3806⟩,⟨⟨Z794,Z5420,Z794,Z794⟩,⟨Z1825,Z6795,Z1825,Z1825⟩,(R u62 (R u57 Z2966 57) 62),(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4716 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z5958,Z1114,Z1114⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7083,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3357⟩,⟨⟨(R u7 Z317 7),(R Z5136 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1393 u95 95),Z6350,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u108 Z2486 108),(R Z7437 u16 16),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3642⟩,⟨⟨(R u107 Z529 107),(R (R Z5338 u26 26) u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u65 Z1695 65),Z6725,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u62 Z2777 62),Z3863⟩,⟨⟨(R u65 Z845 65),Z5509,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u109 Z1899 109),(R Z6829 u28 28),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u121 (R u107 Z3056 107) 121),(R (R Z4274 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4793 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),Z6018,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2279 108),(R Z7130 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3427⟩,⟨⟨Z334,(R (R Z5202 u26 26) u90 90),Z334,Z334⟩,⟨Z1479,Z6426,Z1479,Z1479⟩,⟨(R Z2581 u52 52),(R Z7502 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3689⟩,⟨⟨Z586,(R (R (R Z5359 u26 26) u90 90) u117 117),Z586,Z586⟩,⟨Z1741,Z6748,Z1741,Z1741⟩,(R Z2849 u56 56),Z3886⟩,⟨⟨(R Z913 u84 84),Z5603,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1968,Z6866,Z1968,Z1968⟩,(R u62 Z3191 62),(R (R Z4311 u26 26) u90 90)⟩⟩,⟨⟨⟨Z162,Z4854,Z162,Z162⟩,⟨(R Z1207 u56 56),Z6114,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 Z2362 62),Z7203,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3500⟩,⟨⟨(R u1 Z392 1),Z5261,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1560,(R (R Z6534 u28 28) u95 95),Z1560,Z1560⟩,⟨(R Z2635 u52 52),(R (R Z7592 u28 28) u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3762⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R (R Z5397 u26 26) u90 90),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1763,Z6771,Z1763,Z1763⟩,(R u57 Z2937 57),Z4042⟩,⟨⟨Z971,Z5688,Z971,Z971⟩,⟨(R u7 Z1995 7),(R Z6896 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3233 u64 64),Z4470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4506,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,Z5710,Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z6906,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3260 u95 95) u125 125)⟩,⟨⟨Z189,Z4887,Z189,Z189⟩,⟨(R u120 Z1228 120),(R Z6149 u104 104),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7220,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3509⟩,⟨⟨(R u65 Z418 65),Z5293,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1577,(R Z6558 u28 28),Z1577,Z1577⟩,⟨(R u116 Z2644 116),(R Z7613 u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3778⟩,⟨⟨(R u7 Z719 7),(R (R Z5403 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1787 u43 43),(R Z6782 u16 16),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u57 Z2943 57),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4654,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,(R Z5770 u117 117),Z1082,Z1082⟩,⟨(R Z2157 u44 44),(R Z6995 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3322⟩,⟨⟨Z286,(R (R (R Z5082 u26 26) u84 84) u90 90),Z286,Z286⟩,⟨(R Z1364 u28 28),(R Z6302 u16 16),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2433 107),(R Z7310 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3591⟩,⟨⟨Z493,(R (R Z5322 u26 26) u90 90),Z493,Z493⟩,⟨(R Z1657 u95 95),(R Z6678 u104 104),(R Z1657 u95 95),(R Z1657 u95 95)⟩,(R u120 (R u116 Z2704 116) 120),Z3824⟩,⟨⟨(R Z805 u78 78),Z5437,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u116 Z1847 116),Z6806,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u126 (R u121 Z2997 121) 126),Z4248⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4754 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1123,(R Z5971 u16 16),Z1123,Z1123⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z7090 u104 104),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3378⟩,⟨⟨(R u71 Z322 71),(R Z5176 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1443 u90 90),Z6370,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2507,(R (R Z7447 u16 16) u28 28),Z2507,Z2507⟩,Z3651⟩,⟨⟨Z548,(R (R Z5345 u26 26) u90 90),Z548,Z548⟩,⟨Z1712,Z6734,Z1712,Z1712⟩,(R u62 Z2792 62),Z3874⟩,⟨⟨(R u65 Z854 65),Z5537,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,(R Z6840 u28 28),Z1928,Z1928⟩,Z3071,(R (R Z4291 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4799,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),Z6046,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2294 108),(R Z7147 u104 104),(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3443⟩,⟨⟨(R u7 Z341 7),Z5208,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z6454 u28 28),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u116 Z2589 116),(R Z7523 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3708⟩,⟨⟨(R u108 Z592 108),(R (R Z5367 u26 26) u90 90),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1750,(R Z6754 u28 28),Z1750,Z1750⟩,(R u120 Z2859 120),Z3947⟩,⟨⟨Z926,Z5641,Z926,Z926⟩,⟨(R Z1974 u104 104),Z6885,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u126 Z3203 126),Z4347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4530,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1049,Z5716,Z1049,Z1049⟩,⟨Z2031,(R Z6934 u16 16),Z2031,Z2031⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨Z194,(R Z5059 u84 84),Z194,Z194⟩,⟨(R u121 Z1274 121),Z6182,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2388 126),(R Z7250 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3524⟩,⟨⟨(R u65 Z430 65),Z5301,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z6582 u95 95) u104 104),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2648 116),(R Z7698 u95 95),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3784⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1796 107),(R Z6786 u16 16),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u121 Z2949 121),(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4671,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,Z5845,Z1103,Z1103⟩,⟨(R u108 Z2175 108),(R Z7068 u16 16),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3337⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5087 u26 26) u84 84) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1376,(R (R Z6314 u16 16) u95 95),Z1376,Z1376⟩,⟨(R u109 (R u107 Z2440 107) 109),(R (R Z7406 u16 16) u104 104),(R u109 (R u107 Z2440 107) 109),(R u109 (R u107 Z2440 107) 109)⟩,Z3613⟩,⟨⟨(R Z515 u43 43),(R (R Z5327 u26 26) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1666 1),(R Z6716 u16 16),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2723,Z3835⟩,⟨⟨Z809,Z5453,Z809,Z809⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6811,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u57 Z3022 57),(R (R Z4259 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4784 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,Z5986,Z1127,Z1127⟩,⟨(R u108 (R u107 Z2272 107) 108),Z7107,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3385⟩,⟨⟨(R u71 Z327 71),(R (R Z5193 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1447,Z6390,Z1447,Z1447⟩,⟨(R u121 Z2535 121),(R (R Z7454 u16 16) u95 95),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3661⟩,⟨⟨Z573,(R (R Z5350 u26 26) u90 90),Z573,Z573⟩,⟨Z1723,(R Z6739 u95 95),Z1723,Z1723⟩,(R u126 Z2815 126),Z3878⟩,⟨⟨Z877,(R Z5568 u117 117),Z877,Z877⟩,⟨Z1945,(R Z6845 u28 28),Z1945,Z1945⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R Z4299 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4813,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),Z6070,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),Z7157,(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,Z3455⟩,⟨⟨(R u71 Z363 71),(R Z5231 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1535 126),(R Z6498 u95 95),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u116 Z2602 116),(R Z7568 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3715⟩,⟨⟨(R Z625 u45 45),(R (R Z5372 u26 26) u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1756,(R Z6759 u104 104),Z1756,Z1756⟩,(R u120 (R u116 Z2909 116) 120),Z4002⟩,⟨⟨Z940,Z5653,Z940,Z940⟩,⟨(R u7 Z1981 7),Z6889,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3207 126),Z4378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4562,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1070,Z5736,Z1070,Z1070⟩,⟨Z2052,(R Z6949 u28 28),Z2052,Z2052⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5071 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1280 121),Z6206,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2423 u43 43) u45 45),Z7265,(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,Z3545⟩,⟨⟨Z470,Z5312,Z470,Z470⟩,⟨Z1646,(R Z6610 u104 104),Z1646,Z1646⟩,⟨Z2658,(R (R Z7735 u28 28) u95 95),Z2658,Z2658⟩,Z3801⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,(R Z6792 u16 16),Z1818,Z1818⟩,(R u121 Z2957 121),(R Z4172 u84 84)⟩⟩,⟨⟨⟨Z35,Z4691,Z35,Z35⟩,⟨Z1110,(R Z5871 u117 117),Z1110,Z1110⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z7075 u16 16),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3352⟩,⟨⟨(R u7 Z304 7),(R (R Z5111 u84 84) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1390 u95 95),(R (R Z6330 u16 16) u104 104),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z7424 u16 16) u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3619⟩,⟨⟨Z520,(R (R Z5333 u26 26) u90 90),Z520,Z520⟩,⟨(R u1 Z1675 1),(R Z6721 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2744,Z3860⟩,⟨⟨(R u1 Z823 1),Z5498,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z6819 u28 28),Z1871,Z1871⟩,(R u121 Z3045 121),(R (R Z4263 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4788 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),Z6002,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z7123 u104 104),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3422⟩,⟨⟨(R u71 Z331 71),(R (R Z5197 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1471 u30 30),(R Z6414 u95 95),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2548 121),(R (R Z7474 u16 16) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3674⟩,⟨⟨Z580,(R (R Z5356 u26 26) u90 90),Z580,Z580⟩,⟨Z1734,(R Z6743 u104 104),Z1734,Z1734⟩,Z2836,Z3882⟩,⟨⟨Z909,Z5596,Z909,Z909⟩,⟨Z1956,Z6857,Z1956,Z1956⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4308 u26 26) u90 90)⟩⟩,⟨⟨⟨Z159,Z4842,Z159,Z159⟩,⟨Z1193,Z6090,Z1193,Z1193⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R Z7192 u16 16) u28 28),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3489⟩,⟨⟨(R Z386 u104 104),Z5247,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1557,(R Z6514 u104 104),Z1557,Z1557⟩,⟨Z2632,(R Z7589 u28 28),Z2632,Z2632⟩,Z3757⟩,⟨⟨(R Z646 u78 78),(R (R (R Z5378 u26 26) u90 90) u117 117),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1760,Z6766,Z1760,Z1760⟩,(R u120 (R u116 Z2922 116) 120),Z4026⟩,⟨⟨(R Z967 u84 84),Z5665,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1990 7),Z6893,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3211,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4576 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1075 u117 117),Z5742,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u57 Z2093 57),(R Z6972 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3317⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1355,Z6245,Z1355,Z1355⟩,⟨(R u109 Z2429 109),(R Z7293 u16 16),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3572⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5316 u26 26) u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1653 u95 95),Z6642,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z7743 u28 28) u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3818⟩,⟨⟨Z801,Z5424,Z801,Z801⟩,⟨Z1831,(R Z6796 u28 28),Z1831,Z1831⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4189 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4719 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1116,Z5959,Z1116,Z1116⟩,⟨(R u108 (R u107 Z2225 107) 108),Z7084,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3359⟩,⟨⟨(R u71 Z318 71),(R Z5141 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1426,Z6354,Z1426,Z1426⟩,⟨(R u108 Z2487 108),(R (R Z7439 u16 16) u104 104),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3644⟩,⟨⟨(R u107 Z535 107),(R (R Z5339 u26 26) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1698 65),(R Z6726 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 Z2780 62),Z3864⟩,⟨⟨(R u65 Z847 65),Z5515,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u109 Z1902 109),Z6832,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u121 Z3057 121),(R (R Z4286 u26 26) u90 90)⟩⟩,⟨⟨⟨Z87,(R (R Z4794 u26 26) u90 90),Z87,Z87⟩,⟨(R u7 Z1143 7),Z6026,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2280 108),(R (R Z7132 u28 28) u104 104),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3428⟩,⟨⟨(R u7 Z335 7),(R (R Z5203 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1481,(R Z6430 u104 104),Z1481,Z1481⟩,⟨(R Z2582 u52 52),(R Z7512 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3690⟩,⟨⟨(R u108 Z587 108),(R (R Z5361 u26 26) u90 90),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1743,(R Z6749 u16 16),Z1743,Z1743⟩,(R Z2850 u56 56),Z3895⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5604 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1969,(R Z6869 u104 104),Z1969,Z1969⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4316⟩⟩,⟨⟨⟨Z163,(R Z4855 u117 117),Z163,Z163⟩,⟨(R u120 Z1212 120),(R Z6130 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z7204,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3501⟩,⟨⟨(R u1 Z398 1),Z5262,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1562,(R (R Z6535 u28 28) u95 95),Z1562,Z1562⟩,⟨(R Z2637 u52 52),(R Z7594 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3763⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5398 u26 26) u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1764,Z6772,Z1764,Z1764⟩,(R u57 Z2938 57),Z4046⟩,⟨⟨Z973,(R Z5694 u117 117),Z973,Z973⟩,⟨(R u7 Z1996 7),Z6898,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3234 u64 64),Z4474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4510,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,Z5711,Z1032,Z1032⟩,⟨(R u71 Z2021 71),Z6910,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3261 u95 95) u125 125)⟩,⟨⟨(R Z190 u84 84),Z4892,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1229 u84 84),(R Z6151 u104 104),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7227,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3517⟩,⟨⟨(R u65 Z421 65),(R Z5294 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1579,(R Z6566 u28 28),Z1579,Z1579⟩,⟨(R u116 Z2645 116),(R Z7633 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3780⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R (R Z6783 u16 16) u28 28),Z1788,Z1788⟩,(R u57 Z2945 57),(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4659 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,Z5772,Z1088,Z1088⟩,⟨(R Z2159 u44 44),(R (R Z6996 u28 28) u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3323⟩,⟨⟨Z289,(R (R (R Z5083 u26 26) u84 84) u90 90),Z289,Z289⟩,⟨Z1369,(R (R Z6309 u16 16) u28 28),Z1369,Z1369⟩,⟨(R u107 Z2434 107),(R Z7322 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3596⟩,⟨⟨Z496,(R (R (R Z5323 u26 26) u90 90) u117 117),Z496,Z496⟩,⟨Z1658,(R Z6686 u104 104),Z1658,Z1658⟩,(R u116 Z2706 116),Z3825⟩,⟨⟨(R Z806 u78 78),Z5441,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6807,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,Z3018,(R (R Z4253 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4766 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1124,Z5974,Z1124,Z1124⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7097 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3380⟩,⟨⟨(R u71 Z324 71),(R Z5181 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6374,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u57 Z2509 57),(R (R (R Z7448 u16 16) u28 28) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3654⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R (R Z5346 u26 26) u90 90),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1713,Z6735,Z1713,Z1713⟩,(R u126 (R u120 Z2809 120) 126),Z3875⟩,⟨⟨(R u65 Z856 65),(R Z5538 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,(R Z6841 u28 28),Z1931,Z1931⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z4294 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4800,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),Z6050,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u109 Z2323 109),Z7152,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3446⟩,⟨⟨(R u7 Z344 7),Z5215,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1498 u125 125),Z6462,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u116 Z2590 116),(R Z7524 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3710⟩,⟨⟨Z593,(R (R Z5368 u26 26) u90 90),Z593,Z593⟩,⟨Z1751,(R Z6755 u95 95),Z1751,Z1751⟩,(R u120 Z2860 120),(R Z3978 u84 84)⟩,⟨⟨Z932,Z5642,Z932,Z932⟩,⟨Z1975,(R Z6886 u16 16),Z1975,Z1975⟩,(R u126 Z3204 126),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4531,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1050,Z5732,Z1050,Z1050⟩,⟨Z2035,(R (R Z6936 u16 16) u28 28),Z2035,Z2035⟩,(R u126 Z3293 126)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5062 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1276 121),Z6190,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2391 126),(R (R Z7252 u28 28) u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3525⟩,⟨⟨(R Z436 u105 105),Z5302,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6598 u95 95),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2649 116),(R Z7713 u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3786⟩,⟨⟨(R u71 Z733 71),(R (R Z5410 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u107 Z1802 107),(R Z6787 u16 16),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u121 Z2951 121),(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4672,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1104,Z5846,Z1104,Z1104⟩,⟨(R u108 Z2177 108),(R Z7070 u16 16),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3339⟩,⟨⟨Z296,(R Z5092 u84 84),Z296,Z296⟩,⟨Z1381,(R Z6318 u16 16),Z1381,Z1381⟩,⟨(R u107 Z2444 107),(R (R Z7413 u16 16) u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3614⟩,⟨⟨(R Z517 u43 43),(R (R Z5328 u26 26) u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u1 Z1668 1),Z6717,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2735,Z3854⟩,⟨⟨(R Z810 u78 78),Z5457,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u108 Z1859 108),(R Z6813 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z3029 57),(R (R Z4260 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4785 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,(R Z5990 u28 28),Z1128,Z1128⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z7108 u28 28),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3386⟩,⟨⟨(R u71 Z328 71),(R (R Z5194 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1461,Z6398,Z1461,Z1461⟩,⟨(R u121 Z2541 121),(R Z7461 u16 16),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩,⟨⟨Z577,(R (R Z5351 u26 26) u90 90),Z577,Z577⟩,⟨Z1724,Z6740,Z1724,Z1724⟩,(R u126 Z2816 126),Z3879⟩,⟨⟨(R Z885 u26 26),Z5571,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1949,(R Z6847 u28 28),Z1949,Z1949⟩,(R u116 (R u108 Z3105 108) 116),(R (R (R Z4300 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4825,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),Z6074,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),(R Z7158 u104 104),(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,Z3456⟩,⟨⟨(R u71 Z365 71),Z5234,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u126 Z1541 126),Z6502,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2611,(R Z7578 u28 28),Z2611,Z2611⟩,Z3750⟩,⟨⟨(R u109 Z638 109),(R (R Z5375 u26 26) u90 90),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1757,Z6761,Z1757,Z1757⟩,(R u120 (R u116 Z2911 116) 120),Z4006⟩,⟨⟨Z943,Z5656,Z943,Z943⟩,⟨(R u7 Z1984 7),Z6890,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3208 126),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1072 u117 117),Z5737,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2053 u56 56),Z6951,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1282 u90 90),(R Z6214 u104 104),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2426 u43 43),(R Z7267 u104 104),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3546⟩,⟨⟨Z481,(R (R Z5313 u26 26) u90 90),Z481,Z481⟩,⟨Z1649,Z6618,Z1649,Z1649⟩,⟨Z2659,(R (R (R Z7736 u28 28) u95 95) u104 104),Z2659,Z2659⟩,Z3803⟩,⟨⟨(R u71 Z746 71),(R (R Z5417 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,Z6793,Z1819,Z1819⟩,(R u121 Z2962 121),(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4694 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1112,Z5954,Z1112,Z1112⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z7077 u16 16) u104 104),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3353⟩,⟨⟨(R u7 Z314 7),(R Z5113 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1391,(R Z6338 u16 16),Z1391,Z1391⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R Z7427 u16 16),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,Z3620⟩,⟨⟨Z522,(R (R Z5334 u26 26) u90 90),Z522,Z522⟩,⟨(R u65 Z1689 65),Z6723,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2745,Z3861⟩,⟨⟨(R u65 Z840 65),Z5502,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1893 u45 45),Z6821,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u121 (R u107 Z3047 107) 121),(R (R Z4266 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4789 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),Z6006,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R (R Z7128 u28 28) u95 95),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3424⟩,⟨⟨(R u71 Z332 71),(R (R Z5198 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1472 u30 30),Z6418,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2556 u117 117),(R Z7491 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3675⟩,⟨⟨(R u108 Z582 108),(R (R Z5357 u26 26) u90 90),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1738,Z6745,Z1738,Z1738⟩,Z2838,Z3883⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5597,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1957,(R Z6858 u104 104),Z1957,Z1957⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4309 u26 26) u90 90)⟩⟩,⟨⟨⟨Z160,Z4848,Z160,Z160⟩,⟨Z1203,Z6098,Z1203,Z1203⟩,⟨Z2348,(R Z7195 u16 16),Z2348,Z2348⟩,Z3491⟩,⟨⟨Z387,(R Z5254 u117 117),Z387,Z387⟩,⟨Z1558,Z6522,Z1558,Z1558⟩,⟨Z2633,(R Z7590 u28 28),Z2633,Z2633⟩,Z3759⟩,⟨⟨(R u14 Z657 14),(R (R Z5380 u26 26) u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1761,(R Z6769 u28 28),Z1761,Z1761⟩,(R u120 (R Z2928 u104 104) 120),Z4030⟩,⟨⟨(R Z968 u84 84),Z5666,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1992 7),Z6894,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3231,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4582,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,Z5746,Z1076,Z1076⟩,⟨(R (R Z2105 u43 43) u45 45),Z6976,(R (R Z2105 u43 43) u45 45),(R (R Z2105 u43 43) u45 45)⟩,Z3318⟩,⟨⟨Z247,(R (R (R Z5077 u26 26) u84 84) u90 90),Z247,Z247⟩,⟨Z1358,(R Z6254 u28 28),Z1358,Z1358⟩,⟨(R u109 Z2430 109),(R Z7295 u16 16),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3575⟩,⟨⟨(R Z490 u90 90),(R (R Z5317 u26 26) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1654 u95 95),Z6650,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z7749 u28 28) u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3821⟩,⟨⟨Z802,Z5425,Z802,Z802⟩,⟨(R (R Z1839 u44 44) u52 52),Z6798,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4192 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4720 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1118,Z5962,Z1118,Z1118⟩,⟨(R u107 Z2232 107),(R Z7085 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3372⟩,⟨⟨(R u71 Z319 71),(R Z5142 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1427,Z6358,Z1427,Z1427⟩,⟨(R u108 Z2493 108),(R (R (R Z7444 u16 16) u28 28) u95 95),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3645⟩,⟨⟨(R u107 Z538 107),(R (R Z5340 u26 26) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1701 65),Z6730,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 Z2781 62),Z3866⟩,⟨⟨(R u65 Z849 65),Z5519,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1920 u117 117),(R Z6834 u104 104),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 (R u107 Z3058 107) 121),(R (R Z4288 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4795 u26 26) u90 90) u117 117),Z88,Z88⟩,⟨(R u7 Z1145 7),Z6030,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2281 108),(R Z7134 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3430⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1490,Z6438,Z1490,Z1490⟩,⟨(R Z2584 u52 52),Z7515,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3691⟩,⟨⟨(R u108 Z588 108),(R (R Z5362 u26 26) u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1744,Z6750,Z1744,Z1744⟩,(R u120 Z2856 120),(R Z3903 u84 84)⟩,⟨⟨(R Z915 u90 90),Z5607,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1971 u104 104),(R Z6877 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 Z3200 126),Z4322⟩⟩,⟨⟨⟨Z164,Z4857,Z164,Z164⟩,⟨(R u120 Z1217 120),(R Z6131 u28 28),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u62 Z2365 62),(R Z7205 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3503⟩,⟨⟨(R u1 Z401 1),(R Z5264 u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1566,(R Z6538 u28 28),Z1566,Z1566⟩,⟨(R u116 Z2640 116),(R Z7596 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3764⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R Z5399 u26 26) u90 90) u117 117),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1765,Z6778,Z1765,Z1765⟩,(R u57 Z2939 57),(R (R (R Z4125 u26 26) u84 84) u90 90)⟩,⟨⟨Z976,Z5696,Z976,Z976⟩,⟨(R u7 Z1997 7),Z6900,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3254,Z4490⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28935 ok28935)
