import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s37142 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 130851279847436) (lf 57349)) (node (lf 11208532131) (lf 918820090991149084) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 1035927976698921014) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826572574799) (lf 1130507970007253012) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1155085) (lf 3892740107) (lf 10066984982) (lf 1155085)) (node (lf 4228259887) (lf 954848891365916700) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 117656200593466) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 16443015204) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801122309) (lf 9060728922) (lf 972878685722574886) (lf 46732801122309)) (node (lf 9076653869361651925142) (lf 1026932871938015272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901657) (lf 112157300310092) (lf 8120901657) (lf 8120901657)) (node (lf 3227927) (lf 134703462613062) (lf 3227927) (lf 3227927))) (node (node (lf 86322065875085) (lf 7114014744) (lf 8781541999571487998020) (lf 86322065875085)) (node (lf 13624729795) (lf 105560230330420) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764448) (lf 1035951068054077536) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391821) (lf 101166210138120) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1204359) (lf 9060122648) (lf 855785094202769428) (lf 1204359)) (node (lf 15369281669) (lf 1026906483658752028) (lf 15369281669) (lf 15369281669)) (node (lf 130305886822541) (lf 954863182601158710) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317645164718) (lf 1130514567211335702) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187979) (lf 131948911951879) (lf 130852219371546) (lf 1187979)) (node (lf 16040452263) (lf 1035913684658733084) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406036) (lf 125352782102586) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905708437720) (lf 138001058709546) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 84023517438318590189256710) (lf 85765799510040) (lf 11409162282) (lf 84023517438318590189256710)) (node (lf 483357) (lf 1026943867054456872) (lf 483357) (lf 483357)) (node (lf 15101305037) (lf 8265105231896812109908) (lf 15101305037) (lf 15101305037)) (node (lf 3293473) (lf 138004682096720) (lf 3293473) (lf 3293473))) (node (node (lf 4228112411) (lf 1080976068271767576) (lf 13556645962) (lf 4228112411)) (node (lf 125908377182403) (lf 1008922871206674484) (lf 125908377182403) (lf 125908377182403)) (node (lf 195719848542276) (lf 1117019159881777254) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359067) (lf 1507336) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630618117) (lf 125353386082328) (lf 8191264177221939052564) (lf 4630618117)) (node (lf 1035927981061849222) (lf 819740902544556060) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731143) (lf 963875879145439290) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 1130512368456482842) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 117653516009483) (lf 891800692518862880) (lf 1140957193)) (node (lf 16174686353) (lf 126450682724392) (lf 16174686353) (lf 16174686353)) (node (lf 135804653084887) (lf 8855355995265201438784) (lf 135804653084887) (lf 135804653084887)) (node (lf 3195139) (lf 138000521101360) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346057) (lf 123151745089560) (lf 891820490707484740) (lf 48929945346057)) (node (lf 96114251527134608856825886) (lf 136347898544168) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825364451415) (lf 1080980466318524500) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326251) (lf 675621309442588680) (lf 3326251) (lf 3326251))) (node (node (lf 1318945) (lf 117654858416152) (lf 1318945) (lf 1318945)) (node (lf 118211393151171) (lf 126450683035700) (lf 118211393151171) (lf 118211393151171)) (node (lf 13208400242012121219142) (lf 138001863180296) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424613) (lf 122052099571720) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1630343) (lf 85770362912779) (lf 882806692101259286) (lf 1630343)) (node (lf 95668988559498) (lf 864776897476165660) (lf 95668988559498) (lf 95668988559498)) (node (lf 6510223377) (lf 1080976068271767610) (lf 6510223377) (lf 6510223377)) (node (lf 2056403) (lf 1130514567882424352) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 963875882433953856) (lf 96768029491236) (lf 1812127763)) (node (lf 34638307581975) (lf 123151745237032) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603545) (lf 8855473088855513284672) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195149) (lf 1130511271360757822) (lf 3195149) (lf 3195149))) (node (node (lf 711654513434574986) (lf 131948911951896) (lf 1507408) (lf 711654513434574986)) (node (lf 106115691323553) (lf 117653516009524) (lf 106115691323553) (lf 106115691323553)) (node (lf 122609909481630) (lf 1026943867054456922) (lf 122609909481630) (lf 122609909481630)) (node (lf 3309887) (lf 720660604922314760) (lf 3309887) (lf 3309887))) (node (node (lf 123705863938193) (lf 123153758814232) (lf 123705863938193) (lf 123705863938193)) (node (lf 5973254153) (lf 1080990361923141684) (lf 5973254153) (lf 5973254153)) (node (lf 1630363545429098570) (lf 1130500272888872972) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408241) (lf 7453178237092054122508) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548869) (lf 3408255) (lf 7969669061156398088212) (lf 548869)) (node (lf 11476983971) (lf 1026906483658653724) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 100064014319670) (lf 1679437) (lf 1679437)) (node (lf 61030076833839) (lf 137998642053140) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 9887797112474236461066) (lf 112155286732807) (lf 828750302701420570) (lf 9887797112474236461066)) (node (lf 7449468971) (lf 963856090620674076) (lf 7449468971) (lf 7449468971)) (node (lf 12544182333624451366932) (lf 131948912263226) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130791) (lf 1130500274633703462) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670533) (lf 123153758814219) (lf 7305793449980110340134) (lf 117108525670533)) (node (lf 12886417590) (lf 116554273030184) (lf 12886417590) (lf 12886417590)) (node (lf 136904298930389) (lf 8486511192379956658252) (lf 136904298930389) (lf 136904298930389)) (node (lf 3408153) (lf 16443293766) (lf 3408153) (lf 3408153))) (node (node (lf 121506572181645) (lf 918839882200645656) (lf 1071964470836330564) (lf 121506572181645)) (node (lf 15235375299) (lf 954875276826345524) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 1080987064327864416) (lf 1859683) (lf 1859683)) (node (lf 3178833) (lf 11140382728) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335435) (lf 9060171800) (lf 972878684514615316) (lf 1335435)) (node (lf 30239724216359) (lf 1116978477548339228) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062970472097464460) (lf 1080963973643976758) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1974385) (lf 16442900502) (lf 1974385) (lf 1974385))) (node (node (lf 1695889) (lf 136348770959412) (lf 6494001599448057430048) (lf 1695889)) (node (lf 62125695688745) (lf 9150666010240467468316) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 126452293746746) (lf 1761367) (lf 1761367)) (node (lf 2056429) (lf 1130514568553513002) (lf 2056429) (lf 2056429))) (node (node (lf 118209782145171) (lf 963856087935844376) (lf 12349472816) (lf 118209782145171)) (node (lf 1423172670513905692) (lf 1035953265466703912) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 14832738461) (lf 116555346821204) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 1130534362850115672) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 116554273030168) (lf 999917870841004112) (lf 6375858207)) (node (lf 125908377182341) (lf 1080980466318344244) (lf 125908377182341) (lf 125908377182341)) (node (lf 195719848296484) (lf 137998104625160) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490139) (lf 909834881834975240) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074117765) (lf 9060728856) (lf 9932767252) (lf 11074117765)) (node (lf 22542605918217) (lf 963856087936090140) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 1035933474257109050) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 1130525562596212762) (lf 679987) (lf 679987))) (node (node (lf 2214731785) (lf 123154631229498) (lf 111061412429856) (lf 2214731785)) (node (lf 3691421747) (lf 8456142888) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 954868682575216704) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260675) (lf 1130534360165761072) (lf 3260675) (lf 3260675))) (node (node (lf 48930482233353) (lf 8456044568) (lf 999906881764573252) (lf 48930482233353)) (node (lf 105565935550638) (lf 954863182198259764) (lf 105565935550638) (lf 105565935550638)) (node (lf 69825364418639) (lf 1026938369496268886) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309873) (lf 909808493555515400) (lf 3309873) (lf 3309873))) (node (node (lf 53328528777233) (lf 123151745499160) (lf 53328528777233) (lf 53328528777233)) (node (lf 1035941177349128326) (lf 8456454196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 127008828350631) (lf 138003205521416) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359079) (lf 14898937864) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2751602697) (lf 105557411561479) (lf 999900282413105174) (lf 2751602697)) (node (lf 11879620749) (lf 918820091930968092) (lf 11879620749) (lf 11879620749)) (node (lf 1728595) (lf 116554273030202) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 16442982432) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 112159514902604) (lf 12349374500) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 136347495383080) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901719) (lf 1116998269160849472) (lf 8120901719) (lf 8120901719)) (node (lf 3162383) (lf 1130522266477199422) (lf 3162383) (lf 3162383))) (node (node (lf 86871821664394) (lf 864791188308672536) (lf 1071975470918910040) (lf 86871821664394)) (node (lf 106115624272032) (lf 126450682773556) (lf 106115624272032) (lf 106115624272032)) (node (lf 53332689952801) (lf 123153758814298) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211591) (lf 747685501624123400) (lf 3211591) (lf 3211591))) (node (node (lf 1008894837821505680) (lf 1080990361923141656) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1477229061658427400) (lf 136347495776308) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 13355938164155175485482) (lf 1130514566540247052) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3506545) (lf 90169349013516) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 548883) (lf 9059893259) (lf 720657309608706068) (lf 548883)) (node (lf 15235113123) (lf 819740897712701468) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 8265006136212335362102) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291503) (lf 1130491477466808342) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13758472325) (lf 117653515960331) (lf 12349292570) (lf 13758472325)) (node (lf 11879702699) (lf 1116978477548650524) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 1035951066443415610) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 1130512369261789222) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558232961156) (lf 1080990363735162982) (lf 11140726822) (lf 116558232961156)) (node (lf 16644571321) (lf 1008923970718318632) (lf 16644571321) (lf 16644571321)) (node (lf 136354476007638) (lf 1035940071595622476) (lf 136354476007638) (lf 136354476007638)) (node (lf 3195163) (lf 1130522267282505802) (lf 3195163) (lf 3195163))) (node (node (lf 990878240020267148) (lf 1116998268757737496) (lf 111063962566726) (lf 990878240020267148)) (node (lf 5704884293) (lf 1026932871938015284) (lf 5704884293) (lf 5704884293)) (node (lf 7181459491) (lf 1035953267077333092) (lf 7181459491) (lf 7181459491)) (node (lf 3473749) (lf 11811553288) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597603) (lf 112159246352408) (lf 104463537258516) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 7527091322972686172188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465227) (lf 1008906380545622070) (lf 5436465227) (lf 5436465227)) (node (lf 202317723467824) (lf 1130493676758532122) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1302663) (lf 100064886734902) (lf 101165807829024) (lf 1302663)) (node (lf 11216124826914795094032) (lf 3892740136) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 65426780905495) (lf 1117024657037197370) (lf 65426780905495) (lf 65426780905495)) (node (lf 1941725) (lf 16443064362) (lf 1941725) (lf 1941725))) (node (node (lf 963870385950048390) (lf 85769020735512) (lf 122057602613296) (lf 963870385950048390)) (node (lf 69823350956087) (lf 125352782102568) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034767) (lf 8855446078252865290324) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 16846274670) (lf 3309863) (lf 3309863))) (node (node (lf 14966595743) (lf 116555346771992) (lf 122060286967896) (lf 14966595743)) (node (lf 1026937276495052932) (lf 1008923970718318644) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1099008066820260036) (lf 137999446966280) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3375457) (lf 13153894408) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221798021) (lf 85765799510027) (lf 828750302432985110) (lf 13221798021)) (node (lf 1333091880732508168) (lf 1035913683047759900) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1071978770998051014) (lf 105561572507706) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007267) (lf 1130494776672829472) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 9060565050) (lf 122056528871456) (lf 5436088337)) (node (lf 12282388627) (lf 1008906378532012072) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 1008911876761583680) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 138002266783818) (lf 3514795) (lf 3514795))) (node (node (lf 50029725442067) (lf 112155286732824) (lf 972886383511928902) (lf 50029725442067)) (node (lf 105015575691422) (lf 1035927976698888244) (lf 105015575691422) (lf 105015575691422)) (node (lf 105785658228184424395685918) (lf 1008923971389489238) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3506485) (lf 720658405899026440) (lf 3506485) (lf 3506485))) (node (node (lf 87045020344130017658339344) (lf 131948912263192) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5436399685) (lf 1080987063388209204) (lf 5436399685) (lf 5436399685)) (node (lf 1108016365720846534) (lf 138004682096648) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391851) (lf 666609716033650700) (lf 3391851) (lf 3391851)))) (node (node (node (lf 106507) (lf 116557292929064) (lf 882787995705966614) (lf 106507)) (node (lf 96768433094796) (lf 8855355975473992138780) (lf 96768433094796) (lf 96768433094796)) (node (lf 5704933395) (lf 1080980466318344250) (lf 5704933395) (lf 5704933395)) (node (lf 2007253) (lf 1130496975964553252) (lf 2007253) (lf 2007253))) (node (node (lf 12013756563) (lf 117656804606038) (lf 11006509092) (lf 12013756563)) (node (lf 105015777091751) (lf 1008911876090232872) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 954875279644983372) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293455) (lf 1103490773510832196) (lf 3293455) (lf 3293455))) (node (node (lf 2214830107) (lf 100064014286872) (lf 107764890763326) (lf 2214830107)) (node (lf 5033746499) (lf 8456192052) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457250336) (lf 126452293746778) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342663) (lf 909815090625380360) (lf 3342663) (lf 3342663))) (node (node (lf 1008911880453062800) (lf 8456585240) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 50032947060803) (lf 136347898544180) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676941) (lf 1130534357749841932) (lf 15906676941) (lf 15906676941)) (node (lf 3252619) (lf 909828289194442764) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 85763786211339) (lf 90169885884436) (lf 1138821)) (node (lf 55528894308389) (lf 954848888547082268) (lf 55528894308389) (lf 55528894308389)) (node (lf 1495239061920055308) (lf 918834385582129206) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192058063) (lf 1130500273559961622) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 385055) (lf 126450682724363) (lf 891797393983979546) (lf 385055)) (node (lf 11745452199) (lf 9150593952646429409308) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237781) (lf 123153758814266) (lf 121510599237781) (lf 121510599237781)) (node (lf 25233924214) (lf 1130525563401519142) (lf 25233924214) (lf 25233924214))) (node (node (lf 47830433718291) (lf 1117024658043895920) (lf 130853024677926) (lf 47830433718291)) (node (lf 34638576115755) (lf 7114276904) (lf 34638576115755) (lf 34638576115755)) (node (lf 1558297154224275482) (lf 9150666036628746534988) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178785) (lf 138003205521488) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 112156226453528) (lf 8191327255104513048646) (lf 2214846487)) (node (lf 55531042086981) (lf 1117004865827602484) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 1117019159479009382) (lf 15504007363) (lf 15504007363)) (node (lf 3408215) (lf 111063023042568) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409359877) (lf 117653515730955) (lf 891794095449096212) (lf 1409359877)) (node (lf 127005875298467) (lf 8412535038512355262492) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 1080963974583681078) (lf 5302214727) (lf 5302214727)) (node (lf 132507124990128) (lf 138001058578458) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1695903) (lf 1080963975456096310) (lf 7305793446681575456800) (lf 1695903)) (node (lf 16174686383) (lf 117653515960360) (lf 16174686383) (lf 16174686383)) (node (lf 122610110882003) (lf 918839883140268096) (lf 122610110882003) (lf 122610110882003)) (node (lf 1720444884563640382) (lf 1130507971886301232) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 13745439023113) (lf 3489988632) (lf 972881985465417790) (lf 13745439023113)) (node (lf 69823216705567) (lf 131948912394280) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701911) (lf 1026937271729553492) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195179) (lf 882782497342062600) (lf 3195179) (lf 3195179))) (node (node (lf 12819095703) (lf 117653784674328) (lf 12819095703) (lf 12819095703)) (node (lf 6912794691) (lf 1117010363385823284) (lf 6912794691) (lf 6912794691)) (node (lf 1099008066820014244) (lf 138000520839176) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490145) (lf 13288128520) (lf 3490145) (lf 3490145)))) (node (node (node (lf 319495) (lf 85767946993675) (lf 90170020102166) (lf 319495)) (node (lf 10994520702000933650442) (lf 85770363158556) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7583965261) (lf 1008918473160097850) (lf 7583965261) (lf 7583965261)) (node (lf 2023651) (lf 138001058627616) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 131950724382778) (lf 7969741127546529169444) (lf 11879587985)) (node (lf 3557072917) (lf 112155286781992) (lf 3557072917) (lf 3557072917)) (node (lf 1777753) (lf 1026926275271098432) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 138003608961118) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 123151745187864) (lf 972888582535184458) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 100064014286900) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269340878) (lf 1026938371241181270) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178813) (lf 82468740972552) (lf 3178813) (lf 3178813))) (node (node (lf 106113677910173) (lf 1035951066443415576) (lf 106113677910173) (lf 106113677910173)) (node (lf 5436399625) (lf 1080989262411497524) (lf 5436399625) (lf 5436399625)) (node (lf 1108016365720617126) (lf 1130491476795719692) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3285391) (lf 675616915288408076) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155211) (lf 126453166161960) (lf 108861718052886) (lf 1155211)) (node (lf 129754184581260) (lf 8486457122796149047324) (lf 129754184581260) (lf 129754184581260)) (node (lf 14295916739) (lf 1008923970718318650) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 1130511269615927332) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004497941) (lf 1035945568885194763) (lf 828759099599880230) (lf 29139004497941)) (node (lf 135802102669463) (lf 105561572507688) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865689) (lf 963882478899740748) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227925) (lf 1130525565414785092) (lf 3227925) (lf 3227925))) (node (node (lf 2214830101) (lf 117653516009496) (lf 122058542137406) (lf 2214830101)) (node (lf 13356277955) (lf 105559156588596) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212065) (lf 136347898544218) (lf 123710025212065) (lf 123710025212065)) (node (lf 3490121) (lf 10737680392) (lf 3490121) (lf 3490121))) (node (node (lf 2886000675) (lf 85765396955164) (lf 2886000675) (lf 2886000675)) (node (lf 58829979607107) (lf 963870381587251254) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856929895) (lf 1130494775867523092) (lf 62129856929895) (lf 62129856929895)) (node (lf 3449251) (lf 111060070252556) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 5903633724897170210836) (lf 90117)) (node (lf 11476967587) (lf 954848888546983964) (lf 11476967587) (lf 11476967587)) (node (lf 113263389532298) (lf 100062672142390) (lf 113263389532298) (lf 113263389532298)) (node (lf 69826572574767) (lf 1130512368053829652) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9887580933094851559428) (lf 9328607284) (lf 118757322850326) (lf 9887580933094851559428)) (node (lf 7449485359) (lf 963856088204754972) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 123151745499194) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798679) (lf 16845668388) (lf 7986798679) (lf 7986798679))) (node (node (lf 83417800140907063963435012) (lf 9329164378) (lf 999900283486847014) (lf 83417800140907063963435012)) (node (lf 9076626847213796245654) (lf 112157300195368) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 1080976068271882316) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277079) (lf 138001997496390) (lf 3277079) (lf 3277079))) (node (node (lf 88521223348365) (lf 131948912001048) (lf 111063828348996) (lf 88521223348365)) (node (lf 14161600707) (lf 1080969471201902644) (lf 14161600707) (lf 14161600707)) (node (lf 123709958095008) (lf 1080987063388291168) (lf 123709958095008) (lf 123709958095008)) (node (lf 3440973) (lf 91264834125832) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1335431) (lf 9328558104) (lf 882806691967041556) (lf 1335431)) (node (lf 125355399856260) (lf 1035913683047710748) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062970472097464516) (lf 8265105215404137693238) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131957436039342) (lf 137998776270870) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1187975) (lf 131948911951883) (lf 6125057710773940551712) (lf 1187975)) (node (lf 16040583343) (lf 1080949679992946716) (lf 16040583343) (lf 16040583343)) (node (lf 9002984002601856041108) (lf 126450951569466) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905708437688) (lf 1130507971483648042) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 84023517546404981246148614) (lf 864776894657298456) (lf 118758665027626) (lf 84023517546404981246148614)) (node (lf 532533) (lf 1080987063388209192) (lf 532533) (lf 532533)) (node (lf 15101304989) (lf 9150548947436481200212) (lf 15101304989) (lf 15101304989)) (node (lf 3178789) (lf 1130525566756962392) (lf 3178789) (lf 3178789))) (node (node (lf 6375596059) (lf 1117004865827602456) (lf 118760812511306) (lf 6375596059)) (node (lf 125908377247941) (lf 1026937269984591924) (lf 125908377247941) (lf 125908377247941)) (node (lf 195719848542244) (lf 1117024657037197418) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391835) (lf 999903577189629960) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483200005) (lf 126452897726488) (lf 111060607123476) (lf 2483200005)) (node (lf 1035927981531652230) (lf 864776894657544220) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449862223) (lf 105559156588602) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 1130514567479771162) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 117657073008698) (lf 7969885240535582031904) (lf 2214731789)) (node (lf 132504104607889) (lf 7113965608) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610110881943) (lf 918839885556187200) (lf 122610110881943) (lf 122610110881943)) (node (lf 3219847) (lf 1130522265537675312) (lf 3219847) (lf 3219847))) (node (node (lf 18143619751945) (lf 125351036780568) (lf 909834889216999492) (lf 18143619751945)) (node (lf 96114251527134608588390430) (lf 100059450884148) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 52232909938719) (lf 116556689129556) (lf 52232909938719) (lf 52232909938719)) (node (lf 3178801) (lf 720657306387382280) (lf 3178801) (lf 3178801))) (node (node (lf 53328528793629) (lf 1080981565829988376) (lf 53328528793629) (lf 53328528793629)) (node (lf 127008023044291) (lf 7114276916) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400242012121219110) (lf 138001997414408) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457381) (lf 655368) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2751537157) (lf 9060122664) (lf 891813891356016662) (lf 2751537157)) (node (lf 11879669925) (lf 9150449837458353291292) (lf 11879669925) (lf 11879669925)) (node (lf 7583965201) (lf 1117004865827602490) (lf 7583965201) (lf 7583965201)) (node (lf 2056371) (lf 137999447359520) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 1026926274868150279) (lf 855785095276511268) (lf 10134659219)) (node (lf 65424633159703) (lf 125351036928040) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 1080969471202246720) (lf 6510288983) (lf 6510288983)) (node (lf 3244301) (lf 1130512370872401982) (lf 3244301) (lf 3244301))) (node (node (lf 711654513434574986) (lf 136347495333912) (lf 130854232637520) (lf 711654513434574986)) (node (lf 106115288670369) (lf 6040272948) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 1035951066443415642) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 101165404733448) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454621) (lf 1080989262411497496) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973352457) (lf 1117019159478976564) (lf 5973352457) (lf 5973352457)) (node (lf 1630363545429098538) (lf 138001058463756) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3441009) (lf 828750301761896460) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 286727) (lf 3441023) (lf 82473304375316) (lf 286727)) (node (lf 12013854883) (lf 85769020833820) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 7527136373262611120182) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324303) (lf 1130525562193559572) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10537279629) (lf 112155286732811) (lf 7305631313796454940698) (lf 10537279629)) (node (lf 4228243495) (lf 1008892084881145884) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 136347495645242) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130775) (lf 138001058676774) (lf 16712130775) (lf 16712130775))) (node (node (lf 85771907383428) (lf 1080989263955099748) (lf 891803991053746214) (lf 85771907383428)) (node (lf 136352328261814) (lf 1026937269984591912) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117015867454570708) (lf 9150593979034708475980) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3490073) (lf 16845946950) (lf 3490073) (lf 3490073))) (node (node (lf 720662262378037388) (lf 1026926274868150296) (lf 118760409858116) (lf 720662262378037388)) (node (lf 8338874188302428700867) (lf 963882476215304244) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 1117015861346893920) (lf 6913040483) (lf 6913040483)) (node (lf 3375445) (lf 11408850952) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597579) (lf 3892510731) (lf 999900282278887444) (lf 1597579)) (node (lf 56628540153895) (lf 85770363109404) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707854107422429315212) (lf 100064014581814) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856716849) (lf 16845553686) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302667) (lf 8456142859) (lf 91270202834976) (lf 1302667)) (node (lf 62126769446953) (lf 1080949680932519964) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232775720983) (lf 131948912394298) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056413) (lf 138000118448170) (lf 2056413) (lf 2056413))) (node (node (lf 118209782210711) (lf 1008892084880637976) (lf 891809488611885104) (lf 118209782210711)) (node (lf 1564735) (lf 125351439925288) (lf 1564735) (lf 1564735)) (node (lf 1008927826794610844) (lf 1080980466318393428) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3211559) (lf 16846143582) (lf 3211559) (lf 3211559))) (node (node (lf 10805829787) (lf 1008922871206674456) (lf 14496235600) (lf 10805829787)) (node (lf 1026937276964839618) (lf 1117009263874179124) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 130307497681093) (lf 137998641561608) (lf 130307497681093) (lf 130307497681093)) (node (lf 3277151) (lf 107757508788232) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221601413) (lf 85765396856839) (lf 118757188632596) (lf 13221601413)) (node (lf 26940786663433) (lf 85767947239452) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972615) (lf 105560230330426) (lf 14966972615) (lf 14966972615)) (node (lf 1666396739890462770) (lf 16845586458) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473609) (lf 125351036928007) (lf 972865486348484640) (lf 3288473609)) (node (lf 3959857203) (lf 100059450884136) (lf 3959857203) (lf 3959857203)) (node (lf 122609976533143) (lf 105560230543424) (lf 122609976533143) (lf 122609976533143)) (node (lf 3318163) (lf 138001461477438) (lf 3318163) (lf 3318163))) (node (node (lf 10330573011789929414664) (lf 100059182432280) (lf 13154844740) (lf 10330573011789929414664)) (node (lf 105565935550622) (lf 100061598367796) (lf 105565935550622) (lf 105565935550622)) (node (lf 69825364418591) (lf 117654858448982) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326257) (lf 81369229328392) (lf 3326257) (lf 3326257))) (node (node (lf 53330676293661) (lf 125351037190168) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035945575395639430) (lf 1026943867054456884) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805726941351) (lf 138003608223752) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408231) (lf 15972810760) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2751668233) (lf 105557411561483) (lf 12349259798) (lf 2751668233)) (node (lf 15906250917) (lf 8265060165114212745244) (lf 15906250917) (lf 15906250917)) (node (lf 5839167571) (lf 1008922871206674490) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 16845635616) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 1026932871938015243) (lf 7305766427282834440228) (lf 10403111059)) (node (lf 105015777091763) (lf 8456192040) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973401625) (lf 954875277229064268) (lf 5973401625) (lf 5973401625)) (node (lf 3211535) (lf 1130525565012131902) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 954863182198259736) (lf 14899675230) (lf 1286173)) (node (lf 106115624206496) (lf 7114014772) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332287299617) (lf 125352782102618) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227975) (lf 792721498568917000) (lf 3227975) (lf 3227975))) (node (node (lf 1008911880453079196) (lf 126452293746712) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1477229061658411016) (lf 8456585268) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 16175177957) (lf 137998105182220) (lf 16175177957) (lf 16175177957)) (node (lf 3359091) (lf 91268860657676) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548899) (lf 9060024331) (lf 7969714097152671875092) (lf 548899)) (node (lf 1351717) (lf 85765799706652) (lf 1351717) (lf 1351717)) (node (lf 1495239061920104516) (lf 864791191127326774) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 110620845065368920025317422) (lf 1130493676490096662) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13758603405) (lf 117657073008692) (lf 7305793443383040573466) (lf 13758603405)) (node (lf 11879702695) (lf 85770363420700) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530389) (lf 123152416636986) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577650871) (lf 1130514568285077542) (lf 16577650871) (lf 16577650871))) (node (node (lf 954848892909928580) (lf 131950455947370) (lf 8191327237512327004198) (lf 954848892909928580)) (node (lf 4228341803) (lf 1026938369496236072) (lf 4228341803) (lf 4228341803)) (node (lf 136354476007636) (lf 8855473095452583051340) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244315) (lf 1130525565817438282) (lf 3244315) (lf 3244315))) (node (node (lf 990879889489035404) (lf 105561572507672) (lf 972886377069412422) (lf 990879889489035404)) (node (lf 6778626117) (lf 1035940071326974004) (lf 6778626117) (lf 6778626117)) (node (lf 15504023779) (lf 1080989262411546724) (lf 15504023779) (lf 15504023779)) (node (lf 3490133) (lf 104465953177608) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7158066364012550996100) (lf 116557292929048) (lf 7453367392674450538516) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 7822239228152575868956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465223) (lf 8855473083357955145782) (lf 5436465223) (lf 5436465223)) (node (lf 132507192107185) (lf 1130494776270176282) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1433735) (lf 864791188308672523) (lf 972878685319921696) (lf 1433735)) (node (lf 11216124835161333678096) (lf 105557411659816) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 103367511432038939215151174) (lf 131949851967546) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 137455329968348) (lf 16845717546) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 963870386419851398) (lf 1080949679992307736) (lf 882809992917844030) (lf 963870386419851398)) (node (lf 34638576148527) (lf 126450951569448) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701915) (lf 9150593983432754987092) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408169) (lf 693631310173929480) (lf 3408169) (lf 3408169))) (node (node (lf 10671579287) (lf 1080980466318344216) (lf 130856380121176) (lf 10671579287)) (node (lf 1026937276964839556) (lf 1035945568885194804) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1099008066820260004) (lf 137999715434504) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408225) (lf 108857020432392) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1105927) (lf 85771235573788) (lf 720658409120333846) (lf 1105927)) (node (lf 1333091880732491784) (lf 85769020981276) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6510223439) (lf 954875276826345530) (lf 6510223439) (lf 6510223439)) (node (lf 2007251) (lf 1130496975696117792) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 7114014731) (lf 130852622024736) (lf 5436219409)) (node (lf 100067571941522) (lf 1035927976698888232) (lf 100067571941522) (lf 100067571941522)) (node (lf 9076770979996205891734) (lf 8855446067257749012544) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3383707) (lf 16845832272) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 116553870114840) (lf 999907981276201030) (lf 50031738724379)) (node (lf 1581121) (lf 100062672109620) (lf 1581121) (lf 1581121)) (node (lf 105785658223678075989245982) (lf 8855446079352376918102) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522869) (lf 101165136265224) (lf 3522869) (lf 3522869))) (node (node (lf 87046200935750735069642768) (lf 136347495645208) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5973270597) (lf 1117015860944044084) (lf 5973270597) (lf 5973270597)) (node (lf 1108016365720846502) (lf 1130484879725854732) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3441003) (lf 81373255860236) (lf 3441003) (lf 3441003)))) (node (node (node (lf 221195) (lf 117656804573224) (lf 107762206408726) (lf 221195)) (node (lf 129754184630436) (lf 9150503880653881835548) (lf 129754184630436) (lf 129754184630436)) (node (lf 6107619411) (lf 1117009263874179130) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 1130500274499485732) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 1008923973335646294) (lf 118758262374436) (lf 14161240211)) (node (lf 105015777091735) (lf 1026926274868150312) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332377) (lf 963882476483821644) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326223) (lf 1130512371275055172) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 105557411708952) (lf 108864402407486) (lf 15944730714125)) (node (lf 5570617411) (lf 918839882200645684) (lf 5570617411) (lf 5570617411)) (node (lf 12986944728738332016672) (lf 131948912394330) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3408201) (lf 87966299193352) (lf 3408201) (lf 3408201))) (node (node (lf 1335331) (lf 1117024657037197336) (lf 1335331) (lf 1335331)) (node (lf 58829040083011) (lf 864791188308705334) (lf 58829040083011) (lf 58829040083011)) (node (lf 1941733) (lf 1130485979774369812) (lf 1941733) (lf 1941733)) (node (lf 3375481) (lf 101164465651724) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204357) (lf 85771235328024) (lf 91269397528596) (lf 1204357)) (node (lf 10773132748219717271556) (lf 963856087936040988) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 121509793849541) (lf 8265060179407863906358) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192058031) (lf 138001058545686) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 647199) (lf 9060565044) (lf 108861986488346) (lf 647199)) (node (lf 12819226795) (lf 1008892086894460956) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 125351439925306) (lf 119311307415701) (lf 119311307415701)) (node (lf 206716307161176) (lf 16845684774) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 30238650343447) (lf 85764591550488) (lf 972878685991010346) (lf 30238650343447)) (node (lf 34638576050203) (lf 131948912263208) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224209946) (lf 1080976069211586636) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211553) (lf 138003608223824) (lf 3211553) (lf 3211553))) (node (node (lf 4228128799) (lf 1008918473160097816) (lf 118760544075846) (lf 4228128799)) (node (lf 46734412128261) (lf 112158642372660) (lf 46734412128261) (lf 46734412128261)) (node (lf 15504007331) (lf 126452293779558) (lf 15504007331) (lf 15504007331)) (node (lf 3424599) (lf 12348686344) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 6039994379) (lf 7969885233938512265236) (lf 2483101701)) (node (lf 127005875364007) (lf 8486322014807327686684) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989323) (lf 1116992771602710582) (lf 6375989323) (lf 6375989323)) (node (lf 16175186096) (lf 1130507970409906202) (lf 16175186096) (lf 16175186096))) (node (node (lf 1695919) (lf 105557411708939) (lf 7453367399271520305184) (lf 1695919)) (node (lf 132504104607919) (lf 6040223784) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311441748167) (lf 8265060184905422045248) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884563509310) (lf 1130511270421233712) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 48929945346069) (lf 3892641816) (lf 999903583229689918) (lf 48929945346069)) (node (lf 69823216672815) (lf 136347495776296) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701903) (lf 1035944469642133588) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244331) (lf 909804095508938760) (lf 3244331) (lf 3244331))) (node (node (lf 14966579351) (lf 1008923970718318616) (lf 14966579351) (lf 14966579351)) (node (lf 6912860231) (lf 117656200593460) (lf 6912860231) (lf 6912860231)) (node (lf 1892455) (lf 16443179016) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 111056043720712) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 85769020735495) (lf 8191102048734865047574) (lf 581639)) (node (lf 10994736874783047434250) (lf 7527136358968959959068) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436448785) (lf 1026932871938015290) (lf 5436448785) (lf 5436448785)) (node (lf 2023635) (lf 1130507970812559392) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 136347495383051) (lf 91270471270436) (lf 1204243)) (node (lf 1387137825643986964) (lf 116553870164008) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348821) (lf 8855464081656258527296) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260681) (lf 2007224) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 125351036878872) (lf 13557497930) (lf 85232590831888008332066826)) (node (lf 1441187619047604256) (lf 105557411708980) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123160269340830) (lf 1035945570495938646) (lf 123160269340830) (lf 123160269340830)) (node (lf 3309885) (lf 972859988789870600) (lf 3309885) (lf 3309885))) (node (node (lf 123705863954589) (lf 123152416636952) (lf 123705863954589) (lf 123705863954589)) (node (lf 5973270537) (lf 1117018059967332404) (lf 5973270537) (lf 5973270537)) (node (lf 9076870067985174806694) (lf 1130493675819008012) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309935) (lf 82472767504396) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1269899) (lf 9329000488) (lf 909809593470238742) (lf 1269899)) (node (lf 1433647) (lf 954848890023739420) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1035945568885194810) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 1130512369127571492) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190542357) (lf 123154631229530) (lf 7969786164642314584102) (lf 46731190542357)) (node (lf 105015642841239) (lf 954875276826345512) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120967257) (lf 1008918473160212556) (lf 8120967257) (lf 8120967257)) (node (lf 3277077) (lf 16443277380) (lf 3277077) (lf 3277077))) (node (node (lf 2214830093) (lf 6040272920) (lf 891820483728162884) (lf 2214830093)) (node (lf 13624713411) (lf 1008911876090232884) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 8855464099248444571744) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195211) (lf 101166075904008) (lf 3195211) (lf 3195211))) (node (node (lf 3422871587) (lf 819740897712603164) (lf 3422871587) (lf 3422871587)) (node (lf 99739700883462732043010058) (lf 100061598400566) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574827) (lf 1130496974890811412) (lf 69826572574827) (lf 69826572574827)) (node (lf 3473785) (lf 9395896332) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 828744804740546580) (lf 155653)) (node (lf 12013838499) (lf 85767947091996) (lf 12013838499) (lf 12013838499)) (node (lf 112163810721930) (lf 1080963973643714614) (lf 112163810721930) (lf 112163810721930)) (node (lf 69826438324327) (lf 1130514567077117972) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81000833945388945089052676) (lf 105557411659783) (lf 122055857782806) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 8265105201110486532124) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522516036) (lf 125351037190202) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986798647) (lf 1130534359360454692) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980732527781374738436) (lf 1117015861950873696) (lf 12349390886) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 1080976068271767592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 112158642487372) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293463) (lf 1130522267014070342) (lf 3293463) (lf 3293463))) (node (node (lf 121506840682645) (lf 136347495383064) (lf 972885277557784644) (lf 121506840682645)) (node (lf 15235342531) (lf 1116998268757737524) (lf 15235342531) (lf 15235342531)) (node (lf 123709958062240) (lf 123153758896224) (lf 123709958062240) (lf 123709958062240)) (node (lf 3457357) (lf 972868784883023880) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597575) (lf 100064618266648) (lf 891813891221798932) (lf 1597575)) (node (lf 1368103) (lf 85769020932124) (lf 1368103) (lf 1368103)) (node (lf 990904631520952460) (lf 963870384271835190) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080995317645164718) (lf 1130522263792844822) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1302673) (lf 131950724382772) (lf 6493992592248802672672) (lf 1302673)) (node (lf 8781505959783715651750) (lf 1116978477548781596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002017000365523092) (lf 1080990361923141690) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521802424) (lf 1130511270018580522) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84023517546408279848181766) (lf 918820090991050776) (lf 855785096081817648) (lf 84023517546408279848181766)) (node (lf 532509) (lf 1117015860944044072) (lf 532509) (lf 532509)) (node (lf 14832804045) (lf 1026937269984641108) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 16443441240) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 112158642372632) (lf 122059347443786) (lf 4228112407)) (node (lf 117111747289221) (lf 1035944469373550644) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603336999258325028) (lf 136347898544234) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440987) (lf 12751192072) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630683653) (lf 131950455947288) (lf 8781559987581718446100) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 918820090991296540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 1008911876090232890) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 137999044706330) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 6040272907) (lf 108862389141536) (lf 3288473613)) (node (lf 1080969475564880016) (lf 131948911951912) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 135804250415303) (lf 8265096213702441074752) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227907) (lf 1130525564072607792) (lf 3227907) (lf 3227907))) (node (node (lf 48930482233365) (lf 7113867288) (lf 107764488208452) (lf 48930482233365)) (node (lf 96114251522628260181950494) (lf 864791188308672564) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364451407) (lf 1080980467258097748) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244337) (lf 101165002031112) (lf 3244337) (lf 3244337))) (node (node (lf 35736342732825) (lf 1117010363385823256) (lf 35736342732825) (lf 35736342732825)) (node (lf 127008023109831) (lf 131948912263220) (lf 127008023109831) (lf 127008023109831)) (node (lf 13208400238163494748198) (lf 138002265882632) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506533) (lf 999917870841004040) (lf 3506533) (lf 3506533)))) (node (node (node (lf 22541666230281) (lf 100064618266664) (lf 101165136740374) (lf 22541666230281)) (node (lf 11879669901) (lf 864776898818342940) (lf 11879669901) (lf 11879669901)) (node (lf 62128917192721) (lf 112158642372666) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859795) (lf 1130522264463933472) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 105561572507659) (lf 882806693040783396) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 7114014760) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769431) (lf 105561572851776) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260685) (lf 1130514569895690302) (lf 3260685) (lf 3260685))) (node (node (lf 86871888846986) (lf 8456142872) (lf 999917876880851032) (lf 86871888846986)) (node (lf 869299194036617376) (lf 123151745237044) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332690018385) (lf 123152416637018) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506497) (lf 10334978056) (lf 3506497) (lf 3506497))) (node (node (lf 123708011454609) (lf 125352782102552) (lf 123708011454609) (lf 123708011454609)) (node (lf 1477229061658427460) (lf 126452293746740) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1630363545428901930) (lf 1130507969470382092) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3457393) (lf 7305631306099873546252) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286731) (lf 3473791) (lf 84672327663636) (lf 286731)) (node (lf 15235080355) (lf 1080949679992406044) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 7822284278442500816950) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324271) (lf 1130534358286712852) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10537246853) (lf 116553870114827) (lf 882806692369694746) (lf 10537246853)) (node (lf 7449468967) (lf 85769021243420) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522401300) (lf 8456454202) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130743) (lf 1130507971215212582) (lf 16712130743) (lf 16712130743))) (node (node (lf 954848892909928580) (lf 1080989262411497483) (lf 108862791794726) (lf 954848892909928580)) (node (lf 16644513974) (lf 116556688949288) (lf 16644513974) (lf 16644513974)) (node (lf 123159866687700) (lf 1008918475173527628) (lf 123159866687700) (lf 123159866687700)) (node (lf 3522841) (lf 1130534361642156102) (lf 3522841) (lf 3522841))) (node (node (lf 990879889489084564) (lf 105560230330392) (lf 122058944790596) (lf 990879889489084564)) (node (lf 1613893) (lf 112156226453556) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 1035953265735155812) (lf 7181475939) (lf 7181475939)) (node (lf 3391829) (lf 101166881308680) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335443) (lf 105557411430407) (lf 12349243412) (lf 1335443)) (node (lf 56628003266595) (lf 819740897981153308) (lf 56628003266595) (lf 56628003266595)) (node (lf 1062970472097415308) (lf 8486511180285328752694) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 202317723713616) (lf 1130534358420930582) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1433739) (lf 9329164340) (lf 855785095008075808) (lf 1433739)) (node (lf 62125695639569) (lf 1116978477951549468) (lf 62125695639569) (lf 62125695639569)) (node (lf 48934106488855) (lf 136347495776314) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007277) (lf 1130522265135022122) (lf 2007277) (lf 2007277))) (node (node (lf 819742003734659206) (lf 1026906483658555416) (lf 108863462883376) (lf 819742003734659206)) (node (lf 35738356244535) (lf 1080989262411497512) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 8412724220483030745172) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 1130534363252768862) (lf 3227943) (lf 3227943))) (node (node (lf 10805829783) (lf 1026937269984591896) (lf 14898937936) (lf 10805829783)) (node (lf 954875284410613892) (lf 116556688949300) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 125909316706469) (lf 137998775795720) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 972885277557686280) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 85765396856843) (lf 122055723565076) (lf 11074183301)) (node (lf 26940786647049) (lf 1008892084880883740) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714439) (lf 1080969471201902650) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 1130534358689366042) (lf 2023669) (lf 2023669))) (node (node (lf 5435957257) (lf 125351036928011) (lf 10738073632) (lf 5435957257)) (node (lf 3959873587) (lf 864791188308672552) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571270) (lf 105561572720704) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3449251) (lf 134703463465030) (lf 3449251) (lf 3449251))) (node (node (lf 10330573015638421438472) (lf 3892740120) (lf 1071964475802632260) (lf 10330573015638421438472)) (node (lf 105565935485086) (lf 1008906378532012084) (lf 105565935485086) (lf 105565935485086)) (node (lf 105784551419033653416149022) (lf 117656200626262) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391797) (lf 972858889278226440) (lf 3391797) (lf 3391797))) (node (node (lf 53328528744465) (lf 126450683035672) (lf 53328528744465) (lf 53328528744465)) (node (lf 1035945575865442438) (lf 1035951066443415604) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407143297191) (lf 2007048) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424615) (lf 7231790286609372577804) (lf 3424615) (lf 3424615)))) (node (node (node (lf 79790579942186610048679940) (lf 112155286634503) (lf 7305793441184017317910) (lf 79790579942186610048679940)) (node (lf 15906250893) (lf 8486421093999130017820) (lf 15906250893) (lf 15906250893)) (node (lf 6107603027) (lf 1035944469373550650) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 1130534359092019232) (lf 2040053) (lf 2040053))) (node (node (lf 12013723795) (lf 112157300195339) (lf 107763145932836) (lf 12013723795)) (node (lf 101717107957927) (lf 918839882200645672) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882073) (lf 8265096220299510841420) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244303) (lf 16845881406) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 100061598367768) (lf 15973417070) (lf 18143888236565)) (node (lf 106115221553312) (lf 131948912001076) (lf 106115221553312) (lf 106115221553312)) (node (lf 1585320401457315920) (lf 126450951569498) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260743) (lf 101165807435784) (lf 3260743) (lf 3260743))) (node (node (lf 8265006124671624773776) (lf 131948912394264) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1663051) (lf 1117024657037197364) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 1130525561656688652) (lf 16175177933) (lf 16175177933)) (node (lf 3391859) (lf 855785093665898508) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618266635) (lf 8191075026037589147668) (lf 77978150488493595035746308)) (node (lf 29139809902627) (lf 864776894657495068) (lf 29139809902627) (lf 29139809902627)) (node (lf 1495239061920104460) (lf 9150449851752004452406) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 110621361578709332567638062) (lf 1130494776001740822) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7526974222789667537028) (lf 6040223755) (lf 882790194729222170) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 1008892085552283676) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 1080987063388209210) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 137999850012710) (lf 2039929) (lf 2039929))) (node (node (lf 116558702747780) (lf 131948912394251) (lf 118758396592166) (lf 116558702747780)) (node (lf 4228341787) (lf 1035945568885194792) (lf 4228341787) (lf 4228341787)) (node (lf 52232909840411) (lf 1035940072937799756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 16845979722) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 954875276826345496) (lf 999907975236288582) (lf 1302559)) (node (lf 5167947781) (lf 112157300195380) (lf 5167947781) (lf 5167947781)) (node (lf 15369789635) (lf 125352782151780) (lf 15369789635) (lf 15369789635)) (node (lf 3539285) (lf 107764488110088) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1089541) (lf 116557561364504) (lf 882786896194338836) (lf 1089541)) (node (lf 88859811120685952419553286) (lf 819740900128636956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6376005711) (lf 1035927978309894198) (lf 6376005711) (lf 6376005711)) (node (lf 16175186156) (lf 1130496975293464602) (lf 16175186156) (lf 16175186156))) (node (node (lf 1695879) (lf 963870384875814966) (lf 12349341728) (lf 1695879)) (node (lf 91882494649641645491159056) (lf 112155286732840) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511432038939215151126) (lf 136347898544186) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438225983) (lf 1130534359763107882) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7896026205551422750854) (lf 1116978477548142616) (lf 891817192172601406) (lf 7896026205551422750854)) (node (lf 69823216705591) (lf 1080990361923141672) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034719) (lf 1008922873220038740) (lf 53332690034719) (lf 53332690034719)) (node (lf 3457321) (lf 720652908340805640) (lf 3457321) (lf 3457321))) (node (node (lf 12819095707) (lf 1117009263874179096) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 117654858416180) (lf 1630279) (lf 1630279)) (node (lf 1099004218327990436) (lf 137999849668616) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440993) (lf 972886377069330440) (lf 3440993) (lf 3440993)))) (node (node (node (lf 73735) (lf 954848888546885643) (lf 7969714098252183502870) (lf 73735)) (node (lf 1400875) (lf 1080949679992553500) (lf 1400875) (lf 1400875)) (node (lf 7583965263) (lf 963882476215304250) (lf 7583965263) (lf 7583965263)) (node (lf 2007219) (lf 1130500274231050272) (lf 2007219) (lf 2007219))) (node (node (lf 10805715085) (lf 9329000506) (lf 828753601907441700) (lf 10805715085)) (node (lf 3557187621) (lf 100064014286888) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061472918) (lf 9150593972437638709312) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178761) (lf 134704671424600) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 117653515960344) (lf 13289062470) (lf 50031738740763)) (node (lf 4362592305) (lf 1080963973643681844) (lf 4362592305) (lf 4362592305)) (node (lf 123710025162959) (lf 9150593984532266614870) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359031) (lf 882787994900283400) (lf 3359031) (lf 3359031))) (node (node (lf 87046201075363972919820304) (lf 8456454168) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4765294601) (lf 123153758814260) (lf 4765294601) (lf 4765294601)) (node (lf 1071983720075411622) (lf 1130485979237498892) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457387) (lf 7231799293808627335180) (lf 3457387) (lf 3457387)))) (node (node (node (lf 352267) (lf 123154362794024) (lf 891795194960723990) (lf 352267)) (node (lf 129754184630412) (lf 918820094346887196) (lf 129754184630412) (lf 129754184630412)) (node (lf 5839151123) (lf 116556688949306) (lf 5839151123) (lf 5839151123)) (node (lf 8523817079) (lf 138001058660388) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 1008923970718318603) (lf 122056797306916) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 105560230330408) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901717) (lf 8265105227498765598796) (lf 8120901717) (lf 8120901717)) (node (lf 3178773) (lf 138001863278660) (lf 3178773) (lf 3178773))) (node (node (lf 1946378253) (lf 112155286781976) (lf 12751339582) (lf 1946378253)) (node (lf 6644359235) (lf 954868679756480564) (lf 6644359235) (lf 6644359235)) (node (lf 1585320401054597152) (lf 8456585306) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3424585) (lf 972865486348091400) (lf 3424585) (lf 3424585))) (node (node (lf 2617548835) (lf 131949851967512) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 918834384642457654) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941709) (lf 1130488178797658132) (lf 1941709) (lf 1941709)) (node (lf 3408249) (lf 12349177868) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335429) (lf 9060024344) (lf 93468420816916) (lf 1335429)) (node (lf 10773348927598900822020) (lf 85767947190300) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 112713566560397) (lf 8855355989767643299894) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436235982) (lf 1130507970141470742) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 647215) (lf 7113965579) (lf 10335420442) (lf 647215)) (node (lf 16040452267) (lf 1035913683316555804) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 1080989262411497530) (lf 121510330671253) (lf 121510330671253)) (node (lf 25233924184) (lf 1130534359494672422) (lf 25233924184) (lf 25233924184))) (node (node (lf 47832447000599) (lf 85765396856856) (lf 12349423658) (lf 47832447000599)) (node (lf 532539) (lf 136347495645224) (lf 532539) (lf 532539)) (node (lf 1558295504352788506) (lf 1117004866230616140) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244321) (lf 2007120) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 1026932871938015256) (lf 122059079008326) (lf 6375612447)) (node (lf 117111747289283) (lf 963886874261880884) (lf 117111747289283) (lf 117111747289283)) (node (lf 1035953273856082082) (lf 9150666050922397696102) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473751) (lf 118759604551688) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1409392645) (lf 123154362794008) (lf 108861583835156) (lf 1409392645)) (node (lf 819750800901554310) (lf 819740901202378780) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731147) (lf 918839882200645690) (lf 7449731147) (lf 7449731147)) (node (lf 16175169712) (lf 1130511268944838682) (lf 16175169712) (lf 16175169712))) (node (node (lf 7600842271574581133446) (lf 112159514787898) (lf 882793493264105504) (lf 7600842271574581133446)) (node (lf 12953460881) (lf 123151745187880) (lf 12953460881) (lf 12953460881)) (node (lf 119311441748119) (lf 8412634137495366893632) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162371) (lf 1130512369932877872) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768329) (lf 105557411561496) (lf 12752191550) (lf 18143619768329)) (node (lf 69823216672799) (lf 8456585256) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825498701855) (lf 8855473099850629562452) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260715) (lf 76971182751752) (lf 3260715) (lf 3260715))) (node (node (lf 14966841503) (lf 1026938369496236056) (lf 14966841503) (lf 14966841503)) (node (lf 6912925767) (lf 123151745499188) (lf 6912925767) (lf 6912925767)) (node (lf 61029808136231) (lf 16845832200) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375461) (lf 13556596744) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1237127) (lf 1116978478823964700) (lf 91269531746326) (lf 1237127)) (node (lf 10994736881380318601226) (lf 7822284264148849655836) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 62128917192781) (lf 1035940071326974010) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 1130511269347491872) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 8456192011) (lf 828759099465662500) (lf 1543675923)) (node (lf 1499191) (lf 117653516009512) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 1026926276613275712) (lf 5973401685) (lf 5973401685)) (node (lf 3293449) (lf 2056376) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897477251082) (lf 126450682724376) (lf 118759604551760) (lf 85232590957989897477251082)) (node (lf 106115691389105) (lf 112155286782004) (lf 106115691389105) (lf 106115691389105)) (node (lf 123160269275294) (lf 117656200757334) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244351) (lf 999881586956746760) (lf 3244351) (lf 3244351))) (node (node (lf 123708011454623) (lf 1080987063388209176) (lf 123708011454623) (lf 123708011454623)) (node (lf 5973352517) (lf 125352782102580) (lf 5973352517) (lf 5973352517)) (node (lf 61030076801067) (lf 1130494775330652172) (lf 61030076801067) (lf 61030076801067)) (node (lf 3342703) (lf 828747003226963980) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1400971) (lf 131950724382760) (lf 111060741341206) (lf 1400971)) (node (lf 3288719403) (lf 8855392004271011168284) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 117654858416186) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 1130514568150859812) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801155093) (lf 7114276871) (lf 96768163708966) (lf 46732801155093)) (node (lf 105015642742935) (lf 112156226453544) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288921) (lf 1026932871938129996) (lf 6510288921) (lf 6510288921)) (node (lf 3162391) (lf 1130534361507938372) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397525) (lf 123151745237016) (lf 7969885260326791331908) (lf 88521223397525)) (node (lf 14161584323) (lf 1026926274868150324) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961569) (lf 1026943868799320160) (lf 123709890961569) (lf 123709890961569)) (node (lf 3342667) (lf 972867685371379720) (lf 3342667) (lf 3342667))) (node (node (lf 6644097059) (lf 85765799608348) (lf 6644097059) (lf 6644097059)) (node (lf 99740291233317385855918090) (lf 1008906378532044854) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929871) (lf 1130500273425743892) (lf 62129856929871) (lf 62129856929871)) (node (lf 3506553) (lf 118756651761676) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 675621313334919188) (lf 286725)) (node (lf 15235063971) (lf 1008892084880736284) (lf 15235063971) (lf 15235063971)) (node (lf 113263322349706) (lf 1116992771199549494) (lf 113263322349706) (lf 113263322349706)) (node (lf 61030076833871) (lf 134700107169812) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 9887797105876965343236) (lf 105557411659787) (lf 130851950936086) (lf 9887797105876965343236)) (node (lf 4228243499) (lf 9150548916650155622428) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522515988) (lf 7114276922) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986667575) (lf 1130496976098770982) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670547) (lf 123153758814215) (lf 7969849215037097885734) (lf 117108525670547)) (node (lf 136902151184567) (lf 1117004865827602472) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930391) (lf 8412724216084984234060) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326231) (lf 1130525565549002822) (lf 3326231) (lf 3326231))) (node (node (lf 121506840682637) (lf 8456192024) (lf 13153992772) (lf 121506840682637)) (node (lf 14161633475) (lf 105561572507700) (lf 14161633475) (lf 14161633475)) (node (lf 123709823844512) (lf 9150666047623862812768) (lf 123709823844512) (lf 123709823844512)) (node (lf 3490125) (lf 999890383049900040) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1204363) (lf 3892510727) (lf 101165002522644) (lf 1204363)) (node (lf 30239321546787) (lf 1080949679992504348) (lf 30239321546787) (lf 30239321546787)) (node (lf 1062962225558880396) (lf 1008906378532306998) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131407076245678) (lf 1130525562327777302) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433745) (lf 136347495333899) (lf 90170691190816) (lf 1433745)) (node (lf 1450033) (lf 85770363551772) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834291348) (lf 1117019159478976570) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905573990584) (lf 1130512369530224682) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 84023517546408279781031942) (lf 954848888546885656) (lf 972878686393663536) (lf 84023517546408279781031942)) (node (lf 434205) (lf 123153758814248) (lf 434205) (lf 434205)) (node (lf 14832803997) (lf 1035944469373599828) (lf 14832803997) (lf 14832803997)) (node (lf 3227941) (lf 16846094424) (lf 3227941) (lf 3227941))) (node (node (lf 6375596055) (lf 963886874261880856) (lf 130855440597066) (lf 6375596055)) (node (lf 125907840311429) (lf 116555346772020) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603336999258325028) (lf 1117024657439916144) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473755) (lf 891820483057057800) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000375941) (lf 136348502523928) (lf 972858889278717972) (lf 10000375941)) (node (lf 26940786663461) (lf 954848888547131420) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972619) (lf 1026926274868150330) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 1130522264061280282) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 9328869434) (lf 909815091028377632) (lf 5435957261)) (node (lf 1466419) (lf 136347495333928) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 9150539929242110165056) (lf 119311441649815) (lf 119311441649815)) (node (lf 3252619) (lf 16845766704) (lf 3252619) (lf 3252619))) (node (node (lf 48929945329673) (lf 131948911853592) (lf 972885284000301124) (lf 48929945329673)) (node (lf 106115691372719) (lf 918834384642424884) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364451359) (lf 1117009264277127252) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260721) (lf 891794094777597960) (lf 3260721) (lf 3260721))) (node (node (lf 53328528777241) (lf 117656200593432) (lf 53328528777241) (lf 53328528777241)) (node (lf 963883583311200390) (lf 136347495645236) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407143526567) (lf 16844980232) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539301) (lf 14496235528) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1677860873) (lf 3892641799) (lf 972878684648833046) (lf 1677860873)) (node (lf 11476967565) (lf 7822338307344378200092) (lf 11476967565) (lf 11476967565)) (node (lf 101553901350691461298487312) (lf 963886874261880890) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859763) (lf 1130525562998865952) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 963882479503720524) (lf 891813892295540772) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 131948912001064) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348761) (lf 1080969472141819968) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293453) (lf 138001460625470) (lf 3293453) (lf 3293453))) (node (node (lf 85772310036618) (lf 100059450884120) (lf 14497022040) (lf 85772310036618)) (node (lf 106115624272048) (lf 125351036928052) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332690018337) (lf 1080987063388209242) (lf 53332690018337) (lf 53332690018337)) (node (lf 3547567) (lf 738678302235164680) (lf 3547567) (lf 3547567))) (node (node (lf 864779649745649808) (lf 126450951569432) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1477229060987322376) (lf 131948912394292) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1630361895557480490) (lf 1130512367516958732) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3482023) (lf 7453205258689818394636) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 3506559) (lf 828750302298767380) (lf 286739)) (node (lf 12013887651) (lf 85770363011100) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 864791190053584950) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291535) (lf 1130488178931875862) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112710479093893) (lf 116557561364532) (lf 101165405175834) (lf 112710479093893)) (node (lf 7449600047) (lf 1080949679992815644) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237843) (lf 1026943867054456890) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577781975) (lf 1130511269750145062) (lf 16577781975) (lf 16577781975))) (node (node (lf 116558702747794) (lf 126453166194790) (lf 111061815083046) (lf 116558702747794)) (node (lf 136352328261814) (lf 117653784674344) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354006221012) (lf 1026932873683042380) (lf 136354006221012) (lf 136354006221012)) (node (lf 3162395) (lf 138002265931850) (lf 3162395) (lf 3162395))) (node (node (lf 990879889489084556) (lf 1080969471201902616) (lf 130855037943876) (lf 990879889489084556)) (node (lf 5167947843) (lf 1008918473160097844) (lf 5167947843) (lf 5167947843)) (node (lf 7181492323) (lf 8855473108646722584676) (lf 7181492323) (lf 7181492323)) (node (lf 3424597) (lf 972874282441244680) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597587) (lf 105562176487448) (lf 7453340371076686266388) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 7084369465202851627036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 8855446061760190873654) (lf 1695823) (lf 1695823)) (node (lf 202317723713584) (lf 1130491477735243802) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1695883) (lf 100059450884107) (lf 882806692772347936) (lf 1695883)) (node (lf 11215908654132681310224) (lf 100059182432296) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232641372183) (lf 8456585274) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007261) (lf 1130525563669954602) (lf 2007261) (lf 2007261))) (node (node (lf 963857191810515078) (lf 1035913683047514136) (lf 11811815472) (lf 963857191810515078)) (node (lf 69823350956091) (lf 1117018059967332392) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690034775) (lf 1008922871877861460) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 16443621486) (lf 3260711) (lf 3260711))) (node (node (lf 12819112095) (lf 1035944469373550616) (lf 15972810832) (lf 12819112095)) (node (lf 1026932878448541828) (lf 117653784674356) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307497435301) (lf 137999044263944) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342687) (lf 999906875724562440) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221666949) (lf 85771235524636) (lf 130851816718356) (lf 13221666949)) (node (lf 1333088032240467976) (lf 1026906483658801180) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16040845519) (lf 1116998268757737530) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 1130493677161185312) (lf 2056437) (lf 2056437))) (node (node (lf 3288604689) (lf 126450682773515) (lf 118757993938976) (lf 3288604689)) (node (lf 12282388643) (lf 100061598367784) (lf 12282388643) (lf 12282388643)) (node (lf 8191327264458147414166) (lf 8486511185782886891584) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3482023) (lf 138001998348358) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 105557411659800) (lf 108863999836230) (lf 1269787)) (node (lf 864796144030826654) (lf 1026920777309929524) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105785658228184424664121374) (lf 8412724221582542372950) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3473717) (lf 9932275720) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293657) (lf 7114276888) (lf 53330676293657) (lf 53330676293657)) (node (lf 8486466157489704943750) (lf 123152416636980) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 2056200) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457383) (lf 7453151215494289850380) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1138699) (lf 112155286634507) (lf 7453367393773962166294) (lf 1138699)) (node (lf 15906152589) (lf 918820093004709916) (lf 15906152589) (lf 15906152589)) (node (lf 5704933443) (lf 116555346772026) (lf 5704933443) (lf 5704933443)) (node (lf 2007269) (lf 1130494776941264932) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 1080976069815566412) (lf 891802891542118436) (lf 14161207443)) (node (lf 101717107957911) (lf 954868679756480552) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288981) (lf 8855392030659290234956) (lf 6510288981) (lf 6510288981)) (node (lf 3260687) (lf 1130534361105285182) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 1116992771199516696) (lf 7305793463174249873470) (lf 18143888236557)) (node (lf 1597507) (lf 136347495383092) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315872) (lf 1080990361923141722) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293511) (lf 891800691847462920) (lf 3293511) (lf 3293511))) (node (node (lf 1008911880453079184) (lf 136347495776280) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 58829174317131) (lf 131949851967540) (lf 58829174317131) (lf 58829174317131)) (node (lf 1974509) (lf 16845471756) (lf 1974509) (lf 1974509)) (node (lf 3506547) (lf 882806691430170636) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1106053) (lf 85770966892568) (lf 87970862596116) (lf 1106053)) (node (lf 55528088969251) (lf 918820090991247388) (lf 55528088969251) (lf 55528088969251)) (node (lf 1495237412451287052) (lf 864791192469504054) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 110621361578709332299202606) (lf 1130496975025029142) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 253969) (lf 125351036878859) (lf 107762474844186) (lf 253969)) (node (lf 16040468655) (lf 8855446047466539712540) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237829) (lf 1117015860944044090) (lf 121510599237829) (lf 121510599237829)) (node (lf 206716307161176) (lf 1130522264866586662) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1237015) (lf 8456585227) (lf 122056931524646) (lf 1237015)) (node (lf 3959775259) (lf 126450683035688) (lf 3959775259) (lf 3959775259)) (node (lf 1558297154224275530) (lf 112158642618444) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293467) (lf 1130534361910591562) (lf 3293467) (lf 3293467))) (node (node (lf 2214846491) (lf 963882476215304216) (lf 13288210502) (lf 2214846491)) (node (lf 6778691653) (lf 1080976068271767604) (lf 6778691653) (lf 6778691653)) (node (lf 15369789603) (lf 1080989263351119972) (lf 15369789603) (lf 15369789603)) (node (lf 3359063) (lf 108863999754248) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 117656804573208) (lf 107762072190996) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 8264961085922410414108) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 100064014712886) (lf 7449747535) (lf 7449747535)) (node (lf 132507124990128) (lf 1130500273828397082) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1433759) (lf 100064887128118) (lf 104464342564896) (lf 1433759)) (node (lf 12953460911) (lf 116553870114856) (lf 12953460911) (lf 12953460911)) (node (lf 103367511405016791359471638) (lf 7896125303430559924288) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1720444884563640414) (lf 138001058758704) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143619768341) (lf 85770362912792) (lf 104465953325118) (lf 18143619768341)) (node (lf 69823216705583) (lf 126452293746728) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690001999) (lf 8855464092651374805076) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162411) (lf 101164465094664) (lf 3162411) (lf 3162411))) (node (node (lf 14966579355) (lf 116556688949272) (lf 14966579355) (lf 14966579355)) (node (lf 5839052867) (lf 1080981565829988404) (lf 5839052867) (lf 5839052867)) (node (lf 9003074083391570215076) (lf 138000118136840) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473761) (lf 999907975236206600) (lf 3473761) (lf 3473761)))) (node (node (node (lf 188423) (lf 954848892238331932) (lf 87970996813846) (lf 188423)) (node (lf 58827831894059) (lf 1116978477548388380) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510223437) (lf 112156226453562) (lf 6510223437) (lf 6510223437)) (node (lf 2056439) (lf 134702523744288) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 131948912001035) (lf 747687703466000420) (lf 11879456909)) (node (lf 3557187605) (lf 105557411708968) (lf 3557187605) (lf 3557187605)) (node (lf 9076798001593970114710) (lf 1008911878103760960) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 138003206307928) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707987) (lf 6040223768) (lf 111063023091786) (lf 50031738707987)) (node (lf 4362592289) (lf 1116992771199516724) (lf 4362592289) (lf 4362592289)) (node (lf 123710025162911) (lf 1008923972731666518) (lf 123710025162911) (lf 123710025162911)) (node (lf 3424567) (lf 891795194289242120) (lf 3424567) (lf 3424567))) (node (node (lf 87046201075363972919787536) (lf 1026943867054456856) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5973352519) (lf 125351439925300) (lf 5973352519) (lf 5973352519)) (node (lf 1108012517094375590) (lf 1130488178260787212) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506539) (lf 7453160222693544607756) (lf 3506539) (lf 3506539)))) (node (node (node (lf 614411) (lf 126450682626059) (lf 7969885235038023893014) (lf 614411)) (node (lf 129753781928076) (lf 8412670146501176623132) (lf 129753781928076) (lf 129753781928076)) (node (lf 14430150867) (lf 117653784674362) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 1130507971080994852) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 1035945571099918422) (lf 130852890460196) (lf 1220629)) (node (lf 135802102669479) (lf 1116998268757737512) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385241) (lf 8486466156383682871372) (lf 5973385241) (lf 5973385241)) (node (lf 3195157) (lf 1130522266879852612) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 116553870163992) (lf 118760007204926) (lf 18143888187405)) (node (lf 6644392003) (lf 963875879145439284) (lf 6644392003) (lf 6644392003)) (node (lf 123710025212121) (lf 131949851967578) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457353) (lf 999887084514967560) (lf 3457353) (lf 3457353))) (node (node (lf 2885984291) (lf 136347898544152) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 954863182198292534) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 1130491477332590612) (lf 1957999) (lf 1957999)) (node (lf 3424633) (lf 108861046964236) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597573) (lf 2684551179) (lf 96766955749396) (lf 1597573)) (node (lf 15369281699) (lf 1008892084880834588) (lf 15369281699) (lf 15369281699)) (node (lf 121509793800333) (lf 918834387998048310) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957436235950) (lf 1130512368188047382) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 81605370723245044590002182) (lf 9329000500) (lf 118757591285786) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 8855473069064303984668) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406084) (lf 1117018059967332410) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775325369) (lf 1130500274902138922) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84022336846697872777953286) (lf 819740897712504856) (lf 108863060230186) (lf 84022336846697872777953286)) (node (lf 483381) (lf 8456454184) (lf 483381) (lf 483381)) (node (lf 15101305045) (lf 963886874530332756) (lf 15101305045) (lf 15101305045)) (node (lf 3277089) (lf 2056272) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 1035940071326973976) (lf 130855172161606) (lf 2080595991)) (node (lf 125907840311491) (lf 116554273030196) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 1080990362862747750) (lf 1876069) (lf 1876069)) (node (lf 3490135) (lf 122058139484168) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483134469) (lf 123154631229464) (lf 909808493958610964) (lf 2483134469)) (node (lf 1035923583015338118) (lf 8855256896282189807644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 954868679756480570) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 1103490770692259866) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 116553870163979) (lf 107762877497376) (lf 1187857)) (node (lf 16174817457) (lf 125351036878888) (lf 16174817457) (lf 16174817457)) (node (lf 122610110881991) (lf 918839884214009920) (lf 122610110881991) (lf 122610110881991)) (node (lf 3187075) (lf 1130514568956166192) (lf 3187075) (lf 3187075))) (node (node (lf 48930482233367) (lf 116553870016536) (lf 1071961177267748926) (lf 48930482233367)) (node (lf 96111964126363120197550110) (lf 131949851967528) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232909938767) (lf 1035944470984310868) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309867) (lf 9395339272) (lf 3309867) (lf 3309867))) (node (node (lf 8191210140627843104918) (lf 1035945568885194776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217821735768159698950) (lf 125351037190196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 65427854647335) (lf 138001460477960) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391845) (lf 118753162035208) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1368199) (lf 85770362912775) (lf 855785094336987158) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 8412580074508629049372) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7584096337) (lf 112157300195386) (lf 7584096337) (lf 7584096337)) (node (lf 2056419) (lf 1130512368859136032) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 9329164346) (lf 7969786163542802956324) (lf 1812111379)) (node (lf 30239992635415) (lf 6040272936) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 1035933474525855808) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 138004682702958) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897410068490) (lf 7113965592) (lf 122058139484240) (lf 85232590957989897410068490)) (node (lf 106115691389089) (lf 116553870164020) (lf 106115691389089) (lf 106115691389089)) (node (lf 1008928926440472734) (lf 1080981566769725526) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277119) (lf 10066509832) (lf 3277119) (lf 3277119))) (node (node (lf 106113677893777) (lf 1117015860944044056) (lf 106113677893777) (lf 106113677893777)) (node (lf 5436383241) (lf 126450951569460) (lf 5436383241) (lf 5436383241)) (node (lf 61030076604459) (lf 1130496974353940492) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375473) (lf 7305604284502109274124) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1663115) (lf 100059182432267) (lf 999881586957221910) (lf 1663115)) (node (lf 3288719399) (lf 9150539909450900865052) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 1080981565829988410) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 1130525563267301412) (lf 8523800663) (lf 8523800663))) (node (node (lf 46732801187861) (lf 9329000538) (lf 891813892429758502) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 1008918473160097832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769369) (lf 1035940071327088716) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211543) (lf 1130514570432561222) (lf 3211543) (lf 3211543))) (node (node (lf 88521223397517) (lf 125351036928024) (lf 108864805060676) (lf 88521223397517)) (node (lf 15235326147) (lf 1035933474257109044) (lf 15235326147) (lf 15235326147)) (node (lf 123709958095064) (lf 8855473106447699329120) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375437) (lf 11006148616) (lf 3375437) (lf 3375437))) (node (node (lf 3422904355) (lf 864776894657396764) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385788735498) (lf 1026920777309962294) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574823) (lf 138001058529300) (lf 69826572574823) (lf 69826572574823)) (node (lf 3187075) (lf 122055186694156) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p37142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49bc1af80bb06920b749889313128e4c5498bc4371d29251e354819f034e38cc74c927502fa15742bd8df90c723a5c09d8946a62b015c04f92bd024d4c4e254930f0ac23a4474c91f11d26177c58c854116794c460658db4a61b036c070930ca61f12a425785611d314c369348e32a61702e41a84ce1a3e23c0a66fccdf19c217fc67252ad80ee4ab471a809f0dd61bb436186c70e221c040ad81270a2a12a42b08eaea61306640cf8e2ea60f00e403653058cc6195c0d7926f06060d42981ce930b7a3bfa980c8010dc1492e92582b0a5ff0b7492852fd898e15fa97dd1c10f794be678192ef1e35498632592610f794bde2ff85f91ae94bd603a805903f24b5c12d872b25e7200439c52b9a5721cb2978c1e306d94bbe22592c8a5db3a4c6e292d7019647aa975c6e90ffe1b7a974c5fb15414b9e65485fb19454b966b78ca502a62a7a971c43d08823bfa970c6c725bf1bb404f52dd8fe21daa96dc4470ac14b660f98260a5af07e411852d58cc6195c181836d06914b4e1b884af077d4b468e2829b259f00b413052cd8536098275bc2dd1d6e0d22965d28d1ca94b2626585609d6f0d7c75b52c7887a11044facebf23e23af24f6c9e913ea18144f652c5a3e23c1a159c2b3250d4b0e380811ea577036c07092691c694a9672091f11c854a860368005023d4a7e95d809e85670a7c02f929f04024a8414f8f31056606540de81b9036a06bc1b6834905ba4a92960d2bd013d4a8e951809ea57f1fc43804ce199ce338c3028ce0a54b01e494d92a51d6d251e4a289470bf6252295ec70125731fc437652a5a566386c6de80570506032c72c8e39254a04f407092a38dde479408f42b3853e48dc03c929b00be3cc41a68351017a0d4c1b682fd251a4acc95c8eb7050610bc70d8057257a032c04f86e90d7e1d0c95182b2a57b015c21782832562371c04f862b25771bc415986cb0e914ae670d819f1c714ade95b8e49034e383a95bc19f0346389a39bc283055e49343a1800b00ae016c35f8e171c3e1cdc8f8825b256b177c71052b380e601d471a52b181a6032c6e352af9c6e067c70c52ad9c6a067c70b52ab8ffe1bf2936c05724d94aa602b803b019204f4924c06d013e492436a52a7819e034c73152a59c363b6402b8443013d4a8e3158ed2a5430bc411e529f8d520a7c03c929b04e54a763ec8714a46f029406a92369cf339e46d983d51cf54a6e1048260a53316ec1df529786ba0bc41a4529585ba0d4c945529384fe016404f924d0dda0d4c36383490e5a0b74117529186a60b741a4528f833e047a946c17f24e94a2e15791e9045d4a264008710a50f1aa4942c27504f201f414d928384060982940d1f1083a3c3477e83d11e4149fe40086eaa4fb06bc14a8361069949ee38c81d2a4d7038402b926aa4ef033c93b5279869a02f41a9842f24ef074404f92490e3149d603d8164a4e70d24938c351052a0db2920c6630cae017402f8303248149be0d7835f069949b6070809f24d71ba437586ed0d7e1b0c36387190e221c040e9815b0a5e0482934c1b52389499e071812ca4cb1c0c3ec872ea4c7047c03686fd0ffe1b5237bc8010ded498640387eaa3bf01fc8ef525f8d961cc292ed1f109ad496e404925990061f42923d2471e41495e179812ca4ab1cc404f86cb0de1494e179835f0691493e03d924ea4a307e4117524f81d605a2926c2af2497027c3a192498ffe1ba2923c0d3055e1d0c35f86e9013e10c42199242a48b10fc21d92439e1a47c478b5241816202cc1a8523fa4723a1291ec0a5014e0d4291dc29f2473080411e47e589360442367c6cf0fc948de1b6834ca46b19d436986b8a38b01ec0b4434b8cea47121a4c34b016e0d22919c0b9069948c627d845f23fd083633885050d49082e105820d0cd548be243922d8f261a6c368c6d10ff91b4e3698804a45719dc34b52298cea1aea913c7f50e9b200c3a646d38da61fcc34d52258d060ef425952238d1a19b418386a48d4319b435052218cea1a6a90fc2ab0c5d48761038032a4371e3c24352198d021aea3aac8070ea9485e2b6878d10061eca90ac4730a31484e23684868f1f1fe43c7470b8da21c2a908c06b09d63d6a907c78b0f43201c3d0475783c6161a366c6cd0eae0b9a906c4b324171e2c3cbc8070f2d0aee16182bb0179482634384e7240f047425a52058cbe19448e852038cb2194428486a0a4031adc3168805100e1f7a8ffc69723fb15b48fdc7f70ff21ed28fcc4dd23ef11ac24251f5803600bc1d651f381ce042a8f8c07f088a0e0420351ef81c6042a8f6c10b005a088a8f5c2b123d31ca43ff8742a3cf02a405c81e8a3cb1f6438151e3815e02d40194207840a081c33544cf8d1e133c0308445079147860308445078d477e2238406a3bb18d431e8297089e02f28edc5210851476632c866509a1475e21884668ae314cc2b841f18a4210b20f5c1f1014a07aa8eac5f50d651a9e33686a6a3a7195c2688c7c89ab135432d84ce8ab7371428a8dca8ab3156c05c8558a3a314a435951cf87ea17928e6c6990b46472e3fa87bf90061efa329c6610ca617d48e4c5210d65471e1fa851ca38b1a6435c91c38fe64706403880482c703cc0b151bf89f61a728dec67b0d3546ee23c847b006546e629791b788e6145a8dac4e308ae46d2685c45908be342a8dac3bd07c9) (ReplayFast.packedGroup 6 0x47463e86ab0c9e198407b813901fa31bc2508505061a36f235fd347100a1afc9a88e3b1d96045c91d8e0113020c2409b8dbf06c6396a91dcc87195e198407291c5036e3bac2a0853318fa474c6498507061936fe6df8eb88d7f49cc4028c0316d60d249a388d511a248ec9ae86bf13014d763558e391bea0d7c0c68a5301f2260291dc6a9129238e49b18e37247638c41238e3304e60a7c94d523b92924d8c71b923b26ba38ca9b1c35d069120164029361863e2d4a9afc6750d3149ce9398e39035e49f439b5273a4e606d471c535d849636ba9adc13d1b5d36fe03d86a9054e0dac0d58169251a00b413a8dbf04c2092c14c8e8ca69f18547444805863a201418f8b808f47200c3d14805863e4d644028be91136227c32786571c963bb435189490d7e257a402c6810d560c7c5e186990fe6201c4029229064214b42998a25179e078c2c146bfa49e1aac1af835d036a05941a88193054602049a7811b1ba61afc6dc534f9c224d3c0a18daca6b30c7c5f553578ade4d568fd869a8fef1fe43fb53538de2027a9a8ce3b249e3872943d27d250d4d3e9a781b9249e0bcc09680e31be94d3e70789491be54d3670d934ba49e38e29a4c79f0f76203a3c6c8030f194d1e572831f15854d1618f8ae4a6770984751533986a64cec99c8caea687393471b86a91c8a18e43158caaa683140c250533fa676312a99ec35d1c714cee99d832d066a339299dcc37065e304a99cc33118054cde0f1836aa66b19fc29c86baa667338477253319dca10f4777532f836a0d42927c1b3249d4cae03d932aa65b01ec01b80391bca3804995c0e50302059a6e9c13d027237dc9468dd2a653201c4029228a64f38d42ef8e428ab7156c6d7532588ba0fd4787454782aa151c72453238d52113c990c63d0c454c7e0709314a63b09f413f8e86a6370dc400a5309887e10ec98952938a82389a92bc1b905e60d428f5c24d1cdd25260729268928f01740dc9256928b0a8c13f805903f24a4c21786270c4616ec31491eb25ad207e73081991c411b1e9848e0f032e3842361c1951ca6065c0cc8e35249e385a307c0590dde1cbc04f860f046d1afe7988615128e1b0c6e780cf04961afc03e829b04c200b401892690d8e4c44039881f027a383a363c42f086e10f42038f0e8d7f092c36386bf086e10f42208ce11c4204f44a4860b12894c6675491f11d4d1b1e03a881f027a385a35fc24b019e0164141809f0dd21bb435f86c70daa1cb49688e17027a01b44a48945000e181411852d183f24a4a361c61500b23cc414182b30cbe195c36192a71b62092c9688e6123e2176c72f84410b7a21dc5998b370bf6492a968c059050601dc21e809f0dd21bb435f86c70e861cb49688e53262301f414d826103e64a4a968c0590506177c92892d7167a0b742ff834906a60ad2361c1af24de0d7c05381e70d8610dc95dc43d08824ac66708f0e8d870d7c1a482dd24de0a6c05d80ad00b20a0c36183ed23e2101c958802f24d24acc04f86ed0d8e1cb495d824b1b6e216c0fc85bd046d4aee02c9251046a16f475346c386be0d2416e926f0536016414186c31b8a3aa4065824b00ea027c956d2b924a136a63f8872c8d8705ac1af834905ba49bc14d80bb035e251c14180771b524a3495892d1049636b46d780e100b2027c96893150dd6092c25486c31b5e1584388855b02b536a603b816b035e01641418da9013e1bac37686c30d8e1ce438093111c2e4aec956817d26194c4603b828303f2177c12d530d9c2e37ec6db93078272047a6d4c0cb018a36a2968d2b300b2027c37686c70e5a494470b92bb255a3aa2929c247049636ca4a3c1b905e6494c1a4835106a602b405d829b254e493c959805d0d56251c71a8e53025a038c6fd818d1b6e05b4125814312354aa638e8a8d8fe21b624a3d24f128e38bc927805d025a00bc07184071bea36bc721824b0286177c4a24947a49e0174355812d026600bc0718407031a251c35f86d50e324c1c5468dab25a23812546ca8d25514c1e6d88e6125a3092c2ef8ae51632054c5054a8d82da050c0a28dc51b92177c261855b15194aa63658db102da07424a3c05905061ba4394809f087a110442d824b25ae181c3078b3c90b737148f88dc28d97016412593068c2b3cc414182b326221b2c30a805d03720bcc929834906a20d4c05680bb05363a1c096924f1c6639440cb93170d5600bc07184071bf20634749816d0bbe216c546809f0a2a1ba474c86bf0aba1c642b181d48c2b0acc36593111c2a18540ca8199033e39447198737a51a4a1a365c06f00e601d47198e87036a4b4230ac7370566385498680571e624c5c14186a9013e1ba437686f10d7e1b1c36587190e021f6c4a38e87255239440d7926f06be02ec1a482dd262a12a498785611d223a648f88e930bbe18e474a862b0c2a15046b952a9a6324c3402b811f02420b74254834906a6075c2b185591d3212bc29785391d2235d48f885df1d25251e03e829b04c2080c737824d1b691cde1598e151e624c5c14187371d0e01f414d8261260a00b41018e5124d239bc0cc8e3300e64aa46da4737856638549868f31262e0a0c03a8255128e3944067819926360b741a483530e6d4c6e02b807503324c5c04f86ed0d8e1c0408f9319827a36d2989ce9323e23a424a3c07505664c347988283035e)) (q (ReplayFast.packedGroup 6 0x2ac02a932d1cb63bac064813d00da1b5436c86db0ffe1fc43ec86fd0e3a4f2408f81251856036c29c93c6a77306d477693b9016e06ac12493bd276a493c0da86630cae0894182814f0d7e06dc0ca80b900aa4f149d287d9279a06ac0db8e6b27923caa9e6cc2b065e2fea9e5ce6123e2397a9e4c71f0e0606540558055027a047c09280db0a5e4f1e0b3816b03a54ee60d58249277a4ee49e2ce832787098c75953c1813e0d0c37793bf8fb21d7a727ce5304c6393a9dec0c92777033473153b9a76a053c35f81ab036e065405c80b700aa4e943ec87030e3e39ac9d6c1950156015409e811f03a2036c9d653b5836a4ed41708eeca76b06ac0da924f00aa384470e80c905164ed41b593a904960d649db88bb066a23929dbd24f035638440da8e1d06b206dc71393af032a49329dad24f036e389c9d781b51c3a0a2c0d58e110192065405c80ab00aa4ec404f86e90ffe1b7c9d98dd5006e4ed49b28df301ca059c0b580850812100c710840d1c454ed692793b31baa00dc0db8e27275e06d470e828b03563844064819500aa4ec404f86eb10021b0437487ff0daa1b7c0a786bf015601b411383f387e6059c0b5808287e7493c0d58e11017202ac01780db01ca101c00a8df31c420fcc0bb8084a767493c0db8e27275e06d470e828b03563844064819500aa4ec404f86e90ffe1b549958df30072050c036824904d2384a9d8c07500e2385c1328dd4a75f10ec21f8e2123e2387a9d6c16b02cd4eae21d8435087e4cca9d4ceb905c238629d2c28503f201d4377872f013e08dc2dd86070c4e4e929d3c19924ea01ec0b480e50d5607040c980d701b605ac14281f900ea047c37e87030ffe1f6438c86ef0e5e074c04f82370ac601ec0b48021085e181c05e855d052e4e969228f2ca7470a5499753a1a57e1c4a93fc015013e49fc360473f8f5a1cfa739ce731d3e4a0e03e9282a73f07e49cf833f0636392a9cfc75d0ec21fc43d6872d0de208dc04f85bb088649149cec2970c4d4e5e9cb8e4ca737101c73e539980ba06ec261812ea72f0c6c75a5395880e3afa9c9c20304e94e460718946a71f4bac04f538d8dd6027a9c5ce9f06363ae29c4c07d23a5378e0b782691bc54d9609c9364a70f0bc41b55385863e32729c1c31b02b137fe09c8dfea7032a34371537f81c2047a9bec31b04b14dee5dd831f19014de6239852f0a314dde2978d7ca6eb017c6d55373836a4db614a834ca6c311b4242528780ea096235fc64f1c964d849b692870d7d4dc6191831d16d54a1e927807b0cc6195c35481ab238a4a34010928706020c148e9827501b20d8c14982c5017a08fc30c86a90c694d86725807b0d7e06ac8e2928d005a4d829b7d1c501ca064a9b6d24f0cc6195c016820124d20c129b5c147028237ca9b3c31f195d39967328b6aa6c31aa413c827725370a441304e65863a2e0248bc31f0646312a390c31d19c91afe02a8e4b249e01ec32782dd268e198c32b936106a64d9c183936b016e06540da81b7060a4a6c73280650d7e35d448b936d028604f46f993511c4e385c072828702ce0d0c0b587610f5a1bc4390809f0a6207529b6c0551cb6399c729828706861d8491dc7ad0de2027c402c435087610fc6708e608d7f493c40286bf036a06dc05c80b70cae19849b68e5b1cce1ad491d8e6ca6db493c40286bf036a06dc05c80b70cae198409e93511c4e1ad4716923ba476189c2e684d70a214dae72581651cc94da602a80c90332074408f92bf0e39374e3ec873c82cb01ec0b286ab238a03940c98081249e374a9b3ce4b249e01ec32786ab0cc6195c1808949036a05940c980811cca374e6e98df326cb050c70853619c964d844c0831d13194d86927935d9cd604f4715535b8e7e1b9e3d686e6a6b30334722534384d238c29a0c31f14a54a4e93e8e36a4e70c7c4c051d384120a641304e6593020c7c4af49319262257c5d380fb144924c649880f901fa29ea498c9b101fe24c2468c29304791cd63f38734900b201470881491b5920160a0813f1b611afe7128e65027a3722327c64f26c2193c35f833526b1193e6578c8711a220148e98e0f0c9e038c09681ad03763924299923b1925193e40291d31c1e1afc99c933f0d56193c3308df5268239240dd92731926156426184a11c8e31bc2798980a4e723449498c6f24e604ca949c6ab26860634949534383c64a4e9498980a683474c6fa8c87195e1afc99c933f0a5a15042998c7d192648ec4c0927303c631bc949c0fb14a549ce355864f0cc24d0291dc6ab0b05474e40288d5195e1afc99c933f0656493c8e98165016e02e40db81ab1c4e0dac35a8e2d245f0afc31151d3a49e20146438caf0d56474c072817d238a06dc71385330b06324a8e9c805249e1aac327866123a61284917830d269948be6438caf0a0a142463e85592525474e637924f100a37cc5b580fd130136fe23684f9245d1b4636887929b570a4c91c48059806260435f82e111a24ce499f832b268e201471c8e331b560d8c9a18e37054208f46d78201049a38c26d5d35b1c5d20166018981023a31f408b88d5190e32bc330880501ca059c8e2817d036e0da48e9830d0a0e324c03585331b95201640289811bf236fc6fb813d1b5536fe46888d5190e32bc0d5816902ca00b40f1823d192602ec299855d1c1520165b58c031302) (q (ReplayFast.packedGroup 6 0x4dfc9ea87011bba1fc43ae93db1d0e0a1c9e8c31b067d0cce0e08117001a06fc9e88e331d1a05c419953db80aa09941338e891cde0a04126803b055e01b4546874486674f546ee800d1c664b4c09e80c9032a02dc055805503a24f4c38f833306361f64743874704c209941018e891cde4f5e12682aea7ab0034719807325a604f4064819502de074438f87d90dca00dc04153d381c201cc9d28158a5a70d4c6fb82dd06924b4c9e8c2e127a14cee05b80ab03e607e499d53d183824f1608b800d037e3b9c1ec83e3278a3b8c25f8ee8a78b02e405883d907be3b8c7708379078d4ec677193ad87b23b9a9d2c7130e221fc440087010e3604849a1c1d30952158c2ac52d386a637dc16e8349027a3a341968331130d37de1198e9a91eb00dc9694233801a392c0ca8c2b11ea04f4064805500e64dfc37e87030ffe1f6436a86ef0e5e08cc6f08df7006e09240364c2b827a0324125827f24c508ce02a813d032a4dfc38187d90e5e1bf43ff86d5019202e405b8c2b2686498c036828d000e00ec963823326cb16ec313534384924f12969c16f01054b1e75a82631d0930ae02a813d032a4dfc38187d90e7a1cbc3778073019202e405b81f9050a027c11b85bb0c4e096c12c93a50c0e0c6c0de8eee91eb04f4064819500aa23d4039937f0dfa1c0c3ff87d90daa1bbc3978c2b049609246fb82691d0537de0ca80b9016e39cc0fc8285013e08dc96385bb0c4e3b22615c13d0192065405c80b700aa498c036827f050a0a34003803b1ce608cc13285bb0c4e3ad247ac13d019200340ca88f524c609fc1428e3704ca38d247ac00d049609249a18e368b9b0f6474a400d801a0fcc0d581b7249e02e405b938927a21db49d885cc8edb1aac32b866100ea01dc7298ea9263247c425784d70b063aac2b488f48b9b4f449c48c2b07e606ac0db81b5249e065402a876d1d46394c064813d0b9a027c3768df70fe2001496145cda712394c05c80b70d56195c330828f1d6a189c2e685831d56135c7538569095e355c19b8c789bef0fcc0d593891ca604f406493d11856065405580550dd21bb43ff87f10dbe1c0408f80db02ce05ac04193ac8edb0fcc0d581b5249e0654055805527aa1db49b2813d1cb64f5c6fb8287006e039404f81670dd205ac3ff86df01051db69ea8c2b07e606d40ca80550eda0014996811f050e4b023b6d3d527a230ac1f981b5032a02e405b80b1015601549e98167005a00bc06d8407023e1c0c3ec86ef0eda027c1438289047e3b9477785bb0b9a4b4c77153d9850e09f475c53d382d64f441f9814f0d7e06ac0db81b5249e065405c80b700aa1aac32b866127a64f549d6809f050e0a2412b8e5b1dde189c2e685831dce135c77193c98ad212bc63c53ad98560fcc0d5819500aa1ba437686ef0ffe1fc43ec87190e02047c09280dd27ae4f249d681d30a720c7464653d79bb24cac6fb53d583564ef29e9c16b01824f4461583f3036a065405c80b100aa020c37186e10fe2200438086eb024a027c25484af050e0a247718eef0b9a0f329e8d38918560fcc0d581b7036a065405580551dd6399c75780c9027a01d414393d1013e1ba437687ff0fe21b7c380811f01b6001406e81671c1605ac99580831bd94f460db93c71e2647c478384331e353be678991f1080e3c1c1bd83d51df14f1e05c80b7087210f47838f2d277317343134c2b985606dc79553b78bbe3c4a615cc2b00194ed6126924c801b003474d53b3806e00e46ee932b1bf130ae05c80b718564ec62218435087e49149d7c6270b9a3c0a615c1b51dda4e246158eb2a5b30a3c75a4c2b98561dac3f886ed0356065402a8075050e4ef404f52a786b20ad273cc0b9015639f48f8840706f639e291fd389247239c2615cc2b247d4a6605c80b7016202ac77291f1080e3b8c018836f095e4a64122523f85ba02e405b80b1015608f401884071e2930ae9c4814f0d7e30ac2ef8eb2a47302dc058923898570b7461583f2a4770b7405b80b1247d30ae05b80b100aa090c2dd92d31e62173478543f3a49e38aa006c14f0d7e06ac0db81b5249e06540558055276a00347088e1d1c4e032414593af18564ec49d9809f1baa1ba437586ed006e1ffc40087f10dbe1b04396923b0492384c1318e1703f20fca91dc0b70156494411792d91c2d30ae92781b5001a387414581ab1c2203249da86630cae0894182805506d63864125835911664eda006c1ab001a30ac06492a71ca930ae00693b5249e06d43318657044a0c140a786bf035606dc0ca80b9016e0154615824b04923ae47628e551ce64e943ec87030e3e4f249e693ac98574ed40d581b7249e065402a8c2b0516498c9b2813d1bee399c9958dd900e2499491d8730a4cb02dc0559251045e4b64729526380aa4a843d68731045e003c0039262801b4ed40d581b7032a02dc0558055277230ac1459265001a399c09e92a10f5a1cc4928822f25b23aba950c0550dba1c149505265a77230ac14593b50356065402a80c90182376499582651bee394c09c80dd24a2499408f400da77230ac14593b5032a02e405b8055278e1f64377872f045e08d400685bb013e189c9e7c44324894f1e9da93c727924f3a95cd2b904694f3e0d58e6aa78f4ee49da924f036a198c32b8225060a2b3a615d3b5249e06d43318657044a0c140d581b7032a) (ReplayFast.packedGroup 6 0x63c54981c702de4f6c6ed4c278d563a347498e870d6a1454132818f1bba05bc5494c17862a323236cc0b9016e02ac1f6840700620dec1308ea507aa4c62199c4430d7a065402a8073013e1bbc3ec875f000606b40dc865f0cae0ccc8f885db000606e40d68443032a0154039809f0dde1f643af833323e21b640338003035a1aac2c181b90886065402a8073013e1bbc3ec875f066647c49d886b5063632a464c856919c22fe62de8e94945f0f647714333832a183c45983331dc922ce35a831b06ae0d02307c60f1cb51b9e2ef8c868d7b000c0d693bc8c1f398418d85df0a2a321a2a4d2550461000e0018e2a866714540ebc5df062e321a033c003037638aa001c19500aa198c32b81170006075c0338bf906560a2c17083050c1e4f54459854901820ccc0d886bd24ca376439682650fe2394c3ae93d086670b841958117001a06fc37380e105c20a2c05b80ab00aa0ccc18d8a2f045e07cc0fa82611ce639c41348dde945f0654398872d0f5a1fc4382875d024e0d0c29c854104520774613454985c2183c9ea80e100e60a2c1958117001a065402a8c17037e1b9c51781f5045e1cc439687ad0fe21bc4382875d013e049c2a48342982f06c47354c13887a11049e546e7865600340df8ed91d8a0d8c11486e717e522ce00181d700ce2fe417081170cc6195c19583050c1e4f541458055054e032c4598c170d7a37d479646bd85c24f5419581b106d608a435e8c129beb01cc1458df51d5e0c6c5654df5832a02e405b80ab04c200c4203924d087a3c4a60bc05505160b8430780cb11664f540398195248e1ad422193c0916702e405b86270c4616ec3148df50469183e170828b001a065405c8055049609243078e2f0c2a38e471b8e3106c6098c9ac88b3273e38d2307c24904960b841458195017202dc02a8073182e39549de8e4f03f20c6c604833f0eba1d7c3f887d90e5a183c11b93651cd9305e124824b05c20a2c0d88f2b145f02dc199831b1ce639bc1b18229182e054c2998a2f03b63042737cea104c639d2199c33317f537de2ef8ea299bf0a3402a80cb013e1ba437687ff0fe21d0c39682b5046218a42fc85bb19bd37d68f482b49bc709847294c0f836206f472d406780ce2fe60018117016e3bb49828e6a94830c940ad47ed90061fb4325406783ae000c08b800d0cc6195c19582e1060a4f3499c80670c2a1af479546e780e60a2c05b80ab00aa0c6c0a98eaf04c209940f98ded045e030401b80830dce1cc23a4c32f15951af6170828b0d791d1e0fc937c8d7b06c435e86d99cbe0f6473146bd836201cc0ca805523e239841fb8e63019a027c37687f10e021cb49bf806b24c9185672481b11c5d019e170828b001a392c1958117001a14b40df93cd032a01cc0708333065e054c52081db12e230c4297853100ce4c52199c0e100e6065460485450a824c54033896683af000c08b800d017202dc05586630cae19847198e51260a06c41828e8d1d32075c11985151d2647c42038e9109ae00c425782611d0e0c6c5fc8331190108ce9e68227865a0cc464641d7800639440d88e99261202dc08b93051d1a198c32b8305001a38cc0398195017202ac02a81d71d3a188c31482271d0e098401884071d26145411482bf1d12032c140929e8453303c66683351885089e0018e5103623a6405b8117260a3a340068e330cae198418d822718a2310c28a85411d2649746204227816e045c0018e51260a3a3414380b903ae3a74311862903623a6498482271d120d8c7454227801a38cc039819500aa032c94f41d7800639440d88e99016e045c9828e8d0cc6195c182800d1c66198435a81d71d0e0c6c6048c8d0a2a261c749811d23e2135c64041d7800639440d88e99016e045c9828e8d0d6a0a3c984800d1c6601cc0ca80b90156015413080310406101c7378e930a2a333474583631d12032c9da4003a5a60ccc00181d71bee0b749b18e8a83af0ccc96980030382045c05c80b70d523a2496a93210c29000e0de813d019200340ca80b90156015411986bd27be075c38e871f0fe21f6436286d90e021cb43778747000601b41258229044e38dc762807301c2027c00a843b06de4e52001c13d0192065402a8003000a04843a4824b04523b1404f84af086a10ec6708ebe8e9312a405c80b7016201543a48e731d8a0a1496b84af0b760f3475e4749819249aa0ebc6bd037a04f4064819503ae1d2437e87ff0e8637d49358de29beb06f41258de39d8a15a47604749832a032409e81d70d7a06f400680550e92092c71b8ec501c20484297853913a91d260ca80c9027a07440b581d727be1af40de800d00aa37d403980e127ba04843a48de30f5a3b14378827f013e114c78d4df59c6239246f1812101b603746fa93e1809a042a9efc6bd027a0324006819500aa09249ed86d50db21ffc3f886fd0e3a1d140eb93dd24d638da9eec1bd032a03840908de31d8a49ae13f82ae9bc714bc29c8b1e8d7b08cc16e81bd027a03240068195017202c402a93631c723b6403980e11bc639d401d81f527b61b543ff86bd0dfa0054090836f095212bc1e38ece9bc7003471c8073027a03240ca805504c6378c750926b050a027c21a843b087e338476853db80aa092401d806ca7ab00347254333a7aa0ccc11953d586660034969813d0192065402a8e331d1a)))) (q (q (ReplayFast.packedGroup 6 0x385a948cea305123bba66fccdf027a4d0c91f526b827a0744948937e9cf30f541bd8ee084bb003400193892566096412e81f71d0a177c73c52658936144a92ed38924ab0f64755524782720482922c1f704b148fe02a813d024148ee330852d0cae0ed426b8c8d190214542578e20a473000c9c4800d1df31afc9938e4c9dbf177c1ff4ea5801a000c9c48e35032a01540dd8e17027a4dfc9e98e77865a074273ac28725b139c616e823c9cbb11042198f20999704f49e94c1387b23c7a607d2971db129062ef825c86870a1c18d80110026057c1fc825e862f0c5c7634333806208f218bc0b9016e1aa49908333001a000c9c492b3032a015415980670686303c72d8e3b1dde3a8c77581ad0c2a387404f80e10dd6332c40085150e220c5c0af43439482000c9c482b300ce0ccc0068e710c2a0d0c7178e5306d60c6c6288c4b0bbe397230ac43d18250d0e0d8833300060acc9c48067148239c400692b3032a015404f86e90dde1ffc3ec87430ebe0d0c35a86151d5e0c6c19f82dd24724f5c73f4343801a000c9c492b30566019c0ca8055013e1bbc3ec875f14820d0c16e86a9247209ca738c00d00064e24959819500aa39b49cb81b11e5a491404f86e90dde1ffc3ec87430ebe0cfc9eb923a94830154006800306660acc9c4806706aa290272ec0b901561ad473881b11cc247c42038e5f06f60f5472e4e71817202ac77c4c139826110c22081b111e9339e8f88f1294834e249598195181e396c71d8eeb035a4eac70e809f01c21bac4008711199614545204ccb832a4eac04f86ed0fe21dac772929923e20b747718359895e4c52199c003017202dc472862305660ccc1ac8eec8667239400180b9016e188c15981c106d6339c9c480670d520ccc66582730402000c9c4800d272e39340ca80b70162015411e8edf05ba0bd419f8e2d0eba04f40708e558fe24b0a665c00d00064e249598195017202dc05880ab00aa3954926824d199608f491f933f006208042ef939a9997003400193892566065402a8e55013e1bbc3ec875f0dd21ffc38c81c105ba0d0c19f85fb1c96332c18d81531d42074417a935c8667003400193892566065402a8e3b1dde395404f8333249939562fe860119c9393e09e936899cf000c9c480b9016e239431182b300ce07041b5800d032a015472792b3253e339c6268ce30c164e5c7774e4f86b23bbc7278437087a11049994e4f86b2003471d800327124acc0ca80552496027c199c24d0dda39dc19987f12472387438082dd1c5704f49bf4df5a5c63c3421c8f1699bf3bac0dd8e1c91cb1aa431e48058dd2027a199ce771d960bd491c4067a7b20a0475140039d36000c0338f2a8007239405c80b70666189c2dd8003035a00340ca80ab00aa337c4028e2f0192309c6f18261006207cc203854900ee390a6f1d2b31c6a07e42a44c27887610fc952480599be239405c80b70666189c2dd8003035a065402a8073184e378c9dd88050a91378e05b80ab03e607e46f14c2780e6337c61388e5017202dc19986270b76065405580550cbe195c06485d7076a47c46fa81f3001e001c0fc8261263210ec28a809f0dd21bac37686ef0ffe20043f887d90daa1c4439687ab00da057c0ad8235066a071c2a74df58a9210d421d8f0e99bf309c1258249001a392c00181ad1cd60ccc00181ad00ce3b1c05c80b70c4e1aac32f86570bae3a0c2c18f1f23e2098c2b48f151d661454666c31b1905309e00181b91dd9239600181b91d360a2c7764333800606e419986d98db20a341478e8c8db33a741458eee86670ccc79846bd87aa3bf2199c6bd000606e4033800d06663a647758e490db23abc18d88e5087a110447ad2c51e25239636c8eaf03f200347248073032a02e40558055013e1bac400873904be177c77c46d9801a39240398195017202dc05880ab00aa098401881f30406101c73f8f13049210f42a485bb0b7a0f2478343338d7a000c0d681b911ea0dac19988e50db2309c7288e8d1d263a2435a8ccc984f02dc66f8c27049609247394cdf837206b41b580b7015607cc0fa933b04c239cc35a8e531d5233361ac85151999309e221819500aa01cc04f86ef0fb21eac37687f10e5a1ba43ff8743037206b41b58549045e16f416e8df50d6a309c66f8e610a2a08ca6fac5bb0886065405c80b7016202ac7728ee31d463ae428a826100620f3c15884a90bfe154a613c6b519be0d64613823299bf01cc2218ccd19be309e28a8ebe91cb000c0dc81ad06d6110c0068195016e02ac7198e3b1c5e38dc71a86b504960d6413088e503e6337a199c003037206b447a836b088600340ca8075066638cc71d8e2f1c6e07e4125835919bd23d622186bd001a02e405588f50d7e38cc613932723e2101c720837b1bb30f5471e4c27801a065405c80b7016202ac02a826104ca098c01881f31bae38c403882490a9216ec2de83c91c8123d622186bd000606b40dc8195016e02c4055805500e6027c37686ef0fe21f6439687ab06661b6447a8e511cb639847298e4f0d6a145413082490aa600b493284a905ba04c247ac4430d7a065402a8073013e0ccc36c86ef0fb21eac37487ff0daa1b7c00181ad037200346138df50d6a376428a8ea904ca23d46f44df580e63a8c13288f51bc9376635e8003035a06542a785691d560034355826504c6) (q (ReplayFast.packedGroup 6 0x3abc03e91d3053a339c1308e991e2607cc101828b1cfe092401d8f1b00aa03342188549013e16ec375862710021134360931b1e0d0b0e02e86151dde4b0c1518003069a495c28a86ab0d523a9403f84490806101c05e862306f60b0c91b842c9ddf185477782a327593bbe35485151d4a01fc22484030d56101c1bd842d00ba000c05e80d707b23b9c92b92369d4b3b9415192571da1185628a815500e60c6c30a92a500fa474c14e826103e6080c6658ce780fa0a7413080310892101a665c0551dfe3c3c7498e7d089a033421a828b0492189c2dd85488c2b0c6c12c4317853a3aaa12cc515032a01fc224840700620f64755829d04c106561ec8f0e813b3cb42578e2c8007000c006c0cd1e3d000e001800d017202dc609809d1c8247c49dc9238813b304c006800327124acc0ca80b9016e015404e8259035a06bc0d8924519ce027c37588010e221ce43bd8317277218540ad8ea52531185618b91f11996097430a92e284bb38b412e8eee9997385c30ac0e10642057a18bce1f1d4e3b8c12ec0e10636057a12cc09d1826003400193892566065405c80b700aa09640de81bb248a4b1412e861523e20c5c752871110021bac04f92d926620c6c6468c871996182c7364ea582b60574070831b1c390c5e05b80b90006304c0de9245001a4e24959819500aa49b4752809e84bb4b1412c81bd013a304c12e831725aa47c4998831b191a321c30592d2a5ab3c346fa860f886e338218bc25d258a02dc05c8003182609640de92450376027418b800d27124acc0ca8055013e1bac40087110e721dec96a860f23e24b8c070815f06364f12971ce1d1c420d0c76f460f9dc60c6c307425980064e2412c92c5016e02e460992451e620a2418b92971d4109669628003062e304c673809d001a4e24959819500aa027c12c929703723cc4006800327124acc0ca8055013e1bac400877b013a4b8c98491f1266600440708edf1c414cce98492e31cb247c4006800327124acc0ca8055013e1bb43f887010dd620043bd809d1c3648fc25493331dbe3b42999c0b901620dbc1e3530998263b3a971c00327123a8212cc6ef0fb21eac37588010ef61ce438892b3032a09640ae815b00224b8c18d8ee31dde47c476f8ee4a5c71bbc3ec87ab1d46394c7578eb50d6a153c2b48eaa84b3065405280ab02d6096496a92e31dc6396c8f8816d02de3b947008de50bbe011c1fe840901294b8e18d860f191a321c8f886b5276d4b5677792b586361bce96a815e84b33a8c7298eaf1d6a1ad42a781c713a906fe379809e813b304c006800327124acc0ca80b9016e02c40558055013a06b40d781b1258649149528ce70636027c37586ef10021f6438887390ebe4b140df91f104b20ccc95a80e102b14ad618d8cdf1e261ad4192834099bf0c6c52043339c4e145471042599e5a145492141bfa7124a9418d8f0d1e0e145435a8eff068a101c16e8332813b304c0018195017202dc0df81bd037602749228cdf256a18548f893b926620c6c96c8ccb04b14b66716843d1c41332e02a8cca8c2b06ec0de8c13001a000c9c492b3032a015472f8e1f0c2a038409e93a4a56b4e2475393b924d94916922828705123b8c9dc8eeea48b4e247518ea7277239d266fc09d037e06ec0de8c13001a000c9c492b3032a02e405b8055013e1bac40087110e7218548f893b91d4a337c0ac800f01c2097c95a8e2c99bf06fc04e8ea50dda1fc438086e90ffe1c640de852d032a055c18d8cdf1cb53a9637687f10e021ba43ff8719037a000c9c48ea31d4a394a30ace1f1d4e3b8c0709382813b06fc0dd9245258a027412cc6151cd902760019389182649b404e815102a60c5c00692b3032a02e4058805502de4b4c21b843d19c238846f48eff04d239f401d81f704b21cec3f886c50e02005491f836f09520f1a969d243252310c4790526da63210f475a5245837e06f40019389258a4914935ce7525214916962815318260c5c006800327124acc0ca8055013e1bac400873904ba183c8f881711cda2904730460f9cbe05bc6f38269248a39ea12ec00327123aca0dfcc13001a000c9c492b3032a01549528ce70c1e06fc96c8f310512027c37486ed0ffe1fc438c870104ba49b4713926b1ccd49b612e80032712304c952800d0c1e4b64798828919ce4acc0ca851525a647c4730926d1c414b4e609800d00064e2495981951cbe387c936c13d24d90976006800327124acc6098ce7032a0154952860f25b23cc4144809f0dd6200439c815304ba4b4c783425d82a60034001938925660c5c6098ce7032a0154952860f25b23cc4144809f0dda1fc438086eb10021ce428a92e323e239840b78de904d20972971c15102a606543558e5f1c3e48fc29785410b06326296cc317000600340df9297182602e405b93b91d9d183e0018c1319ce4e24952800d2566065402a81b925860c6c143809f0c1e1bac40087110e72056496ac00f04b1339e05c80b725aa4f3c78393c719cd4b569dc8f07086a3c0a307c0032712304c95281b925860a1c18d800d2566065402a809f0dd61bbc40087d90e721d7c962860f1e0e3cb4969d1f114823c4a307d2c3050e0c6c28a92430d6a0d049698e5f23e2183a969c1c5130d4b166098003017202dc785d3b91e154b0e7718eeb23e2145477252a5a6321454757529981c2) (ReplayFast.packedGroup 6 0x3347738ec11dc349f47314e858112055c3068f3105120ccc8f893cf034601cc02a809f0dda1fc47708e8524753a2e9a78e8a9d0b1cb41ec8e84a4773b8c7488e611d793b860ab93cf00e6068c044860d1e620a2402a809f0dda1fc4396833323e23b8491cd1f100060f648f4cee3069a3bce1ae8ece9dc33c0c742c2890006015474a8ee703f216f41a882dd046d18360ab8657066647c432f85db0112068c039831b050e2a8435a8ca90c1a03348f4460d8d6a4f3c02a809f0dde1f643af860d068939e61bd80d70859183635a865723e2197c2ed8ca90c1a16f42e6460d8c1a3a42550d1f11e1a22ce1ec8f208c1b08ac5754089866647c40ab93cf034601cc00186570cc202247988aa127124a94751829f06a20d3415988b305ba0bf41a9927d1c2e135c72980e1095e393c98a815318fa18346404aa181120ccc03f8e85154202ec14d84071cf24b0a768c3d51dc12a8674281571e620ccc00188b315421b64141828d069a3a241ae8e8a954301fc1308031080a102432b91f10cbe176c9e781a300e60154354809f0dd21ffc36f878915563b4420e8265012618e455085331de64b9423391e99d2a16f47814ef38bf617fc97381531539022677980889d0b49549524089811202ec742829123d148de06580cd1d8147a60ab8657066647c432f85db00fe101c1bd84030d7a1ad4550c6ab0d5210b431c80931542054c6578ca90bf232ca35ec6bd1e193a160ab8e851d69022645980891de74e2492e92a49167032c06080cd1d563b041328dea8113055c19586d90cae0ccc8f8865f0bb601fc9e781a300e60154354809f0dd21ffc36f88b30d6a3a141308031080a10240448153195e32a42fc8cb30c7209947688aab806e021a044c40900aa027c37487ff0dbe195c32f85db0d5202247688265012618e4550caab154e17e45504ed19bd60f646f34e858d6a055c32b833323e2197c2ed92a51d0e16f418a8ca8916701fc0398eb504c200c410184051d0a1024940803b010e37c2228c4a902650cce0ab8515279e068c039800300aa3c3c066833304f6027c37787d90ebe114475488b31dca0a7c14a8e931d7e398612592d09167029c05985151e1e3c5c354831b0d6a22cc14992369167145478b86b50636197c32b88b30bb64c0c65444519e1e3c5c354829b05223b9431c8ebf0d6a18ac18a8cb28667145478780cd02ae3c5c9e781a300e6000c02a84511da23aa4144809f0dd61bb440087f10e721c043968ef300be47a4772835105660b7417e927d066638ac73051e99e1e3c5c354831b0d6a237c05e91e901b248de31c8ebf0c5632ca8f4cf0f0d56160c730856919313bce14480031d263bcc7728351069a0b748f44ef39d2607e41448eef80e64df2768c05500fa474c1308e93004600c40f98203051a39f412485490b760f2498144518a2a3c3c06681571e2e4f3c0d18073000601540548451076a3bbc7548289013e1bb437787f10fb21cb43af8ef325860d441a682dd23d23a4c1788ed0a3d30154928824b1da20d7475f4ef38a2a3c5c1448f0f03461aa418d86b506820d4c31a8cb30c560b1475f48b38636068c14486b5068a0b741a083530a2a1aac74988b305c23984199813325fa07ba777c0b5015e055c28a8f17279e068c039800300aa474c1308e93005a07cc101828d1cfa027c12486ed0fe21cb411782dd025a0d4419982e11dc93b6630e8ebb8c52492a752c24b056a47a4928415782ae3caa6f0c35d1db1096602a843f25c2096230ac0cb0182378212cc0550e5a0f547478ebb03f2092c118415782ae0a8414b827b017602b428a81a300e6096430a88e5a3e2101c1bd88e519970f641ef8ef291cb0b0c78148c98496152230ac0551e1e3afc74980cd086a07e4125809f0a921ba42dd87ff0c3a1d0c31482b084b3055c14e851504b1055e00186ab0d52332c311815700fe100c30a840685870f5477a41579996188c0ab82c30a2a000c3558ee51e1e0d34472927d1bd2160c7308569119137a615d835d2481332e0ab82c3199614540d1807300061aac32b8661085e11342248eff1dca3a94787835109ae0ccc91d80cd05ba03842578533262a31e413e858324fa3afa665c515034601cc00186a91996188c6f4807f19ce101c7518025069a0aec31e4de980063b947878ea9069a033421a807d23a63a4c15f8ebf04964c42665c073029e1aac057842f08923b947878ea9019a474c1308e93040639f412493111d7e099493e8de91cc2063c0b789fc8587000c35586a9058601fc2248403080e188c30ac02506f63bbc05e42c385860a1c6658515034601cc02a83331e1e033421a809f0dda1fc439686150c4e16ec1ec8eff27723a4c17081f9046d332e02e80030d561aa4665807f0892100c20380bd0c460dec777d2390859332e28a8f148c2b3c3c22683d91dfd0b0e28a81a300e60b0c673825984b24c62161cea900fa474c130819503e6080c665415782aa054c0ab82c30c2a48dc1518eef1dd548de71380031dde3bac1a8834d05ba0d4c7278e6724de3b6230ac615246e0a8c92bcee707b24b0a91bc6a9246e01fc22484030d56101c1bd842d004a000c31180bd2473035c31e52378c2a1454161815702a6000c1998ee505460d441a682dd06a6393c730926f1da10b0e0ab815505863bbc77582a324ae3b62777c0730636))) (q (ReplayFast.packedGroup 6 0xa942df8f17089e183e15093208b7f378415088b2854b1c8c0a8828700e6068402a809f0dda1fc439686eb10021ce418d80890a5a0a947498ebf03f2092c12f92d70b1e17842df87d11006202435b8aea854b054414380730342015404f86ed0fe21dac37588010e721c4437487ff0e860954195808900060d0c1ec84510c1e15842ae82a509520efc1ed85bb0c3a18a474a8ec11e32092c2bd92a71cc51c8e3918293032a37860a8828700e6068402a809f0dda1fc43b586eb10021ce4388808906860f643074723876a022432f86570e463c5c2278ddb852e332e2eb86268e47054414380730342015404f86ed0fe21dac37588010e721c44044834307b2183c14b8f208c1f000c02a84510ac212a41df85bb0c4e3c82228c44f1e4105460d0808900e605441f684510d7a339c72e860f24851af61f693190b9b10cc75544518006111c2b084a900fe101c1bd836f006247c4195805508a2474c67382610db20a4404f86ed0fe21dac35e85cd0e463a422e6c055077e0f542de8e8e88a30fb492a931882a3332c0a88437087a3c3a0a8cccb051e068404480730006015404f86ed0fe21c040a8938924ba3a9c977844b1c2e158407084a9097e04840a08eac82a3332c14781a1011232cc0a8845101120684147807300aa027c37687f10e0217346d5c00300aa3a44977844b1c2a158407084a9097e04840a08e968b9b0a3c02a809f0dda1fc438086e90ffe1d0c19580030b9a02ec2b084a90e464bbc25f88c904960d5415748c980aa4ea47618e1902820492391c6e90ffe1d0c75e824b051e0ac43158f028b9b01f400186ab0d52098401181f3040609e42e6844b0ac2157405e84bf01aa161a2e6c6e90ffe1d0c391828f1d7a39ec125803b0437086c19182ae88a301f414780730342015404f86ed0fe21cb43b58003076a173474993031d7e092c118823503e6004c16e82e104c20efc71080b308a1173603985cd04b30dc403e8055013e1bb43f8876b000616f41ec83bf0952158405d82611d8207cc464415180fa01cc02a809f0112000c148826304ca098401181f302a2337c12c8efe99bf1aac22585610aba02f425f80d90b0d096637588010d821ba43ff86df00e6015473d8de7007609620a8c07300aa027c37588010d821ba43ff86df19be00ec6d58e931bba0dc40a84dab80aa16f4124854899bf1bac40086c10dd21ffc36f807300aa39f46ed8371006e05460a8808299670a3c03981a100063a1c92a8ea725de112c6598e169997022418b8f1725223ad403e91d31d3a0cac36c81a100e6000c4598f0d25de112c7168cb38ac2038417084a92629328e37687f10e5a3ad403e91d31d3a0cac36c800300aa4b1c148824903ea09841178023005a0b74170812d1c590c5e227831727120a849dc92551d4d0c5e001844f0ac206841a08aa1062e328c97784bf0a8e3a1c7568e9f1c2e05041258ca985c2498a651cc0f1dfe10c47814c0f887210cc7874aa185020a2c744431780060d0422781a100e6015404f86ed0fe21dac396831715423a9c1f8829d26c92a8622785610952068403992ef0a8e3a1c0ab8e168a8f1aa414e932087e301547488ea71d7a01f414e8261049607cc11843178006113c2b084a900aa06541b883bf0b760f6418b86268683113c2b084a90aba068403986ab0cbe195c14b86270bae018497784bf0b0e036405e807d1d523a1c7558e17051610c40abc0e105c24c52044c08902ae47c478383d91e35055e0448157019a3c6a199c5db0b7a328a0abc15701123cb4789843d06663bac1a08eaf0bbe0fc474c8c0f05650fc60ab80891e5a0d047578073029e0fc4762824b167a4b442a38ae487e3000c14a8de106990d06039800300aa01f48e9829b1d3209841a8834d051a07cc10182dd06a639fc124822f0e621ca43d687ff0de21d0c04f82af032e3b1493e8e668667055c0448f2d087a01cc02a81a1051e027c37588010e720ccc9c48cdf1d5d0cce0ab80891e5a10f403981a100aa0a3c04f86eb10021ce474c83331d5e177c18d81f904bd0cce0448e9902ae3cb421e807303420154147809f06663b1412583410c563c6a1a0c28f013e1ba43ff874306aa0ad2199c07d0dd6200436086e90ffe1b7c044807300aa0a4413282611bda07cc01b82599556020c1f8815182a20052044c08902ae0ccc12c834115420acc92b4aa182ae0224199825906820a4c91c875f9dce0d1694b8ed28683068c039831b068a0a4c91b834505260a1c9e78055013e2a8437786b50fb21d7c1a04345868a033479086b515d601944c34345850e09549e78055013e1bbc3ec875f068a2a8435a8341868232cc354863919523b02659d1f10d5218e4659862b07b23af2654ccb305562baa1a2d3cf00aa027c37887ad0fb61bbc3ec875f00be2a8435a834506820b741a98ca900be1aa430b8629058a035c6d58276995316ec121460d81520b1212cc0890666055c3068ca904b2032c0668ee7052a3b0212cc157066602243068ca91e6201fc05d840706f609ec8f893cf034601cc6658295247609642de8e8a99973b449614ca980fe02ec203837b04f6195c8f8865f0bb64f3c0d1807300aa0c6c665809f019a338479086b517f232a2665c27b0cae197c2ed81a30dde1f643af86bd0d6a0d146548ccb15d608ac74a460d8c1a3a14920c0c90196) (q (ReplayFast.packedGroup 6 0x4c0af831b017e12a41e585bb046208dc12482dd066a0cb473782290c2e0d8c22f85831ad102fe0d0842f017602d405781570aa6389c7578f2304c2131c05f415d8dd6200439c8711034201cc9218ca3068605726f3ce991d3a305e35a8c1682bb1bac400877b0e22068421780a9015e0224039924319460fec18d8409081610340ae8efd1be205ac02580948aa71ad42a94ccd81123c1c7488f0d0d6a323418d8ea704c639ec1248b1e8fa3068421780730892113477f8e910516027c37486eb0ffe200436f87110e721dec3a383fb00120d0c3a5cea704ca021c6f34747851601cc2068de704ca1d1c75341558d56160c0448f2d1cda328c2b48ccc817f00b40974089817e49040448e8f02aa3b4c14f9323056505560aa874b0112000c3e8855d0ac202fc6f586ab1d0a3c0a747c1550e9602242968eb71d2e3a3c03980031d2a3b047818de1049647c40cf8f0f087a4b449888eaa9d1f3a5c04480030fa23a3a74bceb70bee1d2c05f8ee31d2e47c49984eb782aa022400187d10aba158405f8f311d6e1dc4769c0bf02aa3b9a75bc6ab11ca37ac742c4bf0b0d05563a587d1017e05543b58f31086e3adc1598eb905063a1275bc0bf0fa2022400185610aba1d2c0aa876b1e6210dc9c484a900e61aac1498eb706a249f416e82fd1cfe3b462c384bf1d4e387c144931e9d6f02fc3e8874b02aa1dac7988437248a3a123b5c0030d520a8445886231dc60d34779863c82ab1d2c04480030fa215742b084a90d561aa43b58f31086e3a5c747863902a23b0c97784bf0b0e4c1414d8eb70c563b440cf81551c2a092c5734ed1886e01cc02a809f0dda1fc43808dab07c6092c9688eac9d6f01cc0a792af1c32038475b93149d871aa431c865f0cae3a4475e85db049618ac59a4e978db23a12747c55d0ac21aac3318657052a49f41a683510b0e0d7426183029d0b1d2c04480030fa2158425480bf00e601545fccee325de12fc70e8ee901c2067c0a08b39813e4af4090476b811202fc3e8875f0ed61dc635482a326411dae3a5808900061f442b080bf1dc612fc1f18ee88ebf000c2ae85610d56239425f858724fa3bb23a5c7d1017e1d7c1ec874b0c1e0acc773460f8d52183a3a5c3d90ebe1f44044807300aa1d2c7988441167205443b587f10dda027c0aa8657076a197c2ed86a91d2a18e42de83328e970f643af87d10ee21d2c21c83d5032a01fc203837b1de91dc674a827f1d811d2e1ec875f0112000c3e88561095202fc02a8ee705460d34311862706a618a42dd8bf91d2a3b041df824b0ee20ad43b1874a97f30dbc1b88ddb1e1d1d7e05f8bf907b21d7a73fc14f032e1b1c72d82fd06a1398e9c48eaa97f30ed43e880bf011201cc02a88e51e6211041ec8bf916721dac3f886ed013e065c6f58ee11cb537ae93e8ee696732ce41b78371032a376e03f840697f30a3474a4b398882000c2b084a900aa2fe41df47d1817e022432f86570d52112c2278f311bb63b8c3e88deb1d7a18e4159862b1d22176c1258b35966a2ce43028b3e9bd7000c05d80bf0112112c8f48ddb817e02242278f310896197c32b86a907b23b9c6ed8ec10c720acc74a85db0b7a092c5998b350bf62cda6edc003017602fc1ec8ee7069a0d747694333a5ce32920a8c283051a3a2205fc0890006054405f80cb018203347608c09063637ac03c83330fa2303c67087d1065614b433186571e063c3c97c8de11d2a018418282e10b7e300c2ef8f208fa3112c78143338112054406480c1019a37ac03c80cb1d82302418d80bf00061f442ae8c0f0666100c731841d0af60a92607c05f052602f23e8c089088e1f42199c3b511ca3c3c79085df066530266f582651d55239632f86571bb51f460a880cd0182032c04484511e1e3b046f582651d560c6c2ef806915c90cce1da865f0cae0ccc74a43f78d5210dc3079242858701fc223840706f60b0a152c3db07aa3bda0a8c08902a2111c03f88e483e301fc203837b004a100c3548293017a035c0f8415182a20c6c0d0808900e6000c02a82a5085e15842548c0f07ee3bfc03092ef097e388478880e10282048438187d90e7a1f444588f17086e3c3a458c2a127711f46710842f050e0cac00186630cae3a4c18281f905c2097c4588c0924c6182c1258f170b7e3afa1fbc08902a20a94607831b08620fdc001842f0ac214b40018f03097e26046f081411e3116fe32f8657052e189c66f85d6854b054414381a1011201cc0018055013e1bac37688010fe21ce438082a50fa216fc77f92ef089638842b080e1095212fc09081411e211f461528151050e01cc0d08055013e1bb43f887010112000c3918561095222cc73e8dab0fa2055c77f92ef1c4139f61508e5d264522ce00187230ac212a402a8f0d116612fc070812102823ca272ec2931e151f4604480030e4615742b185610952054414380730342015404f86ed0fe21c0437588010e721ba43ff8789063614b46d581f904be0fd40ab88b30fa2290430e862923ae378697c8e22948301542dd854904963b1a3e8c2970fa122ce78692ef1c59055e0d0807302ad1f4602a809f0dd21ffc3c48f1f00061c8c2ae85630ac2475c31483e30c463ca425f8f0c8e47112c2278f0c854b0a940a8828700e6068402a809f0dd6200439c81950b7f0c6c143807314810a9604486a90e46) (ReplayFast.packedGroup 6 0x17e46bb415f87b20024001815f05460d441f8860f05e2328a1f8c00907e21dc400182a306a20b740398055089e11347488f07049609fc0d19311013e4ab475343f19d7a11343b8415f87b20024044807300aa24040af93890c1e019c227844d11fe3b8c753809f06361bca0afc3d91202000c1f8815f0342067c47f8ee31ae34b2470e415f87b224041f8800900e601540af8e8d0a8e092c13f8ea303f2352e5208ed882bf0024354863d02bd32ce3f687ca82bf01cc02a83d912020a0404f86eb10021dec38883f10012022430e8cb30636057c6448011001e116452083fb262532ce1ec890107e2188c14e8eb287e3002403980550176113c22688ff1d223b8c145824b013e1bb43f8872d07e216ec75d861e87e33a4402a92d707e1240600480730d523ae475e81a1089a151c4588e9f1d122a840fc8a410c7a187247dc62b03e122ce77285df1ae51dae9c58ec9190e32342fd8c888ebf3b142578e1883e335dc6b986051add05460a88f3082ab4c741428e88817f0c6c56f40098006002414980bf085e05543af93af279e3cc421e81f08ebf05542178439087e07c678d8f0f03e215720aac42f086610dc218815b2486157445881f11dfd02fe0048293000602fc0aa81a11bd639fa1a2cf2103af11347814155817e00241a2815482bb113c78d4155817e00249c4808900aa01cc77389011d5502fe00482930006057405f81a1033e39fc93e88ff1c3a15842658a2e817f05740048293271201cc00186ab017e0cac93e835105ba0bf41ec81550ed63cc40eb85610aba12a476841d780e60154757875f05124b020aac3d9017e0024001829306a20bf416e834d252e49f40ae938901121aac2968cb30b063cc445886231cbe37a42b488fa817f0574004829300be0224039800300aa0f64922809f0dda1fc4380815503ae22cc7988eeb1dc647c466f80bf1dc922ce149938900be022400186e70ac2157445981f112060c6c64388c70bbe337c77f49038952015475384cb097e385c75680e102820482373cf071d5e3cb48f8831b0dce3c4a0ebc8b11cfa3c1a0aac07300aa0574004829307b2491404f93890112240c0aa81d69207057472e800882ab057400482932712017c044814f0006055406c80bd118e240c35a939682ab1bbc3ec87ab0a5a00249c4808902aa1ad4646854f063615a472948e9881a23a20aec00905264e24001815d065649f41a892971cfe0b7417e83d9194632cc798475f80aa1d7c7334cb380e601547508289013e1bb43f887011c364dfc09e8e58994711347674bf99aea359429c8d4a82bb0f640ae81a111fe112c771415d87b200249c48bf9011205740ebcea31dc63cc48f881d71dc90576004938917f249ac0398055013e0f6404486a902ba305c651831b190e32342fd86351911328e757844b1d4d2fe60049389011201cc02a844f089a23fc1ec8ee31d4e240618d8287013e1bce37588010e221ce437948ff8342068c775475f9c56389a3a5c003052a0d341ae927d1cb100260018009052a0d341ae8edc8e8f4ae404f4553850a494205fc07d1bee23fa004cf1f017e00242a9842f086610dc218875f2485154e00480bf00e6000c02a85530ac21d7c25486d907b22fe22a9c44b145d09763b488010ef5002605f8089000600242178433086e10c412e92428013068405f808900e6000c02a86ab001215842ae84a904ba1b6404f86eb0dda20043f887110e721dec38083d90aa622cc6d5806123e24bbc25f815725c6161c65980d900fa0a4405e45538006158425483d91d22055c70f84c307c63c121a0c07f08050976472829700c247c466f83410636231a004c0bf0896113c36c800907b23a42004c0730342015404f86eb10021dec39c86e90ffe1b7c223844b01120f643918eff0e8e0ff41fd85df00121d2a05fc3d902b602fc776415b886a10c447a40bf834202fc1ec808900e6000c02a815b0db2027c37787d90f562404030825d1d323a7435a8c8d1206153c18d85691d0e394414880d9017909768f880730342015404f86eb10021dec04483e31bce154c18d8c8d1ae2068403980890dd62004388831b02be036c030800304ba3ca4263812e8aa71bbc3ec87ab0dd620043bd81a1011201cc2a98ca29bcf018403981a100aa027c37687f10e5a1bac400871101120dbc00880130792057c2dd82370a920cd403589d49ae33b7c6f349018cbe195c7838f0d0bb61ad46b88c8d1aea24042fc831b1aee3a9c1488ccc82b7000c47282970c46189c03091f10b7633340ad8e9b03420224039800300aa0a2c04f86eb10021dec78a8eb307f6103418d8def118e035c05e415b82b63a6a666c07d0fa30b0405e415b8026068403980550516027c2a486eb0492200478a8e830e221ce41a193c2817f0f64044807300aa10bc05f8eeb1dc6068c8f8844d1dca1b64798809f0dd62004388877b0fa200440af832102b51f4676f83fb1d4610341328de4817f10bc1ec808900e601540d087d10db2027c37586ef10021f643bd87ab199a47c40ae80bf0aa60c6c76f8c8d1bcf1ad478945538d561aa42a986b50a9e115c1fd8d052632099421445539e263abc1fd8265081a37b205fc3d900aa02243e8842f00e6068436c809f02ba333400186eb10021c4437787d90f56379c1f186f10f5a1f6c37687f10e5a02d4355836f0022))))) (q (q (q (ReplayFast.packedGroup 6 0x493c0b480771c46135c06d84af1a9a31dc19b83f0862f00242278065089a10bc05a80af001a0a5c00180550346390403a8287249e05a404f8e1f01b603943768e030fe204e4380811f062e0b8474843f1866a4c52161c4af248d056e14b800900061aac0ad81f19c763b9c03d927502d2008407281f1089a28ba0adc00d052e002400186ab0586056c1acce45056b01ec93a8169004203940f8c2b50179056e00682c30012000c35583d902b622c4720807b24ea05a460780e50569056e004815b00f6392a0adc00d058623948f8806107b20a5c31181f1050e01d4004800300aa16fc05e806502b6036404f86e90ffe1e2478a8629001a002435f83f523ae3cac2b48e6a858700242278065089a10bc05a80af03e20a1c03a800300aa027c37687f10e020b0c18b83d91c8a057492781691c46036c0728343895e491c70443178012000c02a8e41249e05a470f802d01b603947018139023e0b7446842c383e201d41438009089e01942178055013e1bac40086c1089a11240578c1300ea002435f800300aa39047488eff02d207e41fc80db01ca005401c8e0283e30a5c00480030d5607c49c48eab1c6a01ec93a816901ca08a460782b581ae03640c94229801238d403d844d07b2068a044c009000638ec751807b011107c614b800303e223943118061199a3aca0f8c297015e113460981a38012000c72080891d4d057e00480031c863aa4044d2cf02d101960d281a91c4e493c72440098012032c0668ec100ca0024064874a80cb002406680c1019602247608ee718120c6c56f8009011201944bd4009801207c205fc0551d49026e75f843b1d89002600480bf02be068c114842f013601cc760860f1d2a092c4a2422983ae3b020d1c1f10346057c21780bf0012022400186630cae3b9c307831b1d2a08a478191f11e1e10ec6f092f905c20c145fd422982be02fc21c843f1e1e0b0c78d4227846608a20d1c1a303e3057c05f92bb1e41068e0af800903463a8c2e6931907da10ec18b8eae834710bc2a3415f801202240af81f103463cc41598151044e0ff402a865f0cae2c7c58c86050bbe17ec58b92ed23e2176a113c1f102be02fc0ebceab0536089a0d1c1f102be02fc004800305460d441a1827d03460b740398e9505fa183c71181d702ba03840cf83588347057c1a1827d000607c4151835105ba0d341a980bf00e6015412592510e621ca43d687ff0de21d0c04f82b5034618a40ae8622868707c4151815f017e089e001835105ba0d341a980551d5601f48e982611d2a07cc125827f251507c605f834300e601540af800903e24e24033809f0dd6200439c87111cc63b9c0448073256907c605f8ee7017e3a5405f834300e6015411386d902be0024044824b0d5218e479083f10b764bdc0f843f1813e1ba43ff87430e8e0b7411982ae868706847734227844e057c05f80891d2a0d0c773422782be02fc74a8eab1dce0a2c03e829d04c206840f9822682bf02fc0048ec0817f002404480030cc6195c0af842f086610dc218815b24860fdc3b889f5017e47c49778ee51d260fc418b40bf886e10cc218924301123a447718eff0496339c05f86bc87e30c14710831b05c22fea1a1c24b017d057e00480890d52057c31c834305663cc41f8862b16360ff61258e8a87e30f64004815f06860acc7988ec302a21aa431c8073029e000c02a8e8907e2027c0d192af25de3b121f8c00300aa1bac37688010fe21dec39683f11d3e01f414d826106a239cc0f982dd049208ba1f8d1f11d7e022403985df07fa11646b9434380121aa40af863907b20224039800300aa0fc43b5854f271249ac45981a1013e1bb43f88701068618ac3798c890dce0c6c48185608687057c2a7938924d601cc02a808907b20024354863907e222cc0d0809f0dd620043bd87390e22053c1a1454f8ed60fc400486a902be18e41ec80890006153c47d81a1033e35c447f48fb82be1b641f8807300aa23ec0af86d900e6015404f86ed0fe21c0437487ff0e860fc400486a90c720f6404489010c561bcc6bb8c89065e0ad41258dab1d3124060af86d901120f6400486a90c720fc42a780610ed63a741f183df1e523bf41bc83c70952131c0ab8e2c8ed70fc400486a902be18e41ec80890ed64e2493588b303422402459cf311dc63a8c31591f1116524060398055013e1bac400877b0e721c449c480090d52057c31c83d90112053c480844b0dce305c1a149019e1a3a9c315831b19111dae1f880090d52057c31c83d90112153c22588ff02be0fc436c807300aa1dac47dcf311d1a18ac464c24b24951dae04483d902be002435486390a9e112c05d80af0ed609840f982271d3a1bcc74c422780e6015404f86ed0fe21cb4044824b249a089c117476b80e6015404f86eb10021dec39c871100121aa40af863907b202240a786e70de60d0e9218eb5272e0d0c644845907f51bce31586b51aed153e32f86571e1a176c47d43f180121aa40af863907b2022403980551d723af4764876b03420a3c03e91d3013e3a2437687f10e021bcc4648ec50d6a0fc42a748c98006158426584a9097e23222a7c1a100e60154147809f0de21eb43ed86ef0fb21eac04486b50a9e117c30b46f3801201f48e98e8904aa0a3c0d0808900e6015405d844b04c239cc76281f304921ad42a483f19aea) (ReplayFast.packedGroup 6 0xec2a7854700f6493c30a8169004203940178aa10b9a1b7412583c90e511b761e48ebc8b9b0574001809b0ac212a401d854f0a8e01ec927861502d20394391829d01b62a8402a85bb0b9a092c38892d700ea07e43988a410f5a1b7438282271c420b840934227807610c411345cd80763b1a04dce9b007605742a7854700f6493c001861502d200840728723053a036c0178aa10136092c38887290792173471086eb1c091ca670f86eb1c0517360fc807500aa16ec52092d708761cc47138e0b0f5a0b8409c92a0813700ec75f8ebd2752386404d8077262a173425483ce8e471aa499047119bf61bac70b45cd9d3e026c0fc8a408a8f2a8400480031c6e390c7208e330196092c2a38561099612fc7078e47034a0b840a092628a8f00242a38e3503f201dc71b824b019601540328e49184e352a2a7c15d0076183c0ae83b50806493c373803b0c2a01ec001816901ca2a842a7829d0b9a3afc378ce931c42381412586eb85c204e493146e78012000c32b8661034a066c0328e110ac215742bd84d28c2b000c06480cb259618522e6c371087201dc550807b000605a407280db249e015404f86e90dd61bb43ff88010fe21b5436087010e5a068c2e686bd9c2a37e498792468b9b01ec001816901ca036c927805503f2005401c8dfd1be6092c1709250834701ec001816901ca493c74f8dfb1c2e068c743454f876a197c32b8cca880700241ec8e4482bb00ec004800300aa02bc05a80bb085e113c226800d00ca05749278169005a036c072826100ce304c75e8eff1c3e380c03b8139013e1ba437687ff0fe21b5438086cb023e39c47484067a7b2019c74f4227801a3a547118e091d82068e09c86ca82bb00240adc44d024739141ec8e408077002435f815b00763cc409185df1dca47c49d84123807602241488ea28077056c00186ab0d5200ec091938905260ad40f8807f0806101c73c8c0e824700ec004800302ba048c03f91f1080e39040178168824705740ad86d90076002435f800300aa198c32b81a300f6493c0b482b5060a008401780db01ca0a441138561095216fc2e685df1d263bfc7108e0503f20b8409c854f024517369278ea91c2e06941fe45bf80aa38b475a8e9d1e1a069417081f907e2153e38187d90e5e08dc2dd83c8844f0a4403d800302d2039406d924f00121afc02a8065044e0ff498c88f51d26388470281f90d6a0b8409c811f0e061f6415c872f187217e411b43fd80f6000c0b480e501b6493c00486bf00aa01dc21e85df1d0e37ec70b813905c2047c38187d90dde027c06480c11ca64a346ef42278012019403d800302d2039406d924f00aa3ad479683f100ea4f3c38187d90dde089c04f41a380121afc00180551c8239347198e4303e2018403b843d00fa098c1328291199a337c7188dd700ca39240fa824901821ad42a485f9167d057601d80090006068c01d800302ba1584254855d076a056c36c80090d7e195c33083fd249e0ad426982910af600342a783d9032a177c755454f8006059492780090d7e01547168eb51d3a39b417093a687fb0ed46fa800900aa39347198e4303e216f41b88263077e38c43b781f504921eb4398823082bb00ec004800302ba068e03f8407005e0dec8e28dd882bb195c0ad865f076a176c36c803b00121afc00186630cc237d41ec83fd249e0ad418284d70522057403a83450bbe4c0c7898e210d6a068a1a2c07b000605a406d924f00120194716809d1d3a0b8498a82278192030411342b58d560ad20f8c0091df100ee0ad80090d7e00ec1fc806503e24e2473a854f068a3aac2ef92b08a9f02d49c483fd249e02bc0018169005a036c1fc842f11a20b740068f1b1c463aac25780752629114670b8e4f1ca50ff60048e4483e3002401d83f900ca02ec057815b00061b640f88e45249e05a401680db01ca0984670800d06b10fe605d80af00121afc0018451088e391478781690bbe00b41308eaa83e3195c0ad865f076a176c01d80090cc23c847228e951e3616f492786b51c46135c0d1c4af1ab5057632b865f076a176c75781f102b900ee21780b5015e056c004800300aa03341ec81a300ca0fe49c48e750076493c0b4802d01b603941fe83ed23e24c6470f8e0300ea04e404f88d10dda0b7472a43fda712002435f8eb31e62177c78a43f980120f640d1806502b61b641fc41a3817602d405780090d7e000c3918cdf088e068c2ef8efe87f3033421780bb015e000c02a803b249e05a401680db01ca09841ac83ed23e24c647488e1f1c0601d4170813925450d6621780090d7e01541ac8075013e1bb43f8870107e2177c7498e21058238121f8c0551c5a38341608e9c86b310bc05d80af00aa057c7438e1700ee0b8404f92bd261900ee066842f00121afc02a8e411c9a47c49938e4304c6099403b8e311bae027c01d840d25d6021a19bc1a51c5a388418bc5df1c2d0b061709306844f39b49468df083e33ad42de8e8682bb3ad47438e170d6a0b8461a415b8012000c355829703e20a5c00480030d5605741ac815d02b6002418b8227052e188c00182c1181d089e14b815d0c46056c00480030cc6195c47280610576089c182924f1c950c5e35586a900f601e403f8dd7085223a4721415d82b6003400480030cae1984057842f0892113c2268065062e0f64722815d1e1e)) (q (ReplayFast.packedGroup 6 0x19c13d834d06a20d4c16e809b00f6493c93a8169260a0c0c0b5802d01b60d74130815508a1026e01d800304f60d340048e3304fe4cf471b40678076000c033807b02d200b4966809b00ca002435f805503363cc412c8441087a4c5c30385fd2632092c976419b813610bc01d80650ee1026e033803b01120a6c04d807500ee3aa204dc0090d7e019401d806701120a6c15182591e62015404f86e90ffe1b540d185df1cc23a4a044c07b000605a406d802d24ea05ac927803b00aa0d341a8930504c20d4c16e816508a201d404f86e90dda1ffc3f887190e02074408f8e1080cf01940048e371c8638cc03384311c89019e12580091c8601dc01d800300aa027c98886ed03e238d43f882a30e5a4bfc1a840658076002400186630cae0a541a6835106ba4d2c181403b8012000c02a803b00ca38ec9a8807b249e05a430a802d005e036c07280671dca47c42038ee3017610bc2248447011209849358eeb00ea069c113809e80cf002403293511c7601ec001816901ca380409c80db004200b401d86150d7e01dc04d8e8d27123a8c03385df1e620a840cd8233034e3bac11ac44f0c1d08ce02a815d013d066e217843911623b8a0aec0550dda1fc43808e71023d026e03b800900ca4d4471d807b000605a40728e01027249d40b5803b0c2a4cb475c86cb0dae2004370809b0332396c773928d1bca1034042409b8076019475c800926a238ec03d800302d2039470081390c2a1b2c36a87ff0dfa1ba413f807701b6015404f8121085e10ec25485611dd5019601d80090006026c8f8815d2712019c0ca806523e201fc1f680090006015432b86a90cc2066c92189f51c824c64065924f02d201d40178407080a10bc2238409013e3c0c31c88f509ae1ba431586f30d6a1ffc6af87890a5e119a0cdc07f000601540cd840302d2185401780db01ca101c2178447044e027c03a80711c2e3abc6ef928d0ed9089e02a86ed0fe21c041ec8e2306863c6a0cdd24f08050656224860e82bb026c8f8800900060574032c065088e15846ed86e706f6493c26182a51c81057601d8aa1013647c403f83ed0012000c0ae89f51c823a44065924f02d2092c072872882bb026c04e91f100fe000c33186570cc2100c9278169060a00bc20383d9088e388c74a8f211e36135c17086b5095e309204ed1f10012000c2248ddb005e0dec8e28e3d07aa390204dc0090d7e026c0ae938903e2493c19b809b02ba4e240f8807b000605a407280db005e00b401d8615249e39d404e805503363bfc7108e051d5204e403a8195013e10bc1fb8f0e832b017c02a86ed0fe21c04090811f09520b740ca419b813605749c481f100f6000c0b480e501b600bc016803b0c2a493c73a809d00aa01dc0cd8233013d066e00486bf27120c5c02f80550dda1fc43808f310bbe3a9c6fd930d02720b7409084a9032b08f405d83c682bb027404d803b0012000c35586a90db2057403d924f02d203940ca81a50336019470c8e2d1c3e3884708844b0ac24a3425f86391c4610a46ea8e250c5610349b589a0832b00ec04d809d0db2057403d800302d2039430a924f032a1bc44fa419581361b6401d809d02ba01ec9278615000605a401680db01ca0ccc3318657060a06541138233887a4a42113c07700f6000c0b480e501b649d40b58615249e015404f86e90dda1ffc3f886df0daa1c041f8822704664ecc70a8df9010604e46ee806d04ce47aa119c07700aa027c37687f10e5a1ba43ff87430dbe002435f824b056249342fc82330a9208d41fa800703ea0b840438e1304ce3752113c0551c3237f41608e88832b01ec001816901ca036c0178021249e0ff42df415d8012000c7268e371c8639047198077087a05740d2806525de383a0aec0cb00aa027c37487ff0e86092c0658009056218ac722409d813600ec00486bf044e4e240f8924f0c2a0cdc0f88e75076a37d404e819500f6000c0b480db249e39d41da80090d7e015432b866100ee0c5c04f86ed0fe21c040ae85610aba12a4269857b02ca048204ec1f100f6000c0b480e501b6493c1da8df500121afc02a833900ee027c37687f10e020c5c16185df013a491c70642c380aa37ec1618eae862f0c5c716433980aa3aa47108e051e2601d409c84af1671096675f8e9f0bbe3b22113c3b5013600ec00486d9044e493c12c806502ba1b9a12cc03b01361b641138615076a37d419c83d9032a3c8474a807704b20ff219cc09b0db200ec113807b249e18540018169005a036c0728333076a37d402a8359013e1bb43f887010d7a026c01d86d9044e493c1ac807b000605a406d8615076a37d41a2833886b3198432b83b509ae197c2ed80771e2e38847899303095e23e21a2c24b076a195c32f85db00aa0d14926924b0b7a4b9c196874686733afc9d48e190ebe01dc98a4333817609841ac4227876a195c32f85db1bea00243548e4d03e238dc7218e330b7a089c31c8e45066618ac19c8d9e844f16f403b80091c6e092c06582591c921ad459b415d87b20fe204dc03b02ba183c2a7815d007600240018547249e026c0d281a900ca1b9c2b084bf1c4a0f8c6f0409b807605742a7854700f6493c001861502d20394391829d01b62a8402a809b0ac212a42e68e871c2a37e474980750272048437e87030ffe1f6436a86ef044e027a2e6c15d0006) (q (ReplayFast.packedGroup 6 0x79a3a3c385070619aa3a1c52108451cf637583ac8e7711dc18b422f9b5208ba0b2c44b02c91ce636a8737886a183a398c04d23dd1cbe955927a817f017405f472d8bda1aca394c31b03420562393c12f005e0ac2392c1d3010a1c6e980871a8e471bac1d8471f8106040c30a86e28e2b4aa40e9471188960ac2387c3af0062088a386c20704451c160908015a3ca0052381c37907591c0601883ae8dfb19b435946fb8c1e49ea37cc71903a91bce13786b28de3149435943f987f21cea377c2dd06111bb61bc83b0830f061c35946eb86fe0df4335415f82e6057a374c5bf0ad91b9e08886e18a4e063a36ec46d072212121fccda907f1057e06f815e8db31cf49df833e80cb01c403244cf899e13420afc28702bd055e14581568d9701348f6415183320542364c199247d1b1e0cc8c2a8d8b01c455546c3850a4bd22adc0030ab501b602a806c82b301cc0ac422f80b208ba043c071010d096e03a825a810701c404143bf80b60efa11bc059046d08c602c8230824f015c093412180ae0482092c0570249047e02b811e87f701dc1fd408580e202121ffc07707fd1b063fc87cc8d7f1fe43cd46bd8ff21dd2352c7f90f811a8e401878088031fc4200464b8fe21c9a30ac7f10df1183e3ff88048c0f1d9c3a945cd8ece1c322dfc7bb0f7116e63dd87a88b6f1eec3cf45b58f761e4a2d9c7bb0f0d16c63dd87788aa71f9c3ea454f8fce1f3a2a4c7e70f09151e3f38776894f1f9c3e14405900e1012252c8070f91128e3b187dc89431d8c3d744038f5a100a24fc7ad0fb5119e3ec87aa88a31f6438f43fd90020ff2217c8010e49101e3f7864a880b1fac32543298eb20ca2201c75b06510056364801488031b1400a43fd8d8200521fcc0590aa50fde0708057251d0fc602f88d0841b1a2c10643cf809a47ca1e6c66f0b6508f602f823c879701fc20043c980fe1012122c05f0489090602f8240847f017c11f424380be090a130c07d04c10f1e33884a086b301841e4412d80ba04b2099c05d026504d602e8134812b01e404a413180ba04c2097c05d025d0d4633785b0868b19bc2dc43438cde16d219cc66f0b6d0cde33884a6866719c425143178ce2127a17ec67109490b0e33686a2858319b4352416380f6058a0b0c07b02c1059e03d8166856b01841e542b380c20f32158c061078d0a9603e929a84f7000c42d425f8d121a8212cc38123c1095e0018dca846b000c6e442338006371a114c0031b85089e0018dc083e7000c6da41f1800636ca0ebc0031b59068e38e81d0833706b402e9266832b032c365415f80ea068418d815f02b105a60d8857b03d1059603083ce82bf097c6e9871482bb1eb43b0415b8ec61df20aac7ff0e1d054606e8137023d048e0018dbc81b708648e640bf835a02f204fc0031b6102760018dd08133000c6dc40978dde027a044c3630611019e0018dae80cb4e3c043403b80063712006c0031b6d00266e78003800600ec0068009053e0d341a8835305ba0bf4032806724fa1b1c04484470569019e0328009013a00ea032c03b0012000c14f835105e20d3403280670e6e0db2033c06500760024001829f06a20bf416e834d06a64e2493e82b5013202242278f3080cb00ec0048003053e0d4417e9389001a1b1c95b81f124fa08d2004c03b0006019403f8009249e05a401784070176111c1a68351260a0d4c16e80888013002403291f10245019601d800300ce01ec0b4802d259a019c001924f00ca00ec04b8f310e6e026204dc7d90df5026600680090d7e1b0c2ef881e812f00ec001924f00ca0a8c1a68351260a0d4c16e8089089e1dc2044c07b000605a406d927502d6493c00680891c9e069c73340899c220674713406780ca003404b80990076002400180551c6638dc125806700fa0a6c130834d06a207cc94a40678012003404b80990076000c0f88e3505460d341a8835305ba02fc314815b0c45003601d8067001a022404d809d832a0aca04dc03b00ce00340448003053e0d4417e82dd069a0d4c9c4807f24fa026c93a816902ba0ad40b580db089211441448f308137000c01d800d01360226033807f0006019404e8169005e101c05d842f08920544044409d80ce01948f8803b0012015432f86571c66390471b824b04fe027479885db088216f46f188772621019e006803b00ce000c14f835105fa0bc41a6938900be05540af807b24ea0594159836d03be02f4763827d0452075a0b2c15f00f6000c0b480db24ea05ac01d894906a20b741a6835300121afc355927d056a059422881930512095c798897b089e024c15f858312ea260c992897c82bf00ec001834d00121afc0f88e3504fa095c71b927d245e39147178e0f0d56195c330844f089a392426b8583279239020aac03b00ce000c14f835105e20d3402f805502aa01ec93a81691292036c0ae836d03be02f4217819b013e01d403b815e833700ec001829f06a20bc416e80550dda1fc4380819b1bfe047a0cdc03b00060a7c1a882f100124d320aec07b000605a406d802d24ea05ac01d829f06a20bf416e834d06a64e2402f805524fa0ad40b28451015210bc03a9279013e057470841558076019c001809b853e0d4417880091c71019e01d86630cae019c04d924f0c2a4dcc9d1835d0605026e06580c9007600249498e2e80cf00ec00186630cae) (ReplayFast.packedGroup 6 0x380e010801702223f244178139209920be02e9084905301747ae82e11f45209644c87b08047136405a80b1107a21240118801104a0b0c345855f10520cac4174829a2760cd4414482f8dd24862011c83d1092136400b80230d3e380c7028825060e20bc1118e0f1bf2210c33e86e90d7538164248e050d02005c01182231bf217cc421856d0f62470435b85f70bfe18dc4224e058d020b74030805f0ada1ec48e086b70bee17644218e050bfe2112701ce0310391ba6374880e9c23091c7c84e0f865e20a2438c13d0286401a431c863103a008400b8871022203f48244e0d9bf20ec2705c06b1f853826410831f1051381615f83089c07017c7e19111049243c2700c06b1ed937fe42183bd106d219640e8873023a21926fec24b049243726fdc2491f8537e6030805f1bef164c2eb4df580c23e5c12490e69be724443e746f18bda1bc26f8c0f101ce06326f7c111021637b62938316928b478c1ac4741889a0d6238bc0b9015207ba361c37b0795003e105823c800b0c6c38b8159000a003c36147178e2e4a7439f86e51dde001c04146c384fa2512093c19f01c2049a1c4c3890cd508de14282368c27013c1d744a380b616f403b85df03f21b0c12d874125e6128c9c682ad0c2537ae1918b6c9bd3063c3ba80e52389379e22483890795076e0ed8dd494ef379c6f4892d01fa29da6f4c0f901fe26b26f3c95b144203ec5d14de58fea1efc2d04de388ee1a4c3354de18d1a1a826efc397091a1e443ca84a70c0e169c6eec64705b537661cb8dd78b1a16826eac5230b05374e1c985a090fb21f425385a30c7e191c34c922705b521f63a787fb05b6190c34c45b98a6616e432286410bc2496c35b45b98a6616e443e4dd184320b6c3a78751094e16d42d18645090d2446277890f872e1f9a45cc5b30f8922de2fd83b38b1a0ecc2f0487d8a66145a43dc5f90b1e178243cc5f5012609d2310c0ad005208f466688530c4222e443e8dcb122118866668853116e21e405780ad10f618842fc916c916f333442980af015a01fc03e88b7223a456c310890f0bbe45b245bc0ad199a214c0578621015a00a411e8dcb116e45b26e7c6a50fc522de2fc88b69b9708ac8824dc981ee0b6a6e3c0fb1b3d1c6e115871a9b8b11643164dc39b863f642058fd49b87103420790709b831a241614dbd8a0e30e26dcd1c10d7136de2038db58b6a12126d9c5eb0d6536c6294842890a7214c1864daf844609da6d6c07900fa09d413885f31995333603c807d057e3332441c07900f6220a30bc51f0a061f6224fc617093e4d4a6d5c335069533862c685a29107148c0f1818e90a7214c373800906c619b444185270d6600640148ce1196717cc111488380f2009c00c807d00f604440c888578d6209d2427c3f50a2d20d627992129037206c427882301fe20d2427c0fb01f2223a40dc81b109e03f442b4853910632cc42948838642220a6cfc46b09c2121a6b8c687023a138407d84b52416121a6a5c6070f291b9e03c8027003201ec373818a99c301e403e807b04e209dc1b18cdf8d62063a666c5ef04e9332e00c802904451b36366880a99670c7c4274ca3804e02ac0964c398d160b02441c327110530ae14c8209047d309e585839315f5083e10782110cd50ffe3d187b30add0dc603a827d26a5097621c8371077e09741ff456b8af6157a2b3c5670ad63f02612c0d9036202f260bd14707be4572609c44d0565303e7fa803d2059302699487f2967f16a459cd1cb0d3128be02e8a2e966f16342d34b1b80a21c8a58cc40d08163f32520ca41061d2aae3178aa18d9e1fea520c68b035e07bc2838309058128be03084d493eb103404248f9827223e24a4c04d02212516041935b250d240e0cf80e102b124069c0808291ff0a7c11e48fb80ae2ce247cc0dd02e6067c0ac93a1024123d60fb928691d31664472c6910cd523460d980eb0269233e25f87f188960aca305c4450fe104960cc92c1024916e62dc880f0f4e154c2fd85e10c7e1ada2a2c5450c161ada459c5290126064a458c81f0a721e2c44cd1c10d6d21de5238325187d216e2c585a2903f11ac26d8486900f16fc40748058a3e1aca401c51f062d200634682c2822b03940b0410f822a006c08747ff8bf61ae23fcc6570d651fc61c083588767168435287d287570eac00f83b28fdf012c20e837b07591fae299856e8fcf1e343df85a10c8a12123eec66f0d651f6e34984d6866711dc199437d8cca0f341a8805106fa0eb23ecc477078d1f561d183388bcb17ec2f247d183c60da23e7c7b30ad91f362cb80328a3714cc28d47c980e601dc3c3846d24361e923e1c29b06991f060e785748f77165c2ca80328f730ae43e841db83c2076c05e47af857e0daa3d6c899063e233a3d5c5490f4d1ea615f86388f2701dc03887928f3f01dc03a87888f371fdc3e9479388ba10523c4c58d0bcd1e1e236851c8f0b0a6c997478180f2035405e477d86f20ac238dccb30b8507460e8871b01051dee02580948ef301341114777807a015c061877702a24aac36f477782ee020a3bac52303251dc67f3841121751dbe3b78f7101823f9a3b7c0c901863cea3b6c5f508551dae041871b03a51d9e0d9812c823f0694170811e8ec703940d5817d02c11d862be86b28ebf1674335475b8a4a1d6633886b28ea7149c359474b835e)))) (q (q (ReplayFast.packedGroup 6 0x75e29680b50162018402e80250042198432b81d71bb6471426b84af0ab623c2477caa10c591c5609e871500d90dce73f83df06e623ba73fc373021a01848bf4e7d8bd620562c983508fcb1fec34e401180a6032409e8811108e2054008884886e70f641ea9187021b043401080170fca0dcc8244e7b883e21021b9c37307b23d3a1b9c061207a0dcc0864e559bca0f92479c1230d65154638384a10aa11b46334865d09ad159e33c869a83fb1b44242410d91e607f40308e55021a39ec73185669cf702c4051818503d1043601080170a46147c08648f383fa39ec73180610a5a28bc02e8fb31f6a3d5c2b284ab0afe23ca73dc90b1cd939e611a86b28023004491a4e7580121aca739c0611ce308a43594e5580c23954738903b07c640e2738c3db07b2411a72ac0611caa3d1a737c3e3229d398e4858e629cd73c041ef8ef08acf0dd42968a2f00c201747b78fb50ace3d5c25588f283fb39ac73781fd121539be0fe8e6b1cdb01841ba481d903a43ba654c1a5195139ae0fe80611ccf3ee4731cfc707ae3f0a604cc0926bd398629083ac904317bc359445384fe07d4032808707761b8c6d4823085c7009400b86710cde0ec20fec45305c620840fe8fc107a20dcc7d741fd85c607f422988210aee39841e88e631f62126c2ec4e638012008400b8759022139862298fc29c073eec2078f3c9043244c229c4d903fa0b8c030805f00ba39841ef83d51c06140c2849195221641d42bd90c1019204f40cc8847106e19e434b87f50fe61d348e0879708a6212435d828b1952092416d88209cc30b8c701849b230e01841ec917e8bb3009400b83b10be20eb21b9c49b1c050b7e38a93da83fb1764171837303fa0b7c01192651cbf3ec41e88fc283fb0dcc0fe890b87b2242a0fec1fd1f8d39761ec918490eb21d47da437386e6244e0308fb890eb45f41ef919283fb176401181fc86eb465c1f1919a86e7176416f42e392263d3c1ec904885bf20f4035887483fb20f4280890483f707f40fd8404802316f414692df25ba0efc008837506e64c5417182df0d2e10143f94e559e9a0f5c7a545d98ac61762728c74f0e6a093a722c69d108d38962c983cc9c23199432c84d2923338447c445d98bb224626f2c5b10ff924660ab8fc292170f6c8d545d982ae1764477c061232d17660ab83d5230e0f6c01185d924ca055c8d545d982ae41222eac5d90cb2175245ac0b1014607ba2d2d061027a42ba0abc02300c222d40ab8f9707c638948a885a524ca4092470c4a90a15169645a806102ae3e5c02e906302720f8c8a880230b4a1442420c4210d65190e321908b02e63f92321c17702da3f7a0abc1571ca20f8c45a802300c214448cd44538c92190c25941579ca20f7c1f188b508a6115c230845f0046018402e84a9108224640ab88e124ca41b409e90b882af391401180b10146018402f805d004a005c0f481ef02fa06141af88ef1caa19c4359890b075e41b4884916f02ae424a477c66f0d6617c42f588ee9233210472888b500c2017448c813920f1246645a891380c240f2485c5ed12262464485858d1bca1a7272ac061004a005c28983b122f9210672885a587be0f8c45a84570046018442388310d3a1fd43fd87f30f7e153c8e085a51082466c8bf83a30a2516962d288431caa17dc4248e5b8cea1ada2d2c6770b1617142d2881d8492207272ac06100be1a3c2ed8e538b121682092c2e105160492728c061116a3ee2727c5f5012610b245ac02308be393c48c83d70d3a1ff42df83d107b23f1c71c8fb124ca22d47a74e4f87b20f5c0118fc70a260f5c1ec8fc707a23ec424b8e4b1b9a39143594e4b804a005c2f685eb075d392619792289c8f02c401091d102c1205602982e1051620540924e45816a02c42ae82569c7b38f479a81731ec138f60bb816d1e6522d645a81370add38ee2df856e9c2b02c405181ef1c2938e602e8f5e9c4301ac1de8fb8922717b448940238046388405a80b10ab938de15f863c9c6317ac1a84e2f8b161682716c2bf06d938ae41e88b508ae17b44184e1580ba3852713c11d1ea538961ec83df2281388e346830705853886030919d1c3f0f647e44e1d8be61aca70cc0fd091930e61ec919891c3018402e83d920ee04f486148b5907a117c42244ad859212b2439c24704923e3a431c32b060912b62c5885b0d0a4982160c2c109d613f447942c1907a138c41b40238582008c25688298d161a82256c0b50162157a160c0232352017483f8023058212b40a084e3107912b6030805d1f8a3d742568fb685830174011806109aa0b04479886310e63f1441488e1106e02c405181cf03de3dda414c05d1eba0c1c41b88b5027e20a41af8f7690e7008c02e806109aa20dc035887291ef188c2ec486380ba018426a805f22263e1c82d8141106d0b06011886300ba018426a805f22ca454c8349103095a0b04344868d11ee22d4115887290c702d40588c390abd20be7ce813f1ea5008e0118863105d38567098e151e8a017470bc1371ea5385602e8f6d1c27384c09e81432009384e807813920a1383e7ac81371e95380e01080170221219609e908090c702d4058855f0a0a382c431482f804602c4051805d1c0614148af882f03de0c1c83f8e0b10c920be011882f1f81381624c86b2905f38144174e039c06008a702c13d21a1) (q (ReplayFast.packedGroup 6 0x90a229c02d0036088a220c20104810ff63cd869a8773199c2eb43758c622a8434e42e386be290211bc363010908be0fc823683fb0c7c18e894e83f7013408941d790ee0c741908a5c83a7147c1e341958d0619e433f8da082af0f640ab41518d22164c2e8411f9cce242c1ba4105806e041208dc59b006504365ed831f193d026e33a809a820b0304480806c814703ac4a340878bde0b12042c0d903ce07bc16280618a462082029c0e305de04b2012c61d0176187a010c4e109ce13b46994011802238e4010801100ba005e1ec90808023008400b83d507b200448c340238a4a0bf200bc8f10023021c086801102723f0a008c6430042014c00885090a0a05440114011832a190c029869f0022021c1c684d90042018402e8025002e0ec44198df91bfe141c41e80230a5a135c23484850f1a1ecc2ba405390220044043838d0c86136408680dd0042009400b8847010a0ec4287851302361a6c3fd87f30a8e21240518df910860ee41f5803900a6069c0d28c0880a712a402981210dfe0ff4030805f00ba444486681fb0af611a426b40a3810a190c17185130bb239843fc4085908e0044043864309b2028c41e8e450db61ff2008c105021a04dc32184d9010a39143fe85bf0ff6151c2b18513092214442548199010e0e34010806100be01742b6852d087e135c34983eb00224442042c1050ac6043409b81c105c6190c0108025002e008c0eb84af106e14141d685d91c8e1acc0e980850dad041608681370c8606540108025002e20f4082869f0a0e14247068dfe820b043409b883d03320e3432184d901ba00840128017108e028c1d8850f106612a409087070942046c082869b087e07f42a6411b8ce619dc6fc8842820b190c0868137108e028c28784a910220664043838d09b20374010869b0ff61fcc2a391c110921aec35b8441051e23ec06483ea8147190c26c8021021a03dc030805f0c2e14dc6ff84af096217542fb86970fe6470435b884881371b4c35b408785c604340438137020a20f4730809b106211644228e4b1ce9026e0868087026e041441e8e6101a2066401083d905c6102404d8f3f084239d204dc03d1d05021e01083d90c86021c04d8f7905c602c40518025002e00240f4811b075a0ebc24b8e1c8237002417185290d66108479f409b810e00841ec82e30c8608bc004811b1e7e047c21081e30135046e321802107b20b8c0128017075e3cfc004811f03c617cc04d408780420f64321810d032a03dc01e87150236021c30b8f790af6114c1ec8fbd1c3e103425788e688a702042fa91da810f125c1718025002e08bc00488b506c61acc71580870bea0eba043c0c707b2017c02985af1f123ef47c88f7f081a021a117c3d91ef1046e01280b51bb5021e0fa827f048e021c22986e3023608ba38ac3d9004a02d40408ddb0bb2009400b83ad0162028c38a91db0a5207a47bc4715804a005c1d685d908511bde0cc80cf11f51bd6742938c86e34a1c39f83708d9305dc0e8c0c303a1021601083d90c86043406e86f5092e074c04280cd0d92008c4704085804a005c1d6840900721bfc98080851ff51bd601083d90ddf0f548c341fd88da07f236dc5bf0ae91b5e07b8e3d0316205a36ac5bf0ec9190e7318020832b06547d045378c2e20da0e9c025002e107c73d419580420f648b04151895e20da066c1a7095e0482010c06122aa008473689128043043448980cd0041047e05880a3002e07a404a857d1081033608f86f7027220440a8835f116a15ec09c806100be014c8869197225a467413f80cd032a069c39c41518dee018402f910d232e44b48b9827f019a092c654411f80c2054408f82e31cd50546030815102af45fc1ef919682a3009400b85f50be60eba08fc06106ea0d8c45a857d1ce5026e3b088b48043008403090c48043018402e86430042026c0cc90788137244c0868143019200e4030805f00ba026c8859075225603740ca824b04fe1b5438a92ab0ac61b244829193102614da04dc913021a050c064806100be04140e9871d151a026c0ca910c8137018489640218c86244c064810d0072018411480f700be017436b8021020a026c76690ff20c63a1c0cc87150a461dd43798df48137008408289130c8604340a180c900a61bdc0cc809b06ba074c38e92bf0dde0542082c56302ad026e36b8913103a043437b80dd0c86050c064803901ee018471f84810a4e04140c986f5013609a495586db023e4f6c8754e3f821a244c01083df0dae03dc0308025002e45fc45983ac903b018402f910c8def018402e907880431b5c489810d00c21bdc84c80b10042471237bc06100be442c0a180f7029e062c134881c8daf190c489810d0286205a29bc19901ba050c064803900a61b5436b86db2556183c37b84510d9204140e984a90902158c29b80230a15190e08680b100c200840b5816d0c86058484c4643821a05ac48983df1c7e190a73dc497075938fe058802102c1190e0b6816b00c208a405180171c7e190c8498e7b01293a1e489810d028601848a7883d02af15a40ab408582ee0212742c07503f20ff2042c0c30109398601280170a3e3982396c5210e593a0e0bb87249cff0d4472fc66505f9379634b8de507cd241625584e309d2008c48243738a4a11dc17e410d821a0dcc478c0611cbe3ee22adc52d0b05) (ReplayFast.packedGroup 6 0x2e245cf8ba707ea39aa881c4dd09ee26ea880c4e309fa269a87fc2c30d4e1a2c28650ef8722115c27790eba42e4d82873c04b03214376239852f2411430e2fd8e9ea1770e448fc50b981fa20d284cc59306850b9e16482e6a12717ac712508b8bd60d1283ad075090941de23683f509de0e4422b8485082641d62a48790a0db14f40e847ab8f56104a834c45d20c717ec3164e15803a00c41d648e58cde164c4724e099c2a3822251d15922d210f4251505b89ee40ea69acd3509fe26da662c4fb1989411e8238bd309de2eaa823c4fb09ea2e8281dc9df09de26d2010d03b09de13ec4da80211a4540ee82384f52075411e69084e91a6540ee26e8d54894745948b4906722a24404893911b22b2069c251503988ae3dba803c58f0bf2178a7f3c4fd09c625527f2cfe5179214bc5dd4fe58a7214cc5d748ef88b223ba7efc511062d3f667ec895909da2ec27ecc4ff09ca25527eac5fb01353f3605080ab03de1b9a7ddc50109d226ea7d7c1ef031d3e8e4e083f5132d3e3e0c6819101aa07ba7c3c5f71d0936ce3378db29eef0e8c3614f718bf6396a2dcc3f50b713dbe29787cf23713d8647792209ebb165c2c989449eb311a418b4f4b8a82396a7a3caab26bd3cf623b8505062d3cd62ff862c9e67175c2e98f31889a0ac2796c5410d6d3cae0a7851c9e5317c440a4f238be24742790c37b07913c7e35f87a4986f19d433d8c369e3717b437e4ec18a663b0278cc33126693c5e14986369e2b1a442cd866a9e271a3c2884f1180d60532787c4570ad9353e2a08d4e9e1b472c34b4f0b8d1e19aa783c4490c751f4e3e986c10b853c16028804d05f93c0e2f586348f5317bc3d44f01a3fa488259ccb391bad3bfe1cb8efd9bb236d66da87c49df303f42434ef78c0a19f435b4ef587321f9a779c0fb12c93bc6290857e9d9b3b343e24eef8a721ada776c4a50fe51f36164868508090e9e1a283cd074e1f32775d39d0c7939362df85b70b6a19fc23585391c993ba62c4821307993b9e28686a09dcb02dc0f34ee386462882767cecf170d3b862fb863887130e1c1c44edf8b1e18142f04edd889202f276cc3ad06713b4e02480949da30a9c1394ecf8c0a2dfa766c5b5091929ee3f38a7a9d93285c1928b7290b7086442d4ec7843227fa762c39923ed111634785d087970e0422283ca90ab0c9c42a4e8f81fe1f22746ce8f1d193b0e27d850113ad3b0629c8d4898d30c7c6344ebf863e313275ec02d005e098405d8dda9d2b02dc05c8e948f9f1e8c3e74ebb863a2d8a5b4c31d16d13ae65b2831d16f53ade18f8c729d6b0c7c6274eb3863e3142757c3231d5b0c7c6214eab863e3232754cb63063a2de2753c31f190d3a9607e8ea385920b6a750c47d00653a7e34083310d713a7633d86989d3700bc00f81109d33203c35b4a1d8642287274bc5b50f890846108820307993a5613080311bb539ae5cf8e6b174d0ff633b83fd10f52d6e5ad880a9d2706cc07581609d2319242434e8f864e0c8c5314e8d94520c945c24e8b864e29f2744c7f50d3139ae7358bac8e2b1c543e94e878fea1a72742c59312253a0e92c8e7b8fc218b2739c45f0c5939b633e85ff0d6d39ae5d485b9174135062c686429a7734ec6a049138d12174243bc877122534ee2ff8d3a9ccf17ec3028d3c9cc70c9c5404e6181fe03f449b4e4f8bf618145f04e4d890a12cc1e8856c9c9711fc3354e4788da1e1c90784849c8b11fc09487da9c871f9c3fa4e4181fe03f44914e3f8a66302271cc32714bd38d62c680da982f305c7ce4e338ae638ae3d087b09b7f03ec6df4e0d803e088a6ffc4490c7137e6916848c9beb0c745b34cad863e32b26f4cde9063e0c8c61f4de996be0c745ba4de3816e07ba6cfc31d16e134fe2fc8d3e8bd3163c30285e89ae314e42b748b1872e47e241ec8b11079339e2da87fd244132a62fd9234993f01442164bdb84420ce25adc7f726bd2d661938a4c94f71fd49104a5d864e29ea521c67523992906941827894331fd434b4845913a211248ac79b0bc9244e5128325170124360e7891c92170a7431b490596da0c845134901863e2482478c8eb11db0c9c18f8a4c91d72d94473c321143d238645a88bb863e0c9c52348b594320c845af48b1864e4d0244ec323064e0c7c521487786460c9c53048498cea19ec5ac484796ce0c8451048459066210e192831d1425210618e8ab0907b2dac41bc321144920ce50a832116b5128e13e84a29063148c6f44005850200123b5c0c30ed5207633f88b08b7317ec2dc48178ce2378a409c46b1ae115ae0d8856a90230a1c77747678a52393a36bc1ad025d1b1607587668caf0304362461f80e601dc72191f11c8201d471a93891c66339c726865f0cae1b5a29bc1b702c512c6258861f0a6d1b5e2de85db0f59187e40886d700ee01c42f985ef0c3e2432408c5ef12291f5e19593368ecb11742b6476186460c7c45d44b18a6e12c439cc31f11a512c62f984b08e2b1fdc34c44b1863e1b5c03b807100ea1c542f387d70b6612c238ec1e31ba91c562c688cc8e0f080411e46d78be61b5c2fa88ea8daf17d4476879f0b1a1f4c352864310dd1b4e07e8d9e8c8708642d1461f8f3e1f5c2d98393082d187632d86a08a6f227429b87d30d4a17cc2fa8897111617662c68dd28a6f1e7c2f988968963116420a44a18526))) (q (ReplayFast.packedGroup 6 0x48c48580b901093b662f582c11c4a088473e8f7b0cde0c44091924b255923ce1bc811e85833dec18888f302460b02485c5eb1b621d9c1cf8dda91e73dec18885eb0cde242c4794ce9814e378a61fc1ab23892b360c9818f01ca2522485cf7b0622017429185131216305c6999047159a0c8c61f490b9db2087c2f591f51d6a33a448582b922253b662f58ed899d302e438b9260987730ec6744ed9a3c634d62cb8ed8871711f41c54acd9a6a2b3474351138c4e18d2485c90b04e9356e3499112832b06546ad522da1e63f1c1249114a3c709dc13c82b904c1458e18f8c6a85f30be43354e1789f62af2709ce131eda385c7a25153956e0e4455a5131863e3192725c68f1c951fbe0d787ef03dd3b662f58ed89f5f02840558fae9eb701fc7ad4c41863e310286ad36f031d422e195834a836706cc097501380a20d42804c5231d653d6e1bd803298d713ec27a8c6a9db300740188ed899172f1c18f8c8a9e9b3d6c8098f4d027a402282dc0dd0241415615f82789eb73dd47ad814320a93dd609b81391ee93eee1868e2c9f1b012c81d4f81857e09cc1b5829b8536098202ec05d1ef717ac71b4acd8f1a3dec18f8acd175a0e445cd4f7b98ea323436e8c649d6719bc73a4d9f9d660c8c6cf4f778cc21aca783c0a524590a8e15186269c3f112c1ac4dfd86462d9261dccb5065a30ea02ec5eb1bfa0174845490b921609826ffc7410c71310e6ff8340987f495c18f8c3f188a310c6259077187901762f5805d1c4a17ac6fe4e098d2202c43354c15a4fa30526fec2690c7937c656a8aeb065a2be2566cbad26c22f223a4cdf10e922b32059c0b31ef637f486a4db389f63eea627cba1063e31aa517c0ef0cd51fbe05380a506991b1e8ce8e1f2359128e8b1915e858314a46d942678d26392a058c2cf016102d6177866a81673e047c6405da0b609a402e87ef1e0e3dda058c2d10065017682d82670b5a09a410f804b00f217ac33792af0742017423d91bb23c602cc313863a80bb4ac4025807901620ad42ac83110a224a5402e805f016602d41608627094513067af84af1f7109f67e4908521a244c436391168163012c03c827d252a02c405a855d145d09f618885270096126c260831100f218a431d8741119209f46274df186620cd456b427d802209f40198e4506912326150823e84fb3e848ad911d225244f48828055019601dc21d827d03522322627d15322be0f647cf44c1824601e42608c4f0cd605fc6f88e0900654abe33785eb2562024c95752b18012492a957c04b255b0eb41bc8513023d4aae89191770636427a954c3110245416e82d92a78a4e17ac3379265862223ca627d2651f1d3056627833518294a9622b8574a0b7012c04985eb20770eb42ca83cc9a67416c81d84fd1a6545468ae915107b23e726b4cd0d07ea35a2767cecf1701458e8b186b5226d4a8664c831f17a93e0612682471f014a7622b83eaa5371a9c3468308a5333e84894824b22094a5e349847f05a219aa94ac527237600cc08383c6a4a34944949c31d06462ac2948c31f15d549469288ab29a8f4a0457c4af786462bda69acd4709ea34d2662ccc50646411a75bceb7175549ee93d8c74998f13c45fb4cc5998a331c2778cd4998b13d46624d479a8e13bc6c5528f92ae15044aa528d865a261a8ebd1d7139215044dd510189de4402945c9d521f314bc4e34f8da1f237f47c6528385a61baa940c31d15d53ad60278110970b2e14191831d16dd2e1675a8b849b63024c6d84c0d987e0cd4606527d86620cbc603527b863e2eb293cc12b0fb53ace7598b86a4df148c37e526d81ce03a4335526b8362157a933c1af069949960d8818c8edb14a43b6526386220bfa930d1c503150b2e16582c917f949760f7818aa4b70c7c630525796f62de45b98b7521df14cc877525596f215045bb4d5b8cee356a658c31f19612ba618f8ae8a4a30c7c56b524f88ae2e5a5adcb5b1cb50d961868364a497148c35952438bf64802691cd2309ee490a4d8c4f50a0226c2923c4f50a02269a922c4dd09ee2552691cd2309d626d2921c4dd1389357e33a86791abd490612a83ed0bcd48fe1bc82b4a47716342f048638cfe218a903c541240d48e608e9066a46f1a442e94aab8bf62aac910520788e6481a91ac3090585377e07e8dde9cf71efc73d47df8fbe4d8290fc5fb243d47ce33f91f30d6d48be296871ca45b02a42b052298b6a47da913c527078d486e347866b0237166408d48638f2e47042398541096a1aec08b88629eb30e347ac520f89da27828fec39d05f947ce9a484b4a3df2d6c7b847e58fca168a8e5c28101a649323f2c4a70fc92cde59b869c86e309f41b84db98d2e2cde8e58ce08fbf3a5c59b454d9b721f7a233c09708ce153267accf50a8234326dbc3971b6d37ce2778df2a3db16c43e251eb8a0a1f628f4c5291e35479633f85fb104b20942b751e18bf61ada8edccdd06462f728ebc5330a7226e28e9c58d0bc5466672791938bf22f928c2c32319b537ce22f8df2a2fb08ac8884911922239ea8b7c58f0d0a17e48b4c22b0b8545961fa8412a2b3141412f514f8fce1dcc1f5514789a2134c225855ca2771164209512d8542003a38ac6770e2a21ea895c2ab06e9449e0778130a2373c7c8dc47cf8f9e145a889c47d0cd5442e2fd8f46a2130fb41c684229cd7) (q (ReplayFast.packedGroup 6 0x132606784c88dc71b8c73b8331066a25ca39bc0d10e6d173e699902889930a0c96f40b5825e04b425e84c90169172e07880f30b9317242e7866a8b8f171c2e542f985a203bc17c4efb8a3e0bf205fc0d9017d28be0768a2e888f06ec0974387888e0e1a481c1272742240a045c08b0325397677d8e5d1f593bee1e883d51f7d34ce6998ef389ea140427d89aa9a5b13e427f8d2c898b131425d866a9cef1b8c94689928dc71b8c4b84c3ba1663db40a09050982b305461d4c1198220cd46224e618282051c0a49002963311444db4af1825629e634984d083fb07f44b983231299281e58c903492d325a481f840f1fa125a6208840b1f9d259e357866d0ce2160c289494186462afa089c04f02250ae678e82b907be373215cc2b9264624be77d804b0dd90ae62f786af0cde19c415c8efb075624bc214827706f60ec400e8260925f1abc337867107560144214837b0761246e874910504923e82372c92f14f203f451146e392ce25a2228ce611de628aa1fbc45107ed1b7e197833117f9114622881cf038e27fa228caf1038a281a1fbc941127a072c48d4155847e0c1201bc13d019200dc0b7808301c21b8c36f86e5257e055422883f71cee05629a4c3d907a23ec2990c01d26414d0e23b8f0aa68302b4050807900fa0b1413a533f88ba15d299ec46b09be121a99cc5f126714cee23680fb090d1b8603c807b0dc14ce629283a324f94cce46388bd07ea23528e8c5f523a14cc632e86670ba14cbe09c90209153088c138485d90ba0c9c45443b98cba0ee2996c49b07610e9e2f883a69ca3394416d5329806200bc16953278be20d42786cf0d1bad22de2168429071a0fb445b47dd8be61f725edc5f307522f6a06bc27701ae0252992c3991bad4c8e6e693231e393c261ec83df1e114a2e4a5896b01fe247a784d28b1e114c8e1ec8f089173106445c85a8a64300c41d8531f8646264298ec1e30b014a2e77d80510dd908c613f82308ddb19bc33886ec94ff29fc07e8a28852f0a5c31a49a792aa24a407f89a6a3af475c94589e0a6371a4418251698d0a45a231bd2e7094218da98cd10520d60b8489e4ed184aa3b4250cc2a725851d4e3388752870f0e1c6ed47e78fce2862380c01d0e014c5e2f98278a62717cc1e652cf8a4a0e8c18b426784ce00ca14bc44f052d29ee1c88a7aa1fb08ac9674919a1c224647bf50e1a1fa092c12490e0a1fb436c12690fc9eaf015402b805b1ead07562b481d49cb714cc72d53118cf214bc8ff520d8cea2ce28d3cdd909ea3c32844c6170a3e140c7eec04f062d213e8fb846b24191cae239884e8bc717ec2f1442fa34e42247ee421b8e5636a4217874504354c3e2f88344a597149c17e51a782ee3f7214ec29d04c1443e28486a09fc7443c8c885bd234d3f767f1816d1fb942260b99088a0cf4b2c318482f905e052409e906685ef090c11f82f704154c36016810aa61300ac1d75307840e1de2982c51f0eb14c0e82483d920794bfe82684af20794bf61ed9078a5f30a2c30752f580364bd297bc1bb02654bd601783aea50700c40179282a5df17cc1a8429992b2255429c89648413082414c823c9f1f3e3c976c1ad031906ce07581b294cb4bb466b8993038e2992976d2ed153607144f052ed839e072c49b4437888610dc2b642e980ae016417441218bde09ca00ac2e90242015c00a46018c0214ec35b52eb81c604c2973c2a1048506e60dc81328da71e3436952e5854e18c2971c52f0add4b8634592dd8a0a1a82673c5990786175a172c46b09be339c243412185ca0ba40d281209b9f11641c9862d1b9e16827a3c34b23963d1a96cd1cb0ffd4ae62fd8b392476102c31651cb86564ae279ac4350352472a72ace550d2d1b6623f84d2863317ec33a858f26be0d2c5ad87f50ff606a492c854f0d9e178c2e0805b06263cd20ffc31903fe1b6494352c38b1a129c2a992c30b45422e2fd908b06d60a9c7a34e839d06178296bc0511eb54b562de9154a5a71efc3c685a905b2122a968c20b0481244622f89108d9b19fc366933488eb037423a84b4a59f0b3417252cd89e24d5a965caa10d314b2609c81371ef14b1e333865906054b1610991cca587474c109825504e54ae615383669cbf17cc72f83389e6b17fc33b887b0b1e178c79a8f470876170c0fc80d306e14a8e107826080db04dc036505b8d164ae23b6c0930ed91f562f887d490870c8c42142c18be60b02092c0590249109e02b92a285bf032416f4425884e1ac4212406d8332416a003c06d000e08c2960c2bd056e02f295ec59905614aee1de8fb580d63ed295cc5070d414ade3df85a8a56b160428f8523021d4ace02783aca19705b420590ca852f0a5c6124eeb9dd618d2697c4f509f634ba957d0291f3a04e483352ad84f209dc15b8260a43314cc90c52a78096013c0c54faf80f601e47d7527d80f201fc21552618c16108a92ec12909a6387c268525782520c0a133c0b104cd444e03d8079014202ac92e4445878a186422250478b2a0e841a84005818a001281dd03b068920fe27d8501107d172e2e5866a9ef7078c3ba4ed988da122a4b3c32f12cd242e34885d68c3711ec8e2405d9ef64a9c02e42c18b2e087c1e642118422098202ec05d0bd60b04712821f121609d431d861b04c1242e1608ed90a5217ac7128f7b00ba19bc15c8311159a) (ReplayFast.packedGroup 6 0x14842fa89ab0df92c7e31685f70bfe2f7c561806b07d60fa41cb83b51d0a2f5a53aca75170229ec41e4aad8cea19bc2f986b30d32147c3fa8ba717861e3427c933a94f7148c98e4a7586a621dc291857e94cb4b941b64a0fa2562b0a4f8c4f50db90b961728ba70ce2147c14b8be708b22e54483c00923a90b9614b8be705ca15fc290845917290b964af8beb09b2241c5ca85210b060b945da850717d219d434b87f50f1a27c44d78a2493e303ec9098bc285cb14844f88a250bea1edc1728be893e314842c189af83c639924d5c2570a822f0a483c29708b22f9a172cbeb01f60b9244cc4ed2471218628f85090afd1ede00486fc852f399441e82970e3917061cc8ec50a333a5c2d042bb80d62b0a14bc5ef0c6a17045f4852d0bee0aec14b84d910c10aee22785c117d214b428f85230a4215dc2bc8ba7144a2e545e1846d05762ed426f87b70fea1e343d191f7267a46dc865851890c3026c5f542bb8bde226c44f85570c7a0aec43b42978bde226c44f82970b0d170682d85ef0a5a2ed44308509174e170431a8beb0bee22643c588b123f22f5c1c68e7c913319fc44c479d8cfe11ac25985b71d3117065da88610a122e9c23584d90a5a2f7c34183bd244a1e643ce878d0a9e170478188b117ad17065ef85ef0bee17044838bd68b83162c2e0490984564432483cf03089e3baa430c25f17be2ed41de87f11586257c2758fb490bf19b473847cf89ea29ea3dbd22117d51ed607f848c8f431e846ce86051b451e862fd85ff1b31086e6d08da70bf23692062c24703ea031401f821a8b87163c30285c28f0717ec73d8dd68a9b1534316477f89d2491a14bc2970c791dc68809103135613ac69047698a4a0c5a37ac49b096d1b96027932c8db7164c78541ef81b207ba266d3290e8d0446027849b23ea04421bfc5090d4d04b62c5928c80a711dc3ec8317009e0ebc017837f06f2133426981bb025a014c00488168d831ccc12746a5871a4b2a2b3c4e50acd18ce29381928c13130c0d94573863e2b9a2a1c31f15c514fe6588bec8547113c15145358c661aca298c4c325ed14767d5840d1f510f9e6e1906e877f0efc1f38b00896f013c74d83b088b71d1c1584415814e3b921f3c391184d0efe1cb8c26872b1b941ca80fb01fe25721cac9af01f22e921c7d2fb1bad07b62fd91d282eb0154125827f249105c605080ab03d9054e0748ea08233035404ac0470129007e292817102ea04640a9801f07ea35e42828d4c803f14940b8811902a60efc24b84990a3e0e3c6c589f708ae007c8f38341207e03e45f8401f9b1627dc0e38395003e0d021cacd8b13ee071c863401f817202a48f883c9005e007c80890bd2182058404a83d51c790e3e08c83bf0a0a0c9c5dd41539a3a141467c411982e20efc24c85250a3e136425485590232341468e8d0d08e614bc4d281c702a6307c90486bf0f6a4b8a0a9cd0d134a071c5cd80f9202a07ac183902a823305d41df851f09b214c429a841507ea11cc2b9852f0a8614fc6c081190a3a054c64c42898e8e0ad208cc683077a163c48489070f4a1e9c35e86bf0d82154c25b85e10bce04641448b2700d60f9c1f485c5071e0e5422d86f48ae711cc39587a50f461afc3d992251b02115c0e385728a6b136425489d523ae27ac239872b1e3e4892298c4a902ea0efc24b85250a3e1ac429889e108ae20544ea91d713ca0e4c3d5453189b220542988d691afa0e4c29a8413082e11640408d891c6e18d40f58619068229943b845358b1a1e0c3528dd28a63115c0e385311ad616341c98b1f00d60fac8f685a08a630fd42978e33237105d60b883bf0a4a147c26c8d851a2e35d46d2850513e2357422b81c70a5e15cc3d987a326f2054c6574171877e05c41908cae82e30efc0b8817507ea10520b8c3bf02e205d62928327173505c60ba8171082b0c9c5e441758a3e0c9c5ea417189b2115c0b8841502ea190434b87fd02f61b6a0bac17b02ea15d471591c682e31e0c3bf85490fee1e843db86970aea05c432091c6877f2a9c7b48aad0a3e149453a8a9307ea217c4308a9b09b2115c7b78a0f0f9e24dc29a853100d61a743fa87fb0ffa1a8c92c87350a8e16fc209841507d215d41c783950186073c30483bf0ed24c04041460987fa163c2f086090b7a4a7c1284f698a4a29d454983f50a3e2a6c26c850520722a22412c5331049145e2b78e2b0a2d0ffe29983ff0a313d9e22f84571a0538ee71d8f671ed609248544f67849a091c7b44e3ba14a3d9c12590a2903b19fc77791f3103a203c09b8e3aa23311743164ddd8f7e1d346ee85a2a1ef446487b82491f954abe95790a721ea15a487852af9bf64abc12490ab0ad2445a957cf790ad23f226fdcdfb222138de2f78e36a51b0e642d043a5874a008a874c5990786174218dd13d223a0c6c84850518c82121a81ac06b1f4140162fa8278a007147c2c347cf8f9e15b432093549dbb00bc00f810a94fb29f407d80fd144d29f653e80f91751017e03f805f05423b72554caa901f22fb27efc1e901b20d9a7e8d065204e04e47cd4edf836e47120a3d2af1dbe40140a38f529dbf050409d8f4498770c7c4ba43018cb619a418047d39dbe163c3e947ab87ea1eac395482f905e30ea7e7c477259d3eb62938fde8ff319343fc4db18bea36c2307c4350352183a73bc10f1c25)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30fc0c94083873a1da201fc03f03ee020c9ad88109c2308e491b48ef91de1a5a703c0e3025d28be517812e8a3b147479c4d4b9a963a8a6f0c4e5262109f68bc827d222e0b848424dd39eda3e7c2b48f9a9b87443c284865b03a5369e8538f79049242aa6d2c5f30ea5368e04990048dab17cc937435b8daa0d6a6d0c49b1d69367628f857e9b3317e43164d8b849a3e126c4c04f21cd36160ab86ef9f861bbc8cb4d798cce197433186690bae44b4998415782ae4d247dc4c6188ae117c6304d698be20e8c2928e7e9abb08ac7c445fd8bfa11543164d5b8a4e0cda613cc270c590806120859704020f3254dd38904e12a2e5458a850a822a6a3bbd0cd1ff61ddc824407180e201dc7f042679ab6099a59ec5f91679353e9c482748e3f00f438f4bc38cca2f0a1f3cdc307ce3f5c208907a93eb00f40b989f49a9b434c86285bd215507ee2c381b10afd044e0fd81130671348e3c690509a4301241114b819d920c8c5c04d1d86420c7c5144d178a0213a44e14d0d8936043a12dc1f9050a096a260c4c11f91339e9978f92984730b41de8c2299632f542a08bb0995f353c6be4c27881617825f5d1bd23863a7a3cdd22b0f36401a53fca7f23b1069e0ce81a720ad015e02b805920b91e868b692d5220903fe53e893301fe258238fc0df02e61c7a10dc7a104352fa61cc8ecd25192f9e32e86670ba52f7e2c58dd297af4b3c33287d4979f2f3c27e84f717412f3e4ac84ef12a503ce0b392751d2603cc01780b906b2135a5d5c1b724e92dae27e8f1096bf11743184b1980324c22032c0c700c92bc62ab8af0950304fc7a0445188a22c6454080f9175903d609480f494ff387c708480390062dac4a64065881a0192401c0f901f62d7a218c477100501962188064936b26d453f80fb01f22eaa4dac9b5126a03fc4b14bc381ea046a554caa913e52ed61628270974f405c9649056974b44dc892862b227d2e5617784d297030c9c52d4b6b96d6291c07e892096d703fc07c897696a7197432a86630cd24a8a482c905164f0c7c1938a549587199c32e86630cd2083c9c4829d0ba52ab6078816694eb29d45b08321143529d6193831f14911bc633886f094cb14bc22b87aa944b117c22c8cfa8b8719f42e14a0f89ba393200fc527003d26be33f8eee935719c49a1400583420012339c6510ce5257e34790e8913f14948fe47438bda1d0a090c2bf0241226e3478ce6832b1a540ca48758bde415208cc183023120de23b9088902717bc7c047e78bde478a3f1c67f240d04ee09d8f74832b19d40ca47978efe348a3abc5951eb91b361678f1487070de41c182fc8d7b096421446bb81aa1dea341c04d2439127e0d486b5093d0f4e3418e5d07b60f5c1e98faa8d0721d434183e107ba3eca341d17b07c63e9a339c6590cce197c14446158212041c08d45b7853e090a298c39909e21f9a28cce430d3912d68f691b489671414029820c88eb17bc3a94403a54609c21f4c40326a50b9634290fc857705ac41e4297823a0a5a0d1c2030539045e2ff854c82071a247428df71c4a0a84383404588d619e4278869b259a1fd43f987fd0f1a1e5c2df933d23ee12d423a856d008a066409b810301a218540d140ef81de045c5f340ef81de2f3c22f895f1c162b0a14bc335059a1b3208bce371cc903be08b829716a621dc1728be912be045c15d8307244636f42bd850901de39da14bc2e517d20a5c82d8bb4852f12a40778ac3022e28941728be9057614b44af8813023a2e9c2849210822f0a5c5f38ac305ca2fa44d785230b0e1364284850712be2e9c5da80ef00d6045c1f4816516a612cc5c082ab0c6112ce1838a6482cb0474840411797d60b945f48507176a19fc561895f00d603bc15d852d022e16dc40786bb06564dc45c0816516a6122608e8f5e822f0a5c5f382e517d211645ca8beb0a0e2ed433f8509174e11ac4af84d9057614b425984b507a204745a981170d760cac0b28b81065e2daa0b2c3070fa1045e1728be90a0e2ed42848ba708d613644d788090f1a122407b88b281df0aec0dd812f01da002407782e517d20aec0dd86bd174e2ed433681170c7e19cc341866b17be164c5eb83970a3222c208bc83d057606ec08b853102660b945f482bb03761af45d38bb511ca257c0978bdf09c200bc0b292bb158514c629182bb0af618249cc80e30319045e5da82e517d20aec0dd86bd174e11ac08b866d0a5a2f5c3ab84d90a6212d434687990cd60e5c3df8e528eaf0aec0dd813305ca37845f446bd8a1204bc07180ef03a50b961728bea862b148c3ab42e5857614b444d889f26be30243fa832b0f462dac1978b81106e078c1b583150d7a4b042ab82e48d7b0aec296855505cb2ed490a8bc285772b0c5078bd705ca0a5c5f38beb14ea136415d8be924421fec3678631054e151c3f18b8112be2c9c5ca85210bea26ac3388aad03c61af2593c4d907262c7e03583ea955b28944af82e50ce22e9c08780fb1c0d283e5f582bb17d2257c5078a2500122ab2507c7e30e3a2e024d5c5211ce91f8e14b8be705762fa41728a7509b2283a35ec093159a09e215dca750a0e2ed42848ba709b2257c17289ab05760fa63f0878d21762e543f186bd07d60fa41c68397077a2f5c7948bde93570a5c5f38a750a0e2ed42848ba709b2257c1728beb163e1dcc3c690bb172a) (ReplayFast.packedGroup 6 0x35044a7470b90862274385490d8a063e7244ec90d0d2a0c3c44e83231d3e0c8c81a8b80913b19ec34b87f50f1a227450a894f12462dd499d8b78924717ac7c7490d83d61a5418789230646243485a49238d2a0c3c4ff892316f5075e72081d696f707ac50a8b7b129e071c7004923864e40d44914b81864a27e25b5c109020e1eea421c69500ba1c2a419c7671d0e36c2385c70b106637d419188328e1720cc34a830f10861c2c5b5867b0d2e1fd43df8dd903ad2dae33d86970fea1efc6eb838d1ca60c8c0f5890d1cb21bc45c0470b90661c2c191867b1c711c2e421867b0d2e1fd43df8dd7071a20cc92c84771ca60c8c96580f713ea386c763870b0bb22542385c7fd0e16073c5b54ec78bb22e3a70dc5d91569210e4198e1b10853a7e192891c9c3720cc33d8e1b064638e634b87f50f7e49648a24e1b8d2a0c3c70d85ef1f1d386e41983230a4e19ec34b87f323821a54187831d1d3e2d8470d89591e32259270dc11d1c3611d2419cf6b0cf61a5c3fa87bf1c72338441983271d8d3dae7b58b66a2f701ac94e4f6b8cf61a5c3fa87bf24b216346708dd704260e34896867b0b1a3dac06d85d916e53dae2ec8aec9ed317ec5558ca91ee23cd679a862c81ff03fc53e89b297031efc2ec8b809a0f117c6834e399c722df2786c4150f0127d66dc858d1e1a2346109838d2259226609988d125d64bb20d6c89902664bac0d68f6a8c83164c7b444f189e21902063c0c713e92b0e32a8ac283ab03440ea43a7873e0e9a708c59b1c210e7e2ca839e80e301cc038489f88f2227a0c2c1850932043a8bcc6a9054b09e41528276806f068401b40c584fe0312259c68b096505d606581748fa718143e94737833a1cda0eac19d03a907fe14381fea28b16346eb8ce10bb2469c1c68213225a2e2274fd2eb1d3d44fe18e894ca25b3934920876c921b0c944868a1ea20728545138beb145544065ee8b4f17b22fac5be50fda29645541e89160a1d32e5c5b98b4717d62e6a4b9c97321cf0c9418e892092e7248c1908972a1a717c41e64c6789ea25dc2768c66a197140427489c0a18f0244027842ca18746348ce83d51f91430614e85d4a1674d7c50c87faa1570e5c1c98994a15319ac37584952565429e27a8501136d42961cb839318a5428e1098db8a12f13d428089b2a11304e4841507b97520c7c638498f931e0c8c4b04b3f871a2cfa837cdeb1d7f3afc5c14deb863a37aa5b3cb67188e415618f8b7ca0a317ec4d74beb8bf62faa81fc0ef16fe430c5f25039826606e40d683689deb2af42788ab689bf13c426f8bb0947f0c9c51f4d918bf63642771d05f02823e4a52fcef51dc6297a760c6690cba003c5f34caf9d8232ba815cbcb09e22e8a5b4cb6916fd35e618f83231891358632a8d789a5b34b46b0502999860cb4632449f8886127a80ac3991985401e2f990069da73b4c13950079b4609e4046903a81ab035413a50058bea1d6a7f9cb55180b0c7c6024ff1861a3e3a7f0d3611789331634a8cc493ff2acc19389fe9fbb2b941908a0a94132afc1938a089edf0e8473f4c2b8cde16b47b7439f873e4c9a149cc2b052537de2c98df706f23cca54fc327153d3f5e23f8f749f4f0e847d34fb587464c9a748c4f51a6213fc4d9469b8d361fd43c6874d1d220b6a7d9c31f15b515ce2b98ac49f53029c3bd4293852608fa7d3c59307523d6a11dc23b0c453e3e09193049f0b17ac7754f819eea042a78bc2ef0e791cb633780090e59232611f88c91e2d310618e8b6085270a4c1394b7798822dda7bac69324b93dbe248866a9da73b4c13a4f6b9f3a40a40a190b29b0314bc6c04f698b2a29fa5b3c31d06462d9a6b0c9d709e226b23dcc7b90c7932be6578d609ebb3cac0194f5b8ce239d47044f41922e03ba79dd065027a3e6a79cc5d50ba6112c95e4d2184e6348413a4431906e10c2795cfdd078d3ca633a853323fd3c7e41b850308630ebc2184f159e2a254c2768b9c9e2b137c27c89549aaf3c546ab84ff138d3c56272920e9c93150472440458a7201126a9cf151aa613b44ee4f1589fe13944e14f1197ba3c2e18f8ca0847308e44854ef5864a0c9c5be409b8a72139404d4e9988fa3a623ebc2a70fad3bbe04683ae9dcb03dc9654ecd861a459a2f6c5ed0c79394e281843089ab136418a44cf89aa133c1e1860a9c07024c294818e8823084c2084a198bf6286259fc5291ca510461c68b3e881f39d41e3440d835a04ca0f3c0a90172079a205c40f082210342058fee8823450c2088ff08a3b1474701840b08223cea207cff322ae103c8a2481190220642764d26906d53b1694183ae9d4306cc7c74e9f8d8a3e3a5e1d32908b5076e05b81da802300445e142678022099a341c0110d051856008861482a700440a9411b8022046a74cc01124353a4e00892d69c13004470447bb80221eea743c0111eb539fe00892948163004405843a780220e9a612c01118491ee600887b88f0300443c04e7b8022477205ec011017900ce00880329ceb00448dd47cba4b21f2a738d2ff2015076e00880b903b53996322928c9cbb17d437e4db58fea0b543f64641873214c431f86411b6a1682719c4f91c6512b610c84ac9ca7024c3b6819107da3caa726c5f5012609da50cc6cf143218ba721c3f5076538f618f80ee9c673bd47434e2ba31a460c28a90969023)) (q (ReplayFast.packedGroup 6 0x289c50b884d1096331c58f863082eb17cc1a283a901ae08241c688eb0cf61a643fe85bf0ff6151c707892b172e222c22f92311caa15d41f5819d087e071c031837502ea093486b492b91d619ec2f98345071a1a643fa86a311a2115c4954e4184e6082448c48eb900a23aa71cc121057e082470dc30d0165383e7078e1b1c4f0c7c4fe4e1b864e383e4028e17157a2ad422b8abb1e522b22402c66f0be600244024d5188b22e6a65cc4f5175132de27d8bd0944b13ec5c748ef8c5a23bc512845f26c233b2636c45714e1300e89a913707b23e4a3dad3610f6a2aea053ca0526c2280a04ac0d7012a029c1304bf7a55a3ea41304bf5801242a25daccb91e9632da4e9c4f526c1028603e8079014202b45da49a393a60fd44d149dd93ba3e923afc2070ebd1b7e6488a8519250ff65fd8bf50dbe0ff4601471b8e3631b243dc58f10f51c6e6378c71150a2fda298cadb15c214c456c42cd859a1c6a43dc5f907ea117474140118cce00423e5c87b0f9645ba542ce9d1dda45ba194c32909fe2a121fec3f507f92a162768a8493b7354427689da9a7f0e5c8a74d0788b2341a1d9c5f70765331e22f845914d521c64388e0e89a31c04375859c82a700cc0a980e309a130469b08cee953304dc7aa49df850e0a1488346df998e2ff2196c32d0dbe304228ec9df0a3a073c54c4a63a6063d3a4c8cced1e5233aa28ec99113be298a1f3d38921810f861f0851d02720f9a606cfa522e20f7c8ba4245817609125f5c393181924d64f789f30bf627da0e5c1cb12692e9e5d38beb1e9d34ee7d290b7028640c2609cc130c691cee26c873b1389302e6058335066230f2605cbf5065e302a66bcd3f1cce34ea196cc9919ae0cb46184d43814e02a43124d3f9a8a34fc6a140d781ae09ca66acee32271277e0e381c519a9072e4ef81cb132138063448f129ad74ddc6b541178cfa045a6c8c5f91b2137e67d090b5027a41aa67cc52f19f137ae3a384d29bcb26640358afc99cf339c82f44318a06394c1bc84309b6f11b477f4d8b8a260fce699916680cf065c0cc83f300cd2cee82590891f8d07a68d181e92245265e4cb8b3a807f05bc01f4d558a2a3ef25f9d0cd07b243125d3cba7028604f48054af9823e1c0c1ee4a0795f23d7a4b4ce4b1d3200ca1f0c969140e40ca1eecbf31aaa0f841ee8fc29aab3ec41f191869a3300bc1d84b239646115c22f8b0496472c8c57fc45915fd303685f8fb1027a41ca5f9d18b23560f7c7e34beba5923d7a5d0d25303e52be684083df20e527767af82e11f11268657c9150933726844ee8459133523962c988e50d520d425c0c051075d1da63b493391ce9268622b845f134127166d989c4951b048447fc29d0f5121ce8678fc7027a420a3a2c3f111fe0daa2efc5df10e63df412590de8bbf43ec6c590d8855f013c1d841e98bbe46ca065c0a7016e07a2003c0cb04fe0abc3a28a8d1b52001a5bdcfbd1f16177c7e54b7988961df25bad19f2322177c88f4b3fa2c23e841ef914a8a9b17ec2a649c5967e13f427189c4967f277c2758d5495f32be47cd83d71f2d2be61ed8e6e93ff3e844fad16107b245524cbcb0707ea2c724c9c4571a31263e2c68db692e717e4974493d81764c2a495c17b08311d0e3dd80b1102d07ee2908ef10e8607ec96d49298a0213a44de49238f7e49646eb910924752436474811b1c110a466d18e4d05224a8a101cda310f21d9c6d882031d7a3a4a468c4fb254a47ec8df489d8c8a122a442ce6525a518c622e9119267e1d9431884370506067493b4869a4264d8407b8b3e908701f403c82768e17163459c88d119c11b8e2c7860522d1183e18f8c3c8bb73ab45bc44df89be2e742728ba08b4317ec6e244c98b1a16847ac840488031004264433d866a32a219dc38d01ee356a194c92b09ca24a2192c4e9132d06b60fe85011e8206b41928323063a2d0a192c1ad168a0c7c5f941ad864a06b44b943258e1606b4192425180d63d120d6c1ad04a20ca45f5832312c90ca60d6825113261b8c6544251835a1c2c4c741ad86520cec5f5833d108619ec34b87fb0d9e153c94082ab22de44ac31785f7064619ec34b928105561fcc8e087fb0e6a40fc2c981ad0d1e01ac22c8251173608943b385db071a0ed46f241ad8d2a0c3c5dd850f03590cee194870b1bd50ca6434889d02d619ec34b87f323821fec3678887156622145c38ca90bf62aac7b88335067618b4156860f06512276434870b170521a638588430be60cf433d86970fea1d3475f88690cf603f46fc8ea3071a084c1a248699992303465443e980d63e7219ec70b10860cf443483e9064644ac22c886b21d10fa643483e9067a1a54187870b06462fbc198806b121a3e4c5db81b91c4d21a619e870b113a2fac94043e9867a210c4919293225621ac191845f08b22e3a19ec70b20de05ac33d86970fe647043fd86cf10d224f44428887170e17f46548aab06760cf419a82ad07d124f618f870b108641bc33d86970ff61b3c62885fb0c5a116461e886b87461d9a434c86910d63da457c49238e1641ba421c923127a439c33d86970fea1efc421493d92461c2c192c93d06460c94881493d8d2a0c3c81a89fe92473dac491870b06464402491c9230cf61a5c3fa925913e9248e33d86970e163dac3fa87bf06461764874489d86462b12421c93d1316) (q (ReplayFast.packedGroup 6 0x28420083a907421d0c26c82c11cfd1d0e0ca86990fe647043fd86cf0be602047a08aab0bf60a9c13982550f3637145da874319ed0af61d083a908ee185c2818f7507421a4c33782bc864b1c6c2f983450be6148c8fa8eb5064a20420bac1750e351dee18e8b7286533f641938328812b011c04a474398ba392467f473b89d214044e3471b8102211235dc0bb246508462ff8aa68103020426c82110d2a0c54031866f1de6149c41f8db30e761a4c3ec83a90742041c15ec0b10f762fd2108c21105790ba61d483a10e850af617480810d2a0af42f9827904e602044d890a70e36425c84586bb06891c6e69a88fe857b34cc26c933714f60cac2968c09214d020615e848301011b8e2f98eb2882f149c00d810910210cf62938363031e064c08391c481031a5415e805d067a0a9c2f98345071a38542e192ad0102105c2a786e3063e31d46468c9920ee3192371ce6b17362f5483b8bc88a9f4d9c0774417a4421fd4351878d082e2aac38d42bd867a08462f982bd056e0d143bd821104ed0cf619e82e985d210fe2f985270cde153a1bac4770fb23cac1ba43fd80124c121bacedd1f010cf680382e8864b3e341a242e98be609cc1a282c117ed029e280832480c7029c34a82e900c61b8c1ba8ff31c7210fc18f83fd1801018e053869500c61b8c02e833c8e3703bc58f831f18bd0cf62b9867b0d321fec367833c882f3a44468841708321c6c1fa8f671acd1c6e22b8d82867b1c6c18f80ef1592385c19e471b95ca2bac2d08ad88e2b2f6c7b746e3814e148c33785f30a9f1acc32f9312890700246d244018a4e0d0c5b58e5e80c7029c031839b8d2a0ba618681231b49018e03180a70cde17cc17480092496458a174c37500c61b8c1a1859305d20c7c38d42e98cf61a5c3fa806305921b8c1a185890fda164c33785f3014e00242a7924b08da212c1748d01150a33fa174c47108de19ec16486970fe61d5417487fd0b7e1fec36787f50f1a1a8c3a686950e2a0e6c24182db042a4cfc5af91190eca1e4c0ce84370801212e6b28a851ac51c5624682d9061a4392371c54f014e17cc337867b0012492c2f986e3109633c4676845f13211b8e1c686970fea49643c685f3090a4d843228a6b1a0234145558ed10bc5153e05381ad0be619bc031800924960d4c1ba816b0cf61a5c3fa82c90dc60e341a185890b26153c3f646e38cf61a5c3fa878d0e2a23422a7c67b0d2e1fec2a786e308da351443d8cee8dc735dc6b986e31add23466088d028e2b19ec34b87f50f1a1c543fe85bf0d4621ec70c848d26c204046b38f671e1e2344836841890f734c469584571e511c566bb93611a89018e33d80a701de0dd42e186990ff61b3c0318b8f172e2e6c0e8c5fb1ce5018e33d8375014e06b42e180ef06a605ac535867b0d321ff42df87fb0a9e151c3fa86a317a22fbc38a8593068632dc1c68f0f08ae0fac46884190a7a01ac03181d08f6b3f845d4471597de1b8c5f045c38be640221bac0a702eb1a5402e40a78e2a05d40538d350b86424c42283751405170e193871502ea029c69a884510f62ada053c5c302ea029c38a90931a6a09044228695057e0c9c70d89fa8b87029c38a8aaf02ea34d443d8844814f029c38a87b513f2424c511822b0cf603bc27a86970ff6153c2e18a2a8f6b029c33d84f50d2e1fd43c68a01156a0e443da4a01908a1c540ba8d3510f7424c1bac2410d2a0dd2053c4f5108a05d438a867b0d2e1fd4193878d212634d41208695057e386c5008391014d1c5638a8a3f02ea1c5443d8e8b175121ee33d81750e2a21ec5cb8cb90d2e0e443fa878d01fe123243dc715064e289c164867b0d321fd43c68a8f08da1fb42c48343071a13d4242471582ea21ec51b8a31064e2d1c0778327169611b41fa8a690e2a2d42518ca3d146228d423683f514d21c5451d4a698b260d0c1c684f520ea44ea51bca37169121ee43d832702ea29a433d8e4094d321ec33d86990fea0c9c3fd854f0f1a383c5008a6f22de29b42c9834314d20e344e94e0f90f60c9c7078e269c971a542fd830d1e8d39065018a6b14cd38e62f98e249c1f19ec5354b1f88b2106243dc87b14e317cc1a2487b94e219ec475838d0d3205d43fa878d14d613d443d4a7182ea19ec55b8b8914d717cc4254a3f947e2d5251bc327146528b618f8c52944b2534190891c92570c9c18f8a2c91d727e4445c321156121ee5c49361171910fe5a68b55168e2d44077887b169505d634a884502ea04841048e0f06eb0afc70d417582ea20141ba843f09f60c9c51b443f86ea05d4402843f09f623aa21fc37502ea383c40284fb0cf617cc425888a86eb10fc34e87fb0a8e17cc1a283a901ae08241c681751c1e24ac1ba832714e10dd622f83eb06ea093412590d6925705d421f880511d70c9c535443f8be621141a2838d02ea383c402835311d624ac6178459087d23ae2f98345071a05d4707884506a623ac495c69d0ffa16fc3fd85470fea1a8c46884571e1e0fac20c819d00c601ac19381d091d720140ba85f3111619ec4258e0e91170c9c54b4175900a05d45a38a11169a23440e3894a887f10fc1ba4175900a383c42286950cf605d471c8a250be632dc425c45920ce10fe1538e4082eb383c42286951c7223ac33d86990ffa16fc3fd86cf0a8e201470785f3108a0d4c1a2838d02ea) (ReplayFast.packedGroup 6 0xcec0db86710bea4ac426a87f50de20e343df8dd70f260cec29481b70ce217d4049871d0322053c32786b28e3b03dc0778ddd04324d12378c7930ece0cea341c0090de118fe158844b0e3914c60728eb489ab4d7c34e86990cf623fa15ec9b10d0506de34a82bd0f260cec29481e30126063c38e81b710610cee04c82130f26135426c853110920c54442863f0d321fd46ee833b256d22168e686750cf6240461848498a6213548b184d509b20c543c945318132084c424888489ab02641098e37135a1a743fa87bf19c225c418f8c5f0f2613546498531195526c60188e0c935b25c404c879304261a743fa8ddd01ee3dec13780090ea61a543c9809903c6148c1868acd04d24bc24b8c099042621246dc80ee81474e44051818c83b706dc0ed48ff91fe30c2496d2210fe6470433a87ff23962aaa1d8c09107611e4e42287930827104c2724793907a4d7c3fd87930bea2864482935f107a1e4c2fa88b50ff524ae18f8a54920347343f2867b11ff13fc4b848d18a722a0a425c5390ec91e6e1cb89d28f271e6c3c9884a91130c7c522479b91a21e4e3c983270f260c8443d82130f3622168e6858d01dd1e6e33d8b428f2721ec10987930f3624aa3c9ca110cf621ec1098792812b0254152487d8732122a43dc099108921be4428a2490db256c193892c908f26741c889ac8ed30e8c3b44803805e3f5a041c4790105127e147849e8fa705ac40145df8cfa1f4a2ecc1e502d1153e3df8ce1107914662ec884687fb0c844fc41f1864e389a04cc1f100c602641fe8f0b09ab4a4410c831f0a9e32642c687e509fe261a1fec09903e24a4426a81f107fa026410c831f0a9e261c2c6887d0fca03dc30b84ed190113562ef83fd013207c4898831f18ea0e6426a85188bbf02640f88413864e0c7c52c43fd813207c40318f0a813307c41a9806326be1fd43df83fd0132104c2ef887b10de21b4298d35f0ff61b3c3fa87bf0a6211748349347063e08642d48ddd071a03dc6ad84d91e52321a437c86f10f74d7c3fa87bf063e2b846a08c928bbf4e142ef935f0ff61b3c18f88fe90df496c9af87fd0b7e1fec2a387f50d461efc1f245df863e316a209c09907fa4d7c3fa87bf03e2018c0f1831f0bbe21ec10c841310dd21ee572908b15cd177e64e908b193502661fe8099042f002423a409981320ff40f8821726be1fd43df86750a6221bc43d4531a6be1fd433a871b063e14c471a8c6e82430c7c62b409983e20ff403181210132150a090c3fd03e2085c09082bf00c61a5469685432712177a1fec3fd03e2018c2ec935f0ffa16fc3fd85470fea1a8c3df8327063e23c41f28a4490f70c7c29843fda6be1fd43df81f106a6018c1fe85d910f621b6436886f863e08646708c5e90db4d7c3f991c10ff61b3c33a8b05160621bc43687ff221647bc2fd8f3490f74d7c3fd86cf0fea496433a832710f6222495c8a0a91131efc10c874290f719d45068e3515451c6e3df871a90970c7c1938a4489f3086495b43fd83e217bc43d884b07fa19d461d8a2d09f203f418f869b04322b62425c87b03e20afc2f78889260a212c6218fdd00760c9c1fa8a04911322ec7198885864e240243dc1f100c6176618f8327149d07c60f8806317ba2e6c2ec8bd512ca13fc43d869c81330afc090809908e9176644281f100c62f745cd80ef12ca38cc5d685d90cf22eec2818314910b07c4272c4e51455212e2f782bf02424c1404cd389174202622ecc393167113961908b70855b276c27284ff138107c6442935f0ff61b3c15681f101de17645c781d1172d17669af87f50f7e17620f8c88526be1fd43df87ed110a07c40f182ad138e2e5a156c885136203ba10bc2bf266e0cac9178c0883e34d7c3f991c10fea49643df867503e203bc67089b110962ad44448a17171e2e5c10b832123de07b48858601055926c69af87fb0bde22d615f8ee125851f3e7708e5a855b14f415683708bbf144c2ef41f1a6be1fec36787f50f7e07c4077858d1bae234492c890503e717ec61341f18bde0afc09087cf260a4e2404c81f103e6091c47547cf91a21f3c45a48d1942e0c845ae488580c64d7c3fd86cf11a22e444d8888514622f2c0779069144528c60318b9103c603bc8458a2397b217bc15f8475177e310c1fa803a9363018c5c8935f0ff6151c5d189b1179640ac55f895b14030e448bd49b1910a018c9af87f50f1a078c4d88bd9138f422c07749b183c6018c5c88ba3157e0afc3d78e2d075613d417982f112b60e440358e3b15321232468c06311a22e4247fcc8f20d2326a468c8d126be1fec3678063179623fc5ec8991a0d203ba47fcb4f26be1fcc8e08695057e0c941959219177d23be1ae827091a3018c44288d117b2392c07748d183c61a547dd488580c6211a1f2cbdf07c921ee3fa884b8f7e1fb62ec80ee8f7717fc6e2479b8cf61e4e34c87f508270e4c95b43e589f63c3c22b83930bb214cc29c841304ba0f923a1c3930b511c6e1cc8884887f0e5c5c4440189f63c3a192c30d06cd0af61868d8a853f090c14f836682eb03bc10c8b3280c738e403140a1863e319a040c2b121f9018e38d843f01021a54031871b00ba331434e87f50ff61e34367906f1b3e028433a88ef19ae17fc2fd93611ad902861c68a7080c7018c38d8175064a02040508401057a367c040906f0e36)))) (q (q (ReplayFast.packedGroup 6 0x17cc22b82330d65094e0338bd116262e5c4b084ff0d3a1fd43fd87fd0f7e1a8c2a385bf07ca2fba04fcb3901dd019e033850112c1019e5e28b1317de19d40338bd920de026485180ee80cf2c4c0318bef114a48843fd87f30e6a470448280671706087c58f8bb71ca6140c2d6871480cf2c4c03186751142228c077854503c6147c1a982130fba2b14001824f04a6027c033827f019e4a7a589c90516262fba58fc7f3238239245b64b13a6be1fd492c87bf0cea03bc3d8870b17b12c462fd8f60961717b415f81fc96070cbc4a64b019e06256a434c46d10d122264448b34958718dc86d4aad8be62a3e40a8e250206014438145518aa23d3a504cc152279280e88891af0b7a465a4e3cc15215922262ff85fb16651b5e4448a168aa319b42d68a8e81d703ac36b40cd81ba12bc2a880cc92d33e8c4dc40e9821e042c0748316857b332c15e472f81c63682036c1770e5e01b245bc093116d23e63378f2290af00948b641a3857e1ea46d181a310f11dc63468ee68e3f1a24347850e81db38dc0048a6f0be619bc35987b101ee35a41cf881b074e282411082c101fe03b42c98351083e1c7c3b8811f0a26271c081471f92621c7c2fd84508ee3113479889691586215c15b86228e3f206c38f8fcb235e0f8c8d9471f9c02271c2e993751a9d03b607b8d690f6203fc498839f072a17e40768d850e823f2c8c783df235d03b63d880f71ad203fc1ca89310bf217cc33780090d6629bc1cf881b074e28242d6841f0ee2009450186a10a1a12a423f866b155a03b48008fcb210e4284060813911f20c7c38f47718f62002407b8d6914de03fc49883950bf20094501868b21fe1a7c3b891b2940734cc28991b2927f280c55b80f9127d28262f982c1261e002433786b3083e0a924a1d0191e9e092480d489d801229ba033c067013d202e00491d08fef3a548e247b18cde002479145678ace329a35ec5a70b6a22722b3c31f17c5095e5048b2d16422c4c12b87b123821af212bcb2d16422c4c12b85670d7b41445954567965e2c4c590880b0fee159a12bcb2d16422c4c29c825716021d94273894284af2c8458985290bea024c59885390d7a2c0c58585f504ad2c0e5988539141e2cac4079051135e3bdc59685f7165247a432f89128b0b19fc2fd8f2c8aff1e3476c40898afe148c778808910f636741ee805115f10226044857f0a4638dc74640898afe1ac42c2863d0d421a9c3468088940f13ac91246e98a721ba44d7499785ba04744cb923f056a00bc0988a06932f41e420692eb218a40f40a18fb889b7138426d895892bf007498645cf8a26173a49dc099132d1c1e29384b28543164c3448f330e0e02ec15082b11d091f66109809885cb0cd417246438c8e190a361d0d300c51a0e05d877c8c3b11ec32d910f0c3a123c40881ea82e33f340b846198442087c019459986121a34188449597e63de2224c5eb0c6a0e2e6f384490d8638c2123c93b063e24e2118cae9158d03160fa80c5048e08c2040c6f10d220202156c05100960a92040c5ef01021a0c2938671055a1a743fa87bf07160e347bb82fc871716a46eb821301de0264191821915e90ab62f785270ce213649138d5b0fb219841c6924b1aae483415640818102125434a859f0d060e2c188810909360ebc1bc89a08717041c3388b028103149c04083170cc211d2040c6830de2167c34a838b0f520c442cc802b015e02022ccc4930de20e2c34a87a90622042409181070ce21b34019895f00c23eb21c5c6710de2041c24986830b3e1a5458183110c32124c2cf80810c3219c409180611f5a16641e1834107150206249852716223ebc78f8080962304243388615160b00247044b038132332c00482bc95e718549654aef9f323e7c28a8f6295032a046578d58827f04fc0a08f7895cf1d0431a481d89b614e4235881c95a32f0c1584a6f8cde29ba566c31f180d2a660dd8a2e951f49b44a44a81995e35aa312c7171a86378c3124145816e2a3a09dcf4d1cc22a0409d81451ea12a067308a811e852a3e05282c48e931d246f84a6994d2116a306c0bb0c1928ee0c98a3b032107be0f780b701b12a1600d8d1893b7276c5794a8395a2047458840d981b20b12537c5f1239129b68088f730272414a535c3a3261d00fe064803e8f8748fc59f42758f864db413a4a698896160a52bc0930a52435212bc2570ea529567ef836884cf02c4004826691a314cc46843a7858200cc11083a68eef1ddc8404a458cca2f6c73a40d581aa3b4a51fc533242e484a51dc1ab03dd1f6e34987da81eb0b4407a4a378a063f3a51ad20b242528c6339923f06a1201e2b688071cd928b62ff920094470d441e6805104cd044e2f8842902261aac9364a0d8bfe3652502ce870851248e49180ee84af156412b49db872e2bba4e9cedd0705271e016801b005e4a5c7ad850c8fb70b4492b4301825606c418087da87130e241e449ad8a4e04246c492ca93271424911497189ee38621c7c5fb071e1ae225ac393096a2f7a491c46b09ba3bfa480cd1d16de0c9c52b48ff89de19f41de8539109d22168d688499a16264c6c34793841e035a392ce4f01dd03d623f80f48e3b02dc05c86268de306dc0d6408f8a52023c64f4531812614a44598531031d030e06187248c9f35e45b444d58bf61ffc4918808867749c41b441b78f26) (q (ReplayFast.packedGroup 6 0x1f1209dc08912b609fc4a94089819a25940dc8955011225741de85f10a4228c442f40cd8276033482d8bce819b04ec4a980cd12b605ec4ac85210a0e08d472e417b80b625844b28117122104ee4b1807112b603363d88a2480b72c2c02d895312ca25440bd895b02762574066895511623a5c5ef417b803208b202dcb0b12a22594204805b12b2006428f895b027601c44ae89630cfa162c5ef84b30f7a25540fe84a5077a264c2e2894b045624e202dc96500b607cc7f3405b881205ec4ad845700b6258c970895501121ba44ae860501dd016e33a935500b63c3a116c95301de2564585895120ee255a0f9c4d903e620a44b141f380e213ec4ad801912b106e60dc895312aa136c4ac850d141e1ff40f9922112c507ce507880f135e17dc12f895d11fe0e5c58041b992a6255426d867f053225644b081b912b6117c918880712c602244ae41b992c20a644a98df312b105ee4a88457072601c44b1859f027625745ef87c5096a16cc2df895508321c1c48e817b0ae2255a09dc95b12a201c44b1825f0276254c8ac850912aa25641c980ef14ca255a09dc95b00e2258c12f89510276141c4918954827725648778956819b256c4a9839917be1f142da80cd179e4d844ab40cd92b601c44b18bdf0f7a1d542838939227e253c911894b05ca2532044c0cd12ca00644b08689221e4a3c04440cd819a258473e825f0a1a125c37140cd92aa256406689511fce115c4b286e9022f17ec07740cd8b263ed4066850d04bd03362c98fb512aa00644b0895712ca1504044c59312aa254c3368823011203344a885f1073e38942ab8b050541033626e867f21760e443c5884f23820ed47c386b68113255433f89530cc229bc4a890bb0f1603bc8e091e080e307f4077858d00e225844b28a43057e084c2f6809880e32594077858d0cea4d7c8598b390fea1fec2fa92590d9e07cc4a8406d9bae03ba032c4590cfa28b408b852d1606253c032928f0a0e29ec512406592b2016e2998956807f016c3fd86cf007d016e9af8964807f254407785a112c900e620681b906d500d665680ee803301c41da85eb006a155c39682bb1e420e34032905b003202243378563001201b401f8dc3075a0dbc09d82df00b62e9c01c84c1077a0f644f389cd133e1eac1fa84af20f9016e8fa905b026220043468f168073016c5d38969137e270441c91a521923ef483e83bb033a00e406480dd11f603342ef822d0e090b7e8fa80091e42410c816869f0e7a0e2c5d382de87170bbc098413b85761cb403280090bd600d42ab806d007e370c8fa8071076a3c8482d80190112160435085230d1a04c409d81a720860b7e7388968834f0e541de89a680e317ac01a85570e5a0aec790806520b60064044800900da304c01f9191218a3ee481e8dc3028647d44b480710d42466c3468131095501c639682bb1e42019482d85eb006a155c004806d1826464404490c5007e40f47dc81431b860eb40648019233a067421d807722aa19bc34f873d25060b7417782eb05da41e48b9910d01ba0a2c213406da0b61cb42f5866f1b82097c34485091bee1cf41768a8e807f0aec00c872d0112044495a40358e5a0aec790806520b60224337865f0cce19642ca85970b2616b490186730e7a0b0c95991f5009601b401a812f0366251c09880b7254e098417a871d00e22dd4498803e80e300fc1ca8931077a35345bd814312d100fe7e98f4f202e40648069031007e407201ac06d05760194901872d0cde197c33386590e7a012c01a85952566164c82d86730b5a165c00c80890bd6158c5d38969098239c403890d11ffe421487a817703320b7c464911680e3069c03884af1fee43140bb876a80e33f6c82b905902ee0b7c464905c80db019482d865905860aec901872d0cde197c333873d009647d42ca92b30b2619cc7908019011218a42b1876f00e2410c8d290c923223fe45d3907d034e01b2038c04b0ede416c09781b3128e04c4953807105ea1c747f1839520823d24817904500aa127a036c4af00d90aee032905b0bd639f46098d8480cb1cb40328089003237541c5862705761ee41938b988f730fd43dc438b8e5a17ac31a838b011200646ea80650b06147c4da810f20851ee61938bc68c4f2a9454883f514e511264d189ee80cb0064396866f00c600240308e3706223e8402a8627089244f48ad916b011242d40ce85eb0b0618f48b0851f04c609a4087911d1fea303c14380648c4f17ac044866f0012018471b831100320cac2c186350a3e17dc087834b08a240b22bcc5230fb9155e80983cc87a73fa47f582491e7d00661e980190bd6155c39685eb0cde02e40048eeb2126088435993050aee2be22abcf071cf51556151863887a700642aa85570bd61ee200cc72d0bd619bc0148019004e00ac00486b3260a15dc1d68e7d128a0f4a29ac51f0a06161a044c5eb011215f475940898bd619bc04485790c7a18d400485348957130497e83db09564672056c0ad015e189a3dac69324c51b6e33786da8107020c7ae45458a5217d445b44e789ce14e48f244ff81f603e45a443e5817202a405d80af010e39ec162406797de4d7c3fa878d07ca019c5d484f50f6a0e445cb87b112090f965ec8067175213d434e87f50f7e09fe6ec80ee84a70cbc5b64067920a2c4c1298bd90a4e2e5c0338bd10ce2) (ReplayFast.packedGroup 6 0x4d841c683d108460fb413d8a6e896b07dc4bf8985130e28dc0818089130107de4378985130e00fc9af87f50f7e1fcc33a84b512ea1c6c4bb8527130207dc06d82d50206140c26444b5930a261c9af87f524b21efc33a870b130106e64ba80db81b6260c2dc897a81b702244c280db25c225dc877897a81b725e422b84e30dd217dc3d481fc811312d492c87bf0cea0224670821310de1c2c04c81fc8113036c437869500ba022206dc03f063e25fa044c4c126be1fec36780db221641a41538089133a080c43640898982036c9af87fb0d9e1fcc8e0910b0cea17ec35c83551ee218b42b281b9143217d404440db898200fc33a89e30b1a036c12341b9931620b40dc44c1807e130418f8982898300fc9af87fb0d9e41a418f832712421ec44ba44b58cea3a22074c0e9066d12be2fa87b6895b0c1c09144ab81261d9c54284b71021127e193892688fb2f5c03144658556442a21dc93f01f603f44fc442794ee0e4c1cb90ab14ce03e45c443398d121a7c51889fe860336942f989491d6a0ce2173c67b05cd0b7e0d582de835f06bc18042398b3608e220fc06717d9106e27e8a00849711f46f540f3975603ca003c24b000d0eb6346910e85430a841cf85f3208e2a3a1c7c30704190e2e07682cd863e040a089c5b7220903b675c80ed1c6e2f42076c0ef17aa17ec0768bcb0b1a044c6e78b8e82272f5407684ab179503b60768eb91c462f4c314838a81db03b45e98b4d17aa17ec6d5810281db0e3c5e585f3075a03b455e8a8f179a03b45c78b4d0f960fd45de40ed875a313c5de846d071e2f2c55e85f3169a03b440a8351179a162408940ed871e2f2c20d83ed075a313c75c8bbd08da2af45a680ed179a163c089c5f90d0a0b3408140ed8012397420f87b10cde1a242c98113007e03b41dd441b9d720e3c5e58abd001239743d883ad0cde2d3421387cb0836107c5e686890b26044c0769042875b0e3c5e585f3075a2e3c004875a875b2ef422c83f5084e0e3497083ac884f0e3c5e585f3169a20545e687cb15790eb65de8bb119621eaa1c7cb4d071e2ec41d68bd50d0e109c5c7858d0bf6373a213c5f50a4a2f54081833509a90eb65d88427171e2ec46278bbd007e136c1d687990fc62f521d6cc4f0f1a0eb46e38a1e884f313c2c684db0b810e3e75c81b717a6167c5a6838f171e11641c992e108330eac8c3438f977a10642928f3d17aa040c1c683350d020e3a20ccc4f179e36da203c13921010eb63c687a310d10e9e0358f888717040c4738bd526be1fec3678bd10f622e3c2d080ee86e32e9c1798d3a86df41241ef903685b32cd44448b3c85970e7c1d3410386de313c1b88103192e31ac34e87f50f1a2d941938a4d0f6231641c8897112f9040e1c58371059617ac16c836f1c462ff40818ae1192208ac5618419084d0b2e570836f189e0dc42f982cb0d12389440a8b6512fa01ac07e80090aa10b2e6fe8c4516ca324464a8ae106e225f471182ca85b30b641d6821306e217ac1b787b11a6a0d1481d804b0fcd0b661098371192a0b6471c8c9085b32d941d6836f189e0dc43d88c590722320c64c87bb05b215fc3f043bb80d63d3a1b7c36f192e127c34e88f10ff61b3c1b7837100ba1ec464a8c59080e32621b7c3bb06e217ac9709047087611941b743bb86e232546fe8c450776488c5b28ae112fa0b2c12f8c90877737f46228ae1192a0dc44be806b190612b44be8ae100d6141463c8c9107760ef41838f970fe232642a08f9e895b164c7da8c5908b23f0a24fc49f192e13644be84eb105231e224fc50112f90dc624f8c8f06e232546498c9909571514478449f95c22d9464c8c8f18b20e4c10c92b706461f8462284071c6e3252203c5a119250b2e5fe85bb05961b7c64b42cb859616ec1dd42cb97fa08ac34282cb00d64b8462780fd09ee3944109849f080e163c649449f8be60e341c8834318b2481447844079c3216d4203846d19050eee4be8c9117fa31e41de899686df32441dd8c8f06de2b821ddcc9117fa17ac9708a3118f20ef4570863712110dc65b28371034623b2081c5eb212639f4081821306f2119497083ba88cb0a84712443b96ca388c1b84427992225f45708c790bd6304c71044198d160b0c20c830707151066570897d00d6084c5fe83bb192211046ae43bb97fa25f441484d9189e17ac40a838d16ca03f46a58e18875b2d645b2438b96ca0dc61918c4486df2ff41158b6505960864256846912fa01ac728824f01ee03f407c8733189e293435292b6853f128414f42e5a33218ba16fc17f1e190aee0eb8a14853317ec374427f84da063a11ad11b21b908b63ea806283ef338493941f3864e00fa0dcc6750d2e1fcc8e086010fea49643df8ce1162207b47b88aab0ffe11940fb83130a7a0dc20bdc31f007d04ee4eb89bd133a278c42589e481131a743fa87bf00b71f64670403f80b625840448963027600fa044c0890d164b74032408980b62584044845912a204ee03280cd80124012044c0ef00b625844b289550cfe4a3c921406580ca256c4a9808912a20e6402d8961075611648c340658112254402d8961019a25940fe813b00ca257209dc089019a388c55640cd92c6022402d803f12c102264b280cd0112258c78a807112b6143c2f8866f0372148473c4089819a25544a992450112256c1cb813b2452))) (q (ReplayFast.packedGroup 6 0xa6027802b05a211dc014850315e2185c418810a80531a4c05e8477009e0b3c168802900660de426982ef134100a601482cf05a202f40418b18805301f405e802b05a2198c2f982e900524d041c786e1107e217203ec2cf05a202f404186630bde035c41482e9199a01f206bc2cf0fce013c111408388ee14942fa80832672332c15240bd8ce2198c24b804f0a0a00ac24d8193059e02f406b86b280fb0b4433182e901560c4413a807c8257146459b883c81af0b3c65940bd854a17d4157404f80560b3c048804f00a2012c15680530d6214140c982ae80570b3c01580bd012311dc2fa8091074a013415240bd817a012c20b82cf005602f402880530a0a0aba05ec02b106e0b3c029850508ee02f417d82fc817b1ac429381eb01962d4c06a8363167d014e23b8f2b0d62149c1568333079e0252015c2d1059e198c3499005005600cc05e85031ca6147c174837900a6268205ec0bd01ae07ac2f98663200a33a40958707062104ae05e80d70bde1c5c09592670c4644f48b6916b0d6a367a095c0d70be60b3c5a980bd00561c5c0d88781184a22a206bc0bd0cc61d4c0f540bd8cc640141678329017a1d4c0658b530446035a05ec02b066e0b3c16880330d6202f408591e702560e0c0d7855d0da102f62f78337071e198c80280bd04d6026413340bd80560b3c0ef81d9066e0b440198367068e02f41e089fe866f0e3c19482cf05a200ac0198663200a0bb41b189b10132246411843298be600ac16882cf208e00ca015c663200a00ac0b88dad06c20d8c03e402b8056198c80286171ca6147c3ee861285f7013408482ae85bf0b4476f92792389083634984770a0a2e5410642af90f62402095c12b05f60bbc52a426790924582090c121171907f604c82bf109243c47e19111209245841248363048e050c86641cb80663f34085417b82f6004a013c02f0036009c016866f0b5a099a0a9c51d039504fe686813f10061a4c00d81290db21bb423f82d10d26002436d9306827f00bc16f82af25ea1b94004801b0ce204a434986d90a4a0dd4194802f004e00b40a9847f05a2172418281bd066e07f414a813e83fb04a434982d10ce21b6423f852506ea1724182832903fa04fe48c813f048d0cde1af8311075a07aa0fec35d069904fe439813f03f90ca623f82d10fb6048c2e442df8cde04a41688693021e34341d1864117e901fe18889fe80fb01fc03e807b06364ccc8ad4287a63e00fa142c0fd002509ee3d8884484b74e1c1b640e189522a2c29c80e084af08242508272848b202c08741ff864e27f20fecf5f0292415a0fdc39112e107e602c92f883ef4a2c27f8a3301fa28420f9c21907320b6c3a78751094e1af20f4c2191bbd068641481a0837f0c7c63d41a18d421a240d041b9807e068e18f80888343047c91f83dc833f114c4a4419584ae2cc20b9c2b5056600c4122415f81f600fa0acc9d30561049e60a8c02814f36cc86581590efe13640af847d02e6013410f87690e76049c053935f154216820b9c4d908fa147c3388337078e16bc7bb415f92520566865877f1b66147c0ac858d0de20b7426c815f0cea4d7c2fd910b23de1fd43f9834b0f7e496426481a906aa07fc2f1415fa6f613b433c807113aa1a648e684731b6905662c6877f09b205646a9815f0a4e02046ab819526be290c3fa87f30f7e132416a8fd882bf0ca40acc58d0d2a1dfc26c851f02b2357c34c91cd0fea1fcc3df84c905aa107a0acc159167219d439d415989b20e340fd8393014d049e68b8019125103862978a9281bf246406dcba7048d031e0be810e818308ac60d40ad99c203ba037c2df02fe079a014d16709520b7403d807d00f201fc84f91231ffa01bc84182f505e644548bb92ab03f20684014904b01be05cc0af815903d21c4c6d480ad0b7608ba014d167095201bc84182ef00fa448c17a82f313be01ec955802700523c9c16e80c10e6225242938477102e0c5c2d6877881834454879922d07f223d2037c07d224601ec84f802722ce0b7409380e10dfe4bcc94480c7209601bc178917725561ca414388f502d64f84879406f80f6427c09386ff26024bcc0cf80e100fe468c03c8ffd00fa448c0379115050a3f1c12d80c10cae0fbc98a40c785ba01ec84f81270dfe4c0403f91a300f23ff406391aa811307f443780890206261c4c081b901b6260c0d18974837306fc4bf80890206261c2a281b8837f022408181bf130e06e44c041bf8f6207ca0adc38d02ad02260fe801302b61364284850712ee25e4235886f13023bfc4bf80190f62260c4ba83910111056e18a886e81d30e8c6b48bd7009a03a2044d1f70f1647044c3858512f5004e13d87f323821fec36787f524b207dc4c1808912f226144c386751056209c27489811ee21ffc2d085fd0b0a2c44555854b08c60a049a981bf0e7e056c22a83fb00260ddc94385e288ab20ac13d87fb0d9e07dc4c189810bfa261c3f991c1130a19d43ff808912f213a455582811ee2152c4138b1108c64d4c39f85fb0fea49642f085e50b224a1a0fbce3703f902260448975130e09ec3fd86cf03ee260c2d0898083ef07dc4bf805d03e707cc490427b930e4d7c4c24089930207dc4bf8985130e022408180191306148425a89770be212a4415882709ea48845888fd519522aac3fa846308aa06a4140878d08ce) (q (ReplayFast.packedGroup 6 0x3e4c89c809513de27cc4fb896f07c601ea04ac349182a44e47c98cd50292066c014409188ee01346f688f308ee00ac4d68107003e013404880331bda02a40cd8e03012902a623b802b135a041c00f804d012200cc6f680c5099e02a2062c477005626b4083801f009a02440198ded23be02a66d8809585821c02048c4770156220c65186210d1e451a03dc6810a99013624d92e1015100ae293802b00120242015c02b0302041c084807b003e11dc338804d012a1a3c08d812313560b4c102820f052209dc2f98ec5167d02f60d68b84812b0254054c04d167d025601581090936025408f860b06f236c41d740958056126c00f86c500f619041608714809b007c186402b812a02a4017804d057e00aa026c0bd0c2e02a444f8527006202548f5801f0d8a19c400480c903b205fc06282b7009a08dc11e891b164503265d3899b009902f623b92cb01520e844d840a9812a11dc96592270a4e47ac00f807b0ce202a405e80c9075e03cc30c85ad01e20c3409184c513fd03ce2f9931704e605fc3c2836481af21c453640c9803e025405480bd08ee149c8f5808d1e0a03161388785064902f623b92cb0a4e47ac30b801f0ce202f41d787011e0a0fc40fe40bd861a02ce0918e1c8153149c3388906812b007c3628095003e06b429391eb061e185c1a48c151d96369405485f5012622cc51d8ce9148221e2054c01f0692149c8f5830f08ee4b2c30b816b075e013c7828a3b1fda2a6c0598ce7020a3e4a04ac52723d606b4187861708ee4b2c3628379012a064c67481ab069e049a04ac17f1c260a1a048d0050fba12ca03fcd7f045630ba03ed0651f3605048ae404d861a4582024d39304f100ae61f8ec880530d244e3401f8ce211dc349801f00a600ac014800913621d7a014c02b0426014c014801f0d2611dc004881700fa01fc028804d1e0a012419992cb0d62024459f8d85098e0c141ae9284812313642c48e8d0fca297a03fc4770ce2002402986930e1a00aa03ec477003e19c400488e90056014c03e8525170211dc34980530012007c338881700fe361203ec0090ce21a4c0158477040e014c023cf05044500ae014801f08ee19c40158617008e01f404892cb06e60bf4355887b012a38dc13340958d9a1a4c1c4887b012a2a3442481fd2342246449d40958b8e0bd43d488490129024603e80470056185c014801f08ee19c404880cd013200242e387a91092025417a9160812b41247e19081235e04e449a4091808e01f42dd8053005200ac30b8671113602442928906812302641d7804b10ea21240fe911121e244bc0628ffa80fb00a4015861708ee01f435885f50bde0f1c188902d22c23e844cd813920d6020e26389fe80fb00ac30b802900fa149429381eb10f6054c18890b480fb00a43389264809f3bbc9654047819a00240158053003e1a4c23b8671102e134496582fd1b0a1ac43a3804e805700ac6c2849b023d00ae33884770d26007c029802b0d52205c03f80290bea10c435887470c260c5c26384bf008e09b408c85ef0bea246403e8b1d164a2d04299888480ff1d1c10585c90b39011e23b8693003e00a4029802b0d5217d440b84310d6219c43a38613062e131c02392c7060a01fc2cd820f12be0d6413880bb015202e419e808680ff01fc0e581070121011e3388747003a0424023859d10f6172496383051d1a01fe14d88ee805701fc05e80090106025406480d7003e205c029859d078a11dc33888430066041c349802b0a4a376c21140d78106007c0048817017a19c42cd8e0514fd03260418693001211dc3388e0509a502f600f800901061a4c3388e0504950256421801f0d2611dc24d84d314f20de470f800908ee19c440b890d0c2a04fa041c009017a04a434984770ce200ac041810a805700ac04a40bd80121d4a03fc01d00fd024643d8e8c81071494863407f808e0a92029c00900a617cc421807f02520ba41a2407f803e002440b864100fe125c3ee407f94e2014e00f8009102e16b411084770db63694029807f0eae361203fc69301e603d2029c01f0012205c398864109321f72027c59d0ebe00ae00e87928053141434986a0803f199c01492ef003e013c01482d1059e11dc28280531bde0cca00fc01f0052361200fc04f003e00ac37382cf05a211dc01492cb021200cc33886630d260af47298ded098e0f2c1e1807d00fe0c444098849043600948d7407f9bf211248ad407d81320c446fc81b8809f00a416882cf00fa013a00fc2cf003e084c111805309b204ac00f82cf0446012436580291ca600ac16e8b3f05de0bac18887af10921dda00fc2d10052059c729802b059e11dc43d801f05fa042c76e8095008e0f242f78849219a468484e8ffb02de189a00fc0291ca621ec16786b1012a0ccc00f8b3f05da07f4188401f8d6200a4729802b059e198c34984770ce23484951829b053a02dc05d836b003e157431c83111092128a03ec5250bea49f404883730066042c1c0876c809f00a401582d1059e11dc048837302160b7c701402980560b441678663009e3a1c014807900660ba41ce837900fa01fc1c782cf095226c4409809913fe212417782ed05d63f0c8d09175232e43348409111019201dc21c813d024901fe02782cf05a200a403c803306f2083402782cf05a200a403c803306f201fa03ec02b0a69) (ReplayFast.packedGroup 6 0x165416085f30c3200cc156834480eb38dc05e4029858238dc2f9802900ea02ac05b81bb037a04fc004815302aa06b409241558cde288c3da8593047d054e00c92e10d1620a487f84b906121b6c0aa413f8032156203ac01900ea157c2278f0280eb006403a8593088a157203ac029058238dc2f9813f1c6e01d405e41258616282203ac5f3058201d40148e370526049203ace37005217cc1608075027f1a2c41482c31192130c184830526da155203ac2c10be6232403a8e37005204963da936d054618ea03ace3702f100a600c8029015602bc2ae40298be6199c2ab8e37003219bc014812500ea04fc18483110162411c3b8413f8cba0b0c00c8511027d01d6333865d0cc62a62014c0751c6e0c4400c805d03d605bc0d68153005105be188801f02de0fca03ac5f30cce155c32e8e3705860c2405882ed113601d431e41258032049478141bf95ce39120bcc441061606b4882856702f22b341158af682f32d5c1158ac682a338dc42240a1837e2eca03ac3e51f09019618490fe8043034c21a819a8027008403280a100ea1ec4032802100e61fd43c68695063e0544629801318a9054601080730fea1d340318213063e01d4032878d0d2a07e416d817900ba05420bcc31f02f20c7c34a828482f301cc3fd86cf02f107e601080730fea0c7c03a80650ff61b3c3c686950c9201740a882d7090e05e663a85a118dd054663890bb18fd01d6032802100e61fd43c68695063e319c4708a75002711ac77c801280cb00842c9822d063e01d40a8821f00ca1aac292851f1f4e040c73e8c61064e29d46f08a4a82a301cc3fa87a32672230c46a88c7117a1cac2a088de80cb164c116821f00ea084c010869100e61fd43a68a4500ca198c0018073063e029c3fd873503fe093c1128073063e1fcc1938a491496218c52c40758a4e1a5402e87b10b2608b410f802100e61fd43a68213063e1fec3678075148a0024032c5930cde1a447d380650cd501d645e8dad11b2116497240658cd20b1c6e482fc8043164c010822d00ca4ce42c98bdb043e1ec40048d691dba3d6a032c07500ce01940a88bbb170e354456484e922550546077807500ce019403987f3238207e47b8407580ca164c010822d0d22006473e8eb91fb237dc7f28559001246c48b582ed185501960328e3700cd0196010880501da117c7ec80730ffa16fc2b68fe501d9011622f80ec804301cc3fe8045040a03b40a886950a1600842c9866f0d86459c79387b1059601d417c8b3b00c90546449888f141e22b204dc77b16b901162f98073040a137c07687f50f1a080402280671cfa164c2ab8179013617dc381815082f31a5402e8a74808b1ff42df87f323821fec36787f50f1a01144c88b8a808b4cd46b885390eca0d5c5c4804502f2207a102c89d0032019c03987f323821fd43c68201041a2e2c1028b8c841b01cc3fa878d113a080400c80670fe647041068b9d175e3c5436e420d840a42ec5cf42058b0a03ba100cbbb175a42ec5cd41f9a4aa3aec2a08c4080e701cc00f935f214e1a72006c00d03f107f600686308397003437d41c3801a1cda00ac00d002906c6006927e835f003437b4097801a025a0cdc00d26a50646006931483030034926417f9c2605ea0b7c511003e144a0a0c691121608ec2e8413f905e05ea095c45f249d04a61cc821903e6191c32485a71d2e21f2093c44104ad0496227926a8237117c03d411999ba4054664410b872610fa084c509034103d603583eb09f21dca079cea701dd03c65e2831f191103967578ea8819303f434d40b39d562f2201cc22b05ba08041d340079c6e3704711829f000e0b0c34580250f861e82003c0071f423704711829f05861a2c71b903920d600e409c8df9205a0d8498c8ad31236098c3b1831b180100e64f589e913ce17ec42b40079f423704711829f220a0b0c3458353253244a45698b15000e047401c906a81533e247dc85bd1f9501d603a83dc80ef0d7c0f540758012043c24e85af0eb1013e2108cdf032603946d0404d838614f42b7400d801a013c9af804c80e7029c34e404f80ea01cc3fa80a9009d01ce3fa87a300e601dc06488d70032040c05988dc81930c7c0068695083e00643fa831f01da1e8c03980771156146c44a40b38a362312054d2590f3e02ca03ac0750e7203bc03ac04d001a01dc03a891526bd003600680a8818b03f462740b39c7a234a054c761110e0c74440404f919a0c7c44b404d809e237201dd2cb08f20f22006c0a9009a031403b80750166187c006803b1d7a1fda062c04d0342136406280c9007e213407d87c9112903260d084d901922064747883a819303f43e4832710b10316054804d0342142442a888c816712c493740a98716013405480c5019202cc06280c909620c9c18f81a101e2230428288be81e3068403b84a9046a14344578851095a1d4a064c1a100e601dc01f888d0a0a2244239852f26f208d43d2887f0d7e0c1c5038dc10f59031625881a109b201cc03b80750f0e391c3d3838d0aa60314077879f1156225c2f488150f59031603b80730f0e1e943c790b901670c7c41540a9912a0c7c46240958456024621d8246809f0c7c455404d914e0c7c46d402ba5c2007c18685270ce202cc293804d08ee00ac0c88093009e0e0c4ff404d842e0134970801f01220c3c0d68349182a))))) (q (q (q (ReplayFast.packedGroup 6 0x20403881a109b20e4c07a8b0f0236115c03881a109b202041c980f5016604842ac81370a722b3c08d845702f204dc04080710342048428685271132047483f40818102048408d80710342136401f89a91392141412380f313960e4c10c91d7256e1ecc78740f380e20684282811b0242102426c80f3016502060a58081048d052e09b896c8103046c2408121081201c409b8081004e266c2f98a8f024e45f44e6408182360e44090807103421364040817902d600fc4e489cb08ae243c0948219117202cc3d98101254a41b42b6412180e2068426c8179026e148c2838509024225b401f89a913720b24343846b139e263c37189ca824301c40bc8523026e068428388990a12052c6108b090242347a0a5c1af063e2b7c08d8391035e01c407e81a109b238643ca831f0b9a04dc035814b039a04745fd41cd80e206842838c76835f01c40bc8523026e0684283889916962aec5d7812180d6122208dc0710342136409b811b0a0e14240908c19171a33ac679899901fa047436987091bca052a090c07102f21ec40d085090a4612aa08dc179035e07fc09087b100e2068426c811b039a07e45e2857303d234aa0fcc1cd00e2068426c81f915762e7c076806b08be34fa0fcc0710342136463481e903f1046e059813712da02244e889c9139e0cd408d41ff835e08040ff8cea840301c40bc800923d107fe038802719fa2e340d084d9133207a457e41af835e01c40bc8527095d06be03881a10a0a04dc60c8c5719f626646798297016504de0388e2301c903ce0388027139226e44e8899908ba0a644e740b187420ea405840f1867e05740104071810201c42ed4081863a0c8c5b14071825a05e440580f100e2162c64580b30cea4b1404c407180e204dc64580f1036e01cc3fa87bf02f203cc04c821319c235cc6b68d0101021c6c69440f3991603c40db80730fea49643df80b30cea05e438580f280e304dc64580f1036e01cc3fa92590f7e02cc33a817917822f140408b9f00e238cc5c6870b01dd04de64580f1016605e407981b700e61fd43df8ce10a8a1f62092c6750d321fcc8e086010ffa16fc3aa87fb0d9e1fd43a6845f09f63a8c7399067246215d430186b50a720b9c06e8137035d03c60e681790f6203c40ff831f024907fe64580b326be1fcc8e087fb0d9e19d40bc80ef171a41a488587ff0fae03b2092cc8b01664d7c3fd86cf01e205e43d881ff024a03b40779069171907fe0f1908b190d049664580b326be1fec36780f102f21ec471b812519f634047b39062824b322c059935f0ff61b3c07881250b423592092cc8b01664d7c3fd86cf01e21174834812517f2029c780412581e2322c059935f0ff61b3c83488fd0ffa16fc0bc87b100c6084c33a835302d600ac6948d2f024a1a6a0fcc31f15bd03c671b80f0839b321418f8bbe819f033c0c041bf990a009c64441bb8be63fc20bcc179063e28720bcca4b064e2d8a069c0d3039a15d2096c12d1b9a3c2478e412d9b9a4c8c78e812d07be24ba096c12d0d5a09e20bac139048d04b6096866d0ce21e5c2878f24825b05e40ba8655037619340fc82ff06c606fc09686af0ca219b433885d7098e132c2c08d331e4907e60bc835d1b7605e41b0835d03f2395c3368ed5029205ea0fcc17906c206fc2618966837f06ec0ba8179025a193432a830306ba4c6a0ddc17502f219b476d836305ea39a4714817b027a37320bacedb0cda0c32096c12d057205d20bcc66d06223b6a0bac66d004a086c797416797260c7c62e412d8ce20ae433780251e5e335c0b382631d0205d40bc86f100e61fd43df9259025a06ec077821905b106ee2c582550d5e1ab430285f90bce375c68d83ed071a06ea0bcc1790c0a17e46cb4175804a3cbc337817503f236320bac2631d02095433880251e5e335c15386af0d5a1bc403987f50f7e49640ba8dd7264a1e241c681bf07da06ee132842a82cf0ae433880251e5e335c153866f1d62059c0dd80ef1b1a366c33a935f0fea1c6c1938d11153a39342088766837719bc0dd81f99b22363a0ddc67119ae19b437880730fea1fec3df86cf264a06fc0fc81bb05ca107a0fcc5dd0de201cc3fa87bf0b46084c6eb838d24b244b20dfcd152216344a0ddca9f064e25ca0b3c66f02ce18142fc8d9717de1bc403987f50f7e216c2b9416f84222a8a0b3c66f02f2059c236816e82f328346c9416f81de19dc378858b00e61fcc20282d52399059e6ba85ff1ae505561508e2482a704ac076413f893e00fa092c0fd03f9047e8c2806681c30e2c5b38de909e2026e04d83230c1d02f682484071f8500f601e81990d9102d613480988157316c18f8b9080cb06dc28c40378d2a3b32019c03f142e03ec5c4402981c22a2c4688a88804f009c32c86a10be605440148e3705860c2400c8fcd006602f428680270cbe36940a84027827e019471b85f30032009c01b852b073e48d43448ae7023e1a2c19c40378be61eda013c13f00321dc471b801900ca20040f5813f0be60f3408792ef0d1a1a843378027024a059c00482cb00f202ac40d8275016a3f4c80590171e9e40c401b900c827f17cc3db92ef092e1a8471b929a80cb120c00c8e3700ca1ec409280190ee104962f992ef1c6e155c00c866f0d1620a41be91f50e0643fc184802909ae49e400480b4817b164c2ca81be8067) (ReplayFast.packedGroup 6 0x3dc6ee842d071a375c0c74249871a375c57242178de201cc3fa878d00721e6c09292590f7e31bc63a86750e1622ea0edc5f508520ec4211418f84322b92092c6f100e61fec2fa80ef024a22d437880ef0bea019c859807301de1fd43df8dd7071a02b410992590b1a44b427241258de201cc3fa87bf015a084c92c80ef0b1a375c1c6912d108903c616e8c0b2051028e0588c2a80a30144387408f8b86023c0d081e3023604241d58216811f148c04780f10236078c186818f266e096c05185870012049404c891901be05ec0868b070dea2faa0c7c08f04da05e6004817881e3148c9788123015709b4080408f8a46220c0f1818f03b6078c4184049815601cc3f991c10ff61b3c16e80491942232c2fd867520c6442c5ad86b90a7a0d5414080f080930c8418f8a21063e0124153910b17b9012604985f5009209e40478453106508fe2fa8521020108b68a491430a2a423210bc2170b06148435586b11baa09142848b3f1b0a043c116823f070a0d442138248847f361428382b51e6208fa124c10f045a29dc6c2813704360bbc5d38091136200fc10c90ec848b1a7c59f423f842e160c35888150a4237542848635021e08b42288931084e03fc2fd918e842f141c59f8d850d3e112c10b823d8012085210bc507047a2cfc2848d850e223a6c5d3803f0896233c1da869f0aee14b426c8e23048e022411f8245181a002410b82ed1e7217dc12489b70af226c44f28219072e43b2124c32f16ee1e746f44245837a158211fcd850e223a6c116844b08a2075c1978561037a303211ed399005e089211dc2b11b0908de2268214846b0eac0288a850a4217d4502422d86de3d3a112c7111b09034e3b2911916be110c14180d2844713cc07e8a3e825b04b47624221825a091210dc12d0999085e0968a68842b04b45684211825a0e22107c12d163508360968820841704b43af4207825a0a22102c12d080508060968ec083ff04b45174061825a01820fcc12d08b507a609685ca839b04b42e441bf825a0bda0ddc12d250506be09691d0830f04b40c3419d825a4b420cac12d0e450606096926c82f304b4925414b825a1b32042c12d010904fe096820a801f04b4007413b825a083a09bc12d0e8d04be09688e8824b04b43794121825a1baa08ec12d040d03d6096866a8193296477b8a5081671f4c52380fd142501d617683b880e32ee407c8a86806f381c097847b05f90056072801500ea019434a81ad01920c34091811d00e202cc81a80370a2603d42d78b3e81eb04b41938695061a492c07a891f0b7611046e540f5825a0c9c9258933126e1a7433a87f50d461e34537892d01ea2492059c0b3019101c60648695061a01c434a80e500ea032400a830d0246084c0329035136626dc4b58125027e15e4627411d835a039426c850109ea3bcc18a813e8193032428082468193039400a807500ca1a5408e80c90f6222741868247021e10ec2e740c98ae6084c34e87f50e9a048409b8675048e032457d4137983e33c475289a48243084c34e87f50e9a0c7c3fd86cf0f1a1a8c123812115aa3a9458641218cea16843dd8adb01eb11641c889f1217603d412e8e54823b01d40d68695083e1a743f991c1061a2abc564867b01de4b6488540f5872244ea074c0fd1a461a6a072c695061a03a40728065037603d48b040e981ca005403286950be20e8c2928d6901d20f3c249830d0246227428886db24c243f2080c12d0d6503d603a8153064e331c6368a9681cb0e6c032401580ca018c3d8806500c629ac0328063002a13d42f88345071a1a743fa878d016b4d8401c401580ca018c00a889d1de5005603a8695002a3a2c20f401580ca01d403185f1068a0e3400a80b51cc62eb205ac0631622117c44e8c4e802b03bc52e8c370d321fcc3aa87fb0a8e1fd43c6806309ea0c9c5518a3d154e282c164889d152a25c48fb8485091a117c092847108de04041f582150492005203ac69500e901960d68065016a03940db8121023a35f48df87fd0b7e1fd43c68d0f01ea1002090c0b5036e1a5408e830d1d86488409187fd0b7e04840158475032a14441f4813a82431a541d58513182d04760968695061a048c8e840f59a1e27940fd8d3900562a02069c765267e034c0ce8180816b019407a811b0a46078c08e80f70eea02d499b832b0ab6302208ec06501ea4d7c3fa874d023603940db831f17fe1f64751411b825a202a07ac0e5036e3c2a079c2bf0bde1f3c01c40e5836e2afc059c695061a01c681a803e8073039408d840900e20684079850501ea115c01c859f07261062040c547083500e603881a101e61414040811b026e02cc1c68391184234942f98815161200e469340b39c6e01c40d080f30a0a020408d840909b204dc08e85f3151e0484584857315762c5c70c87910d9e1eec0594121823610240388137034203cc2828a8f1c6e02040908c29007235ba090c08100d6046c07a845700e2068426c83eb0b621fa488c80b30bfe16846b6411d8236102407a845700e206840798505083103d6090838a81e704dc0408121016603cc5a580ed175e0a5c5b140f382420b34040811b08ae03cc07a811b00e202cc29c845700120c7c08e8629037d04760bc80710342048428685591f8201ac6d2819481eb05e403881a1024214342938d4904661f72079c11b08ae)) (q (ReplayFast.packedGroup 6 0x103c2bd80ab06d9035608486170a3e078c0c681b302fd0036006810903c6016a006c51f001a160a068cfc91aaa3d92006c0f7021205ec30b83530ac6035422381b325ee00bc388849502863ee40bd814305ea03dc7e18f6506e23e24068843302da065c00686f881ab03dc0848ba702f5034e824901f0c56413a067d15f0a2a423a064c54922c902b68b08fa107c60f648b391550a0648fc0568b7913fd02b67d080ad04b227d2056c0ad216a025c1bf849b02f6050c81640ada2d6456c04b837f093605ec01c902d0a2a04e484880eb20d5025e287871f0585007600e82ac8103009c3804065812e0192014c5bb05b1005633182008027004c04b841e802700a40398013015a0122009c039002a002411f801301d900a604b80390be6005420f801301da05e402d4013801616e402480290f620204009402980e616e402480290642151400940ad88b200541c987830015029e0138096813f0b4c2ce80f4813b26c4229820b023a0b4a04cc11d008d025e71b805c81030c84014400180023ada039c001021901c60008ae880cf00040384065800214fa031c001046101760008b8480b70004480405580022122029c001136901360008aa8809300045cc4035800229ca014c00116dd00860008cb4803f00046314019800231ca00ac00117e1004e0008a28801700d4000c00b0092005400080530025000600580010d2a017401c801500160124000801907161ec400f8021063e31846f040218716007c18f8053014231fc640831918f9000620980390052005403987fd0b7e1fcc8e082dd009200841a980190016026402980a7071638fc72d87eb086e013414780008053005403987f3238201240108019001638dc029802916b61c9418f80c914a5012600a801900aa104c478804900aa01cc3fd86cf120a074441e405580320124005809900b61a5403987fb0d9e1fd43d8806304260e2c0328055083e03bc0338081173604ac8314067a4f641a45c44055863e03a483d927b18a641a4637401f80e61fec3678695083e03bc0338055003d019e88c90692325019634a817a80b7006477940558632059a024ce370043008434a800b00ba0544010c019001641bc42287b1035a01cc3fd86cf004203b40778d9f20d2026a010c7b1035a01cc3fd86cf063e0c8c0818c3d1b3e41a448b401fa2622e6a00cc019082600640478d9e8033002c00f80190092008441e4049964e019a010c00b0032007c2f98021113a018c024821f221617ec84582a701aa0a7404e930511c101269af87f50072496433a8905107a442c2fd908b054e035443782551b7e473c36b4021908a007e00580190132007c047906f011e3d049af87fb0d9e11942d0805a803f1ec4005c021003e1462000c1c926be1fec39a801f064e0c8419f875d277e192c04b805900aa0004005821d049d008600f802101de0c7c64d4021813e00840568065011e4d7c3fd86cf003e033c18f8c9d0092040a067d35f0ff61b3c00f8695083e03b4024d069009102b600f8f108043007c8ed8099013e008400f811f08ca4dc2010c675013e06b403987f323821fec36782dd003e026466c88e319b6442c83187ff1ee20aa40d4802102ba02b419f409f803e2d9c047809e815b0c7400f9054813f019404f80730fe647042f7801f057e0e2c01c87cf1e21027e00f8b668133007c04f8543013e07c43d880ad0132158c34a805d1de615cc04c809f0d3a1fec3fe86cf0b7e0c7c4338ad915d644645af933f0eca14ec29e86030646033a056c7b102d6027c04c869501ca13ec03987fb0ffa1b3c2df831f10ce2b6402e85730646034c0fe409f813e02b4475886b015a1a54475805d0ae62b249af87fb0d9e026455a9069268d02b600f8abe813f007c55f80990ac63bd4564809f156a02b42b9845d1e5200e2056cac90132158c77a92210fe647040799250813f222c3d889f88133494404c80ed1562023c1fe4099a4a20c7c0f88023811e040a00fc6f100e61fd43df80e10e86008c33482130cc2196c00f82110072038434a809f1e820fd4188915a8047167c0328023013201cc3fa87bf01c21fb410c9250804701cc3fa87bf0b520e340118ce1013202b46ee8ee510ed026600f809901c201cc3fa87bf04261d0a070c0e1036e01cc3fa87bf003e02641098ce10215046657980f480b7183c5b940238de2049402d80231c660222011c02301c3007c04d409f803e026202dc12501c201cc3f991c10fea496400f805b023219d404f818f063a33043ff831303d9063e18e8cbe813f01cc3fa83990e36027a08cc05b0e42016c00f80730fea1efc2cf8dd7063a046202dce3d00e61fd43df801f00b5038603987f50f7e03841098ce100463d02092c0231bd1038600f887b00461a5407092a900c1038600f80230b3e0382085ce3d18bd008e03987f5003e026410992b702160c7c852401f824a0c7c09286f100e61fd401180f71bba086410b801f15ba063c01180f70de2049403987f50b1a377401c87f30cf211cc12b418f824a1bc403987f5004603dc0c78ddc80471bc403987f5024a1efc1258219049204941258219042e008c572858d024a0864378801f15ba11a409286f100e61fcc33c825785aa1012125c6f100e61fd409282170a9e14942fa809304962044216802d071a0a9410992b68497024c29287bf0bea) (q (ReplayFast.packedGroup 6 0x5e06b803e802b0314076400f801200040d0803b060e00ac0128037002e401497a8131092e1a7c24880990dfa38dc24d810906a600a4007801501be09b401a40158002068401d8e37004a1a7c00b8497002a04248f380eb11ed00d65d382471336369c1e98943007a4202014c001034200ec183802b004a00dc00b900525ea04c424b869f0922026424d801502120adc065802901bd0096000802b0342005c91f803b0d3e0c1c24b849b0922005408480091c6e40140ce87dd00a24bd409880251232036c05980770085009600081a100760c1c0158017247e002480284970fba4bd4098869f00a238dc0128491033a1bf424d801502120d741b1826d0086125406d806b12860f4c87b803502ee25cc029403b800201cc00b403593da270c4f483bd233d005e00081a1048a0004161802b0212068400a8e230012005c358848f007200ec1b191e7019610342b5863d001e016c0ab80352185016e12c82b1003600bc056403b802e3614000803b0056388c11e403b8002068424c852500721ac47118109005602e40998d85089a112c31a803b174e266a01dc0d7003246b201ac6230baa280c02d803502ca028200bc001002a005c05c8e23007600ac02f82fd022a361412c844b00f3006c01c405f80020684084801523ce02e401584790072124c0b18225003609640ab90c301ae006200bc0011c4600ac00b403b80564bac89382fc802b00040d0802b00f2388c04f869f002a02e400bc009042a361200ac0010342027c34f8e2300f2005c370803b002a056c024d19707aa3f0a00ac001002e1b840d0809f0d3e388c03c801480773ec48c383d9002a45fa014c13f0e8900560158259001208dc10d82150e220ad405d80390036005430d8118802f000404f8e2310a6077c0d0869f00f2042401580390ab2005c0148d610012046433285d71226017c30d801a80530004084802b0072156403c8259003601e4293817d0c360bf200bc001021200ac01c85590a4e01e400b8259056a0e0c0be801b81a238ac1ef807a802f00e4000809f1c4606840248009021200ac03c85592186038400c83630d3e11d400b8493033a369404e80251232280c054802907be006a00bc0790a4e0bf430d80010a4e01e4711802b113200ec00b4049813e0d8c101401781a2012409c8016813f000429382c30ff2027c0ec836906da06d413f409f8002388c19d80010a4e01e4161865b05fa042401580390ab200ac87e825902fa03a407940798002149c3db85f30d5206bc00081a10a4e124435480790d3e026404f810b0056388c06640d388be2bfa066c701025a023413882050d060f9a04fc001034201e434f84910d52388c0ce802b247e042c293889909360374066809f004e16bc01290e1048e15cc00b813901a5027e00080dd019a068403c869f09221aa4711819d0216149c01588990212026487080b31e36027a085c00100f2068424d852706c60192059c0b30ae5027e00081a10e024bd403c869f1c461aa424881bb013d02ce123923f002e02cc22f8a8281bb00040d080790d3e12443548e23033a00ac293889909360d741af804f01b624642d78050819b00040d080790d3e12443548e23033a00ac91f85271132126c084810b00873d5c0ce802b1f72033409d8f891e9e3d7c4ee8fc31f4a011c06e8c23086606941458f7f08c2064402181f5076e06c2085c001005648fc2938899004e009405489dd1f8630b422f8c32819b3d5c7dc8f891e9e3d7c4ee8fc31f4a3e2c06e8c230866069414584610336064492f83bd045d01e6000807380563704038d23f13fd0196136819280c7190c6e8405d9b82000202ad23f00aa44ca02dc9d913d614e4050405587be44da00cc01921f2278200cc541003100d60508c2d0a7230d2010cf9321c609348924017802e41e200fc17d03d5006629989ba802746548d483db1f81000602e8035002638dc0008055005605ec28889c51f7e01ac0314013819a0006009800100b5002e1c891f68003000418f8079003100060388065063e0084000810b00e604a400f85450015042e02e808f020601943d8810b09de043651f80388217040c22e801e81ff138451a87e28117078404540c981921e4207cc39109de4d82079c17d00cf019c01c40eb8056479c0ac40e9845a0f7c57740e5875609641bc81da81c302842a08d8081ab03547ca83d9228103561e883df1f2d033e333865d0ba611341dc402ba5c200ac02d40b38dea02f2056c1ab02c101ee84e91ad0a2a468203cc0fd02f5019e067915680a705bc54e4049a086413428a900c806b023c02d4033a156211a006ce37006a003407f8451001201240fb823f009a0cd4498807b063e1164019404d81660222024c00d006a388c02940378be6055201ac52303c6160c07b831503c6148c0c6860901ee078c016cba70371006e8c483d92301003671b851f0036160c084817b01ee003406a804d0c2e147c0ee8035006e012401684591fa1012607b80350ca63bea01ac00d015900b60168048803703dc00680d50212185c0bd806709d6006c0f281dd02d2074c76b865b0cca07fc0a3402d81f200d200dc0f70a3e042400680d50036400c01680ad05f900b629b8491085e0e1c212840b0069006e07b800d01aa04240bd801b02fe17640a3401b801a048c07b80790c2e147c223802d0036) (ReplayFast.packedGroup 6 0x20abc0050829055600283f682a7443c0004151a0b600020a6c001000a48d20a4c0050e2d051e0028ece827f00147e64087800a021a09dc005069902160028084827336f4000413384be0002098c507000104b6353800082571a8400041278d1a0002092c6890001047e0028cc2823b00146674119800a3362086c00518a1042e0028b768207001465d40ff800a32fa079c00514b503ae0028aec81d300145b940e3800a32f2070c0050589037e00281ea81bb00144c440d7800a2632066c00516fd032e0028b82818f001455940c5800a2df2061c005170d02f60028cd08167001462540ad800a338a055c00515e902a60028a60813f00145a2409d800a334a047c00519c9022628480008107001456b407d800a311a03dc005189901de0028c4880e7001418f8ab280db001492840278156064a011c2330af1005e00b9175007e009c0118fc2804f00fc1978e0b1561005e0028059002e0bcc1a44017806a009c00285630fde005a01ac03f000a37a401384fd01ee0432011c0050045007e002801e804f03b40138035156e01b455f83970f0603ba036c035000200fc55b806d13f208cc36a4027800e00fc036802704663f0c03580610ae5009e00084f7144e27e4013806b1a7e2882036c16b01f601b2034c0050691019e1cb90490dea461a02cc05903710196159835900563a6a02cc06900b209644ff40598002016485880651fa201f403985090af6031c0334073800a01a402c90b100ca3f440f5871724d603ca034c0011b7a00ac87f4065800201940158dbd00d2457427b84fd189d01a6041806580b242c4206805b9002000202ccf9b0292050c79d915d204e1cbc07190fd2732131c12c81b300cd010e00280010a4e1a241378099092618740c94041800a367a01bc0051a8d008e0358ab2802b0014422400f800a0c22006c77d00b600e2003cde9000b38dc0028327001a001c4958004800f023c08d8e37008600040068007060e001460280410f2a181c3c5803700460034002800f05920194627801503e601646bd40658002008c02087950c0e1e2c01b800d000e0c1c007806900b217cc039812700c90166006800501fa3a8c18f82130be638e401c846d00b23292034c023006e003c034806b0722115c1d58faa80d300dc006800f1a6e003c1c9845708310196032822b1a790196011806b08ae3e0a020c03700820034002800f03f631c201bce37000a003492d4023801a38dc2b9400d800a0c7c04480370046003c0068069189d00de011800f1f660012006c0370046003c032899508b20034007808f00db043c8244065806e0034011800f011e043c1dd904908b22bea02fc0fd0345008e002802301fa010a011c005063e0c9c021805f00460194047806c80e700040038307001e2a3a036c10300d3117c7054065801e018e08783ba8047008c03189fd02362b62011c02313f9018e031845d007217cc00290b908da1e443c587950a92181c751805904260d1471c838d22ca2cca031c001000e0c1c565405f80020194047811b000a010c0d084d900be3be4031800f0756034c1df918680c7000408d808f0f22129c0d0800509b2018c6838e0a80cb000400281a109b2010c02f8ef90f22129c1938007060e019416489fb00c628e202fc005063e192402f806580020014193831f034213640f88dd1149d017e000864503421364047811b0206117c7058ad917d22b8a02cc0051d463ba43e64053a47e408c1ef902680a319f433f80a08087068c0024007800e0002020c31f000900f602c840b007a01a41ef90af228641848a69149087a06641468569039500f67b68f951e6e3d4c6e980410332030a01dc35921f90016000803b060e003c00281a10a1a003401f803d15722adc5648aaf01fe00e201ec001007e01ac0d0800f007a043c002850d001a3d3a01dc001001e00f4087800503421434006803f0086408c128803b001e454a021c001001e00f4087800503421434006803f1e8a37040358ac1247e2ae41de9024807b000401f8005001e0684286803b03c6148c01e92f10fa2048c37e8dd5037a010c87e811100c9010e007844b0e221c9c74d8e12807b0004002800f0342143429183071132078c01f803b174e3a6c959863f1b0900ee0008005001e068428680378a4212bc0004005806e17d400080370342141c00285ef02a500de71b80010342141c076800508be00fc007812b0ae62ea4035803d17b200ec01b838d07a2010c53e88350071010e40a88f90a524984114403b8002068428380ed000a04ac3ca85cd0f6200040d0850701da001422f803f09b2003c01d403d8002068428380ed000a117c0078ba9072e00dc3c884a700d900ee53e8a27038e053201bc001034200a626c80b4804b3d141ec9024800b00240008e23000200d40d08005098e12f401b8abf005200945604029800203bc0d0850701da00d401b8abf004e15cc0078ab7007e13646cc87e10f1a00e441a93610052024201bc0ef0002003c01a8ab7072e068426c8efd08da00e201ace0b007d00966b086da800b00fc705803f000a0092014c00f156e0e5c1c88abf11f22ad2012d0cd10ca3f0a002c029004a05f40c18001004a077c0b5868b1c460b0c8408ffb213a2abc171836322ea44bc1708005222208248904029817a00fa012c03f1c16003c08780912091)))) (q (q (ReplayFast.packedGroup 6 0x158c0128049006e037c2938001005605241598199024e3614004849b092205bc021847502fe2464051809880931364000802b0ac60524159926b0382012429c803908e60ffc28b814f07da008a024c0010056014426c81c10142004441280388077147c0448586806b073c1ad87c080630c8c01a40118c0a4dc4008402f896e3d3a008c0110c0a02aa008c60501ae00440128049000e13dc03580550c2216ec7e38009119e3f2435a8fa5007600bc0188207026e015c0a8835902923f0c0238f790386043c38c816b03a9015630285ff015a01540358fb90092029c00386050b7a0464035839701de086495b86c080ab181406b40498c0a035c015810b077a16ec03580491f7217bc60940498b7600ac08583bd021201ac2ff809d0a723ee43f88fc8806b0c7c03d401d803a33d2010c0350041011e1b88020808706fc010403b85e20082019c2ed004100c61798020805f0bac0104011824e0092007c15b008e004a006c02105ba003a000c021026600bc06f814903320034000802b0a4e05c40078009041a04040bf8623008649ac708826104e2060c037808d02da00440188140803b14cc67c4001805e037c08d802f01be00cc2f780010012061a000c133001a00bc06f81990066000409f85ef001208340c2802f02920d0431e8199017e0122000c5ef0002002400e8261030e36ba019c00d07560084099802f001e063c0a48199024a00cc0048d850976131c01a83050c462f9a019c1330a1a00be0068133021204c42bd857d00660964072800900f206ac1068041238a00bc22981e900da068c0b08f310bf643da019c00d0212361401d8021024a04cc0848d8500660034004814d00ea083c531819500960eac1c68121047215f40ab8a770bea076c1f683e704e2036431a83b3126100ee99083ab035e024c11a9178804700ec8d6400d8042003c02a8149033200342c980a700b200ac29380090282188c3be82b11c220d0c017847900460e0a02cc02102660154286800f029206642c980a7024a050431184bb0ba6002401a40558b8600362c980a70266049406f815d029a04c42bd800d0281014e07e8006809306e41f0809a807b01cc0414025801e008602d812d004201744ff84c7004900ee06883d92322467428a909a806309643be8078804b0ad4159802f017204d2010c05d00a6009403480210062029c091816b025a11d410683ab077e3e5401d8185031216940828fee807741847ca8175204500c6012805300d200840538031220a048c01d89b108a617bc23a8b81007a37fc87e403d814e2e040b58269025a016487e860b119e1d041ac81491292384c01e403b804a01a401080a7123600c61218241017600c4380803a8043016402a91050b6e1284973844100ce15cc010804902d101a60298123035d019e02c845f02d22e9202ac05500d2019c22f80c11a1101a62b98d130456307202ac45708b201fc2b9405380ba04b4029802b00aa3b7424d82b521f9015601280df1c2606e2029c05d004a014c02a839503ee01c411591050b6e1284220802080ab014c087825110dd014e08780df012205548074025825a04e4044809700a604e401282b3127a01547c94025825a0224034802503ee0e540298139010a069c89a809502250216096808900d2043c73b8ce7247a066a012c12d011201a40878053204204e449e82b30049014e096808900d2043c09c80711e8a014c096808900d201c40878025804a0162038c45103ee0cc40b2800502be001a034c069010a04b40448139012e01c2042c059025a048c044813901aa025c15988cf02e602ec05c8dd5010a4a62034c06902ee44f2033c0d300b1012622b804880cb04ac0c8812c809303c40b38c1e8027004c0248fb707ae3f12024c3e31871011e29785412541006e02c80e300b2007c015800f0092064482482330936124c24c86ef029600d400d866701ce033c0ac806700470c04023401b8056096409781f901ea1c4405780b90072185408a801a803f41240d280330dde01640078023034a14340249049046612ec263803500ca43c484c8dfb003d01960cf894901ce239201ac2ed0399007e8248247006e00d4003801f02fa0e5c4a0401fa092043c0b58059001e0b7401181a50a1a12a47d59071027a42f400f831f12064252024c059032204ac02c9049009208cc4678065056a12ec1ac80bb037e02e42638191001e0444333813b0609044602c823300ca0ad40158359017606fc0c881811292019e8788dfb00d90196305802f06f2019401c80b9238a006a024c049230e126c74d8049230e126c9598233096e23e46864023834a41240448023006708840884023a0920694044810f004606948248089021e019c8c38e0b0ece00ca033c1a50112001c03381a5011200dc82485430069069602c80e3832204aa040c3970722038a002c00505750006040800081e3001407841a3800a3d02084c1090001026e002809a8343001413d419d800a1aea0cdc0050e9506660028ce8832f001451d4171800a05c20c9c0050c9d01be002806e832300142cc418f800a1fba0bfc00503dd05f600289da82f7001430640d9800a03620bcc0050c4905de0028748828b00140a2416f800a444a0b6c0051d4105a6002832c82cf00146054165800a075a0b1c00516cd0586002906e82bb00140f3415b90c2) (q (ReplayFast.packedGroup 5 0x12942c69169013e049c014812a8017029c002c1b9001e00140298012800b002c0068041000a0544076800f0031003600a8bee800b003c003800b000a03b400680170196030c08b881c802f002c0068041000a03b40e7800b065e2db427380ee801b2eec085832f16c10016006800b000a005612980ca800b003c0048013002a001c06380fb00d600140d78579075600aa00ac00f001200340058013065e005c22c8011035e2d72008c00f00990036007801301ee2fbc06184510a4600dc03582ab001a000400e8009004d00360618bef006e0aac5dd8be5077a3e440bd82b31f71002e006800b0026009400a857300d6004407b804680232fbc000817917c200447e54015801e004c00580ed002a001c04880fb09e60014155845f0069006622f8016802b003c009800b01da03dc00a8bad018600dc27982ab006a11745cd85290126065c1014015801e005c022800b801e054400980f70032002c5db8b9d021603ec50d8ab90a46022c00a4019801e004c07b8bef01861144291808b006e005603582ab1f223e9414a80e08017003c00380ef0cfe004c07b800b0ffe1ae45aa8e4f0002011a005c4e1101220343c686cf002a002c55a8b97243e03a200ac809002a1e8c3c688690071004e007801302c20064063801f00c6003c0358023005e00aa00fc00f01da117c00f401982c20064018806b004200b40bf8f788063004c420402d801e05440b083bb00423a6c0bd82b1004612dc6c24019863a003c00981cf01da05440e0816115620aac1dd802100323a6c0bd8023075608ea009c013006100ae007800700123ec40d780808047003c1dd80090af2043a009c32300260c7c011809b001e116400f4023802a0684059854500f90086155801d80d63e4200dc00f000d004e19180128033003c0358f910776051452b810e80270c7c086400f804a049c01580130002003c0a9855902920acc363400f801e14b40ad838a802700ec1c5800f802a009403285270056158c01c8559001e004c00c802301ee126c24981070036002403c84570366471499580b7014a02e40da8101084a0acc043801d004209f2011c019004a149c015800f07060ad415880b9033a00240c681b3238a07a4168931a8033009403285270ac6049c6c28009093612440b78019016203d42d58100803301940128d850922126c004800f092a004c293802b0ac600e42ac81270132298c00c81b301b64abc01981210c66012c1d7804f020100662ac802301a2050c00c401380ca003c01582591b0a126c009837b0936062c20e83c8802706cc016400f8ac600ac000814924d60acc02180390026003c299937a8087) (ReplayFast.packedGroup 3 0x58c008800f000e002408f80dd044600e2008c00f000e0e5c01c800f000e13bc07c87910a924594009808e801b0024006801100160c7c03e401186460022006c00f000e002402f800900da086442d87c50f8e16d430382db0c920e5c245400980da002c0048df5001900260028009032600fc00d839709ee38bc3e285b50169002600a803f00d6003c092803f029a000400680091ef201840e28a2b021e011c7a7832f00210056000800d01da00fc0e7806b1ef1004e29990ea801b002c00780c501de001c1cb8dd70f8a16d40098133019a051c0064013801e00a4003400d801e03140638007072e375c3e285b50f7a))) (q (ReplayFast.packedGroup 2 0x240098015064e03ca00ac00f02c6001c0048165025200f2009c00f000e0e5c11380608023003c0b18007072e00240028011002613bc22b80ff001e001c01c80eb04321f7a009c00f000e0e5c08180bd0bde18d401c85f71c8500460078163000e0e5c0068011023a040c09984d9017a00e406493608023) (q (ReplayFast.packedGroup 1 0x1b410c800d024a04ac26c8001072e0c9c05487df00710006007800d000a00040d78531000600aa006c00d00120c7c03b40058022001400783ab02c6) (ReplayFast.packedGroup 0 0x580090646003c004800702c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37142 : (runProg 6 (evenMask 217) (s37142,get4 s37142 0) p37142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h68 h76 h84 h86 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s37142 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R (R Z7036 u52 52) u116 116),(R u1 Z3 1)⟩,⟨(R u65 Z840 65),(R Z4910 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1920 u117 117),(R Z5426 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2833,Z6136,Z2833,Z2833⟩⟩,⟨⟨Z247,(R (R Z4259 u90 90) u93 93),(R (R (R Z7285 u52 52) u104 104) u116 116),Z247⟩,⟨(R u7 Z1137 7),(R Z5020 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R (R Z5558 u93 93) u127 127),Z2136,Z2136⟩,⟨(R u57 Z3031 57),(R (R Z6394 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z460,(R (R Z4646 u109 109) u127 127),(R Z7593 u28 28),Z460⟩,⟨Z1390,(R Z5142 u84 84),Z1390,Z1390⟩,⟨(R u36 Z2262 36),(R (R Z5728 u109 109) u117 117),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3425,(R Z6634 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z683,(R (R (R Z4822 u76 76) u93 93) u117 117),Z7802,Z683⟩,⟨(R u65 Z1698 65),(R (R Z5348 u90 90) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2503 u128 128),(R Z5846 u127 127),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3672,(R (R Z6808 u28 28) u68 68),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3986 u76 76) u90 90),(R Z7128 u28 28),(R u65 Z25 65)⟩,⟨(R u86 Z909 86),(R Z4946 u90 90),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1969,(R Z5465 u109 109),Z1969,Z1969⟩,⟨(R Z2874 u117 117),Z6212,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4301 u90 90),(R (R Z7397 u52 52) u116 116),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5050 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2185,(R (R Z5576 u93 93) u127 127),Z2185,Z2185⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6456 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z515,(R (R Z4737 u76 76) u93 93),(R (R (R Z7680 u52 52) u104 104) u116 116),Z515⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5172 u84 84),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2388 126),Z5754,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3473,(R Z6688 u104 104),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z719 7),(R Z4856 u76 76),(R (R (R Z7835 u52 52) u104 104) u116 116),(R u7 Z719 7)⟩,⟨Z1746,(R Z5375 u90 90),Z1746,Z1746⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5868 u127 127),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3733,(R (R (R (R Z6846 u28 28) u52 52) u68 68) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4026 u76 76),Z7160,(R u1 Z42 1)⟩,⟨(R Z967 u84 84),(R Z4965 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1996 7),(R Z5512 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z6268,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4387 u93 93),(R Z7469 u104 104),(R u7 Z335 7)⟩,⟨(R u86 Z1224 86),(R (R Z5083 u84 84) u90 90),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2221,Z5605,Z2221,Z2221⟩,⟨Z3319,(R Z6516 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z555,(R (R Z4761 u76 76) u84 84),(R Z7741 u28 28),Z555⟩,⟨Z1577,(R (R Z5192 u84 84) u127 127),Z1577,Z1577⟩,⟨Z2413,(R Z5783 u117 117),Z2413,Z2413⟩,⟨Z3525,(R Z6731 u68 68),Z3525,Z3525⟩⟩,⟨⟨Z758,(R (R Z4872 u76 76) u117 117),Z758,Z758⟩,⟨Z1802,(R (R Z5392 u90 90) u109 109),Z1802,Z1802⟩,⟨(R Z2634 u52 52),(R Z6000 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3778,(R (R Z6875 u68 68) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4119 u127 127),(R Z7249 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4987 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u36 Z2048 36),(R Z5539 u93 93),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2959 121),Z6328,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4434,(R (R Z7520 u52 52) u116 116),(R u1 Z398 1)⟩,⟨Z1358,(R (R Z5108 u84 84) u93 93),Z1358,Z1358⟩,⟨Z2246,Z5644,Z2246,Z2246⟩,⟨Z3373,Z6572,Z3373,Z3373⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4796 u76 76) u90 90),(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),(R Z646 u93 93)⟩,⟨Z1640,(R (R Z5331 u90 90) u93 93),Z1640,Z1640⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5817 u109 109),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3611,(R Z6764 u68 68),Z3611,Z3611⟩⟩,⟨⟨Z799,(R (R Z4888 u76 76) u127 127),Z799,Z799⟩,⟨(R u36 Z1833 36),(R Z5409 u90 90),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6060,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3827,Z6926,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3882,Z7049,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z4915 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R (R Z5430 u93 93) u127 127),Z1924,Z1924⟩,⟨Z2838,(R Z6152 u104 104),Z2838,Z2838⟩⟩,⟨⟨(R Z271 u22 22),(R Z4269 u90 90),(R Z7297 u28 28),(R Z271 u22 22)⟩,⟨(R u7 Z1145 7),(R Z5028 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2160 u58 58),(R (R Z5563 u93 93) u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3046 121),Z6408,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z484,(R Z4671 u127 127),Z7605,Z484⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5149 u84 84) u109 109),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2280,Z5733,Z2280,Z2280⟩,⟨Z3433,(R (R Z6646 u52 52) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z696,(R Z4827 u76 76),(R Z7811 u104 104),Z696⟩,⟨(R u65 Z1704 65),(R Z5363 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,(R Z5851 u127 127),Z2507,Z2507⟩,⟨Z3689,(R (R (R Z6816 u52 52) u68 68) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3994 u76 76) u93 93),(R Z7133 u28 28),(R u65 Z29 65)⟩,⟨Z922,(R Z4950 u90 90),Z922,Z922⟩,⟨(R Z1974 u104 104),(R Z5485 u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2878,(R (R Z6226 u52 52) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z322 71),(R Z4308 u90 90),Z7412,(R u71 Z322 71)⟩,⟨Z1189,Z5054,Z1189,Z1189⟩,⟨Z2189,(R (R Z5580 u93 93) u127 127),Z2189,Z2189⟩,⟨(R u126 Z3197 126),Z6472,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z535,(R Z4742 u76 76),(R (R (R Z7695 u28 28) u52 52) u116 116),Z535⟩,⟨(R u30 (R Z1521 u22 22) 30),(R Z5178 u84 84),(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨(R u126 Z2394 126),(R (R Z5764 u109 109) u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3498,Z6700,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4860 u76 76) u109 109),(R Z7843 u104 104),(R u7 Z725 7)⟩,⟨Z1758,(R Z5379 u90 90),Z1758,Z1758⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5956 u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3739,(R Z6857 u68 68),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4046 u76 76) u127 127),(R (R (R Z7165 u52 52) u104 104) u116 116),(R u65 Z67 65)⟩,⟨Z973,(R Z4970 u93 93),Z973,Z973⟩,⟨(R u71 Z2019 71),(R Z5516 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),Z6284,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4396 u93 93),(R (R Z7477 u52 52) u116 116),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,(R Z5616 u127 127),Z2225,Z2225⟩,⟨Z3323,Z6532,Z3323,Z3323⟩⟩,⟨⟨Z564,(R (R (R Z4767 u76 76) u84 84) u127 127),(R Z7745 u28 28),Z564⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5317 u90 90),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2418,(R Z5790 u109 109),Z2418,Z2418⟩,⟨Z3550,(R Z6742 u68 68),Z3550,Z3550⟩⟩,⟨⟨Z773,(R (R Z4876 u76 76) u109 109),Z773,Z773⟩,⟨(R Z1814 u100 100),(R (R (R Z5396 u90 90) u109 109) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2655,(R Z6016 u68 68),Z2655,Z2655⟩,⟨Z3784,(R (R (R Z6881 u52 52) u68 68) u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4137 u84 84),(R Z7254 u28 28),(R u36 Z160 36)⟩,⟨(R u86 Z1114 86),(R Z5004 u109 109),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2083,(R (R Z5543 u93 93) u109 109),Z2083,Z2083⟩,⟨(R u121 Z2963 121),(R (R Z6342 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4524 u109 109),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),(R (R Z5113 u84 84) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u36 Z2250 36),(R Z5652 u127 127),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3382,Z6588,Z3382,Z3382⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4800 u76 76),(R Z7765 u28 28),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5335 u90 90) u93 93),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2463,(R (R Z5822 u109 109) u127 127),Z2463,Z2463⟩,⟨Z3644,(R Z6780 u68 68),Z3644,Z3644⟩⟩,⟨⟨(R Z806 u76 76),(R Z4895 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R u36 Z1843 36) u52 52),(R (R Z5413 u90 90) u117 117),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R Z2745 u61 61),Z6080,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3831,(R (R Z6957 u52 52) u116 116),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3895 u76 76),(R Z7077 u104 104),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z4937 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,Z5436,Z1937,Z1937⟩,⟨Z2843,Z6176,Z2843,Z2843⟩⟩,⟨⟨(R u86 Z292 86),(R Z4279 u90 90),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u86 Z292 86)⟩,⟨(R u71 Z1158 71),(R Z5034 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,(R Z5567 u93 93),Z2164,Z2164⟩,⟨(R u121 Z3059 121),Z6424,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4700,(R (R (R Z7625 u52 52) u104 104) u116 116),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5158 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5743 u117 117),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3443,Z6660,Z3443,Z3443⟩⟩,⟨⟨(R Z703 u94 94),(R Z4836 u76 76),(R (R Z7821 u52 52) u116 116),(R Z703 u94 94)⟩,⟨(R u36 Z1723 36),(R Z5367 u90 90),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 Z2525 57),(R Z5856 u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3712,(R (R (R Z6837 u52 52) u68 68) u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4006 u76 76),(R (R Z7143 u52 52) u116 116),(R u65 Z33 65)⟩,⟨Z940,Z4955,Z940,Z940⟩,⟨(R u7 Z1981 7),(R Z5493 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6240,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4316 u93 93),(R (R Z7448 u28 28) u104 104),(R u71 Z327 71)⟩,⟨(R Z1205 u22 22),(R (R (R Z5074 u84 84) u90 90) u93 93),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2209,(R Z5584 u93 93),Z2209,Z2209⟩,⟨(R u126 Z3207 126),(R (R Z6486 u52 52) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4747 u76 76) u117 117),(R (R Z7730 u52 52) u116 116),(R Z543 u76 76)⟩,⟨Z1560,(R (R Z5182 u84 84) u127 127),Z1560,Z1560⟩,⟨Z2403,Z5771,Z2403,Z2403⟩,⟨Z3505,(R (R Z6712 u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4864 u76 76) u117 117),(R (R Z7849 u52 52) u116 116),(R u71 Z740 71)⟩,⟨(R Z1762 u100 100),(R Z5383 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2607 u116 116),(R Z5972 u68 68),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3758,(R (R (R Z6861 u52 52) u68 68) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4067 u93 93),(R Z7192 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4974 u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z2024 u104 104),(R (R Z5520 u93 93) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2951 121),Z6300,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4406 u93 93) u117 117),(R (R Z7486 u52 52) u116 116),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),(R Z5095 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2238,(R Z5634 u117 117),Z2238,Z2238⟩,⟨Z3337,(R Z6548 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z606,(R (R Z4788 u76 76) u90 90),(R Z7750 u28 28),Z606⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5322 u90 90),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2426,(R Z5798 u117 117),Z2426,Z2426⟩,⟨Z3569,(R Z6749 u68 68),Z3569,Z3569⟩⟩,⟨⟨Z779,(R (R Z4880 u76 76) u109 109),Z779,Z779⟩,⟨(R u36 Z1819 36),(R Z5400 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2660 u116 116),(R Z6028 u68 68),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3803,(R Z6896 u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4150 u84 84),(R Z7267 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u86 Z1123 86) u94 94),Z5009,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u57 Z2093 57),(R Z5548 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6356,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4590 u109 109),(R (R (R Z7559 u52 52) u104 104) u116 116),(R u65 Z430 65)⟩,⟨Z1372,(R Z5120 u84 84),Z1372,Z1372⟩,⟨Z2254,(R Z5716 u127 127),Z2254,Z2254⟩,⟨Z3388,Z6602,Z3388,Z3388⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4812 u76 76) u127 127),(R (R Z7774 u52 52) u116 116),(R u30 Z655 30)⟩,⟨(R u1 Z1672 1),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5831 u109 109) u127 127),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3651,(R Z6787 u68 68),Z3651,Z3651⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4900 u76 76) u117 117) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1876,(R (R Z5417 u90 90) u127 127),Z1876,Z1876⟩,⟨(R u126 Z2815 126),Z6100,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3854,(R Z6995 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3975 u76 76),(R (R Z7093 u52 52) u116 116),(R u65 Z20 65)⟩,⟨Z879,(R Z4942 u90 90),Z879,Z879⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5456 u109 109),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2857,Z6192,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z314 7),(R Z4295 u90 90),(R Z7378 u104 104),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z5040,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2175,(R (R Z5571 u93 93) u127 127),Z2175,Z2175⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6440,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z497,Z4722,(R (R Z7632 u52 52) u116 116),Z497⟩,⟨Z1458,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1458,Z1458⟩,⟨(R (R Z2318 u46 46) u61 61),Z5750,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3469,(R Z6676 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4851 u76 76) u109 109),Z7827,(R u7 Z710 7)⟩,⟨Z1729,(R Z5371 u90 90),Z1729,Z1729⟩,⟨(R u121 Z2547 121),(R Z5864 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3718,(R (R Z6842 u28 28) u68 68),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4015 u76 76),(R Z7153 u104 104),(R u1 Z37 1)⟩,⟨Z958,Z4960,Z958,Z958⟩,⟨(R u7 Z1990 7),(R Z5507 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6256 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4360,Z7461,(R u71 Z331 71)⟩,⟨(R u86 Z1212 86),(R (R Z5079 u84 84) u90 90),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2216,(R Z5600 u109 109),Z2216,Z2216⟩,⟨(R (R Z3233 u61 61) u64 64),Z6500,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z548,(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z7737 u28 28),Z548⟩,⟨Z1569,(R (R Z5187 u84 84) u117 117),Z1569,Z1569⟩,⟨Z2407,(R Z5778 u127 127),Z2407,Z2407⟩,⟨Z3519,(R Z6723 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4868 u76 76) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1768 36),(R Z5388 u90 90),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R Z2612 u116 116),(R Z5988 u68 68),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3762,(R (R (R Z6867 u52 52) u68 68) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4091 u109 109),(R (R Z7213 u52 52) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1044 u22 22),(R (R Z4978 u93 93) u127 127),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u36 Z2042 36),(R Z5535 u93 93),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2955 121),(R Z6312 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4412 u93 93),Z7497,(R u71 Z368 71)⟩,⟨(R u30 Z1305 30),(R (R Z5104 u84 84) u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2242,(R Z5639 u117 117),Z2242,Z2242⟩,⟨Z3353,(R Z6560 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z620,(R (R Z4792 u76 76) u90 90),(R Z7755 u28 28),Z620⟩,⟨Z1614,(R (R Z5326 u90 90) u127 127),Z1614,Z1614⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5806 u127 127),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3598,(R (R Z6759 u68 68) u104 104),Z3598,Z3598⟩⟩,⟨⟨Z787,(R Z4884 u76 76),Z787,Z787⟩,⟨(R u36 Z1825 36),(R Z5405 u90 90),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2664 u116 116),Z6044,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3823,(R Z6912 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4172 u84 84),(R (R Z7276 u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u86 Z1128 86) u94 94),Z5016,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u121 Z2117 121),(R Z5552 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3021 57),Z6372,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z452,Z4603,(R Z7578 u28 28),Z452⟩,⟨Z1377,(R (R Z5126 u84 84) u127 127),Z1377,Z1377⟩,⟨Z2258,(R Z5724 u127 127),Z2258,Z2258⟩,⟨Z3415,Z6620,Z3415,Z3415⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4817 u76 76) u93 93),(R (R Z7794 u52 52) u116 116),(R u30 Z664 30)⟩,⟨(R u65 Z1689 65),(R (R Z5344 u90 90) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2484,(R (R Z5837 u109 109) u127 127),Z2484,Z2484⟩,⟨Z3658,(R (R (R Z6791 u52 52) u68 68) u116 116),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4905 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1888,(R Z5422 u93 93),Z1888,Z1888⟩,⟨Z2826,Z6120,Z2826,Z2826⟩,⟨Z3861,(R (R Z7025 u52 52) u116 116),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,Z7038,(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R Z4911 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5427 u93 93) u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2834,Z6144,Z2834,Z2834⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4260 u90 90) u93 93),(R (R Z7288 u52 52) u116 116),(R Z268 u22 22)⟩,⟨(R u7 Z1139 7),(R Z5021 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,(R (R Z5559 u93 93) u109 109),Z2145,Z2145⟩,⟨(R u57 Z3032 57),(R (R Z6396 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z461,(R (R Z4648 u109 109) u127 127),(R Z7594 u28 28),Z461⟩,⟨Z1391,(R (R Z5144 u84 84) u117 117),Z1391,Z1391⟩,⟨Z2269,(R Z5729 u109 109),Z2269,Z2269⟩,⟨Z3427,(R Z6636 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z689,(R (R Z4823 u76 76) u93 93),(R (R Z7806 u52 52) u116 116),Z689⟩,⟨(R u65 Z1700 65),(R Z5349 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z5847 u117 117),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3674,(R (R Z6813 u68 68) u104 104),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3988 u76 76) u90 90),(R Z7129 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4947 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1971 u104 104),Z5474,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6216 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4303 u90 90),Z7398,(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R Z5051 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2186,(R (R Z5577 u93 93) u117 117),Z2186,Z2186⟩,⟨(R (R Z3119 u116 116) u128 128),Z6460,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z517,(R Z4738 u76 76),(R (R Z7683 u52 52) u116 116),Z517⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5175 u84 84),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2390 126),Z5759,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3488,Z6692,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z720 7),(R Z4857 u76 76),(R (R Z7838 u52 52) u116 116),(R u7 Z720 7)⟩,⟨Z1755,(R Z5376 u90 90),Z1755,Z1755⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5869 u117 117),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3735,(R Z6853 u68 68),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4030 u76 76),(R (R Z7161 u52 52) u116 116),(R u1 Z43 1)⟩,⟨(R Z968 u84 84),(R Z4966 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1997 7),(R (R Z5513 u93 93) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z6272,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4388 u93 93),Z7470,(R u7 Z336 7)⟩,⟨Z1228,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1228,Z1228⟩,⟨Z2222,(R Z5607 u127 127),Z2222,Z2222⟩,⟨Z3320,Z6520,Z3320,Z3320⟩⟩,⟨⟨Z557,(R (R Z4762 u76 76) u84 84),(R Z7742 u28 28),Z557⟩,⟨Z1578,(R (R Z5313 u90 90) u93 93),Z1578,Z1578⟩,⟨Z2414,(R (R Z5785 u117 117) u127 127),Z2414,Z2414⟩,⟨Z3545,(R Z6733 u68 68),Z3545,Z3545⟩⟩,⟨⟨Z762,(R Z4873 u76 76),Z762,Z762⟩,⟨Z1805,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1805,Z1805⟩,⟨(R Z2635 u52 52),(R Z6004 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3780,(R (R (R (R Z6876 u52 52) u68 68) u104 104) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z4126 u84 84) u90 90),(R Z7250 u28 28),(R u36 Z157 36)⟩,⟨(R u86 Z1103 86),Z4989,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u36 Z2049 36),(R Z5540 u93 93),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u121 Z2960 121),(R Z6332 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4445,(R Z7522 u28 28),(R u65 Z415 65)⟩,⟨Z1361,(R (R Z5109 u84 84) u93 93),Z1361,Z1361⟩,⟨(R u36 Z2247 36),(R Z5647 u117 117),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3375,Z6576,Z3375,Z3375⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4797 u76 76) u90 90),(R (R Z7762 u28 28) u104 104),(R Z647 u109 109)⟩,⟨Z1649,(R (R (R Z5332 u90 90) u93 93) u109 109),Z1649,Z1649⟩,⟨Z2454,(R Z5818 u109 109),Z2454,Z2454⟩,⟨Z3613,(R (R Z6769 u28 28) u68 68),Z3613,Z3613⟩⟩,⟨⟨Z800,(R Z4891 u76 76),Z800,Z800⟩,⟨(R u36 Z1836 36),(R Z5410 u90 90),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6064 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3828,(R Z6936 u28 28),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3883,(R (R Z7051 u52 52) u116 116),(R u1 Z10 1)⟩,⟨(R u65 Z851 65),(R (R Z4917 u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z5432,Z1925,Z1925⟩,⟨Z2839,Z6160,Z2839,Z2839⟩⟩,⟨⟨(R u86 Z287 86),(R Z4271 u90 90),Z7300,(R u86 Z287 86)⟩,⟨(R u7 Z1146 7),(R Z5029 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5564 u93 93) u109 109),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),(R Z6412 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4682,(R Z7613 u104 104),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5151 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2289 u100 100),Z5736,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3437,(R (R Z6648 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R Z699 u94 94),(R Z4832 u76 76),(R (R Z7813 u52 52) u116 116),(R Z699 u94 94)⟩,⟨Z1706,(R Z5364 u90 90),Z1706,Z1706⟩,⟨(R u57 Z2509 57),(R Z5852 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3707,(R (R (R Z6827 u52 52) u68 68) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3995 u76 76) u93 93),(R Z7134 u28 28),(R u65 Z30 65)⟩,⟨Z926,(R (R Z4951 u90 90) u127 127),Z926,Z926⟩,⟨Z1975,(R (R Z5487 u109 109) u127 127),Z1975,Z1975⟩,⟨Z2888,(R (R Z6228 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4311 u90 90) u127 127),(R (R Z7421 u52 52) u116 116),(R u71 Z324 71)⟩,⟨Z1200,(R Z5055 u127 127),Z1200,Z1200⟩,⟨Z2196,(R (R Z5581 u93 93) u117 117),Z2196,Z2196⟩,⟨(R u126 Z3198 126),(R Z6476 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z538,(R Z4744 u76 76),(R Z7713 u104 104),Z538⟩,⟨Z1553,(R (R Z5179 u84 84) u117 117),Z1553,Z1553⟩,⟨(R Z2396 u109 109),(R Z5765 u109 109),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3500,(R (R Z6704 u52 52) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z733 71),(R Z4861 u76 76),(R (R (R Z7844 u52 52) u104 104) u116 116),(R u71 Z733 71)⟩,⟨(R Z1759 u100 100),(R Z5380 u90 90),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2592,(R Z5960 u68 68),Z2592,Z2592⟩,⟨Z3754,(R (R Z6858 u68 68) u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4057 u90 90),(R (R Z7168 u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z976,(R (R Z4971 u93 93) u109 109),Z976,Z976⟩,⟨(R u71 Z2021 71),(R (R Z5517 u93 93) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6288 u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4397 u93 93),(R Z7479 u104 104),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R (R Z5088 u84 84) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2233,(R (R Z5628 u109 109) u117 117),Z2233,Z2233⟩,⟨Z3326,(R Z6536 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4784 u76 76) u90 90),(R (R (R Z7746 u28 28) u52 52) u116 116),(R Z570 u28 28)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5319 u90 90) u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2420,(R (R Z5792 u109 109) u117 117),Z2420,Z2420⟩,⟨Z3551,(R (R Z6743 u68 68) u104 104),Z3551,Z3551⟩⟩,⟨⟨Z774,(R (R Z4877 u76 76) u109 109),Z774,Z774⟩,⟨(R Z1815 u100 100),(R Z5397 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2657,(R Z6020 u68 68),Z2657,Z2657⟩,⟨Z3786,(R (R (R Z6883 u52 52) u68 68) u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4139 u84 84),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u36 Z161 36)⟩,⟨(R u86 Z1115 86),Z5005,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u57 Z2086 57),(R Z5544 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2964 121),(R (R Z6344 u52 52) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4531,Z7532,(R u65 Z424 65)⟩,⟨Z1368,(R (R (R Z5114 u84 84) u93 93) u127 127),Z1368,Z1368⟩,⟨(R u36 Z2251 36),(R Z5709 u109 109),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3384,Z6592,Z3384,Z3384⟩⟩,⟨⟨Z652,(R Z4803 u76 76),(R (R (R Z7766 u28 28) u52 52) u116 116),Z652⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2472,(R (R Z5827 u109 109) u127 127),Z2472,Z2472⟩,⟨Z3645,(R Z6782 u68 68),Z3645,Z3645⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4897 u76 76) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R u36 Z1844 36) u52 52),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u126 Z2809 126),(R Z6084 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3833,(R (R Z6969 u52 52) u116 116),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3903 u84 84),Z7078,(R u1 Z17 1)⟩,⟨Z864,(R (R Z4938 u90 90) u93 93),Z864,Z864⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5439 u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2848,Z6180,Z2848,Z2848⟩⟩,⟨⟨(R u86 Z293 86),(R Z4280 u90 90),Z7370,(R u86 Z293 86)⟩,⟨(R u71 Z1161 71),(R (R Z5035 u109 109) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2166,(R (R Z5568 u93 93) u117 117),Z2166,Z2166⟩,⟨(R u121 Z3060 121),Z6428,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4710 u117 117),Z7627,(R Z491 u90 90)⟩,⟨(R u30 Z1449 30),(R Z5159 u84 84),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5744,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3445,Z6664,Z3445,Z3445⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4837 u76 76) u127 127),(R Z7823 u104 104),(R Z704 u94 94)⟩,⟨(R u36 Z1724 36),(R Z5368 u90 90),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u121 Z2535 121),(R Z5857 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3713,(R (R Z6839 u28 28) u68 68),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4010 u76 76),Z7146,(R u65 Z34 65)⟩,⟨Z941,Z4956,Z941,Z941⟩,⟨(R u7 Z1984 7),Z5500,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2908,Z6244,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z328 71),Z4319,(R Z7449 u28 28),(R u71 Z328 71)⟩,⟨(R Z1206 u22 22),(R (R Z5075 u84 84) u90 90),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2210,(R (R Z5585 u93 93) u127 127),Z2210,Z2210⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z6488 u52 52) u116 116),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4748 u76 76),(R Z7733 u28 28),(R Z544 u76 76)⟩,⟨Z1564,(R (R Z5183 u84 84) u117 117),Z1564,Z1564⟩,⟨Z2404,Z5772,Z2404,Z2404⟩,⟨Z3509,(R Z6715 u68 68),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z742 71),(R Z4865 u76 76),(R (R Z7851 u52 52) u116 116),(R u71 Z742 71)⟩,⟨(R Z1764 u100 100),(R Z5385 u90 90),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2608 u116 116),(R Z5976 u68 68),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3759,(R (R Z6864 u68 68) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z88,(R Z4068 u93 93),(R Z7197 u104 104),Z88⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4975 u93 93) u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u36 Z2035 36),(R Z5532 u93 93),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2952 121),Z6304,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4407 u93 93) u117 117),(R (R Z7488 u52 52) u116 116),(R u7 Z344 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5097 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2239,Z5635,Z2239,Z2239⟩,⟨Z3341,(R (R Z6552 u28 28) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z609,(R (R Z4789 u76 76) u90 90),(R Z7751 u28 28),Z609⟩,⟨Z1606,(R (R Z5323 u90 90) u117 117),Z1606,Z1606⟩,⟨Z2427,Z5799,Z2427,Z2427⟩,⟨Z3570,(R (R Z6754 u28 28) u68 68),Z3570,Z3570⟩⟩,⟨⟨Z780,(R (R Z4881 u76 76) u109 109),Z780,Z780⟩,⟨(R u36 Z1820 36),(R Z5401 u90 90),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2661 u116 116),Z6032,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3805,(R (R Z6899 u52 52) u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4154 u84 84),(R (R Z7270 u52 52) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u86 Z1124 86) u94 94),Z5010,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u57 Z2095 57),(R Z5549 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,Z6360,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),Z4594,(R (R Z7562 u52 52) u116 116),(R u65 Z431 65)⟩,⟨Z1373,(R Z5121 u84 84),Z1373,Z1373⟩,⟨Z2255,(R Z5717 u109 109),Z2255,Z2255⟩,⟨Z3390,Z6604,Z3390,Z3390⟩⟩,⟨⟨Z657,(R (R Z4813 u76 76) u93 93),(R (R Z7780 u52 52) u116 116),Z657⟩,⟨(R u1 Z1674 1),(R Z5341 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2479 u64 64),(R (R Z5832 u109 109) u117 117),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3653,(R (R Z6788 u68 68) u104 104),Z3653,Z3653⟩⟩,⟨⟨Z811,(R Z4901 u76 76),Z811,Z811⟩,⟨Z1877,(R Z5418 u93 93),Z1877,Z1877⟩,⟨(R u126 (R u86 Z2816 86) 126),Z6104,(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩,⟨Z3858,(R (R Z6996 u28 28) u104 104),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3976 u76 76),(R (R Z7105 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R Z885 u22 22),(R Z4943 u90 90),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1955,Z5457,Z1955,Z1955⟩,⟨Z2858,(R Z6196 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4298 u90 90) u117 117),(R (R Z7381 u52 52) u116 116),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R Z5041 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,(R (R Z5573 u93 93) u117 117),Z2177,Z2177⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6444 u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z499,(R (R Z4733 u76 76) u84 84),(R Z7648 u28 28),Z499⟩,⟨Z1461,(R (R Z5169 u84 84) u109 109),Z1461,Z1461⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5751 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3470,(R Z6680 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z713 7),(R Z4852 u76 76),(R (R Z7828 u52 52) u116 116),(R u7 Z713 7)⟩,⟨Z1730,(R (R Z5372 u90 90) u127 127),Z1730,Z1730⟩,⟨(R u121 Z2548 121),(R (R Z5865 u117 117) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3719,(R (R (R Z6843 u28 28) u68 68) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4019 u76 76) u109 109),Z7154,(R u1 Z38 1)⟩,⟨Z961,Z4961,Z961,Z961⟩,⟨(R u7 Z1992 7),(R Z5508 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6260,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4371 u93 93),Z7462,(R u71 Z332 71)⟩,⟨Z1217,(R (R (R Z5080 u84 84) u90 90) u109 109),Z1217,Z1217⟩,⟨Z2217,Z5601,Z2217,Z2217⟩,⟨(R (R Z3234 u61 61) u64 64),Z6504,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z550,(R (R (R Z4754 u76 76) u84 84) u93 93),(R Z7738 u28 28),Z550⟩,⟨Z1571,(R (R Z5188 u84 84) u117 117),Z1571,Z1571⟩,⟨Z2409,(R Z5779 u117 117),Z2409,Z2409⟩,⟨Z3521,(R Z6725 u68 68),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z749 71),(R Z4869 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1771 36),(R (R Z5389 u90 90) u127 127),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2613,(R (R Z5990 u28 28) u68 68),Z2613,Z2613⟩,⟨Z3763,(R (R Z6869 u68 68) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4105 u117 117),Z7224,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1046 u22 22),Z4980,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u36 Z2043 36),(R Z5536 u93 93),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u121 Z2956 121),Z6316,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R Z4415 u93 93),(R (R Z7499 u52 52) u116 116),Z387⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5105 u84 84) u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2243,Z5640,Z2243,Z2243⟩,⟨Z3355,(R (R (R Z6562 u28 28) u52 52) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z621,(R (R Z4793 u76 76) u90 90),(R (R (R Z7757 u28 28) u52 52) u116 116),Z621⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5327 u90 90) u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5810 u127 127),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3603,(R Z6760 u68 68),Z3603,Z3603⟩⟩,⟨⟨Z788,(R (R Z4885 u76 76) u117 117),Z788,Z788⟩,⟨(R u36 Z1827 36),(R Z5406 u90 90),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2665,Z6048,Z2665,Z2665⟩,⟨Z3824,(R (R Z6915 u52 52) u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4176 u84 84) u117 117),(R Z7278 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R Z5017 u117 117),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z5554 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),Z6376,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z453,(R Z4624 u109 109),Z7584,Z453⟩,⟨Z1379,(R Z5138 u84 84),Z1379,Z1379⟩,⟨(R u36 Z2259 36),(R Z5725 u109 109),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3417,(R (R Z6622 u52 52) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u30 Z666 30),(R (R (R Z4818 u76 76) u93 93) u109 109),(R Z7798 u104 104),(R u30 Z666 30)⟩,⟨(R u65 Z1692 65),(R Z5345 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,Z5840,Z2487,Z2487⟩,⟨Z3663,(R (R Z6796 u28 28) u68 68),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z825 1),(R Z4906 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1893,(R (R Z5423 u93 93) u109 109),Z1893,Z1893⟩,⟨Z2827,Z6124,Z2827,Z2827⟩,⟨Z3862,(R (R (R Z7029 u52 52) u104 104) u116 116),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R Z7043 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R (R Z4913 u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5428 u93 93),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2836,Z6148,Z2836,Z2836⟩⟩,⟨⟨Z269,(R Z4261 u90 90),(R (R Z7290 u52 52) u116 116),Z269⟩,⟨(R u7 Z1141 7),Z5022,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5560 u93 93) u109 109),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z6400,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z462,Z4666,(R (R (R Z7595 u28 28) u52 52) u116 116),Z462⟩,⟨Z1393,(R Z5145 u84 84),Z1393,Z1393⟩,⟨Z2271,(R (R Z5731 u109 109) u127 127),Z2271,Z2271⟩,⟨Z3428,Z6640,Z3428,Z3428⟩⟩,⟨⟨Z691,(R (R Z4824 u76 76) u93 93),(R Z7808 u104 104),Z691⟩,⟨(R u65 Z1701 65),(R Z5350 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z5849 u117 117) u127 127),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3675,(R Z6814 u68 68),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3990 u76 76),(R Z7130 u28 28),(R u65 Z27 65)⟩,⟨Z917,(R (R Z4948 u90 90) u117 117),Z917,Z917⟩,⟨(R Z1972 u104 104),(R Z5480 u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2876 u127 127),Z6220,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4304 u90 90),Z7400,(R u71 Z320 71)⟩,⟨Z1177,(R Z5052 u117 117),Z1177,Z1177⟩,⟨Z2187,(R Z5578 u93 93),Z2187,Z2187⟩,⟨(R Z3120 u128 128),Z6464,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z518,(R Z4740 u76 76),(R Z7688 u28 28),Z518⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5176 u84 84),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2391 126),(R Z5762 u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3489,(R (R Z6694 u52 52) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4858 u76 76) u127 127),(R (R Z7840 u52 52) u116 116),(R u7 Z722 7)⟩,⟨Z1756,(R Z5377 u90 90),Z1756,Z1756⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z5871 u117 117) u127 127),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3737,(R (R (R Z6854 u52 52) u68 68) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4038 u76 76),Z7162,(R u1 Z44 1)⟩,⟨Z969,(R Z4968 u93 93),Z969,Z969⟩,⟨(R u71 Z2016 71),(R Z5514 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),(R Z6276 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4391 u93 93) u109 109),(R (R Z7472 u52 52) u116 116),(R u7 Z337 7)⟩,⟨(R Z1233 u84 84),(R (R Z5085 u84 84) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2223,Z5610,Z2223,Z2223⟩,⟨Z3321,Z6524,Z3321,Z3321⟩⟩,⟨⟨Z559,(R (R (R Z4764 u76 76) u84 84) u117 117),(R (R Z7743 u28 28) u104 104),Z559⟩,⟨Z1579,(R Z5314 u90 90),Z1579,Z1579⟩,⟨Z2415,(R Z5787 u127 127),Z2415,Z2415⟩,⟨Z3547,(R (R Z6738 u28 28) u68 68),Z3547,Z3547⟩⟩,⟨⟨Z770,(R Z4874 u76 76),Z770,Z770⟩,⟨Z1808,(R (R Z5394 u90 90) u109 109),Z1808,Z1808⟩,⟨(R Z2637 u52 52),(R Z6008 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3782,(R Z6878 u68 68),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z158,(R Z4130 u84 84),(R (R Z7252 u28 28) u104 104),Z158⟩,⟨(R u86 Z1105 86),(R Z4990 u127 127),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2050,(R (R Z5541 u93 93) u127 127),Z2050,Z2050⟩,⟨(R u121 Z2961 121),Z6336,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4467 u127 127),(R Z7523 u28 28),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2248,(R (R Z5649 u117 117) u127 127),Z2248,Z2248⟩,⟨Z3376,Z6580,Z3376,Z3376⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z4798 u76 76) u90 90) u127 127),(R Z7763 u28 28),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1653 u94 94),(R (R Z5333 u90 90) u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2459,(R (R Z5819 u109 109) u117 117),Z2459,Z2459⟩,⟨Z3618,(R (R (R Z6777 u52 52) u68 68) u116 116),Z3618,Z3618⟩⟩,⟨⟨Z804,(R (R Z4893 u76 76) u127 127),Z804,Z804⟩,⟨(R (R u36 Z1839 36) u52 52),(R (R Z5411 u90 90) u127 127),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6068,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3829,Z6939,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3884,(R (R Z7066 u52 52) u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R Z4918 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,Z5433,Z1928,Z1928⟩,⟨Z2840,Z6168,Z2840,Z2840⟩⟩,⟨⟨(R u86 Z290 86),(R Z4275 u90 90),(R Z7354 u28 28),(R u86 Z290 86)⟩,⟨(R u7 Z1148 7),(R (R Z5032 u109 109) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R (R Z5565 u93 93) u109 109) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z6416,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4683,(R (R Z7616 u52 52) u116 116),(R Z488 u76 76)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5156 u84 84) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5737 u127 127),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3439,Z6652,Z3439,Z3439⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4834 u76 76) u117 117),(R (R Z7815 u52 52) u116 116),(R Z701 u94 94)⟩,⟨Z1712,(R (R Z5365 u90 90) u109 109),Z1712,Z1712⟩,⟨(R u57 Z2512 57),(R Z5853 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3708,(R (R Z6829 u28 28) u68 68),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3997 u76 76),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z930,(R Z4952 u93 93),Z930,Z930⟩,⟨(R Z1976 u104 104),Z5489,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6232,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4312 u90 90) u127 127),(R Z7444 u28 28),(R u71 Z325 71)⟩,⟨Z1201,(R Z5056 u127 127),Z1201,Z1201⟩,⟨Z2198,(R (R Z5582 u93 93) u117 117),Z2198,Z2198⟩,⟨(R u126 Z3204 126),Z6480,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4745 u76 76),(R (R Z7716 u52 52) u116 116),(R Z540 u76 76)⟩,⟨Z1554,(R Z5180 u84 84),Z1554,Z1554⟩,⟨Z2401,Z5768,Z2401,Z2401⟩,⟨Z3501,Z6708,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z736 71),(R Z4862 u76 76),(R (R (R Z7846 u52 52) u104 104) u116 116),(R u71 Z736 71)⟩,⟨(R Z1760 u100 100),(R (R Z5381 u90 90) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2596,(R Z5964 u68 68),Z2596,Z2596⟩,⟨Z3756,(R Z6859 u68 68),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4059 u90 90),(R (R Z7170 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z982,(R Z4972 u93 93),Z982,Z982⟩,⟨(R u71 Z2022 71),(R Z5518 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2949 121),Z6292,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4399 u93 93),(R (R (R Z7481 u52 52) u104 104) u116 116),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),(R Z5089 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2236,(R (R Z5631 u109 109) u127 127),Z2236,Z2236⟩,⟨Z3333,(R Z6542 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R Z4785 u76 76) u90 90) u93 93),(R Z7747 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5320 u90 90),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2423,(R (R Z5795 u109 109) u127 127),Z2423,Z2423⟩,⟨Z3564,(R Z6744 u68 68),Z3564,Z3564⟩⟩,⟨⟨Z776,(R (R Z4878 u76 76) u109 109),Z776,Z776⟩,⟨(R Z1816 u100 100),(R Z5398 u90 90),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2658,(R (R (R Z6022 u52 52) u68 68) u116 116),Z2658,Z2658⟩,⟨Z3787,Z6893,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z162,(R Z4145 u84 84),Z7265,Z162⟩,⟨(R u86 Z1118 86),Z5007,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u57 Z2089 57),(R Z5546 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6348,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4539 u117 117),(R (R Z7544 u52 52) u116 116),(R u65 Z427 65)⟩,⟨Z1369,(R Z5116 u84 84),Z1369,Z1369⟩,⟨Z2252,Z5710,Z2252,Z2252⟩,⟨Z3385,(R (R Z6596 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z653,(R (R Z4805 u76 76) u109 109),(R (R (R Z7768 u28 28) u52 52) u116 116),Z653⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5337 u90 90) u93 93),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5828 u109 109) u117 117),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3647,(R (R Z6783 u28 28) u68 68),Z3647,Z3647⟩⟩,⟨⟨Z808,(R (R Z4898 u76 76) u117 117),Z808,Z808⟩,⟨Z1871,(R Z5415 u90 90),Z1871,Z1871⟩,⟨(R u126 Z2812 126),Z6092,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3835,(R Z6992 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3915,Z7079,(R u1 Z18 1)⟩,⟨Z866,(R Z4939 u90 90),Z866,Z866⟩,⟨(R (R Z1948 u46 46) u54 54),Z5441,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2849,Z6184,Z2849,Z2849⟩⟩,⟨⟨Z295,(R (R Z4283 u90 90) u109 109),(R Z7372 u104 104),Z295⟩,⟨(R u71 Z1163 71),(R Z5038 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,(R Z5569 u93 93),Z2171,Z2171⟩,⟨Z3071,(R Z6432 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4711 u117 117),(R (R Z7628 u52 52) u116 116),(R (R Z492 u76 76) u90 90)⟩,⟨(R u30 Z1450 30),(R Z5160 u84 84),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2310,(R Z5746 u127 127),Z2310,Z2310⟩,⟨Z3446,(R (R Z6668 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z705,(R Z4849 u76 76),(R Z7824 u104 104),Z705⟩,⟨(R u36 Z1725 36),(R (R Z5369 u90 90) u117 117),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u121 Z2541 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3715,(R (R Z6840 u28 28) u68 68),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z35,(R Z4012 u76 76),(R Z7147 u104 104),Z35⟩,⟨Z942,(R Z4958 u109 109),Z942,Z942⟩,⟨(R u7 Z1986 7),(R Z5502 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6248,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4334,(R (R (R Z7451 u28 28) u52 52) u116 116),(R u71 Z329 71)⟩,⟨Z1207,(R (R Z5077 u84 84) u90 90),Z1207,Z1207⟩,⟨Z2212,(R (R Z5586 u93 93) u127 127),Z2212,Z2212⟩,⟨Z3231,Z6492,Z3231,Z3231⟩⟩,⟨⟨Z545,(R Z4749 u76 76),(R Z7734 u28 28),Z545⟩,⟨Z1566,(R Z5184 u84 84),Z1566,Z1566⟩,⟨Z2405,(R Z5773 u127 127),Z2405,Z2405⟩,⟨Z3512,(R Z6716 u68 68),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z745 71),(R Z4866 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R (R Z5386 u90 90) u117 117),Z1765,Z1765⟩,⟨(R Z2610 u116 116),(R Z5980 u68 68),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3760,(R Z6865 u68 68),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4083,Z7198,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z4976 u93 93),Z1023,Z1023⟩,⟨(R u36 Z2036 36),(R Z5533 u93 93),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2953 121),Z6308,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4408 u93 93) u117 117),(R Z7491 u28 28),(R u71 Z362 71)⟩,⟨(R u30 Z1293 30),(R (R Z5101 u84 84) u127 127),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2240,Z5636,Z2240,Z2240⟩,⟨Z3351,(R Z6554 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z615,(R (R Z4790 u76 76) u90 90),(R (R (R Z7752 u28 28) u52 52) u116 116),Z615⟩,⟨(R u30 Z1608 30),(R Z5324 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2432,Z5800,Z2432,Z2432⟩,⟨Z3572,(R Z6756 u68 68),Z3572,Z3572⟩⟩,⟨⟨Z782,(R (R (R Z4882 u76 76) u109 109) u127 127),Z782,Z782⟩,⟨(R u36 Z1822 36),(R (R Z5402 u90 90) u127 127),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2662 u116 116),Z6036,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3806,Z6909,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4162 u84 84),(R Z7273 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5011 u127 127),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u57 Z2099 57),(R (R Z5550 u93 93) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3019 57),(R Z6364 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z436,Z4595,(R (R Z7564 u52 52) u116 116),Z436⟩,⟨Z1375,(R (R Z5123 u84 84) u117 117),Z1375,Z1375⟩,⟨(R u36 Z2256 36),Z5718,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3412,(R Z6612 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z4815 u76 76) u93 93),(R (R (R Z7789 u52 52) u104 104) u116 116),(R u30 Z660 30)⟩,⟨(R u1 Z1675 1),(R Z5342 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R (R Z5834 u109 109) u117 117) u127 127),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3654,(R Z6789 u68 68),Z3654,Z3654⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4902 u76 76) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,(R Z5420 u93 93),Z1879,Z1879⟩,⟨(R u126 (R u86 Z2818 86) 126),Z6108,(R u126 (R u86 Z2818 86) 126),(R u126 (R u86 Z2818 86) 126)⟩,⟨Z3859,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3978 u76 76) u84 84),(R (R Z7116 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R Z889 u22 22),(R (R Z4944 u90 90) u109 109),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1957,Z5461,Z1957,Z1957⟩,⟨(R (R Z2872 u117 117) u127 127),Z6200,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4299 u90 90) u117 117),(R (R (R Z7390 u52 52) u104 104) u116 116),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R Z5047 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,(R Z5574 u93 93),Z2180,Z2180⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6448,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z503,(R (R Z4735 u76 76) u90 90),(R (R (R Z7650 u28 28) u52 52) u116 116),Z503⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5170 u84 84) u109 109),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5752 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3471,(R (R (R Z6682 u52 52) u104 104) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),(R Z4853 u76 76),(R (R Z7830 u52 52) u116 116),(R u7 Z714 7)⟩,⟨Z1743,(R Z5373 u90 90),Z1743,Z1743⟩,⟨(R Z2556 u117 117),Z5866,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3721,(R (R Z6844 u28 28) u68 68),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4022 u76 76),(R (R Z7156 u52 52) u116 116),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R Z4962 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5510 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6264,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4380 u93 93),(R Z7463 u104 104),(R u71 Z333 71)⟩,⟨(R u86 Z1222 86),(R (R Z5081 u84 84) u90 90),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z2219,Z5602,Z2219,Z2219⟩,⟨Z3317,Z6508,Z3317,Z3317⟩⟩,⟨⟨Z551,(R (R Z4755 u76 76) u84 84),(R (R (R Z7739 u28 28) u52 52) u116 116),Z551⟩,⟨Z1572,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1572,Z1572⟩,⟨Z2411,Z5780,Z2411,Z2411⟩,⟨Z3522,(R (R Z6726 u68 68) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z751 71),(R Z4870 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1773 36),(R (R Z5390 u90 90) u109 109),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2632,(R (R Z5992 u28 28) u68 68),Z2632,Z2632⟩,⟨Z3775,(R (R (R Z6872 u52 52) u68 68) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4116,(R (R Z7225 u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1047 u22 22),Z4981,(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z2044,(R Z5537 u93 93),Z2044,Z2044⟩,⟨(R u121 Z2957 121),Z6320,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4419 u93 93) u127 127),(R Z7512 u28 28),(R u1 Z389 1)⟩,⟨Z1341,(R (R Z5106 u84 84) u93 93),Z1341,Z1341⟩,⟨(R u36 Z2244 36),(R Z5642 u127 127),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3357,(R (R (R Z6564 u28 28) u52 52) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z623,(R (R Z4794 u76 76) u90 90),(R (R Z7759 u28 28) u104 104),Z623⟩,⟨Z1637,(R (R Z5329 u90 90) u93 93),Z1637,Z1637⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5813 u117 117) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3609,(R Z6761 u68 68),Z3609,Z3609⟩⟩,⟨⟨Z794,(R Z4886 u76 76),Z794,Z794⟩,⟨(R u36 Z1829 36),(R (R Z5407 u90 90) u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2732,Z6052,Z2732,Z2732⟩,⟨Z3825,(R Z6922 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4180 u84 84),(R (R Z7281 u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),Z5018,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),(R (R Z5555 u93 93) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3029 57),Z6380,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z456,(R (R Z4633 u109 109) u117 117),(R (R Z7586 u52 52) u116 116),Z456⟩,⟨Z1384,(R (R Z5140 u84 84) u109 109),Z1384,Z1384⟩,⟨(R u36 Z2260 36),(R Z5726 u109 109),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3422,Z6628,Z3422,Z3422⟩⟩,⟨⟨Z679,(R (R Z4819 u76 76) u93 93),Z7799,Z679⟩,⟨(R u65 Z1694 65),(R Z5346 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2493,(R Z5842 u127 127),Z2493,Z2493⟩,⟨Z3670,(R Z6802 u68 68),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4907 u84 84) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1895,(R Z5424 u93 93),Z1895,Z1895⟩,⟨Z2828,Z6128,Z2828,Z2828⟩,⟨Z3863,(R (R Z7032 u52 52) u116 116),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R Z7048 u104 104),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z4914 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5429 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2837,(R Z6150 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R Z270 u22 22),(R Z4263 u90 90),(R (R Z7292 u52 52) u116 116),(R Z270 u22 22)⟩,⟨(R u7 Z1143 7),Z5027,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z6404,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z473,(R Z4669 u127 127),Z7601,Z473⟩,⟨Z1427,(R Z5146 u84 84),Z1427,Z1427⟩,⟨Z2274,Z5732,Z2274,Z2274⟩,⟨Z3430,Z6644,Z3430,Z3430⟩⟩,⟨⟨Z693,(R (R (R Z4825 u76 76) u93 93) u127 127),(R (R (R Z7810 u52 52) u104 104) u116 116),Z693⟩,⟨(R u65 Z1703 65),(R (R Z5351 u90 90) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2506 u104 104) u128 128),Z5850,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3677,(R Z6815 u68 68),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3993 u76 76) u93 93),(R (R Z7132 u28 28) u104 104),(R u65 Z28 65)⟩,⟨Z919,(R Z4949 u90 90),Z919,Z919⟩,⟨(R Z1973 u104 104),(R Z5481 u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6224,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4307 u90 90),(R (R Z7409 u52 52) u116 116),(R u71 Z321 71)⟩,⟨Z1182,(R (R Z5053 u117 117) u127 127),Z1182,Z1182⟩,⟨Z2188,(R Z5579 u93 93),Z2188,Z2188⟩,⟨(R (R Z3123 u116 116) u128 128),Z6468,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z519,(R Z4741 u76 76),(R Z7693 u28 28),Z519⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5177 u84 84) u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u126 Z2393 126),(R Z5763 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3491,(R (R Z6696 u52 52) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z723 7),(R Z4859 u76 76),(R (R Z7842 u52 52) u116 116),(R u7 Z723 7)⟩,⟨Z1757,(R (R Z5378 u90 90) u117 117),Z1757,Z1757⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5872 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3738,(R Z6856 u68 68),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4042 u76 76),(R Z7163 u104 104),(R u65 Z66 65)⟩,⟨Z971,(R Z4969 u93 93),Z971,Z971⟩,⟨(R u71 Z2018 71),(R Z5515 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),Z6280,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4392 u93 93) u109 109),(R Z7474 u104 104),(R u7 Z338 7)⟩,⟨Z1235,(R (R Z5086 u84 84) u90 90),Z1235,Z1235⟩,⟨Z2224,Z5615,Z2224,Z2224⟩,⟨Z3322,(R (R Z6528 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z561,(R (R Z4765 u76 76) u84 84),(R Z7744 u28 28),Z561⟩,⟨Z1584,(R Z5316 u90 90),Z1584,Z1584⟩,⟨Z2417,(R Z5788 u127 127),Z2417,Z2417⟩,⟨Z3548,(R Z6741 u68 68),Z3548,Z3548⟩⟩,⟨⟨Z771,(R (R Z4875 u76 76) u127 127),Z771,Z771⟩,⟨(R Z1813 u100 100),(R (R Z5395 u90 90) u109 109),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2652,(R (R Z6012 u68 68) u104 104),Z2652,Z2652⟩,⟨Z3783,(R (R (R Z6879 u52 52) u68 68) u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4133 u84 84) u93 93),(R Z7253 u28 28),(R u36 Z159 36)⟩,⟨(R u86 Z1108 86),Z5002,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2054,(R Z5542 u93 93),Z2054,Z2054⟩,⟨(R u121 Z2962 121),Z6340,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4518,(R Z7524 u28 28),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),(R (R Z5112 u84 84) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2249,(R Z5651 u127 127),Z2249,Z2249⟩,⟨Z3378,(R Z6584 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4799 u76 76) u93 93),(R (R (R Z7764 u28 28) u52 52) u116 116),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5334 u90 90) u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2461,(R Z5820 u109 109),Z2461,Z2461⟩,⟨Z3620,(R Z6779 u68 68),Z3620,Z3620⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4894 u76 76) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R u36 Z1842 36) u52 52),(R (R Z5412 u90 90) u117 117),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6076,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3830,Z6940,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R Z7072 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R Z4920 u84 84) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,(R Z5435 u109 109),Z1931,Z1931⟩,⟨Z2842,Z6172,Z2842,Z2842⟩⟩,⟨⟨Z291,(R Z4276 u90 90),(R (R Z7357 u28 28) u104 104),Z291⟩,⟨(R u7 Z1149 7),(R Z5033 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2163,(R Z5566 u93 93),Z2163,Z2163⟩,⟨(R u121 Z3058 121),Z6420,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4696 u117 117),(R (R Z7621 u52 52) u116 116),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5157 u84 84) u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5742 u127 127),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3441,(R Z6656 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R Z702 u94 94),(R Z4835 u76 76),(R (R Z7817 u52 52) u116 116),(R Z702 u94 94)⟩,⟨(R u36 Z1713 36),(R Z5366 u90 90),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R u57 Z2518 57),Z5854,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3710,(R Z6835 u68 68),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3998 u76 76),Z7139,(R u65 Z32 65)⟩,⟨Z938,Z4953,Z938,Z938⟩,⟨Z1977,Z5491,Z1977,Z1977⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6236,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4315 u93 93),(R Z7445 u28 28),(R u71 Z326 71)⟩,⟨(R Z1203 u22 22),(R (R Z5073 u84 84) u90 90),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2207,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2207,Z2207⟩,⟨(R u126 Z3205 126),Z6484,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4746 u76 76),(R (R (R Z7725 u52 52) u104 104) u116 116),(R Z541 u76 76)⟩,⟨Z1557,(R Z5181 u84 84),Z1557,Z1557⟩,⟨Z2402,(R Z5770 u117 117),Z2402,Z2402⟩,⟨Z3503,(R (R Z6710 u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z739 71),(R Z4863 u76 76),(R (R (R Z7848 u52 52) u104 104) u116 116),(R u71 Z739 71)⟩,⟨(R Z1761 u100 100),(R (R Z5382 u90 90) u109 109),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2605,(R Z5968 u68 68),Z2605,Z2605⟩,⟨Z3757,(R Z6860 u68 68),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4060 u90 90),(R (R Z7172 u52 52) u116 116),(R u65 Z70 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4973 u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2023 71),(R Z5519 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2950 121),Z6296,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4403 u93 93),(R (R Z7484 u52 52) u116 116),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R (R Z5094 u84 84) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2237,Z5633,Z2237,Z2237⟩,⟨Z3335,(R Z6544 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z599,(R (R Z4786 u76 76) u90 90),(R (R Z7749 u28 28) u104 104),Z599⟩,⟨(R Z1604 u127 127),(R Z5321 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2425,Z5796,Z2425,Z2425⟩,⟨Z3568,(R (R (R Z6746 u52 52) u68 68) u116 116),Z3568,Z3568⟩⟩,⟨⟨Z777,(R (R (R Z4879 u76 76) u109 109) u117 117),Z777,Z777⟩,⟨Z1817,(R (R Z5399 u90 90) u117 117),Z1817,Z1817⟩,⟨Z2659,(R (R (R Z6024 u52 52) u68 68) u116 116),Z2659,Z2659⟩,⟨Z3789,Z6895,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z194,(R Z4147 u84 84),Z7266,Z194⟩,⟨(R u86 Z1121 86),(R Z5008 u117 117),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u57 Z2091 57),(R (R Z5547 u93 93) u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6352,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4542,(R Z7547 u104 104),(R u65 Z428 65)⟩,⟨Z1370,(R Z5117 u84 84),Z1370,Z1370⟩,⟨(R u36 Z2253 36),Z5714,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3386,Z6600,Z3386,Z3386⟩⟩,⟨⟨Z654,(R Z4811 u76 76),Z7769,Z654⟩,⟨Z1659,(R (R Z5338 u90 90) u93 93),Z1659,Z1659⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5829 u109 109),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3649,(R Z6786 u68 68),Z3649,Z3649⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4899 u76 76) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1874,(R (R Z5416 u90 90) u127 127),Z1874,Z1874⟩,⟨(R u126 (R u86 Z2813 86) 126),(R (R Z6096 u52 52) u116 116),(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩,⟨Z3840,(R Z6993 u28 28),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3974 u76 76),(R (R Z7080 u52 52) u116 116),(R u65 Z19 65)⟩,⟨Z868,(R Z4941 u90 90),Z868,Z868⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5442 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2850,Z6188,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z304 7),(R Z4291 u90 90),(R (R Z7375 u52 52) u116 116),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),Z5039,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2173,(R Z5570 u93 93),Z2173,Z2173⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6436,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4719 u117 117) u127 127),(R (R Z7630 u52 52) u116 116),Z493⟩,⟨(R u30 Z1455 30),(R (R Z5167 u84 84) u109 109),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5749 u117 117) u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3447,Z6672,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z707 7),(R Z4850 u76 76),(R (R (R Z7825 u52 52) u104 104) u116 116),(R u7 Z707 7)⟩,⟨(R u36 Z1726 36),(R Z5370 u90 90),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 Z2542 121),(R Z5861 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3716,(R (R Z6841 u28 28) u68 68),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4014 u76 76),(R (R Z7150 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z943,Z4959,Z943,Z943⟩,⟨(R u7 Z1987 7),(R (R Z5505 u117 117) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6252,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4356 u117 117),(R (R Z7459 u52 52) u116 116),(R u71 Z330 71)⟩,⟨(R u86 Z1210 86),(R (R Z5078 u84 84) u90 90),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z2213,Z5599,Z2213,Z2213⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6496 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z547,(R (R Z4750 u76 76) u127 127),(R (R Z7736 u28 28) u104 104),Z547⟩,⟨Z1568,(R (R Z5186 u84 84) u127 127),Z1568,Z1568⟩,⟨Z2406,Z5776,Z2406,Z2406⟩,⟨Z3517,(R (R Z6721 u28 28) u68 68),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4867 u76 76) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1767 36),(R Z5387 u90 90),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2611,(R Z5984 u68 68),Z2611,Z2611⟩,⟨Z3761,(R Z6866 u68 68),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4084,(R (R Z7200 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,(R Z4977 u93 93),Z1038,Z1038⟩,⟨(R u36 Z2041 36),(R (R Z5534 u93 93) u109 109),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2954 121),(R Z6310 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4411 u93 93),(R Z7496 u104 104),(R u71 Z363 71)⟩,⟨(R u30 Z1294 30),(R (R Z5102 u84 84) u93 93),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2241,(R Z5637 u127 127),Z2241,Z2241⟩,⟨Z3352,(R Z6556 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z618,(R (R (R Z4791 u76 76) u90 90) u109 109),(R (R Z7754 u28 28) u104 104),Z618⟩,⟨(R u30 Z1609 30),(R Z5325 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2434,(R Z5801 u127 127),Z2434,Z2434⟩,⟨Z3575,(R Z6757 u68 68),Z3575,Z3575⟩⟩,⟨⟨Z783,(R Z4883 u76 76),Z783,Z783⟩,⟨(R u36 Z1823 36),(R (R Z5404 u90 90) u117 117),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2663 u116 116),Z6040,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3808,Z6911,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4171 u84 84),Z7274,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5015,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u121 Z2112 121),(R (R Z5551 u93 93) u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),Z6368,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,Z4602,(R (R Z7566 u52 52) u116 116),Z440⟩,⟨Z1376,(R Z5125 u84 84),Z1376,Z1376⟩,⟨(R u36 Z2257 36),Z5720,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3413,Z6616,Z3413,Z3413⟩⟩,⟨⟨Z663,(R (R Z4816 u76 76) u93 93),(R (R Z7792 u52 52) u116 116),Z663⟩,⟨(R u1 Z1678 1),(R Z5343 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2481,(R (R Z5836 u109 109) u127 127),Z2481,Z2481⟩,⟨Z3656,(R Z6790 u68 68),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4903 u76 76) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,(R Z5421 u93 93),Z1885,Z1885⟩,⟨Z2825,Z6112,Z2825,Z2825⟩,⟨Z3860,(R (R Z7020 u52 52) u116 116),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3979 u76 76) u84 84),(R (R Z7126 u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R u86 Z897 86),(R Z4945 u90 90),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1968,(R Z5463 u127 127),Z1968,Z1968⟩,⟨(R (R Z2873 u117 117) u127 127),Z6208,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4300 u90 90) u117 117),(R (R Z7393 u52 52) u116 116),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5048,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2183,(R Z5575 u93 93),Z2183,Z2183⟩,⟨Z3107,Z6452,Z3107,Z3107⟩⟩,⟨⟨Z514,(R Z4736 u76 76),(R (R Z7671 u52 52) u116 116),Z514⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2386 126),(R Z5753 u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3472,(R (R (R Z6684 u52 52) u104 104) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),(R Z4854 u76 76),(R (R Z7832 u52 52) u116 116),(R u7 Z716 7)⟩,⟨Z1744,(R (R Z5374 u90 90) u109 109),Z1744,Z1744⟩,⟨Z2560,(R Z5867 u127 127),Z2560,Z2560⟩,⟨Z3722,(R (R Z6845 u28 28) u68 68),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4024 u76 76),(R Z7158 u104 104),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),Z4963,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1995 7),(R Z5511 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z6266,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,(R Z4383 u93 93),(R (R Z7466 u52 52) u116 116),Z334⟩,⟨(R u86 Z1223 86),(R (R Z5082 u84 84) u90 90),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨Z2220,(R Z5604 u117 117),Z2220,Z2220⟩,⟨Z3318,Z6512,Z3318,Z3318⟩⟩,⟨⟨Z553,(R (R Z4758 u76 76) u84 84),(R Z7740 u28 28),Z553⟩,⟨Z1574,(R (R Z5191 u84 84) u127 127),Z1574,Z1574⟩,⟨Z2412,(R Z5782 u127 127),Z2412,Z2412⟩,⟨Z3524,(R (R (R Z6729 u52 52) u68 68) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z754,(R Z4871 u76 76),Z754,Z754⟩,⟨Z1791,(R (R Z5391 u90 90) u109 109),Z1791,Z1791⟩,⟨Z2633,(R Z5996 u68 68),Z2633,Z2633⟩,⟨Z3776,(R (R Z6874 u68 68) u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4117 u127 127),(R Z7248 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,Z4985,Z1049,Z1049⟩,⟨(R u36 Z2047 36),(R (R Z5538 u93 93) u117 117),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2958 121),Z6324,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4420 u93 93) u127 127),Z7518,(R u1 Z392 1)⟩,⟨Z1355,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1355,Z1355⟩,⟨Z2245,(R Z5643 u117 117),Z2245,Z2245⟩,⟨Z3372,(R Z6568 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z625,(R (R (R Z4795 u76 76) u90 90) u117 117),(R (R Z7760 u28 28) u104 104),Z625⟩,⟨Z1638,(R (R Z5330 u90 90) u93 93),Z1638,Z1638⟩,⟨(R Z2452 u127 127),(R Z5815 u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3610,(R (R (R Z6762 u52 52) u68 68) u116 116),Z3610,Z3610⟩⟩,⟨⟨Z798,(R Z4887 u76 76),Z798,Z798⟩,⟨(R u36 Z1831 36),(R (R Z5408 u90 90) u117 117),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2735,Z6056,Z2735,Z2735⟩,⟨Z3826,Z6925,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4255 u90 90),(R Z7284 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),Z5019,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),(R Z5556 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3030 57),Z6392,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z459,(R (R Z4636 u109 109) u117 117),(R Z7590 u28 28),Z459⟩,⟨Z1389,(R Z5141 u84 84),Z1389,Z1389⟩,⟨Z2261,(R Z5727 u109 109),Z2261,Z2261⟩,⟨Z3424,Z6632,Z3424,Z3424⟩⟩,⟨⟨Z680,(R (R Z4820 u76 76) u93 93),(R (R Z7801 u52 52) u116 116),Z680⟩,⟨(R u65 Z1695 65),(R Z5347 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2501 u104 104) u128 128),Z5844,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3671,(R (R (R Z6804 u52 52) u68 68) u116 116),Z3671,Z3671⟩⟩,⟨⟨(R u1 Z828 1),(R Z4908 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1897,(R Z5425 u93 93),Z1897,Z1897⟩,⟨Z2830,(R Z6132 u28 28),Z2830,Z2830⟩,⟨Z3866,(R (R Z7034 u52 52) u116 116),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37142 ok37142)
