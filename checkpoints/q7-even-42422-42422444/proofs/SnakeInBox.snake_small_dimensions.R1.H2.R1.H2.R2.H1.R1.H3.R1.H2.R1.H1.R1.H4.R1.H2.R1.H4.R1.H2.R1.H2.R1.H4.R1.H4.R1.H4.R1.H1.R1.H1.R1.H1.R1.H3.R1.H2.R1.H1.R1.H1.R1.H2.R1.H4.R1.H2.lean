import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s37164 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131951865454704) (lf 999890383050244134) (lf 90117)) (node (lf 10773348921001831055364) (lf 1035944472997576788) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 62128917192781) (lf 1080989267780304996) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023669) (lf 891813890416492552) (lf 2023669) (lf 2023669))) (node (node (lf 1155211) (lf 116553870131211) (lf 118754235842640) (lf 1155211)) (node (lf 7449468971) (lf 954875276826345512) (lf 7449468971) (lf 7449468971)) (node (lf 9076770979996205891734) (lf 9150621005030519259220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211529) (lf 8191264172823892541452) (lf 3211529) (lf 3211529))) (node (node (lf 10403094675) (lf 1117009263874179083) (lf 10403094675) (lf 10403094675)) (node (lf 12953575599) (lf 136352328155256) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457315872) (lf 1103473177297993736) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244351) (lf 999880488116797460) (lf 3244351) (lf 3244351))) (node (node (lf 720662262378037388) (lf 131948912394251) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15503909063) (lf 963886874261880886) (lf 15503909063) (lf 15503909063)) (node (lf 62129454243881) (lf 16442523728) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359083) (lf 792721500716531744) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1204359) (lf 116557561364520) (lf 101166881767472) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 136349911810138) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430150867) (lf 963882476483821644) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 999873891047030792) (lf 8121147495) (lf 8121147495))) (node (node (lf 7526974222789667537028) (lf 117660630179926) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62125695639569) (lf 1117009263874179112) (lf 62125695639569) (lf 62125695639569)) (node (lf 136903762043093) (lf 1026938369899003990) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326223) (lf 828750302298767380) (lf 3326223) (lf 3326223))) (node (node (lf 117108525670533) (lf 125353386082394) (lf 117108525670533) (lf 117108525670533)) (node (lf 6644392003) (lf 1080980470345105492) (lf 6644392003) (lf 6644392003)) (node (lf 6913024067) (lf 1103478675661520916) (lf 6913024067) (lf 6913024067)) (node (lf 3342667) (lf 6494001593950499291158) (lf 3342667) (lf 3342667))) (node (node (lf 10805829787) (lf 126454307012648) (lf 10805829787) (lf 10805829787)) (node (lf 113813212455107) (lf 7114276918) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177933) (lf 6493920521460625080328) (lf 16175177933) (lf 16175177933)) (node (lf 3424627) (lf 972865487422292000) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483134469) (lf 136348770959400) (lf 999906881764573252) (lf 2483134469)) (node (lf 57727649128457) (lf 12886310952) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311307530389) (lf 1026932872340865100) (lf 119311307530389) (lf 119311307530389)) (node (lf 206716307161176) (lf 7969660049559096819724) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433739) (lf 954875276826345479) (lf 1433739) (lf 1433739)) (node (lf 1080969475564880016) (lf 123152416636968) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101305037) (lf 1117018059967332442) (lf 15101305037) (lf 15101305037)) (node (lf 3326241) (lf 8191102047635353419796) (lf 3326241) (lf 3326241))) (node (node (lf 963857191810515078) (lf 1026943869403299936) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 55530505150469) (lf 1035951071141085280) (lf 55530505150469) (lf 55530505150469)) (node (lf 130307497435301) (lf 134702523777060) (lf 130307497435301) (lf 130307497435301)) (node (lf 3539285) (lf 7305766419586253045782) (lf 3539285) (lf 3539285))) (node (node (lf 123708011454623) (lf 12886179894) (lf 123708011454623) (lf 123708011454623)) (node (lf 130305886871749) (lf 1117024657037197366) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927759) (lf 6051252706886319079432) (lf 7449927759) (lf 7449927759)) (node (lf 3441023) (lf 882806693040783396) (lf 3441023) (lf 3441023)))) (node (node (node (lf 188423) (lf 125355869110283) (lf 118759604682840) (lf 188423)) (node (lf 97318390243469) (lf 123151745204264) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511405016791359471638) (lf 1026937269984641108) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162371) (lf 7453250294686092181516) (lf 3162371) (lf 3162371))) (node (node (lf 5435957257) (lf 963886874261880843) (lf 5435957257) (lf 5435957257)) (node (lf 16644571321) (lf 117659287601206) (lf 16644571321) (lf 16644571321)) (node (lf 6376054815) (lf 9150666047623862812768) (lf 6376054815) (lf 6376054815)) (node (lf 3309867) (lf 7453367392674450538516) (lf 3309867) (lf 3309867))) (node (node (lf 1269787) (lf 1035953265466703883) (lf 1269787) (lf 1269787)) (node (lf 125908377247941) (lf 12885639222) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526567) (lf 134701986414640) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440993) (lf 7453250302382673575962) (lf 3440993) (lf 3440993))) (node (node (lf 6644097059) (lf 126456723374182) (lf 6644097059) (lf 6644097059)) (node (lf 7449747535) (lf 1035945574925123670) (lf 7449747535) (lf 7449747535)) (node (lf 1657386792662138960) (lf 6494001586253917896712) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 112160656154700) (lf 7969786164642314584102) (lf 112160656154700) (lf 112160656154700))))) (node (node (node (node (lf 286731) (lf 11543830568) (lf 972868785957175334) (lf 286731)) (node (lf 125355869642914) (lf 117658213892182) (lf 125355869642914) (lf 125355869642914)) (node (lf 12396716465226540220432) (lf 1117019164310962278) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023651) (lf 101164197412872) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 6040240139) (lf 130849266532432) (lf 1155085)) (node (lf 11879702699) (lf 1026932871938015272) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348821) (lf 1008923970718351446) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 1071933684510949388) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 1008923973335646294) (lf 12013723795) (lf 12013723795)) (node (lf 106115691389089) (lf 1008918478260535372) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709890961569) (lf 1103486371437723656) (lf 123709890961569) (lf 123709890961569)) (node (lf 3547567) (lf 6051252714582900473878) (lf 3547567) (lf 3547567))) (node (node (lf 990879889489035404) (lf 136348770959466) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13356277897) (lf 116555346772022) (lf 13356277897) (lf 13356277897)) (node (lf 66527500738601) (lf 1103512765085892696) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506539) (lf 972878685319921696) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1335435) (lf 123151745089547) (lf 891809490222497840) (lf 1335435)) (node (lf 126455045701766) (lf 1080987066341130336) (lf 126455045701766) (lf 126455045701766)) (node (lf 14430134419) (lf 8855401037858544992332) (lf 14430134419) (lf 14430134419)) (node (lf 974935) (lf 5682263784414951669772) (lf 974935) (lf 974935))) (node (node (lf 253969) (lf 123158187999243) (lf 253969) (lf 253969)) (node (lf 11216124826914795094032) (lf 1035945568885194792) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101272277) (lf 8855473100950141190230) (lf 15101272277) (lf 15101272277)) (node (lf 3326231) (lf 6125057704176870785044) (lf 3326231) (lf 3326231))) (node (node (lf 116558232961156) (lf 126450683035659) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235326147) (lf 1026938374328189014) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 134700107366420) (lf 15504023779) (lf 15504023779)) (node (lf 3490125) (lf 8191102048734865047574) (lf 3490125) (lf 3490125))) (node (node (lf 10671579287) (lf 11544002614) (lf 10671579287) (lf 10671579287)) (node (lf 112163810721930) (lf 1035951066443415606) (lf 112163810721930) (lf 112163810721930)) (node (lf 15906480301) (lf 7969660047360073564168) (lf 15906480301) (lf 15906480301)) (node (lf 3408249) (lf 828753601907441700) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9463472261) (lf 116559776374868) (lf 999907981276201030) (lf 9463472261)) (node (lf 1342097980609806346) (lf 11543461928) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 9003002018649834406084) (lf 9150621000632472748108) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905708437688) (lf 7453160222693544607756) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1695879) (lf 112159514902604) (lf 1695879) (lf 1695879)) (node (lf 1466531) (lf 125351439925288) (lf 1466531) (lf 1466531)) (node (lf 14832738461) (lf 131948912394330) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 765693307493105684) (lf 3162407) (lf 3162407))) (node (node (lf 1543675913) (lf 1035951068658057312) (lf 1543675913) (lf 1543675913)) (node (lf 11953940565911115702276) (lf 125355869159524) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9003074083391570215076) (lf 134701181108260) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490135) (lf 7969885235038023893014) (lf 3490135) (lf 3490135))) (node (node (lf 123708011454609) (lf 10469720118) (lf 123708011454609) (lf 123708011454609)) (node (lf 121509793800333) (lf 1117004870659801164) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058031) (lf 7969714090555602108424) (lf 132507192058031) (lf 132507192058031)) (node (lf 117656804573195) (lf 1071957877390688292) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 1237127) (lf 11543592971) (lf 107759119499332) (lf 1237127)) (node (lf 792728653582860428) (lf 131948911968296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804653084887) (lf 1117009263874228308) (lf 135804653084887) (lf 135804653084887)) (node (lf 3252619) (lf 792710507210866700) (lf 3252619) (lf 3252619))) (node (node (lf 9731940489) (lf 1008922871206674443) (lf 9731940489) (lf 9731940489)) (node (lf 12819259563) (lf 11543593014) (lf 12819259563) (lf 12819259563)) (node (lf 123160269340878) (lf 1080989262411546724) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244337) (lf 8191246162823429537812) (lf 3244337) (lf 3244337))) (node (node (lf 10537361555) (lf 1080989262411497483) (lf 10537361555) (lf 10537361555)) (node (lf 8412670172895966150788) (lf 12885770294) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143297191) (lf 16443179088) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391845) (lf 6125057710773940551712) (lf 3391845) (lf 3391845))) (node (node (lf 15235063971) (lf 954875281658249292) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 123158187999322) (lf 6375989319) (lf 6375989319)) (node (lf 132507192107185) (lf 7969741112153366380552) (lf 132507192107185) (lf 132507192107185)) (node (lf 10469720071) (lf 855785095410728998) (lf 10469720071) (lf 10469720071))))) (node (node (node (node (lf 548899) (lf 12885229575) (lf 7969786166841337839658) (lf 548899)) (node (lf 30239321546787) (lf 117658214023254) (lf 30239321546787) (lf 30239321546787)) (node (lf 1728595) (lf 7896161338824648720460) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 891787499989942280) (lf 1859763) (lf 1859763))) (node (node (lf 1207006482650996746) (lf 125353386082358) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 11745452199) (lf 1117004865827602472) (lf 11745452199) (lf 11745452199)) (node (lf 6510288983) (lf 1080981565830021206) (lf 6510288983) (lf 6510288983)) (node (lf 3260685) (lf 828744804740546580) (lf 3260685) (lf 3260685))) (node (node (lf 7748434236364146507923) (lf 1035945568885194763) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115624272048) (lf 1080976072298594380) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709958062240) (lf 1103463281961631756) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162439) (lf 720658410730946582) (lf 3162439) (lf 3162439))) (node (node (lf 4228128799) (lf 10469425192) (lf 4228128799) (lf 4228128799)) (node (lf 118760544960648) (lf 1008923970718318646) (lf 118760544960648) (lf 118760544960648)) (node (lf 13282196226605860044840) (lf 6124949611188743929864) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3342703) (lf 7969876233336327274528) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597603) (lf 126450682626059) (lf 8781623053369664536624) (lf 1597603)) (node (lf 22542605918217) (lf 1117018062383415396) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734814781461) (lf 1035940071327088716) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 6272559594774731063308) (lf 7986667575) (lf 7986667575))) (node (node (lf 647215) (lf 126456722931723) (lf 647215) (lf 647215)) (node (lf 132504104607919) (lf 123151745499176) (lf 132504104607919) (lf 132504104607919)) (node (lf 1117015867454570708) (lf 9150666042126304673878) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3522841) (lf 7453223277486374420500) (lf 3522841) (lf 3522841))) (node (node (lf 3691175955) (lf 9329000538) (lf 3691175955) (lf 3691175955)) (node (lf 14161633475) (lf 1117010366875762774) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 1103500666028621846) (lf 15504007331) (lf 15504007331)) (node (lf 3260753) (lf 7969786155846221561878) (lf 3260753) (lf 3260753))) (node (node (lf 14966579351) (lf 117659288174678) (lf 14966579351) (lf 14966579351)) (node (lf 44535388921869) (lf 125351439925302) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211051) (lf 5903633718300100444168) (lf 7584211051) (lf 7584211051)) (node (lf 3506553) (lf 8781397866791225835556) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000375941) (lf 11543461895) (lf 972888582535184458) (lf 10000375941)) (node (lf 11611234467) (lf 11543593000) (lf 11611234467) (lf 11611234467)) (node (lf 9003002018649834291348) (lf 963886874530332756) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007261) (lf 7453205258689818394636) (lf 2007261) (lf 2007261))) (node (node (lf 7600842271574581133446) (lf 1035940073810214988) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 303125) (lf 1080990361923141672) (lf 303125) (lf 303125)) (node (lf 6510338139) (lf 1026943867457142880) (lf 6510338139) (lf 6510338139)) (node (lf 3309863) (lf 882806691967041556) (lf 3309863) (lf 3309863))) (node (node (lf 5972877321) (lf 123154362876000) (lf 5972877321) (lf 5972877321)) (node (lf 125907840311491) (lf 1080990365949755494) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616135) (lf 134701315129382) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440987) (lf 82470352060438) (lf 3440987) (lf 3440987))) (node (node (lf 8265006124671624773776) (lf 10469851190) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1062962225558880396) (lf 1026937276158738516) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131957436039342) (lf 6493992579054663139336) (lf 131957436039342) (lf 131957436039342)) (node (lf 10469310475) (lf 999889283538616356) (lf 10469310475) (lf 10469310475)))) (node (node (node (lf 2751537157) (lf 136350985674872) (lf 1071965570347958342) (lf 2751537157)) (node (lf 1062946280693858444) (lf 117660629778472) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609976631447) (lf 8855446078252865290324) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326211) (lf 972878683977744396) (lf 3326211) (lf 3326211))) (node (node (lf 11879456905) (lf 1026937272601968724) (lf 11879456905) (lf 11879456905)) (node (lf 12752142490) (lf 116561118855252) (lf 12752142490) (lf 12752142490)) (node (lf 1008928926440472734) (lf 1117019159479009382) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391797) (lf 8191264177221939052564) (lf 3391797) (lf 3391797))) (node (node (lf 121506840682651) (lf 126450951569419) (lf 121506840682651) (lf 121506840682651)) (node (lf 12027664488512300269574) (lf 963882476215304246) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1071983720075411622) (lf 134706147819630) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539301) (lf 7969732118148251156512) (lf 3539301) (lf 3539301))) (node (node (lf 12013887651) (lf 1035940074951065676) (lf 12013887651) (lf 12013887651)) (node (lf 14966972619) (lf 131954281152602) (lf 14966972619) (lf 14966972619)) (node (lf 16175186096) (lf 7969759126551875895304) (lf 16175186096) (lf 16175186096)) (node (lf 125354795368459) (lf 101166210482214) (lf 125354795368459) (lf 125354795368459))))) (node (node (node (node (lf 1204357) (lf 112155286634503) (lf 999892582744703018) (lf 1204357)) (node (lf 56628540153895) (lf 125354795368538) (lf 56628540153895) (lf 56628540153895)) (node (lf 5704933395) (lf 8486457149184428113996) (lf 5704933395) (lf 5704933395)) (node (lf 2007269) (lf 74773770665992) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049477) (lf 136348502523958) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 1026937269984591912) (lf 16040452263) (lf 16040452263)) (node (lf 8120901717) (lf 1008923971389489238) (lf 8120901717) (lf 8120901717)) (node (lf 3211535) (lf 675621314945531924) (lf 3211535) (lf 3211535))) (node (node (lf 172037) (lf 1117010364392734806) (lf 172037) (lf 172037)) (node (lf 1597507) (lf 1008922876307046484) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 134699570495500) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 7305649325995941199894) (lf 3342663) (lf 3342663))) (node (node (lf 6375596059) (lf 117658213859368) (lf 6375596059) (lf 6375596059)) (node (lf 1663051) (lf 1117010363385823286) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098538) (lf 5534689829625983565832) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457393) (lf 972865486348484640) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1409359877) (lf 131948911853579) (lf 999903583229689918) (lf 1409359877)) (node (lf 57727112241161) (lf 131951865233514) (lf 57727112241161) (lf 57727112241161)) (node (lf 12544182333624451366932) (lf 8486511192379956658252) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 136356019618006) (lf 7231790286609372577804) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 1302673) (lf 131954281373808) (lf 1302673) (lf 1302673)) (node (lf 132504104607889) (lf 131948912263208) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558297154224275482) (lf 1080987063388209242) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277083) (lf 738671709728833556) (lf 3277083) (lf 3277083))) (node (node (lf 5838921751) (lf 136348502523994) (lf 5838921751) (lf 5838921751)) (node (lf 55530505150531) (lf 11543593050) (lf 55530505150531) (lf 55530505150531)) (node (lf 1603338648727339076) (lf 134702523744288) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3391829) (lf 972878684648833046) (lf 3391829) (lf 3391829))) (node (node (lf 6509830161) (lf 126455381196902) (lf 6509830161) (lf 6509830161)) (node (lf 1495239061920104460) (lf 1080990361923141686) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7449960551) (lf 828744803935240200) (lf 7449960551) (lf 7449960551)) (node (lf 3416479) (lf 7453277329477995986980) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 123156845821959) (lf 122058139484240) (lf 13221666949)) (node (lf 130304007577771) (lf 112155286749224) (lf 130304007577771) (lf 130304007577771)) (node (lf 48934106488855) (lf 963886875604074580) (lf 48934106488855) (lf 48934106488855)) (node (lf 210014640652382) (lf 828753600296828940) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 3288473613) (lf 1080976070084001868) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 1117024657037197352) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338079) (lf 8855473106447699329120) (lf 6510338079) (lf 6510338079)) (node (lf 3522857) (lf 972878684514615316) (lf 3522857) (lf 3522857))) (node (node (lf 5972959241) (lf 1080987065200279648) (lf 5972959241) (lf 5972959241)) (node (lf 13758931077) (lf 1117024660526923888) (lf 13758931077) (lf 13758931077)) (node (lf 61029808136231) (lf 134702523875376) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277151) (lf 999881587628425238) (lf 3277151) (lf 3277151))) (node (node (lf 2617548835) (lf 117660630351958) (lf 2617548835) (lf 2617548835)) (node (lf 1695823) (lf 1117009268706312276) (lf 1695823) (lf 1695823)) (node (lf 62129856913489) (lf 7969732104954111623176) (lf 62129856913489) (lf 62129856913489)) (node (lf 10470088758) (lf 1071946878650482724) (lf 10470088758) (lf 10470088758)))) (node (node (node (lf 106507) (lf 12886040630) (lf 972888577166475338) (lf 106507)) (node (lf 4228259887) (lf 126456722931752) (lf 4228259887) (lf 4228259887)) (node (lf 135804653068439) (lf 8855464092651374805076) (lf 135804653068439) (lf 135804653068439)) (node (lf 3514795) (lf 7969849200743446724620) (lf 3514795) (lf 3514795))) (node (node (lf 1543675923) (lf 116555346771979) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 125357211877476) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 1103463281693196296) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359031) (lf 81370840432660) (lf 3359031) (lf 3359031))) (node (node (lf 88521223348365) (lf 1117019160485757030) (lf 88521223348365) (lf 88521223348365)) (node (lf 14430036163) (lf 1035940071326974006) (lf 14430036163) (lf 14430036163)) (node (lf 62129454243941) (lf 134703462809670) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457383) (lf 828753601639006240) (lf 3457383) (lf 3457383))) (node (node (lf 2751766563) (lf 963886878959517780) (lf 2751766563) (lf 2751766563)) (node (lf 16040845519) (lf 123158188081248) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 7969786148149640167432) (lf 811091) (lf 811091)) (node (lf 10469851143) (lf 1071957877524906022) (lf 10469851143) (lf 10469851143)))))) (node (node (node (node (node (lf 286725) (lf 136349911810059) (lf 91266445082662) (lf 286725)) (node (lf 125905692565667) (lf 116558702395476) (lf 125905692565667) (lf 125905692565667)) (node (lf 53331750395921) (lf 1117018064799334500) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007267) (lf 101164197216264) (lf 2007267) (lf 2007267))) (node (node (lf 1269899) (lf 117656804573238) (lf 1071975465952673872) (lf 1269899)) (node (lf 4228243495) (lf 963882476215304232) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061472918) (lf 1080980466318524500) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227913) (lf 909804097522712588) (lf 3227913) (lf 3227913))) (node (node (lf 12013707411) (lf 1117009265149542484) (lf 12013707411) (lf 12013707411)) (node (lf 12953575583) (lf 954875282731991116) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401054597152) (lf 1103475376321282056) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277119) (lf 8781650059574266019860) (lf 3277119) (lf 3277119))) (node (node (lf 990879889489084564) (lf 131950724382826) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127008023044291) (lf 116554273030198) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500754985) (lf 134706147213392) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391851) (lf 792721502327144480) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335431) (lf 117656804573224) (lf 1071957878195994672) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 1026943870812586080) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916739) (lf 8412679180088710447180) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 8781650052977196253192) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046280383705464964) (lf 12886007898) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369121227842846736) (lf 117653784674344) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 15101272279) (lf 8855464093750886432854) (lf 15101272279) (lf 15101272279)) (node (lf 3227927) (lf 7969714097152671875092) (lf 3227927) (lf 3227927))) (node (node (lf 85771907383428) (lf 125351037190155) (lf 85771907383428) (lf 85771907383428)) (node (lf 13356277955) (lf 1117009267364134996) (lf 13356277955) (lf 13356277955)) (node (lf 6913024035) (lf 134702523645972) (lf 6913024035) (lf 6913024035)) (node (lf 3375437) (lf 828753600967917590) (lf 3375437) (lf 3375437))) (node (node (lf 10805829783) (lf 10469851176) (lf 10805829783) (lf 10805829783)) (node (lf 927853687049044106) (lf 131948912263222) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177901) (lf 828743704423596040) (lf 16175177901) (lf 16175177901)) (node (lf 3506547) (lf 999887085186564128) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630618117) (lf 11543830582) (lf 107764488405060) (lf 4630618117)) (node (lf 10920940892388331929636) (lf 112161729380392) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 121510599237781) (lf 8855464088253328293964) (lf 121510599237781) (lf 121510599237781)) (node (lf 206716307046488) (lf 8191020978444014092300) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1695883) (lf 954875276826345483) (lf 1695883) (lf 1695883)) (node (lf 1080969475564863632) (lf 1080987063388209192) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101304989) (lf 126450951569498) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 747678908983590932) (lf 3195173) (lf 3195173))) (node (node (lf 117657878806662) (lf 1026943867054456843) (lf 117657878806662) (lf 117657878806662)) (node (lf 55531042021381) (lf 123156845903968) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099008066820260036) (lf 1103489671851704356) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359063) (lf 7969849206241004863510) (lf 3359063) (lf 3359063))) (node (node (lf 106113677893777) (lf 112160655638582) (lf 106113677893777) (lf 106113677893777)) (node (lf 112713566560397) (lf 954875284074168396) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 6125039683181291503624) (lf 7449927727) (lf 7449927727)) (node (lf 3473791) (lf 972878685588357156) (lf 3473791) (lf 3473791)))) (node (node (node (lf 319495) (lf 126455380754443) (lf 122058139566174) (lf 319495)) (node (lf 130304007577765) (lf 125351036895272) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215052822) (lf 1035944469373599828) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3187075) (lf 765688907835981836) (lf 3187075) (lf 3187075))) (node (node (lf 3288604689) (lf 116557292978260) (lf 3288604689) (lf 3288604689)) (node (lf 2031801) (lf 11543461942) (lf 2031801) (lf 2031801)) (node (lf 105784551419033653416149022) (lf 1035953265735155812) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326251) (lf 882786896194338836) (lf 3326251) (lf 3326251))) (node (node (lf 1270031589404983306) (lf 125351439925259) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 117111747289221) (lf 123158187999286) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 134702926594110) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490145) (lf 7969786158045244817434) (lf 3490145) (lf 3490145))) (node (node (lf 11208532131) (lf 12886179946) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 117660629942358) (lf 5302214727) (lf 5302214727)) (node (lf 1657386792662138928) (lf 828753600028393480) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 116558702665812) (lf 8191147093527231856678) (lf 116558702665812) (lf 116558702665812))))) (node (node (node (node (lf 548875) (lf 11543052299) (lf 999890383721447462) (lf 548875)) (node (lf 125355399856260) (lf 1008923974744932438) (lf 125355399856260) (lf 125355399856260)) (node (lf 101553901350691461298487312) (lf 131954281152618) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023635) (lf 1071957875511640072) (lf 2023635) (lf 2023635))) (node (node (lf 1206973497100812292) (lf 123154362794038) (lf 999917871512141912) (lf 1206973497100812292)) (node (lf 11879702695) (lf 1035940071326973992) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882133) (lf 1026938369496268886) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 5903633724897170210836) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 1008923970718318603) (lf 14161207443) (lf 14161207443)) (node (lf 106115691323553) (lf 1026932876770050124) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709958095064) (lf 1103489669972656136) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178821) (lf 828750302432985110) (lf 3178821) (lf 3178821))) (node (node (lf 1302559) (lf 1117024657037197323) (lf 1302559) (lf 1302559)) (node (lf 14564253833) (lf 1080980466318344246) (lf 14564253833) (lf 14564253833)) (node (lf 66528037642281) (lf 1103512765488545886) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244399) (lf 999900283084193824) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1597579) (lf 125351036780551) (lf 972874282441506864) (lf 1597579)) (node (lf 126455515504774) (lf 1117015863360159840) (lf 126455515504774) (lf 126455515504774)) (node (lf 963886882651390098) (lf 9150548943038434689100) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 974903) (lf 5903624713299868942348) (lf 974903) (lf 974903))) (node (node (lf 647185) (lf 125357211287563) (lf 647185) (lf 647185)) (node (lf 1369155862660448272) (lf 117654858416168) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 136904298930389) (lf 9150621006130030886998) (lf 136904298930389) (lf 136904298930389)) (node (lf 3408153) (lf 6493992585651732906004) (lf 3408153) (lf 3408153))) (node (node (lf 954848892909928580) (lf 126453166162010) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13624729795) (lf 1035945573582946390) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 1103512760522489876) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 7969759134248457289750) (lf 3178833) (lf 3178833))) (node (node (lf 12819095707) (lf 12886311068) (lf 12819095707) (lf 12819095707)) (node (lf 113263322349706) (lf 123152416636982) (lf 113263322349706) (lf 113263322349706)) (node (lf 1080994217999302828) (lf 8191020976244990836744) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3424633) (lf 7305658340891777351716) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000343173) (lf 116559775957003) (lf 108864000032838) (lf 10000343173)) (node (lf 10994736874783047434250) (lf 123156845821992) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9003002018649834406036) (lf 1080976068272013388) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121531563521802424) (lf 7969669056758351577100) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433759) (lf 1026932871938015243) (lf 1433759) (lf 1433759)) (node (lf 1466515) (lf 1080989262411497512) (lf 1466515) (lf 1466515)) (node (lf 1008927826794610844) (lf 136347495776346) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3211559) (lf 828759098391920660) (lf 3211559) (lf 3211559))) (node (node (lf 5972877333) (lf 1035951066443415563) (lf 5972877333) (lf 5972877333)) (node (lf 13758931139) (lf 1080989266438127716) (lf 13758931139) (lf 13758931139)) (node (lf 1099008066820014244) (lf 1103475378334548006) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3539287) (lf 8191246163922941165590) (lf 3539287) (lf 3539287))) (node (node (lf 864779649745649808) (lf 123155772080182) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 130305886822541) (lf 963886881375436884) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436235982) (lf 8191075019440519381000) (lf 131957436235982) (lf 131957436235982)) (node (lf 123154362793995) (lf 7969849213937586257956) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1368199) (lf 11543863402) (lf 1071964470836527172) (lf 1368199)) (node (lf 1062946280693907620) (lf 136347495350312) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610110881943) (lf 8412724220483030745172) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260675) (lf 882806691430170636) (lf 3260675) (lf 3260675))) (node (node (lf 10805715085) (lf 1008922874092453972) (lf 10805715085) (lf 10805715085)) (node (lf 12819194011) (lf 131952938975286) (lf 12819194011) (lf 12819194011)) (node (lf 1008928926440472734) (lf 1117018059967381604) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309873) (lf 891794097059708948) (lf 3309873) (lf 3309873))) (node (node (lf 711654513434574986) (lf 1080989264223535204) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1630279) (lf 131954281152566) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 134704671424600) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424613) (lf 6493992592248802672672) (lf 3424613) (lf 3424613))) (node (node (lf 11476983971) (lf 963882480913006668) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 125357211287642) (lf 7449731143) (lf 7449731143)) (node (lf 16175186156) (lf 8191102041038283653128) (lf 16175186156) (lf 16175186156)) (node (lf 10469720075) (lf 882806693175001126) (lf 10469720075) (lf 10469720075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12886007848) (lf 101166479114282) (lf 77978150488493595035746308)) (node (lf 56627600613411) (lf 1080981568782991446) (lf 56627600613411) (lf 56627600613411)) (node (lf 5839167571) (lf 954875277229064268) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 8781541966586139164680) (lf 1728691) (lf 1728691))) (node (node (lf 95118293082253) (lf 126452897726518) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 963886874261880872) (lf 12819226795) (lf 12819226795)) (node (lf 8120901719) (lf 1117010363385856086) (lf 8120901719) (lf 8120901719)) (node (lf 3293453) (lf 675621313334919188) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 117656804737110) (lf 1220629) (lf 1220629)) (node (lf 106115624272032) (lf 1117004869317623884) (lf 106115624272032) (lf 106115624272032)) (node (lf 123709823844512) (lf 1103478675124649996) (lf 123709823844512) (lf 123709823844512)) (node (lf 3211591) (lf 6125057705276382412822) (lf 3211591) (lf 3211591))) (node (node (lf 6375612447) (lf 12886179880) (lf 6375612447) (lf 6375612447)) (node (lf 13289160840) (lf 1026938369496236086) (lf 13289160840) (lf 13289160840)) (node (lf 61030076604459) (lf 6493884492663606050824) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375473) (lf 882793494874718240) (lf 3375473) (lf 3375473)))) (node (node (node (lf 7158066364012550996100) (lf 126453166161960) (lf 1071953475720249392) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 126454307045478) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933972254741) (lf 112157300310092) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 6493920523659648335884) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723245044590002182) (lf 12885770251) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 125351037190184) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909905995) (lf 1026943867054456922) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162395) (lf 738671708118220820) (lf 3162395) (lf 3162395))) (node (node (lf 5838659603) (lf 131950455947354) (lf 5838659603) (lf 5838659603)) (node (lf 15235375299) (lf 123156845822042) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 134700241584150) (lf 1876069) (lf 1876069)) (node (lf 3293521) (lf 8191147084731138834454) (lf 3293521) (lf 3293521))) (node (node (lf 14966841503) (lf 11544002650) (lf 14966841503) (lf 14966841503)) (node (lf 42336231399437) (lf 1080989262411497526) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211047) (lf 6051207670890045292552) (lf 7584211047) (lf 7584211047)) (node (lf 3539321) (lf 7453250307880231714852) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074117765) (lf 11543830618) (lf 999910180299456586) (lf 11074117765)) (node (lf 783720904639398026) (lf 131952938975272) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1761367) (lf 8265105231896812109908) (lf 1761367) (lf 1761367)) (node (lf 1941725) (lf 6272631652368769122316) (lf 1941725) (lf 1941725))) (node (node (lf 1187857) (lf 112157300195335) (lf 1187857) (lf 1187857)) (node (lf 169328146415636) (lf 1117019159478976552) (lf 169328146415636) (lf 169328146415636)) (node (lf 53332690001999) (lf 8855464099248444571744) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326247) (lf 891813891221798932) (lf 3326247) (lf 3326247))) (node (node (lf 2214764553) (lf 123152416636939) (lf 2214764553) (lf 2214764553)) (node (lf 125908377182403) (lf 1117019162968784998) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 134701315325990) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473755) (lf 8191327228716233981974) (lf 3473755) (lf 3473755))) (node (node (lf 1008911880453079184) (lf 131951865233462) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1062970472097464460) (lf 1035944475413495892) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1080995317645164718) (lf 828752500516749320) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 10470121512) (lf 90166933454884) (lf 10470121512) (lf 10470121512)))) (node (node (node (lf 9740061023700435124228) (lf 136350985551883) (lf 999907975907491910) (lf 9740061023700435124228)) (node (lf 1433647) (lf 12885639208) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 9150593983432754987092) (lf 118211661586583) (lf 118211661586583)) (node (lf 3350935) (lf 999900281742016524) (lf 3350935) (lf 3350935))) (node (node (lf 11879587985) (lf 1035944471588290644) (lf 11879587985) (lf 11879587985)) (node (lf 12752076954) (lf 117660630483030) (lf 12752076954) (lf 12752076954)) (node (lf 122609909481630) (lf 9150666050922397696102) (lf 122609909481630) (lf 122609909481630)) (node (lf 3473717) (lf 909808495569223700) (lf 3473717) (lf 3473717))) (node (node (lf 86322065875085) (lf 126453166194790) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736546106338197510) (lf 112156226453558) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108012517094375590) (lf 134702925938750) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359079) (lf 8191093047033168429088) (lf 3359079) (lf 3359079))) (node (node (lf 15235113123) (lf 112160655884364) (lf 15235113123) (lf 15235113123)) (node (lf 16040714443) (lf 136352327729242) (lf 16040714443) (lf 16040714443)) (node (lf 16175169712) (lf 828759097586614280) (lf 16175169712) (lf 16175169712)) (node (lf 125354795688036) (lf 972878685722574886) (lf 125354795688036) (lf 125354795688036))))) (node (node (node (node (lf 1335429) (lf 112155286634507) (lf 891813893100847152) (lf 1335429)) (node (lf 56628540203047) (lf 126454307012698) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107619411) (lf 954875278302806092) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 8191327221019652587528) (lf 2007253) (lf 2007253))) (node (node (lf 112710479093893) (lf 136347495350283) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040583343) (lf 1035944469373550632) (lf 16040583343) (lf 16040583343)) (node (lf 8120967257) (lf 8855446079352376918102) (lf 8120967257) (lf 8120967257)) (node (lf 3244303) (lf 7969687075554907602964) (lf 3244303) (lf 3244303))) (node (node (lf 696341) (lf 123154362794074) (lf 696341) (lf 696341)) (node (lf 4765294659) (lf 1026937274816561236) (lf 4765294659) (lf 4765294659)) (node (lf 6778806339) (lf 1103464382010146836) (lf 6778806339) (lf 6778806339)) (node (lf 3162443) (lf 7969732112650693017622) (lf 3162443) (lf 3162443))) (node (node (lf 4228112407) (lf 10469720104) (lf 4228112407) (lf 4228112407)) (node (lf 58829979623499) (lf 123151745499190) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545428901930) (lf 5903624711100845686792) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3482023) (lf 87967910199328) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 131950724382760) (lf 104465953521726) (lf 2483101701)) (node (lf 26940786647049) (lf 136349911810154) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531270608053633044) (lf 1008918473831350348) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2039929) (lf 7305577262904345001996) (lf 2039929) (lf 2039929))) (node (node (lf 1433745) (lf 136352327852152) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 136347495645224) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558297154224209946) (lf 1117015860944044122) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293467) (lf 6494001592850987663380) (lf 3293467) (lf 3293467))) (node (node (lf 84023517546408279781031942) (lf 136347495645195) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55531042021443) (lf 131952938975322) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603338648727339044) (lf 134700912672800) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3424597) (lf 999900282413105174) (lf 3424597) (lf 3424597))) (node (node (lf 1297089471455674384) (lf 11544002666) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1495237412451287052) (lf 1117019159478976566) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61030076833871) (lf 7969669054559328321544) (lf 61030076833871) (lf 61030076833871)) (node (lf 3359103) (lf 7969786163542802956324) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221798021) (lf 123156846141536) (lf 12348883024) (lf 13221798021)) (node (lf 95119232770189) (lf 116553870131240) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 8855401042256591503444) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640652350) (lf 8191102043237306908684) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 5435957261) (lf 1117004867103031372) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 12886310966) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376087639) (lf 9150621011627589025888) (lf 6376087639) (lf 6376087639)) (node (lf 3162411) (lf 999900282278887444) (lf 3162411) (lf 3162411))) (node (node (lf 1261056276323024916) (lf 1117015861950873696) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 15369674949) (lf 112163071557686) (lf 15369674949) (lf 15369674949)) (node (lf 108203214782563847118798918) (lf 1103489672657010736) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3318163) (lf 8781650060673777647638) (lf 3318163) (lf 3318163))) (node (node (lf 2885984291) (lf 12886179930) (lf 2885984291) (lf 2885984291)) (node (lf 5436465227) (lf 117660629811286) (lf 5436465227) (lf 5436465227)) (node (lf 62129856913457) (lf 738665112659066888) (lf 62129856913457) (lf 62129856913457)) (node (lf 10469425163) (lf 828755801064947750) (lf 10469425163) (lf 10469425163)))) (node (node (node (lf 221195) (lf 112155286749191) (lf 999910174930747466) (lf 221195)) (node (lf 7449485359) (lf 12885770280) (lf 7449485359) (lf 7449485359)) (node (lf 9076798002144061571270) (lf 9150611997831264501844) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3547567) (lf 8191246158425383026700) (lf 3547567) (lf 3547567))) (node (node (lf 1812111379) (lf 1080980466318344203) (lf 1812111379) (lf 1812111379)) (node (lf 4228309039) (lf 126456723505254) (lf 4228309039) (lf 4228309039)) (node (lf 53332689952801) (lf 1103466580228128776) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 1071938082557263892) (lf 3408183) (lf 3408183))) (node (node (lf 121506840682645) (lf 1117019159478976523) (lf 121506840682645) (lf 121506840682645)) (node (lf 15503777987) (lf 112157300195382) (lf 15503777987) (lf 15503777987)) (node (lf 66527500755045) (lf 134703731048522) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211625) (lf 7969741125347505913888) (lf 3211625) (lf 3211625))) (node (node (lf 6778298403) (lf 116558702264404) (lf 6778298403) (lf 6778298403)) (node (lf 1071978770998051014) (lf 1117015865776078944) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 811059) (lf 8191147077034557440008) (lf 811059) (lf 811059)) (node (lf 10469851147) (lf 7969849215037097885734) (lf 10469851147) (lf 10469851147)))))) (node (node (node (node (node (lf 548869) (lf 136349911965816) (lf 1071947978161913894) (lf 548869)) (node (lf 125905692565637) (lf 1080980469271363668) (lf 125905692565637) (lf 125905692565637)) (node (lf 62127843418129) (lf 126456722964582) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007251) (lf 972878683709308936) (lf 2007251) (lf 2007251))) (node (node (lf 1400971) (lf 6040240135) (lf 122052770775120) (lf 1400971)) (node (lf 7449468967) (lf 112156226453544) (lf 7449468967) (lf 7449468967)) (node (lf 9076798001593970114710) (lf 1117009263874359380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260681) (lf 972854491232206860) (lf 3260681) (lf 3260681))) (node (node (lf 14161191059) (lf 117656804606038) (lf 14161191059) (lf 14161191059)) (node (lf 105565935485086) (lf 963882481986748492) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025212065) (lf 1103478674856214536) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309887) (lf 1071938082557460500) (lf 3309887) (lf 3309887))) (node (node (lf 990879889489084556) (lf 136348502524010) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8486466157489704943750) (lf 1008922871206674486) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 1103503968992739416) (lf 66528037642341) (lf 66528037642341)) (node (lf 3441003) (lf 8781442900588476366880) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597575) (lf 123151745089543) (lf 7969849220534656024624) (lf 1597575)) (node (lf 95668720124038) (lf 1035951070067343456) (lf 95668720124038) (lf 95668720124038)) (node (lf 14295916691) (lf 8486466156383682871372) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 1071931485487693832) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046286980976582794) (lf 12885639179) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11216124826914795094032) (lf 1008923970718318632) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136904298930391) (lf 9150611998930776129622) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277079) (lf 720657311219318804) (lf 3277079) (lf 3277079))) (node (node (lf 954848892909928580) (lf 125353654517850) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13624713411) (lf 117659287634006) (lf 13624713411) (lf 13624713411)) (node (lf 7181459523) (lf 134700107169812) (lf 7181459523) (lf 7181459523)) (node (lf 3391821) (lf 7305658333195195957270) (lf 3391821) (lf 3391821))) (node (node (lf 12819112095) (lf 131951865233448) (lf 12819112095) (lf 12819112095)) (node (lf 927853687049044106) (lf 136347495645238) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676941) (lf 7010429355525432049672) (lf 15906676941) (lf 15906676941)) (node (lf 3252619) (lf 1071944679627227168) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 12886310923) (lf 1071964475802632260) (lf 4630683653)) (node (lf 10920940888539839889416) (lf 116559775957032) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 119311307415701) (lf 9150611993433217990732) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775325369) (lf 666609717644263436) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1302663) (lf 112159246467148) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 1117015860944044072) (lf 1466419) (lf 1466419)) (node (lf 14832804045) (lf 1080990361923141722) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 8781397857995132813332) (lf 3227941) (lf 3227941))) (node (node (lf 117658348609670) (lf 1026943869671735392) (lf 117658348609670) (lf 117658348609670)) (node (lf 11953868503918561476612) (lf 1080987067414872160) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1099008066820260004) (lf 134701180911652) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408215) (lf 7969876227838769135638) (lf 3408215) (lf 3408215))) (node (node (lf 123705863938193) (lf 116558702215222) (lf 123705863938193) (lf 123705863938193)) (node (lf 121509793849485) (lf 963882483328925772) (lf 121509793849485) (lf 121509793849485)) (node (lf 110620845065368920025317422) (lf 6493974564656153624584) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3506559) (lf 999900283352629284) (lf 3506559) (lf 3506559)))) (node (node (node (lf 581639) (lf 126455381057638) (lf 1071978769453793374) (lf 581639)) (node (lf 130304007577741) (lf 126450682740776) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311441748119) (lf 116555346821204) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195139) (lf 8191120057635816423436) (lf 3195139) (lf 3195139))) (node (node (lf 5436088337) (lf 116554273030155) (lf 5436088337) (lf 5436088337)) (node (lf 16644571321) (lf 123156845822006) (lf 16644571321) (lf 16644571321)) (node (lf 123710025162959) (lf 8855473108646722584676) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178801) (lf 7969876226739257507860) (lf 3178801) (lf 3178801))) (node (node (lf 10404368998033136959498) (lf 125353654567012) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125907840311429) (lf 125357211287606) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941383) (lf 134703329247300) (lf 135805726941383) (lf 135805726941383)) (node (lf 3514795) (lf 882806692369694746) (lf 3514795) (lf 3514795))) (node (node (lf 11476967587) (lf 131954281513072) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 1080981571198910550) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792661942320) (lf 7305658325498614562824) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 117658214260822) (lf 792724800862027814) (lf 117658214260822) (lf 117658214260822))))) (node (node (node (node (lf 286739) (lf 9060139048) (lf 8781650069469870669862) (lf 286739)) (node (lf 125355869642884) (lf 1026938373254447190) (lf 125355869642884) (lf 125355869642884)) (node (lf 12396716473473078771728) (lf 136352327729258) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023603) (lf 882780300735184904) (lf 2023603) (lf 2023603))) (node (node (lf 9887797105876965343236) (lf 123151745204235) (lf 1071975465952804952) (lf 9887797105876965343236)) (node (lf 12819243183) (lf 112157300195368) (lf 12819243183) (lf 12819243183)) (node (lf 5973401685) (lf 1035945568885227606) (lf 5973401685) (lf 5973401685)) (node (lf 3195149) (lf 6051207677487115059220) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 1026938372113596502) (lf 12013756563) (lf 12013756563)) (node (lf 106115288670369) (lf 1035940076024807500) (lf 106115288670369) (lf 106115288670369)) (node (lf 1013431976714764448) (lf 134699301863432) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195205) (lf 7969714098252183502870) (lf 3195205) (lf 3195205))) (node (node (lf 2214846491) (lf 1117024658312331376) (lf 2214846491) (lf 2214846491)) (node (lf 14564237449) (lf 1117009263874179126) (lf 14564237449) (lf 14564237449)) (node (lf 13282196226605860044900) (lf 134706147213416) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3285391) (lf 101165808025632) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 125353654517800) (lf 8191327243009885143088) (lf 1335443)) (node (lf 1035923583015338118) (lf 125354795417700) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1744981) (lf 1008918473160212556) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 6051198665889813790732) (lf 7986798679) (lf 7986798679))) (node (node (lf 385055) (lf 125357211607140) (lf 385055) (lf 385055)) (node (lf 106114751783085) (lf 1080981565829988392) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711885013) (lf 1080981565830152278) (lf 16711885013) (lf 16711885013)) (node (lf 3424537) (lf 828752501322055700) (lf 3424537) (lf 3424537))) (node (node (lf 116558702747780) (lf 9060565082) (lf 116558702747780) (lf 116558702747780)) (node (lf 14161600707) (lf 117659287765078) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 1103472078725873686) (lf 15369789603) (lf 15369789603)) (node (lf 3211601) (lf 828759098526138390) (lf 3211601) (lf 3211601))) (node (node (lf 14966579355) (lf 112161730035788) (lf 14966579355) (lf 14966579355)) (node (lf 1679437) (lf 1080987063388209206) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 666607518621007880) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 7969741127546529169444) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 116559776407636) (lf 1071965575314260038) (lf 11074084997)) (node (lf 10994736874783047434250) (lf 125355869110312) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9002984002601856041108) (lf 1117004865827848268) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905573990584) (lf 7453178237092054122508) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1695903) (lf 1026932874555457612) (lf 1695903) (lf 1695903)) (node (lf 417829) (lf 1117018059967332392) (lf 417829) (lf 417829)) (node (lf 1826911) (lf 1117024657037197402) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 7969786154746709934100) (lf 3227943) (lf 3227943))) (node (node (lf 2214780937) (lf 1035951068926492768) (lf 2214780937) (lf 2214780937)) (node (lf 14295802051) (lf 1117018063457157220) (lf 14295802051) (lf 14295802051)) (node (lf 1892455) (lf 1103478676869480486) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 7969903249436533407766) (lf 3359067) (lf 3359067))) (node (node (lf 1008894837821505680) (lf 125354795368502) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1062970472097464516) (lf 116561118183508) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131957436235950) (lf 720650714149552136) (lf 131957436235950) (lf 131957436235950)) (node (lf 10469310471) (lf 7969885242734605287460) (lf 10469310471) (lf 10469310471)))) (node (node (node (lf 1630343) (lf 131952938975243) (lf 999907975236288582) (lf 1630343)) (node (lf 1062946280693907596) (lf 112163071557672) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311441649815) (lf 8486511196778003169364) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293443) (lf 909828289194442764) (lf 3293443) (lf 3293443))) (node (node (lf 11879456909) (lf 1026937272333533268) (lf 11879456909) (lf 11879456909)) (node (lf 12013887643) (lf 136350985551926) (lf 12013887643) (lf 12013887643)) (node (lf 123160269340830) (lf 9150666049822886068324) (lf 123160269340830) (lf 123160269340830)) (node (lf 3326257) (lf 909808493958610964) (lf 3326257) (lf 3326257))) (node (node (lf 88521223397525) (lf 1117018059967332363) (lf 88521223397525) (lf 88521223397525)) (node (lf 56630687883331) (lf 136352327729206) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108016365720846534) (lf 134705074077790) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457381) (lf 828752502127362080) (lf 3457381) (lf 3457381))) (node (node (lf 12013854883) (lf 1008918477186793548) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 126456722931802) (lf 7449862223) (lf 7449862223)) (node (lf 132507124990128) (lf 747672311913824264) (lf 132507124990128) (lf 132507124990128)) (node (lf 10470121562) (lf 891813892429758502) (lf 10470121562) (lf 10470121562))))) (node (node (node (node (lf 1106053) (lf 12885229579) (lf 909820590197129258) (lf 1106053)) (node (lf 30239724216359) (lf 1117010365802020950) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107603027) (lf 8265096220299510841420) (lf 6107603027) (lf 6107603027)) (node (lf 1108019663920054450) (lf 7969903241739952013320) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 112710479126669) (lf 126450682740747) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 116554273030184) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 8412724221582542372950) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326221) (lf 7969669061156398088212) (lf 3326221) (lf 3326221))) (node (node (lf 172051) (lf 117654858416139) (lf 172051) (lf 172051)) (node (lf 106115624206496) (lf 963886880033259604) (lf 106115624206496) (lf 106115624206496)) (node (lf 1859683) (lf 134702523580428) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 6493992586751244533782) (lf 3227975) (lf 3227975))) (node (node (lf 2080595991) (lf 112160655638568) (lf 2080595991) (lf 2080595991)) (node (lf 14497136776) (lf 1035945568885194806) (lf 14497136776) (lf 14497136776)) (node (lf 58830516477995) (lf 7969624018563054534664) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408241) (lf 7969903254934091546656) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1089541) (lf 131948911853575) (lf 891817192172601406) (lf 1089541)) (node (lf 26940786663433) (lf 1080990364876013670) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531272257522516036) (lf 1117004865827717196) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130775) (lf 828743704692031500) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187979) (lf 12886040682) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 126450683035688) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232909840411) (lf 1035951066443415642) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 7969732111551181389844) (lf 3195163) (lf 3195163))) (node (node (lf 3691241495) (lf 131948912263179) (lf 3691241495) (lf 3691241495)) (node (lf 8338874188302428700867) (lf 125355869110362) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139264549) (lf 134702523695130) (lf 57731139264549) (lf 57731139264549)) (node (lf 3342673) (lf 792716004769005590) (lf 3342673) (lf 3342673))) (node (node (lf 1318945) (lf 123156846313568) (lf 1318945) (lf 1318945)) (node (lf 44535388872717) (lf 1117018059967332406) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856897071) (lf 6124994647185017716744) (lf 62129856897071) (lf 62129856897071)) (node (lf 3187075) (lf 828759099465662500) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 11543461899) (lf 111063023288394) (lf 13221601413)) (node (lf 97318390292645) (lf 136350985551912) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775721031) (lf 8412679184486756958292) (lf 52232775721031) (lf 52232775721031)) (node (lf 16376496348) (lf 7453223273088327909388) (lf 16376496348) (lf 16376496348))) (node (node (lf 1140957193) (lf 112157300195339) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 131948912394280) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338135) (lf 9150612004428334268512) (lf 6510338135) (lf 6510338135)) (node (lf 3408169) (lf 909828289731313684) (lf 3408169) (lf 3408169))) (node (node (lf 5972959253) (lf 1080987064931844192) (lf 5972959253) (lf 5972959253)) (node (lf 14295867589) (lf 131952938975338) (lf 14295867589) (lf 14295867589)) (node (lf 57731273252903) (lf 1103478677137915946) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490139) (lf 972859989864153110) (lf 3490139) (lf 3490139))) (node (node (lf 1008911880453062800) (lf 136349911810102) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8707854107422429315212) (lf 116561118314580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407076245678) (lf 7305649318299359805448) (lf 131407076245678) (lf 131407076245678)) (node (lf 11544002571) (lf 8191327236412815376420) (lf 11544002571) (lf 11544002571)))) (node (node (node (lf 9731907717) (lf 136350985707640) (lf 8781650087062056714310) (lf 9731907717)) (node (lf 3288719403) (lf 123158187999272) (lf 3288719403) (lf 3288719403)) (node (lf 135804653068487) (lf 8486529211176512684116) (lf 135804653068487) (lf 135804653068487)) (node (lf 3449251) (lf 101164465848332) (lf 3449251) (lf 3449251))) (node (node (lf 792721505079361672) (lf 1035944469373550603) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11946770586) (lf 12886311002) (lf 11946770586) (lf 11946770586)) (node (lf 1843297) (lf 1117024657037197418) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 8781559987581718446100) (lf 3506485) (lf 3506485))) (node (node (lf 121506572230805) (lf 1080990361923141643) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736550504854511622) (lf 1008918473160097846) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1108016365720617126) (lf 134703328591940) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408231) (lf 738678306798600224) (lf 3408231) (lf 3408231))) (node (node (lf 8338730055520019054755) (lf 1080976071224852556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966972615) (lf 1026943873228505184) (lf 14966972615) (lf 14966972615)) (node (lf 974947) (lf 7305703361494888349704) (lf 974947) (lf 974947)) (node (lf 126454307012619) (lf 999900283486847014) (lf 126454307012619) (lf 126454307012619))))) (node (node (node (node (lf 1597573) (lf 116553870016519) (lf 101166881570864) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 10469851226) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5839151171) (lf 8855392030659290234956) (lf 5839151171) (lf 5839151171)) (node (lf 2023543) (lf 972852293282758664) (lf 2023543) (lf 2023543))) (node (node (lf 112711552966797) (lf 116561118552148) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 116555346772008) (lf 1450033) (lf 1450033)) (node (lf 123709622509781) (lf 9150593984532266614870) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260687) (lf 693635713455046676) (lf 3260687) (lf 3260687))) (node (node (lf 5704425477) (lf 123151745499147) (lf 5704425477) (lf 5704425477)) (node (lf 5033730115) (lf 1035944474071318612) (lf 5033730115) (lf 5033730115)) (node (lf 6778806307) (lf 1103469879568367636) (lf 6778806307) (lf 6778806307)) (node (lf 3195211) (lf 8191093041535610290198) (lf 3195211) (lf 3195211))) (node (node (lf 6375596055) (lf 123155772080168) (lf 6375596055) (lf 6375596055)) (node (lf 99739700883462732043010058) (lf 125351037190198) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 6051198663690790535176) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359091) (lf 1071944679627030560) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630585349) (lf 136348502523944) (lf 909834889216999492) (lf 4630585349)) (node (lf 57727649128485) (lf 1117024659453182064) (lf 57727649128485) (lf 57727649128485)) (node (lf 1531272257522401300) (lf 8855446073854818779212) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1693419988264484952) (lf 7453151215494289850380) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1695889) (lf 136352327729163) (lf 1695889) (lf 1695889)) (node (lf 1080969475564880044) (lf 1026943867054456872) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1558295504352788506) (lf 125351439925338) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326235) (lf 828753600833699860) (lf 3326235) (lf 3326235))) (node (node (lf 118208171532435) (lf 136348770959450) (lf 118208171532435) (lf 118208171532435)) (node (lf 55531042086981) (lf 136350985551962) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603336999258325028) (lf 1103473179177041956) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473749) (lf 101165136936982) (lf 3473749) (lf 3473749))) (node (node (lf 106113677910173) (lf 131952939335792) (lf 106113677910173) (lf 106113677910173)) (node (lf 1495239061920055308) (lf 131948912394294) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 61030076833839) (lf 8191029983444245594120) (lf 61030076833839) (lf 61030076833839)) (node (lf 3383707) (lf 792723701350400036) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 123156845821963) (lf 130854232637520) (lf 1105927)) (node (lf 130303739125925) (lf 117653515976744) (lf 130303739125925) (lf 130303739125925)) (node (lf 103367511432038939215151174) (lf 9150548947436481200212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014640521278) (lf 747674510937079820) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 2214731785) (lf 963886874261880839) (lf 2214731785) (lf 2214731785)) (node (lf 1573049) (lf 112161729380406) (lf 1573049) (lf 1573049)) (node (lf 6376087631) (lf 1080987063388291168) (lf 6376087631) (lf 6376087631)) (node (lf 3195179) (lf 101165002719252) (lf 3195179) (lf 3195179))) (node (node (lf 1261056275651919880) (lf 1117015860944044043) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 14295801989) (lf 116561118134326) (lf 14295801989) (lf 14295801989)) (node (lf 108203214782563847118798886) (lf 134701986218032) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375457) (lf 1071939182069088278) (lf 3375457) (lf 3375457))) (node (node (lf 6644080675) (lf 123158188490848) (lf 6644080675) (lf 6644080675)) (node (lf 5436465223) (lf 1008923977160851542) (lf 5436465223) (lf 5436465223)) (node (lf 62129856716849) (lf 8781388844198808289288) (lf 62129856716849) (lf 62129856716849)) (node (lf 12886179851) (lf 828759099599880230) (lf 12886179851) (lf 12886179851)))) (node (node (node (lf 352267) (lf 112159246352438) (lf 8781650089261079969866) (lf 352267)) (node (lf 3154468903) (lf 131954281152552) (lf 3154468903) (lf 3154468903)) (node (lf 8191327264458147414166) (lf 1035944469642133588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3383707) (lf 909804095912099852) (lf 3383707) (lf 3383707))) (node (node (lf 1812127763) (lf 1080980468130512980) (lf 1812127763) (lf 1812127763)) (node (lf 4228309023) (lf 12886311018) (lf 4228309023) (lf 4228309023)) (node (lf 53332287299617) (lf 1103469878763061256) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424567) (lf 8191327227616722354196) (lf 3424567) (lf 3424567))) (node (node (lf 121506840682637) (lf 1117019160754192486) (lf 121506840682637) (lf 121506840682637)) (node (lf 14430101703) (lf 1080976068271767606) (lf 14430101703) (lf 14430101703)) (node (lf 57731273498665) (lf 134703731245130) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309929) (lf 8191102054232423186464) (lf 3309929) (lf 3309929))) (node (node (lf 6778331173) (lf 1008922875233304660) (lf 6778331173) (lf 6778331173)) (node (lf 53331750412365) (lf 1035953271506518116) (lf 53331750412365) (lf 53331750412365)) (node (lf 679987) (lf 792708308187611144) (lf 679987) (lf 679987)) (node (lf 10470121578) (lf 8191246172719034187814) (lf 10470121578) (lf 10470121578)))))) (node (node (node (node (node (lf 155659) (lf 11543052295) (lf 8191327237512327004198) (lf 155659)) (node (lf 94569074278532) (lf 1117009266290393172) (lf 94569074278532) (lf 94569074278532)) (node (lf 12396644407632502292496) (lf 1080990367291932774) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007219) (lf 999900281473581064) (lf 2007219) (lf 2007219))) (node (node (lf 1663115) (lf 9060433974) (lf 1071978764487606352) (lf 1663115)) (node (lf 7449600047) (lf 1008918473160097832) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 9150666041026793046100) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 8781650055176219508748) (lf 3293449) (lf 3293449))) (node (node (lf 10403111059) (lf 117653784674315) (lf 10403111059) (lf 10403111059)) (node (lf 106115691389105) (lf 112161729495116) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179297) (lf 134702523547656) (lf 123710025179297) (lf 123710025179297)) (node (lf 3350935) (lf 7969687076654419230742) (lf 3350935) (lf 3350935))) (node (node (lf 990878240020267148) (lf 136347495776267) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14564253893) (lf 1035944469373550646) (lf 14564253893) (lf 14564253893)) (node (lf 62129454227497) (lf 134704670769240) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457387) (lf 891813892027105312) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1204363) (lf 123154362794024) (lf 8191246178216592326704) (lf 1204363)) (node (lf 1035923583015338118) (lf 123155772162144) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430134467) (lf 963882477557563468) (lf 14430134467) (lf 14430134467)) (node (lf 974951) (lf 5534689831825006821388) (lf 974951) (lf 974951))) (node (node (lf 7527046286980775231620) (lf 123158188318816) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1369155862660497424) (lf 1026938369496236072) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16711885015) (lf 1035945569153761366) (lf 16711885015) (lf 16711885015)) (node (lf 3293463) (lf 8781370836397368541204) (lf 3293463) (lf 3293463))) (node (node (lf 116558702747794) (lf 126452897726554) (lf 116558702747794) (lf 116558702747794)) (node (lf 14161584323) (lf 1008923975818674262) (lf 14161584323) (lf 14161584323)) (node (lf 7181459491) (lf 1103500665894404116) (lf 7181459491) (lf 7181459491)) (node (lf 3457357) (lf 7969741119849947774998) (lf 3457357) (lf 3457357))) (node (node (lf 14966595743) (lf 136349911810088) (lf 14966595743) (lf 14966595743)) (node (lf 113263389532298) (lf 1026943867054456886) (lf 113263389532298) (lf 113263389532298)) (node (lf 15906676909) (lf 7305577260705321746440) (lf 15906676909) (lf 15906676909)) (node (lf 3375481) (lf 6494001601647080685604) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630814725) (lf 112161729380363) (lf 972886383511928902) (lf 4630814725)) (node (lf 1400875) (lf 117659287601192) (lf 1400875) (lf 1400875)) (node (lf 121510330671253) (lf 1035940071595622476) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905708437720) (lf 8781316788803793485836) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1433735) (lf 112156226453515) (lf 1433735) (lf 1433735)) (node (lf 450611) (lf 1035953265466703912) (lf 450611) (lf 450611)) (node (lf 14832803997) (lf 1117019159478976602) (lf 14832803997) (lf 14832803997)) (node (lf 3309861) (lf 7969759133148945661972) (lf 3309861) (lf 3309861))) (node (node (lf 2214780949) (lf 1035951066443415559) (lf 2214780949) (lf 2214780949)) (node (lf 11953940561512599404548) (lf 1117015864433901664) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1099004218327990436) (lf 1103500666968145956) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424599) (lf 882787997316579350) (lf 3424599) (lf 3424599))) (node (node (lf 123708011454621) (lf 117658213859382) (lf 123708011454621) (lf 123708011454621)) (node (lf 130305886871693) (lf 112163071672396) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192058063) (lf 828750301493461000) (lf 132507192058063) (lf 132507192058063)) (node (lf 9060139019) (lf 101166076461092) (lf 9060139019) (lf 9060139019)))) (node (node (node (lf 1122439) (lf 11543592967) (lf 130854232637544) (lf 1122439)) (node (lf 130303739076749) (lf 7113981992) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610110881991) (lf 1080980466318393428) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227907) (lf 8781415867995595816972) (lf 3227907) (lf 3227907))) (node (node (lf 5436219409) (lf 1008922873824018516) (lf 5436219409) (lf 5436219409)) (node (lf 16644571321) (lf 125355869110326) (lf 16644571321) (lf 16644571321)) (node (lf 123710025162911) (lf 9150621013826612281444) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211569) (lf 8781532965983954173972) (lf 3211569) (lf 3211569))) (node (node (lf 10671595675) (lf 1080989262411497479) (lf 10671595675) (lf 10671595675)) (node (lf 125908377182341) (lf 126456722931766) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941351) (lf 134703463465030) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375461) (lf 972878684917268506) (lf 3375461) (lf 3375461))) (node (node (lf 12013838499) (lf 136352328024184) (lf 12013838499) (lf 12013838499)) (node (lf 7449731147) (lf 1117010368217940054) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792259289136) (lf 7453232278088559411208) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 117658214293590) (lf 8781442903887011250214) (lf 117658214293590) (lf 117658214293590))))) (node (node (node (node (lf 548883) (lf 3624206347) (lf 1071947978162110502) (lf 548883)) (node (lf 1368103) (lf 1035945572509204566) (lf 1368103) (lf 1368103)) (node (lf 12396716473473078755344) (lf 1117024661869101168) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1859795) (lf 8191246156226359771144) (lf 1859795) (lf 1859795))) (node (node (lf 9887797105876965343236) (lf 123154631229494) (lf 1071978764487688286) (lf 9887797105876965343236)) (node (lf 16040468655) (lf 1080976068271767592) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 117654858448982) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 6124994653782087483412) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 1035945571099918422) (lf 14161240211) (lf 14161240211)) (node (lf 869299194036617376) (lf 112161729626188) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709958095008) (lf 134699302060040) (lf 123709958095008) (lf 123709958095008)) (node (lf 3227973) (lf 8191075027137100775446) (lf 3227973) (lf 3227973))) (node (node (lf 2214846487) (lf 11544002600) (lf 2214846487) (lf 2214846487)) (node (lf 14497136836) (lf 117653784674358) (lf 14497136836) (lf 14497136836)) (node (lf 13282160193960349040680) (lf 5460866824533992112136) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309935) (lf 1071957877122252832) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597587) (lf 126452897726504) (lf 972874283515314224) (lf 1597587)) (node (lf 26940786663461) (lf 1080989265364385892) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933972369429) (lf 1026932871938129996) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798647) (lf 6124985642184786214924) (lf 7986798647) (lf 7986798647))) (node (node (lf 647199) (lf 126456723202150) (lf 647199) (lf 647199)) (node (lf 132503030849709) (lf 1117010363385823272) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950553) (lf 1117010363385987158) (lf 16711950553) (lf 16711950553)) (node (lf 3490073) (lf 7305649324896429572116) (lf 3490073) (lf 3490073))) (node (node (lf 1237015) (lf 7114276875) (lf 1237015) (lf 1237015)) (node (lf 15235342531) (lf 1080981569856733270) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 134702523662358) (lf 15504007363) (lf 15504007363)) (node (lf 3244369) (lf 7305703369191469744150) (lf 3244369) (lf 3244369))) (node (node (lf 12819095703) (lf 116559776546900) (lf 12819095703) (lf 12819095703)) (node (lf 44535388921925) (lf 1117015860944044086) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929895) (lf 8781316786604770230280) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473785) (lf 747687705076613156) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221568645) (lf 117659288002646) (lf 111063023091786) (lf 13221568645)) (node (lf 11745468587) (lf 126455380754472) (lf 11745468587) (lf 11745468587)) (node (lf 9003002017000365523092) (lf 9150666036628746534988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007277) (lf 6272613637970259607564) (lf 2007277) (lf 2007277))) (node (node (lf 1695919) (lf 1035940071326973963) (lf 1695919) (lf 1695919)) (node (lf 417813) (lf 126450951569448) (lf 417813) (lf 417813)) (node (lf 53332690034775) (lf 8486529217773582450784) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 792714905257377812) (lf 3260711) (lf 3260711))) (node (node (lf 5972959255) (lf 123152416636935) (lf 5972959255) (lf 5972959255)) (node (lf 15369543875) (lf 126455380787302) (lf 15369543875) (lf 15369543875)) (node (lf 57731273482279) (lf 134702523793446) (lf 57731273482279) (lf 57731273482279)) (node (lf 3391835) (lf 972859988790345750) (lf 3391835) (lf 3391835))) (node (node (lf 1008911880453079196) (lf 126454307012662) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 990904631520952460) (lf 1008922877649223764) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080995317645164718) (lf 6125057697579801018376) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 10470088744) (lf 8191264186018032074788) (lf 10470088744) (lf 10470088744)))) (node (node (node (lf 1122313) (lf 131952939196528) (lf 108858631127110) (lf 1122313)) (node (lf 1062944631225090188) (lf 116561118134312) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122609976631495) (lf 1008922871877861460) (lf 122609976631495) (lf 122609976631495)) (node (lf 3318163) (lf 101164465651724) (lf 3318163) (lf 3318163))) (node (node (lf 10805715081) (lf 1026937269984591883) (lf 10805715081) (lf 10805715081)) (node (lf 12752142506) (lf 112163072344140) (lf 12752142506) (lf 12752142506)) (node (lf 123160269275294) (lf 1080990361923174502) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375413) (lf 7969903248337021779988) (lf 3375413) (lf 3375413))) (node (node (lf 88521223397517) (lf 1117018061242564708) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630687948871) (lf 954875276826345526) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365720846502) (lf 16443179112) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506533) (lf 7305649331493499338784) (lf 3506533) (lf 3506533))) (node (node (lf 15235080355) (lf 1026932875696308300) (lf 15235080355) (lf 15235080355)) (node (lf 13893198023) (lf 12885770330) (lf 13893198023) (lf 13893198023)) (node (lf 132507124990128) (lf 8781397851398063046664) (lf 132507124990128) (lf 132507124990128)) (node (lf 123155772432480) (lf 909828290939273254) (lf 123155772432480) (lf 123155772432480))))) (node (node (node (node (lf 1138821) (lf 12886040616) (lf 972870984980430890) (lf 1138821)) (node (lf 56628003282983) (lf 123155772080218) (lf 56628003282983) (lf 56628003282983)) (node (lf 5704933443) (lf 8412670172889455689804) (lf 5704933443) (lf 5704933443)) (node (lf 2040053) (lf 972852292208951304) (lf 2040053) (lf 2040053))) (node (node (lf 112711552868493) (lf 131950455947318) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 1008922871206674472) (lf 12819226791) (lf 12819226791)) (node (lf 6510288981) (lf 8486511197877514797142) (lf 6510288981) (lf 6510288981)) (node (lf 3162383) (lf 8191029990041315360788) (lf 3162383) (lf 3162383))) (node (node (lf 5704425491) (lf 1080981567373705302) (lf 5704425491) (lf 5704425491)) (node (lf 106115221553312) (lf 116559776006228) (lf 106115221553312) (lf 106115221553312)) (node (lf 6913040483) (lf 134699570298892) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 828752501456273430) (lf 3293511) (lf 3293511))) (node (node (lf 4228112411) (lf 116558702215208) (lf 4228112411) (lf 4228112411)) (node (lf 14497120392) (lf 1080981565829988406) (lf 14497120392) (lf 14497120392)) (node (lf 1630363545429098570) (lf 630578721601978376) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441009) (lf 8191264183819008819232) (lf 3441009) (lf 3441009)))) (node (node (node (lf 872488965) (lf 131950455947304) (lf 972881985465417790) (lf 872488965)) (node (lf 57727649128487) (lf 1117019161895043174) (lf 57727649128487) (lf 57727649128487)) (node (lf 1531272257522515988) (lf 8412724216084984234060) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16577781975) (lf 7010429357724455305228) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187975) (lf 131954281152523) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 7114276904) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558297154224275530) (lf 123152416637018) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244315) (lf 8191093040436098662420) (lf 3244315) (lf 3244315))) (node (node (lf 5838725143) (lf 131950724382810) (lf 5838725143) (lf 5838725143)) (node (lf 1613893) (lf 126455380754522) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 1103472079396962336) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375445) (lf 891813891356016662) (lf 3375445) (lf 3375445))) (node (node (lf 6509830175) (lf 125355869569124) (lf 6509830175) (lf 6509830175)) (node (lf 1495239061920104516) (lf 126450951569462) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7584211023) (lf 6493929528659879837704) (lf 7584211023) (lf 7584211023)) (node (lf 3219847) (lf 7305703376888051138596) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 11543863386) (lf 118759604551760) (lf 11074183301)) (node (lf 97318390292621) (lf 12885344296) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775720983) (lf 8486466160781729382484) (lf 52232775720983) (lf 52232775720983)) (node (lf 7449862207) (lf 6494001588452941152268) (lf 7449862207) (lf 7449862207))) (node (node (lf 2214731789) (lf 1080976068271767563) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 136347495776296) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338127) (lf 1035951066711900256) (lf 6510338127) (lf 6510338127)) (node (lf 3457321) (lf 101165002522644) (lf 3457321) (lf 3457321))) (node (node (lf 5972860937) (lf 1080987063388209163) (lf 5972860937) (lf 5972860937)) (node (lf 15369609413) (lf 136350985551978) (lf 15369609413) (lf 15369609413)) (node (lf 56631493189671) (lf 134702523826218) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244383) (lf 8781623039076013375510) (lf 3244383) (lf 3244383))) (node (node (lf 1335331) (lf 116561118724180) (lf 1335331) (lf 1335331)) (node (lf 1062970472097415308) (lf 1080980471687282772) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1974385) (lf 7453223270889304653832) (lf 1974385) (lf 1974385)) (node (lf 11544002699) (lf 972867686445547556) (lf 11544002699) (lf 11544002699)))) (node (node (node (lf 79174032212100) (lf 12886007862) (lf 1071965570348154950) (lf 79174032212100)) (node (lf 3288719399) (lf 125357211287592) (lf 3288719399) (lf 3288719399)) (node (lf 122609976533143) (lf 1026937270387376212) (lf 122609976533143) (lf 122609976533143)) (node (lf 3482023) (lf 1071957875780075532) (lf 3482023) (lf 3482023))) (node (node (lf 1204243) (lf 116555346771975) (lf 1204243) (lf 1204243)) (node (lf 104465551409306) (lf 123158188621920) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332690018385) (lf 1103458883646619656) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522869) (lf 972858889278717972) (lf 3522869) (lf 3522869))) (node (node (lf 121506572230797) (lf 1080990363735162982) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768159698950) (lf 1026932871938015286) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 134703462613062) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424615) (lf 6494001599448057430048) (lf 3424615) (lf 3424615))) (node (node (lf 1351717) (lf 1117004868243882060) (lf 1351717) (lf 1351717)) (node (lf 16040714439) (lf 1035951072483262560) (lf 16040714439) (lf 16040714439)) (node (lf 974931) (lf 7453277314084833198088) (lf 974931) (lf 974931)) (node (lf 126454307315814) (lf 101166210678822) (lf 126454307315814) (lf 126454307315814))))) (node (node (node (node (lf 1138823) (lf 116557292929064) (lf 972878686393663536) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 131951865233498) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839151123) (lf 9150539935839179931724) (lf 5839151123) (lf 5839151123)) (node (lf 991351) (lf 8781623031379431981064) (lf 991351) (lf 991351))) (node (node (lf 6346382602072256233604) (lf 116561118134283) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62125695688745) (lf 1080980466318344232) (lf 62125695688745) (lf 62125695688745)) (node (lf 14564384981) (lf 8486529212276024311894) (lf 14564384981) (lf 14564384981)) (node (lf 3293455) (lf 6125039689778361270292) (lf 3293455) (lf 3293455))) (node (node (lf 117108525670547) (lf 123154631229530) (lf 117108525670547) (lf 117108525670547)) (node (lf 5033746499) (lf 116559776137300) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 1103472078591655956) (lf 7181492323) (lf 7181492323)) (node (lf 3293515) (lf 738672809240461334) (lf 3293515) (lf 3293515))) (node (node (lf 6375858207) (lf 125354795368488) (lf 6375858207) (lf 6375858207)) (node (lf 99740291179273090748661770) (lf 126450683035702) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177957) (lf 6124985639985762959368) (lf 16175177957) (lf 16175177957)) (node (lf 3391859) (lf 8191327234213792120864) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409392645) (lf 136347495235595) (lf 107764488208452) (lf 1409392645)) (node (lf 57727112224777) (lf 11543167016) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311307530437) (lf 9150593979034708475980) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716307161192) (lf 666609716033650700) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1302667) (lf 136352327884920) (lf 1302667) (lf 1302667)) (node (lf 1080961229026328720) (lf 1035951066443415592) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101305045) (lf 1080989262411497562) (lf 15101305045) (lf 15101305045)) (node (lf 3277089) (lf 7969741118750436147220) (lf 3277089) (lf 3277089))) (node (node (lf 86871553228934) (lf 1026943867054456839) (lf 86871553228934) (lf 86871553228934)) (node (lf 46734412128261) (lf 1026943871886327904) (lf 46734412128261) (lf 46734412128261)) (node (lf 1603338648727093284) (lf 1103478676735262756) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3490133) (lf 1071957876451164182) (lf 3490133) (lf 3490133))) (node (node (lf 123705863954589) (lf 136350985846904) (lf 123705863954589) (lf 123705863954589)) (node (lf 121509793849541) (lf 136347495776310) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449960527) (lf 675614717875765256) (lf 7449960527) (lf 7449960527)) (node (lf 3408255) (lf 8781442902787499622436) (lf 3408255) (lf 3408255)))) (node (node (node (lf 73735) (lf 123156846174304) (lf 999917876880851032) (lf 73735)) (node (lf 130303739125901) (lf 6040240168) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038939215151126) (lf 1008922871206723668) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210014103650366) (lf 7010528436916257636364) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 3288473609) (lf 963886877550231636) (lf 3288473609) (lf 3288473609)) (node (lf 16644571321) (lf 116559775957046) (lf 16644571321) (lf 16644571321)) (node (lf 6376054863) (lf 1117015860944126048) (lf 6376054863) (lf 6376054863)) (node (lf 3244331) (lf 1071957876316946452) (lf 3244331) (lf 3244331))) (node (node (lf 1261056276323008520) (lf 1117015862219309152) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 15369543813) (lf 117660629778486) (lf 15369543813) (lf 15369543813)) (node (lf 131407143526599) (lf 1103500667773452336) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408225) (lf 828753601236353050) (lf 3408225) (lf 3408225))) (node (node (lf 2886000675) (lf 125357211746404) (lf 2886000675) (lf 2886000675)) (node (lf 6376005711) (lf 1026938375670366294) (lf 6376005711) (lf 6376005711)) (node (lf 62129454063665) (lf 6272640657369000624136) (lf 62129454063665) (lf 62129454063665)) (node (lf 12886179979) (lf 7305703377987562766374) (lf 12886179979) (lf 12886179979)))) (node (node (node (lf 614411) (lf 116557292929078) (lf 1071967769371410506) (lf 614411)) (node (lf 4228243499) (lf 136352327729192) (lf 4228243499) (lf 4228243499)) (node (lf 9076798002144061571222) (lf 8855473099850629562452) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178761) (lf 7969903243938975268876) (lf 3178761) (lf 3178761))) (node (node (lf 10134659219) (lf 1117009264881107028) (lf 10134659219) (lf 10134659219)) (node (lf 1432179319744348190) (lf 131954281644144) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1585320401457315920) (lf 1103472077786349576) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522871) (lf 972858890352525332) (lf 3522871) (lf 3522871))) (node (node (lf 121506572181645) (lf 131948912394247) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503843527) (lf 1117004865827602486) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642343) (lf 134704670638160) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342697) (lf 747685506053357600) (lf 3342697) (lf 3342697))) (node (node (lf 6778298373) (lf 1026937273742819412) (lf 6778298373) (lf 6778298373)) (node (lf 62127843434573) (lf 125357211336804) (lf 62127843434573) (lf 62127843434573)) (node (lf 1666396739890462770) (lf 8781442887394336833544) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 131951865233419) (lf 8781559997477323096102) (lf 131951865233419) (lf 131951865233419)))))))
set_option maxRecDepth 524288 in
private def p37164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x483614a85d48d3b0fd42bb40b38d3a02ca905c04900ce458a904c04d2199481e27992058946144a901c04d21d5476e00991db0d1d01de011801b00ed023e38a808ea28f04fc00c9146a403177420451ff80fa45ea8fec7110cfd478e02f91e2a3f71e7c3ba51f9996e13546475179a2f202ca8fbc27d22a91c763db871ca3eb021414480d0874f021c1d3469780be02cc34b87b50cfe01cc001820ca3e70adc06851f181e607321d5c087075547be56885b915a947b6035828b01a147a60cb807b23d11e0e3c187b90f7e19628f5c4f5081947a607e82d522f5479e05e82c0a3cb00dc04751e3846a0aa48709154a3c30f6c02f831f06e5477e02f8372a3bb02cc34b87b50e561022350c6a10165476e3d28666a3b313ec27651d78d061cba334c05f0cd1475622d83e923a719cc1ba51d18d2e02ca8e7c0b30d2e1ed433f8072841b083410f479f8f721e7c2ff51cd8e56101a8e5c6830dd1472627d840ca2f345e411047038f1a1c0a8b3c0130166459c33246e18eb61b828e3c28f0ba9471603481b108d6050235dc19700f61aea387c7a50e1d470e0f2826c8e331c1c38c50e582f2439235dc2ff02c61c143ad86ba8e2b1c5405951c180a6096c0f282068d331a640595169816645a40b151bf861a0b9a276c0b3081a13b434b51bd851e17aa8ddc63b05c546e6341868ea36f106c26784b88f3301ac3cc51b5882a10d2124c07d049146ce033804b228d43a6033804b21d146c639a87070d2946be370875b0d2546b607682610575460604080ed04c24602337c66f0e6946ae08d8a02844b0a2c11246d78f361b5a8d4c0b9018a45f289ec415093244f233cc6790e7d1e661458798a34f129417151a58c3e18fa8d1c7bf0e9f1ee43a751a18d461b7a8cfc50121f219023d5c7ad0f551a7e34f80b2a33b1d243b287c48e731ee439c519b838e0c528ccc62909aa19728cbc57b2169453e075914e8f771ef43dd91388da303a4368519583c6081a8c9c069035e04fa36dc7b50db546463d286cc8d071e94341517b80c202cc8bd813aa31f1b7437382a48d1b1edc346518da2a20a928c5d0a10ecd457e2ff915f0ecd4606029809e849701f403181df2302092c36591898f6e1b728bcd1790d99461e0e38316a2eb018c8c047158d2e1ed434546d18102012404f46c98092012c0c346738e3219be05986730d41198e36486d10cc619bc33f871722e91a6e34d80b28cd302cc34b869b0cc619a433f871522eb45d403951858f4a1c528c1c6d10eb61c5a8c0c1df043d45de8bb80b2a2ff022c151868d0dcf1edc373517d809601da351c7a50d4545ee35191798f4a1a6a8bbc69f054e1bae33786eaa2eb00141b9514f810205e48a75173852e45c603582248d731e3435c516f83fa32528b0d1610d9145b63da86c88d6b1edc35a47118f6a1c428b5c0b322d31ad48b3c7b70d31459605c82baa2c703a403b46cf81fe04fa352c6a50f1a1b3a8b0c7b50cfd457e3de879ca2bb038c8a950d9810e43628adc66f0da145663df91578f721e0a106c6d1016619bc34f42098412006c106515583be08728a9c2a322a302cc37287b50d2d453e028809ea29b01ac14b879983c6089233bc6770f31452e30f865b2147428c31e5149803a00c4103514781de01da8a2c3f509e5429e30f90a6a287187c8a0c4870c811bfe30d8355098a112233dc67b0dfd44fe0f681ef0c294436264910c8c8f185c2568646a27b10dc89dc73f0c8219e633c87b08cfb19f43dd51398c3e1972378c7b90de119f633e87a70c8144de8958500a26b187c320513383d200ca898c73b086d44be315865c8df31ef437c512d89fe44ae39c87b90ebd44a624a8640a24f105421b51258826442a891c13905b1448631a8617094e191a88fc2c704320b5a3d0c7a10bfd1cee3d6873a8d5f19e4357511d8e6e1d363de874ca2371d343de87a6a23303cc15d51178c2e191a88ac1c70a2519d633a86fd05b1444e39b87438f7a1d0a888c2f105e60b24129510f85720ac4068510d838602540c2510b8c621244884c13908bd441e30190b8a20b0a441295103898a16941b083cca2030d14009870b0f6a198287fc6590bc21eec3de8792a1fb18f487dc4ff21f31eac3d68760a1ef18642a18653089143d62098434a1e7079c0f282f4a1e30bc417a90ef810a07941498252a1db11dc2378110a1d7019c874c0f100ed0e8e19583a2a1cf021c1f7832b0755439607f8122a1c7048c016820aa1c31b243da86e4a1bf02f406681cca1bb1e3435250db8186032401941e983ce07a430a50d987e20eaa86bc63509d1435603686470c6618d41c250d38bd617cc14790d187f20342867c4c107a5433607790cb80ce01da0eac4c107ad073e0ea80b9039d1936257864ca19316a432a50c78c2e1932862c40721871c44276c7b50e55120e14785d28747021c1f783a288fb120c305847c89d313b406684e8a183189485fc49b0c8142f62d490bb8c0a42e62648654a16f0e6c2cd50b58c7e14ec859c7a90ed31ee43b450b18c0a42be2d490ad89821952855c39b097942a6082810f0305429e31f90a58cb6428e3d390a18f7a1eea84fc6230926190284ec10f02d5426e307860b0ae615b414c8224a1334264638848b19354266247849518b5425e3128640a12b108c2128032845b07ac148822ca127133c848c41b096d) (ReplayFast.packedGroup 6 0x450620987390869218e43187a922ae4504965c07f00fa167c9768974a283218c3d4874f2282252c96592fb8c32195297cc09d07ad450643187a90e9e450297bc5ad0cb1450603d807f25c224a2431c61f2282218a8a1d2e725d5218e8a1894b10c6187c3208495091e23d448892f386b64bc6210844ca287218c979914325e24bd61ad8450a5e712fc978c8f5093244d2971c73b08694b163c3859c92e3108422548318b1220c2458c3610a91218e3fa886312524b8c4a58113098622c40e386550c3623d496f84870a25218e49492e312964b144ba88630ca6187c03d807f00fa169c4b8896125d616143c287890f561d5425d84cd0c7a4bbe243850aa5db25c4975c5b10b354ba60e38312a5cf1e0439152e58ebe13fa971c49b25c543de1ad90f6a5c724a430f807b00fe134495784baa5c3134425d52d180f601fc20892d0a5bf01ec03f92a9226310548988750a5bb1c3439652db8f52190296cc121089d4b5e296852b00654b5624a8435066e0f5a969c07f00fa166a8f9c2af23e54b4625e8928a59f07140df80d0a59b12a428552cb80f601fc25f8929255223d2964c2b506294b1e15a85eea58b168c43152c3852a4b060f28252a57f169495ec971256e258295dc07f00f24aca95cc971256f01fc03e92aaa56b1eac3c252b388020ee2958d1b7255f1d443d58640a55b01fc03e859f12c225c4955c5190b394aa620a84bca54f018c38b918522b61a6c004821ea54b01fc1f3871aa547020407580d0a543006410351fba3f6157294fc05501414a761d383ab064a075294dc05704154a663468712a52f0c7c94ac373252747f4039529187ea0684237909d038a13aa947c27905fd4a3630c820aa51700f406f824100e54a262618188a50f01240505285820e487a1eac5a907a94a0e05e80bb0ba14a060d4813ea4ff036c021923ea31f076c8c7527d88ae04ea2b2c03b00e5157e2af85650c291d263a48460a4f703cc8a7817900a20994050812d24f3131493bc61b0ca949d60408186a4e7131c32a5271a4160602937c32f065a18528b4c07d04fe45a2936d161043d49ae3bb92698ea212da933c28d01e60c2c15d5265882a12da931c3f5070949861ef871aa4bf01a40d780d0a4bb1cd4206525b836204fa92cc0192195495e14782baa42701a4909525584c61952929c5a10ca949460cb8162a49f0c0c06850d183664342926c49f08421bfa925c4fd080d492618d8370a48f087c922c01106e5490e13b85530bb61712868c29b21a1478e01b80d523c54906346808aa47f0ed4046523d8c2e195291dc45b027548e68798206a46f0c8c1c2523588a615341c2523384ce1952918c68300e548be02690caa45b1554915c31b06e5480618482dca3d3145c85a51e587ee03428c7c275231e0932883c3570b4a441c2a147498e9217fa8f1c08b235e0932194c17d0ca90c9e19483270c29477e02982670796028a8e8c1990e35472602590caa3071d8c27f517f84ee08bc8bc517d8252131c0c2517981b201043de50e3844243568c183728f7b01e48bf408f80f2023a106c06304191ee603191788f6f039c90047b584ee478a331c0650cc51eb607084068f4b0f7c8e447a384f20aa23d0c28323d11e7630b90d48f37015c871479187ba477a3c7c07923c9092e13e824a8c9b185c326407380be01ca0b1c07b02c50876031821c82cb01ec0b2437380ca0dca045c07901150e7e03f839e86e301941b8437780ca0dda1bac06506e9088e0318222843f018c10f422180c6088209dc06102750e7603f839c811b01e4046409180f20242126c07d04991e36034917c8eef1eb43d0476b8f5a1dda3a3c7ad0e8d1bf63d686fc8d5b1eb435647658f5a1daa392c7b90e49199e3d286668d8b1e94362471b8f6a4742330c7b50cc11c263da871a8def1c2437b46d98e121b62358c7090d611d8e3b287628eab1d943aa47498eca1d2239fc7650e7d1ca63b287288f0f1e6c3c347798f361de2393c79b0e4d1db63cd876c8ce31ef433847818f7a1e023b9c7bd0ee51c1e38387908eff1c1c3bf47358e0e1cd23adc75b0f1d1df63ad877c8d8f1d6c36347598f1a1d6235fc78d0d7d19963db86648e1b1edc38646c38f6e1b0a2ffc7a30bfd19c63ce85fe802719c4009466d8cda004a335c66b0025199e33380128ccb199400946618cc2004a8fbc06323ed488e0c69222844b01ac11252298c66191a882c0852209029e04080a68147020405145458c3215121d2c08707490ea604383a8845301ac114422780d6089a115c06b0455094e04282528897186c225413f80d204fa0a2c0690289028604080a0813f020404f40a5810202920a1c0690285050603481408a8718642a1454b8c32152a2a3c6190a8d152630c854888a3186c228444d8c361132224c61b0891113e30d844e8c93185c324464b8c2e192a84ec083213905ae041816aa44f18cc88b422d80d608b2912c1a30d9f01a4367522380f603ec0b152218b4a195290fc069034604fa8b1c5a904d5451e03481a3228d1b9e024806922c51b7637386dca43b16a41e6521b834e141c0e6438580da0e12380c6a30e014556221812c8e0b1d6c38246cd8506018c0cb82ff22aa1b343d28700a433135459247218e0e1c82359c68b0f6a1aca90bc02f06d148560fe90b4a427068c068521183c6082a907c3810901)) (q (ReplayFast.packedGroup 6 0x19c6de8e211bf608dca07541b818a03242788021002a04a40348067283636f40a38daaa83701a478081531d2d41d680580691e0208e47ac506d80d2019c6e58f011e1d400606280c9094e13c49d1900120d941ce7038f3b02923b6a836c0c5019213c403488932742243a806c645094e12b42438823104e207ca01941a9e03402c0a48021002a503c09482391e01402e035806900ce008400a8deb1e5205240948ec09ffb41b48058ffd0aa24032836d06d20e6154c83a506d8aaa1564847500180da01ac842906d0aaa4002a0ec5b3210d506e036806b1116220c44986290aea13fc2d6896192c21d72a0cc06d2091505e32e9183a3061f12a0ac22f1bf95016a02910a9b8b370c11b8dc4a82708e41208f76a823095415d4e9f80d6019c7528e9f0472366a889cecf1b4208e475d4f8788be444c21a4e0180da01a40338f371c0205347c3540f904604e4406540d846a08c47da540b8b4e152aa04c06d00d6501e2948572a03701b40338e01046a406aa02c7430eb9500e20994012226442aa00c11b12514ffe86593fd803645c2947c191251d4fee13b820c8cc7198c10f53e98c1e184c0fa523f835211b40a046b381b6066425a923f0d664fa29fcc1d927ef0a1410f53f5898e11229f9c407246348c439753f19f0608d47bf53ef819a02f40e953ed817a02ec2ea53eb864a0e929f4c0fb02c94f9e89f91708e3f0e7c2e2875b0e3d4f9604f90b901454f8e25a8164a7c3065407e813aa7bf03ac0b7809ea7bb0ccc30a53db84fa088a239c10b08e60502371c19b0275092e03f859303be092c12686e323121c1c34c82a10b894f66251850aa7af4b3c9e353d58f0e1d4a9e9c11b13fd3a367578eb508b23a329e8c7a90ed214e29e7c6210c794f3625686fea79717ec16953c98a3214e29e3c4c30a1d4f160d29312a78313449e085f90bee4f0e3c18596a783134495e93b4a77f07f416986f30dea1db439f853b0bf210da9dec61f0c794eee2fc84310a794ee62948542a76f16c4981c5192606165a9dac4d1096d4ece2d7851f0b2d4ec62d4809d04d94ebe1a7835f0065485e00c9216814f015405353ad853a178a9d5c2191fed21064be858110814ea608982d2a4db49b403953a78e6e1d0c22f464b894e192a9d2c27d0e354e8e3198648a74304e479d52e3866e4b8a9cfc02922e14e762ff939b8e7e10d29ccc73f0bfd4e5e26483d2a72b020400b80850052082c13753938b1242d29c8c081010a09b413485a726d54e3e2548448a6df020404282b526dd4e36329826ca70b02040419384a41f18dc907538b897e12744b853898a3214ea9c3c58b0c7d4e1626181c703094e0e1cd8596a703161c29d537f873612da9bec497224d1f8e08d87e2a24718c4891537b8826123421b5379873616729bbc6f70e8145f60408027002e020c8be8180a6eb194c0c25373899a12e29b8d28d04dd4dbe2d1826ca52f0f8c94b536d84de4dae00b8029041520ee2c4858510754da631293688ceb19d43e0536985b2190433d87b2a6cf134425c53658102020c3298185244a061a325c6350c954d8e3bb87c0a6c30a2c9ac535f80aa028a9aec61503e60bd29adc07d04ea1a7a9acc1e3044d4d5e28384f0a6ab15641ba535380fe0f9438d535184823fda9a7c283033e1a6a9a6c05101da095c051534b8c4e196a9a4c0f3268f069406843c1878219529a2c0f32687069c06853418512094a99fce75007e3b723ddc7bb0f4d4cf620a84b8a677161429f9339a16618fa991c06926454cde28c853ca66b0ec41d78e38a64f4c9c1725333a56a1662998c5e30cee1eba997c5170a3e2ec2993c635034a4c9a996ce4102a2389a995d1a309714c9e99381d2a65318d4993c4a5264b0b74325532380da11f2990c0eb1c7d4a4e1ee929306e9463e2c9918ea63f00dc1d8808ca63b12d41ce531b80ae04a298cc569044d4c5e0ca80fd02c5475e8eb8408a62b46e40455313810a0a4c068531181f203f4714530f8cca1a02986c09704d91b7613a82a30dba0922985c3eb0aa20dca984c5dd05514bb60d4810702814b4614582bea597166495fc2f9048e0bba95ec7550f8a1d4c3c385b10b2e17d432c52b984ca0b0e07680a2857b0b0c05d82bca55b0c4c0bd865489bb13742df865892f7132404e818892eb24a426a873712c3428432c494b8a2e14ea494c413091210da488c55d11eb1dcc3b34831897e1122093c12d0032049a3fac8310fe9233e2d8865a912b0d542284831906222543c488cf255a25d2467c8950f1201fc03e92ec912b24444a584c3112a24a403d807f00f21ca43aa92a911ea4b4437f8449119e0cdc1dd48319222252c2618831247a25ea488c895125201ec03f92e10ea21d4c39d87270f0e4af447a8415257e4ae44b0883112f6448488b89110c1212242a1833708694afe95692bf12ea4aec46752b980fe01ec49492e10ea61e1c95c52bd80fe01ec49492e10ea61e1c44a84c7257a4b2c1ad8449260f183c2a14895925220c44bd807b00fe4c1c4a584d125c21d443a3930911ea1284488841b22162252984c48725bd4c1e418897b1252121c25588f525bf046c96f530585260c12981c5390eca1e12980c59f0be54b9e97383baa5ff445c304854490c713442804831a5fe1ea48d288631062258297fc86312c2455c95c52fd8e721da429c85f90869) (q (ReplayFast.packedGroup 6 0x1d3403d807f25c224ba4a1c29d062923a63ed8653113e1434455c1c70ff5227e3ed84a911f212bc2518987122a19e6a468679213d20a643485a712c51f6e423865300f601fc03c94970b4e51f43c287890f561ca43aa92bb07760cdc3ed88ab067a20a44a188e9113e112420884bd1239227e243948f113e25724a1c6530a1e142c0e38487095e200c44fc585277920a632988a9259a227a3edd47d0f121d5403d807f099a1f6c25d88a48fb7133442394970b4e01ec03f80790f0a1e243c387650e521d543e192bb077612ec2d887db128614649c088288fb7133432986591b9618ac49d948f0a26071c3ed54998952144aa4bc65300fe01f43ea88450b624bac3c487870e521f0c95d885d038e144c28784af099a372c43954958f5618fa455c7f11156250ca49c1c7278d52460f19170a91f12bc4a1833d095a23a2423d48f0b4e1694423548fa91e232c2d48860a91f523ca4894930b4221b2a49c8472923168c2d488d6a91f523c2d488d5256e14643c287652702206aa47c869256e14643c287652702202aa46c11b26f54e060fe9380a917127c22454898892521e3059116a90b4bac3c294838f564692a40c1c728ff12bc289547d80fe01f4975547ba2ae1e542f15479851608aa36ac24512961da436a5477805a0064105547583c608a2a39d2b50c8151c63088572a8df037c331532786124c9aa36c04d232951ae14a85ce8cc7369c331546987f206cc27753db83be4f6aa33c33d266d519625f844aa8c703cc288546185ea0954878514588de4512a2fc4fd081951760ec828304394a1e0749286a8b726b44db833d135d516630a83270a6314c401950a38c3e428c32c5421863a0ebc1ce510583d644127d5cfab046a5082a2bc0470a6e0d1aa2ac3f109dd514e0839192a8a3263c0fe89b6a89f03cc0e581d305760b04a26c4c3226d17360d783048b97172c06785cca89716cc32d87c10dfa1dac16b85fb0ab9244628b894b0b662442a24c28b044d511e7658da324063ab2276c27901ce177c2764345876a010c06d83dd0636511c9248713230a1c343978345092e101aa23c3b50086036c2468491068a4b742035445891a12442498c72a88746141b853d18c42145c9e8863ea88312542458908a017402c31f53f78ab24fda362c68f0d8a0802a1fc6050c02121233ec67d0cb150f610385488dc30924370935aa87708d441e5425877e1952a10c2311f6d507e06b808c8d67011435952538982494a009c7350025506e31b84849e030f24780466f8cde102aa0ac6230c81503e22d8908a5f3077c106517584fa45d294ac7bb234944de2d18654a01b008400a861b0251402e33887a69f0f1bcc36b82449e2314a42a24575a82a37b22b8c5750c1215c2787c18f1c4d3c061e586549d3f0f2432a4dfd8c6e50226e5c61f0cb136f62d492f89b4b1d8c28047c7818a02dc0e9821280e350dc2539437095a36946de87c7029205340628071016e074ca1b848700da019c010801507260cdc6e58dfd02523a7c40f4dfd882644dc21c4dcb804200540948e9f104d36f63e38da502920534a1b848700da019c48484ad0726237c19b8501225610f26d3c01100064a526d2c7c7018a01c405b81d3286e03240348da509e23c3a6d2c06b00d2008400a8153095a04a474c8e8f0472204a3e3c0c500e202dc0e980c900ce1f1ca1b84ad2835243e26492529047167c2a1436d8a2e14e210bc2b5062d084e0348067201904c609a813122cd01c6a1b80c9018a129c256807109d6402a038d437094e12b403680671e020e4c19b890f0426191410b8071046e084c1198021002a04a4036806700460db44118da11b4e3674183855504163694a0482d51125208e1b680c9018a051c41184f1283d208e06480c500ce0c343e3c4f11b950db606480c500d2019c2758dbc80e301a403380711b7d085e0108015025201a411c823500e23cd474c830d02a63c42109c827101a208ca01881e80e3008400a812900da019c10980711dd60524708421380d6019c76181491bd901c6a078021002a04a4033802300e2502410582131b5a376c0a3822f1b9a0c346fe4213829208c475c407187ba503c01080150252019c02e9421027204dc09987c710fe224c08d821704260db46d680e100e2459a487d437090e192430e8633284a5064805890f0aaa418a487c89311e6243c20981391f0d50e62d38654a86f01b40338394a857046c21e4fdf858e50aa789c4591e253eae7d5823b1fbd50d611782311bf150ce78d8dd9029a3dc2a18c23502ae3aaaa17cdb702963682a16cf27029a3deaa15c517129618bc8af542980da01a42108480a84b0324062863509e13c067809423819203142774f019e0201b4035806908fa508c70794251ea6401ca078239211550960358069284a3ca47809423244e1244a13c88b129208644135425a8463c040a88e0f80da01a40338e1b1b7a116470754239e02508c034806d08fa208c4418219244e243aa11c06900d6019c8038deb02a23ca2a10c90f1106086441150759c0a053c6dc500da00240346d1806900ce41b60a38db8a01b01a480080671b8d4006800814d02a63a42800cea102923c2a7c5c2230d4a04ea7a5c14d1f153c0606480c5016e01b403484a7095a13c48059001283641b40e9830d283e3c0483a8f591e961554806541f80d2) (ReplayFast.packedGroup 6 0x189ca5454cf8876362e39f876e83e707cc0f285448b37439c1238399049e533c2cd8d8b0c3253aca7f90ad29be280aa7fc6192a125404a8790ad25d616c430f87850f0e1eac3e1865929fe4d24a569485144953fe50b849509aa4f3c50494ff1435543e50e950d215a289aa86c61f092a542e95794dcaa0328eca8090ad1455542651c8a1f295a521451a550789a2521463e95058afe3a9ca81d4830f814f3e2bf93cea9ff14a4a78c6370ad952b631385b910c253c43c382f9295953c620a851f0c4e21843c287890eee1d5416294f1255152161ab93b8a29716cc2bf914aa5df06a4083816aa23b0cdc9dc511b8bfa10da858d093223a24a26c5c59b299e093c873839929d6091c88d84c121621954300948529fe362c97792eb0c3e51ca977c4c125dd362e3008a210b62362c26d8a15094611eaa7fca3d140a091c5178a1f0c3e146420a859d0f0a1ddc16389d2a9d70fcc2e85485940642c451c8a3b143a28b420a8585290a4ef43d48739235610daa42c487091611ec508511ba2365214a6fd4eb13f95216a6f8a2b1446521451454dfa9be540424a934929fe2862a80d3491441537ea6f8a2ea237280c5138a39143a28ec88d8a2ca90b1614a425495a92a1e12a7fc5190b0a16743c287ab2779446e30f84950b0a446aa7bc2f929e3058417854ed8a5253c2898d13129b9166e30b8655077e53b41f980cd017a533c87394f70b351e0ea738c7f18ce189c43084d10f0553f60b082f90eee0b1417854fb8f2a1782a7bc3930a960134a664ea78c4e16cc32c459b8c2e19542608251049e439c12383991d4e53cc2cd94f729d5166ea74859b0f0a288c4ce8a290eca53e628c9380a9ef53dc97593490f0a1d9450c899b143607f442554f7a9be32fc67294dd27aa2182a6fc5190b3a1e24a6f8a1e9d4f185c32a84c104a2093c87394f32242049c0e691ab144e3a9ca7794f70b66330c5db94f5194d53de6648cad177a53d62689402a9df53bc64154f3a2e215c2a76d4cf0c2e19541e294eca9e318cc2b654eda9da0eac00e83250666094412790e70a86082c13882c101e20e4aa77c5b318f953b61d5801d064a439ca7682b329993a9e7538f0309f63beaa76c3ab064a0ccc00e825104e2150c10554eb93f64d2450254e98b6216e466c54e78b6216e463f54e589a2135462854e3866200bc31a813f0909533ea6794e187e617aa88dc63d082a446aa6fc75529bb10549da54db80660b2ca6cc4290c29535620a94d52551535e4ef85891325535688e8434a9a7136c64b54d189a24a52a67d4cf1f65532ea658cdea99f0eac19282b7003a439ca66d0cb0725532e2688ccaa237446c9da51dd81ce4772a64c519242b162490a54c7803a082a962d2c50ea5531615a85f2a9870fcc2f754c185264f5aa5fd13b087952f624a843ca95352a443054bb8f761902a5cc5b10b0a428aa5bc1e50a9152d6257850aa96716c48a554b1a5d616c4a57c787295b1f0c32d436586ca52ae1028548a9531ddc3c254a78b664d2aa52c1a101a1528e15a8fb2a9431554851549f8c3e42d2a4ec2890581526e3d4863ca92f17e42ce54559dae3a8427d8edaa8430a542f6541f85c60c4aa09c35907ad4ffe3c393b2a7e70a542e853f185be35aa9f1c0e127e51c7e1f3871ea2d3065c8b447bd81b21ef29e8c3f3075524462bc8910a78315ec9e853718c9e4dc29d5d41327e14e3e2c193aaa613039c984534f80c64d3a4bac62912e94a4e07092928f6b037c3da5357808202329aac28b27fd4d262d893c0a63306649f1527d833a49f2968c3eb26a94a061469348a47f069c9ab4fb9807e022a7d9c5a10be5398613f82488f4b03943d247a381c61e8a72ac4bf271d07b60f682289ca70f6ca104df7835a51526dec1ad02d5255e01f941e926b13246de48fb83460502459c107247d227e07892d0909715e44a5484785324c62405c10725011e3e06a878e8fb706b484e4729878e097c7dc88b3014509763ed889f109623ec405886d00f201f403f8e61108e169c12e89691caa4adc3c48729077614dc741480b909623ec03c807f0b46167c40582091ca9202e2cf85a3101523ee3ed8df711f621b42cf87db1bee23ec4258847075a01e403e8935074e033c1298031075124d6104880b1ca522ce00d801d04a6033c1d248618a3e167242ec5590cc5212e3ed8df7126a212c32980eb0a1e227c4ab88b310ba134442a484b913e255c4368847075a028c028935f0ca601ec03f859f10c24adc42a87890eaa12f49548411089e212a4abc8470ca6193c03f807900fa169c2d1923304be25a47d992b70f121ca41dd8537202924d63ed8df7108e0eb449a80bd074d24d642383ad11f6525c051480b901607f443048fb913e211c03f80790b4e168c4b492b70f121ca41dd833d11f6523c4ab88b309a224d2a4bc01d0751523e32992cc9f7302ec05e825300620e926fbc7db099a22ca6ebc3f9052a0342474c8e91bae08d47dc48e9845e08c46fb48b3913e01ec03f88b310da167c43092b70f121d5425d8854916701ec03f85a70b4625a495b87890eaa12ec49a489f9302168c43447db80f601fc3ed88e9099a22cc44f84bb125d22ae20084fe913f1f6c42386530ea61c9c95d8953113e22ac28948e991d222ce3ed88b2922b01fc48a9093125d23a63ed88e912a61f6c42392bb0e46)))) (q (q (ReplayFast.packedGroup 6 0xe9c1f992c729811e0e1cc8a7327be02745f787832a3553061cc8bef17f2543460653df944e2874a868a3a94e729cc87385eb237a0fcc2ea83ab0c6600c419991710ae5218620a851f0b72189caa688610f0a1efc3bb950b0cb542ee32a9565078b13241e24a73a17629ccab284c10a1e5384a89808707564a7400e80eb27ca4f7c04f860705ea530417852f78a3207f429d50bbaaca53fc1e24a7394e642eca9548618a3e10543a791570f3e4aa4ab48860a57f16e43138658a17729cc85d9511078942eea8983a9006200bca9d4a73873229cc85d8b4d167a1054ab785190eaa2bb4163862b0bfd42ee87383990c3e4bdca618415257e55944da90bb099219543009501090e122c23d8b26aa03146457292db858e1e7c96d54c396660e6424a85190c3e19043d491572aa94e4e19e92fca5ef2cd4a868b3ea57f105428c861f29ba13443a887530eaa1ddc3c387c5058a4aac95f9138978f537426887550f8a4bdc2f54a7394e60ad4a6183a70b370f142cd93b094e72f1c5398bfb07320f142cd809d04de07dc6018bf32a025372539ca730c3e0f142cd809d04de07dca878519272629d2a87c61f2a3e32caa85c2f9058a0bba539c61f07320f142cd809d04de543c0fb8beb2ae629ca5e3c399178e2fec6018bf329ba1d443b28bc92a8e519a5e3c61f178e547c5f44bc78c3e1254a858beb0a322f1c19e95410b1229caa80c7510eca540499b55738a324e4a55ac39916722d0c8588b2d094e2ad2ab4c2472ad155c60b082f2aadf2cf4a6e8b46aadb03ac04f556b8c02180c2b6556982c2559e16282f4aa57552ca955565a9c20e9aab1c45b1c854d560789354aac3091c955553d8efa1c5a9ddd53d0edd10be19e851905a24eeca33842f22bd557e26a8658aabb1dcc3d351978a2e18848cb555b858e18bc33851bda37a17ca8e3d1c70be543c630890f0aab314540fb8544aaaf18d488b5555aa86165aaa9c4af222d54b6310952ca7bb0cc49ee55519e2215c43cc85f0aa9f122c24a8c94aa9700c400e954aaa9b147c2dc8596aa970ccc192943caa93014c050554783fa29faaa2c29d04d5550e2d685eaaa8314e4a9fd0b3277954f639f843caa77021c9d785430a960ccc1028032aa734ebc2a1553583fa252a9ddc6410f521da439c93bb086954ce2d685ecaa5b15ec31f551783fa264a9dbc33d21e94c361c7804f07290f161e29517077e4c34066952ca61b166c1e29517077e4edca89930d0bd54ede17786110a854c3604383f305364c321e2c59b2a66545c1e2826d04de0abc9db8305019a06ac1d590f3298d4ede17782f305924edc10555178b3654cca9a850f0caa54e430382f52a2e072aa9ac59b2a66275c2cd923d2a660e64a9a5539834206941795535aa6a2772a9bc415201554d64f3950d13b554ce15a826b04da530c1e292330756181c01782f52a630bbc0d5816aa61b47cc98680d0aa5f0f1432a552d87560ccc2a1552ba9c20eaaa8bc0b92a2d54a631b8576aa47021c84a844908960c9408f8032aa43136c25b551d819a0c1287cc50121f218f2a8bc16b017a52b601783aaa8e7135464553b7803200740b580cd07554b66262836325b14b960808122a25313544894ab58c6a439c23d847d084e10a41d580cd027d25ee3a792e48f07543c5fc459b8b36091c1cc951d12f6548c3c18ab522522f5c97587850f5646942bf948517a544a65eb93b717a12ad63c1952312f654441cc952517e24edc5f54783aa4625ec87382470732524c55a912928e61e0c30f934925d64b5454b478398e252143c1547398ce2a5430f92eb25ab1e143d59386a2530274264912925aa4d249db8c6aa5ab091c63c8c7125561e0c3c48755276a4b84849841102c2316c0c39521030944a663393b718c12ad6a49839922522ad4a8b92eb013a543ca56948519b12ad61cc92d50c3e4bac3c287ab156a12549c38ab0956b4ef49e7858b290a2ad296ac09d073232e430f849525aa1902894c09d073244a4a8b92ab25d6543c6695129a8e6187c97587850f564edc8948cb2a8e732fc65c861f28e5548e4bd84c92a4654a491e8bd8aa5313241cc923d2926321c634934918e5548e4bd82472a4e132491e83992a46545c2ce851925d633b2a91c4c9247a0e646608ccd0a324bac3c2876527022aeaa83c2c705a525ee4bd95072a462f52a93c3571269548e4bd952512f62fbca83c09d09920e64a49952719063194637861f09a2541c63b85850936548c31e5527a92654946648cb7156e187c9c387a90e72046ca8094bcaa4b187ca8f5513804a544a4bdc4c92a4a25ec91e8c8492f713244bd923d181925ee20a84c9073248f4a49897aaa4b132491e8ccaaa471ea43d8874f0ec64b842808161036a0612a90c637244a1212a8fc11b227951ce24a851928e61672a8ed4ff0b35546e20a84c9247a0e644bdccdf09a24ed43a8874f0e761d7c24b8501086e06d4089897aa92f0b9c6a052d58f524b548ab9496a76f16149db5519899248f2a8bc415013a13241cc87850f121cec3aa92a902c2061c089950108754edea8093b6a9ff53fc2f55515805e0074094551381920eaa96ac4c90f521ce496a551189924beaa87c415099253743a8873b25a954263aa87c50cb1540619b8934a9ff0fcc1d58325126953ae260850aa017147c310900aa9bf18d423d54a98a3e) (ReplayFast.packedGroup 6 0x16bc2cc558587365612ad3c0c704a55696a3682f12b4706940c155a1851203b415f507d89a216e41cd907cab3f0bc41798085291156762488b30ab37020c04282f2ab3302d405f81d322f9565ea4480332b2b05a4abb5589817a13aaa45cb3d236e2cc2a44c2c9059600ca93ac08324e9520e06780bd057d51b60c1818701d6074a9a5c39b12f54b66311862517214b2e2d88dca86670d6c199522187364d245ac4333866613a4881c421098e522a87fc39b269125ee267897b21250cce1ad8332a0a7147c2dc92cb26950cce8299589098e0ccc59c8b3d247a51b4ac58ae30b4a2c9459d862b160e13542d8865908021f143b184ff090e5222199d0532b120ccc26384d1244243fc88192d90b624d241cd8b1328da2c1456e862908361964a4187c0a5b32c445ac839b24524b6287fcb5516ae48f457485a50c562c3c2009229169e16cc87f858114a1563e2fb82f90b3212e4ab8c2472ae1414e19995892442131cac7905316722cec58385b10802564c85f8b24ab27135424791831b9542fe210948aa0a7187c268959320a616c46e587c10f5642fa829c4d116220e6c8dd9052ab2713445aa8b0f08022ba424d90fb218156460e18314ab1f0ccc881558d89aa2f6aac5c59f24795626ac48b32887f182c21f9116ab130d6c5a1958b2442131c8838b45168e2c24a36839b2b112ad62d8839b216e2ad42cb824705f217e41798161215543c62a190f10a95562e9108333168a440c584839b10b22b9426e858b1495544e28a8596a90b4cc48d2546d88421284224543d8b6615fc2f05221898e37de2cf92fa8667021c19983f11bee13bc85dc0cb03664442843c5a529090cce19983c50732439ca369087287a48841d383f329da4b6459290bb166d4b662689349299a2d42843d46d2a26131c19983c52b162cec2d892d9074e0ea458383f3006200742009523210e135424f8b24a5b316941b092d90a85562ea8990e7098e0e64268934916b2187ca668b510a52562c1d383a9019a00c4017801d0662548c2438641027e1ea43d5874f29ee424c3068485165d562e2d283610a8548862638619244151b68738333078a0e645728b33168a51b45a3943d2b132c9cac2c41b09b6548695e84b6a8db2ccc42c90e7073213742bf8b4106b614a49dc85470b4a0e9c1f9839328da15c226ec5b10c56469485387a90f5e1e9c17d82fd22ae19dc85092eb0b2e178c2f084dd0a4e039c37054f389b6196296cc60f25b112f60b084bca8b3106ca904ab58b62165c2fa865a86670ccc5a18b1f073251645ab811b1569516658f950d16712d2601982c928b10cce1e28333169253cc2d58b57247a131c4dd54f386662d0ca7993cd16ad53ce1cc8b390842104459684d1276a2ba4a6fc75129071d1c8854b4996920d84a0ec32507512d268738b4316920e9c1d480cf07e600c459c8b55161e53cc20084d1283a2d3aa1ec42129bd2d262628b49089212b45ab53e58e8e1d425a4c4c50b4a186c30784230a920eac05e83d700a64f92199c333064a0d541d44333878a2d0c199861b169216ac93989ba96930e64262943d0892121c59c8b4916aa161432187a90e9e424c9268b2ca87b0e643098b4916722d542c2948329ed0cce5a183c52b0a0ea4018801d06620ccc192943d0ca611242438b0f16722d5457484010c4a561e32087b10ec6134427f55858b4a49e296cc4c506c2113c2d295130c2214b419995770756040406692d902d5560e2d0923cab03533490cc4d1243151ce26894728cdf067c337557f83fa292aa6fc4a129bd42ee26a94cc878b0f1485d557d82c20be432e91a325c155ee0fe8a54aaf3136c2688c9c86c7131404d836307ad4b66262808725b200cc19283d702e6113aabbc2f505e20a4c12955758ca617aa1e2c3c52ae7168493c556989b63252ab2d0b30c79555690a8a3eaa97167c9dc554787e617c2aa0d0a1225d54ee3c2876b0ab953de26887510f824b842cdd4f722710f162cd83c5163e166c1e290bb29462f52a4ac59f2a950f161e290bb0b42544c87380872a7642ec2d094950c2e42e42cd89d6878b42ec2d094950c2e0f1432a552b8b7255348ac934aa9ff167c2f55495a9fe52542cf92c7294654aa5e3cbc704a54b1e2cf83a707520fcc963954aa92b53fca4a85a12946544c87380872a7754441f983ab006200bc199953b01960c0414a82ef05e6181c85c816aaa7716842ea85f305720894a8d860d0ae5546e068825306060bbaa88c5a10bd55256a7f859b21ce0e9c1d480cf07e600c4199950f04a65254a878b22a92b0fcca878adf0c4a0b1c1f9950f019e0e64a4a8a730c1a18dc17782f505f20584a88874f162e12f420d8b14aa231bec16b820f0ae15256a878b1b292a2c72a87c5a3258d53fe2cd950f0b42275ca7f8af0aa1f0e9c1f98af12a17168c2f554958c3e15eca4a954caa0343ec9de5339a6724f22a66d54d22b24afa9cdd39b0edd530e2098c92a98307f452054b7867a53529efc17704dd166e2cd85a121770ea41d390e7064a007405e94cc94e745c42bb459b94e6166c30b90bb137642e4ab250bb8b36185c85d4783823610da2cdca730b361e0ca928a3b292630323c1ca1d29262fba2cdca730b361e0a5e3c52d296d1e0e1cc8b39178e1e0c66f4bc79686187c5e34783aa1a2d5a2cdca7327be166c15a8782a7bf)) (q (ReplayFast.packedGroup 6 0x2ca622084c92b0614645998b2715ca2ca45a253bf873651629b2c02d2b292ca6314841b09b62ca27e7c6710ece4e227acc2c70c621dda5c9c16103052cde2c393be96530b1ca8d4aefa6ca575a220d12103e611042749473166a2e4c5978b2915ce106c163813922161d2c33d8209149a3d6416d82331e3911060f984e915de110459b84d1165e2cb45748139041229440fe8f1c966f14645978b37078a3f3c0fe82cd148e1344314841b0f3e28fc894c74522153f3e2689129160a0e6c1048fcea25313441048f1d1f9e0e6c09c8adc966f2cbc30b85ab24e65602597d2ed028600b4165957688832bbc2748441165e44a4268861721722cdc5968ae9092204e4a018f53095a2c7a597caef09d211040f984d100e2134428c84c92b06185c85c8b37165e07f41668a53148e28fc3149518aa374d8cae94b2f8992560c26882092a363c74597813915d55606268958103fa291c51f94031489560626895812a370824a8d8f1cab032cbc57594031641546ea8d8a4715c218ac90c551b8c524864a84c139147d48662d885870cb244368c59388966f4bb40a1814526ca443401682cb01960334a8d4aefa4322ce428c9509167656345778b07164a2b8c3149229166e560495f87bf0f821f143b486fd0e8e1d8c163849102720b6c23184ff0aaa0ebc29c53b789124edaac6c4c92b05542690c85192a121efc3b4958caa13574ca844aefabca2c5a220c44115ea13445778afd0736533457d92292bb511060f98af90992560c2208afe8cbf134428c85b10cbe563c32c558da7022922220c4c908822bd457e8519249a2bc456d8415085a134431595d30f7e1d3c3cf9367058a0584ada51b782923cc2220c44102c21324ac191b6aa132e3c31486590b622e828dbcaff2b1a2bcc57a8afd0c5246dc2d8950892c318a42d889610a0157d626884d519212e4e314862b17255466ae9841b26c51106220860d05965462ac6c4d12b1954669929599099212b4afa951901960694888444188825582a57d4af2b49110626482f105ea560c220861726ba18cc17c82472bf61efc8ab8afd2b4a16e457d55a58a321662220c4c92b4a55dc018802d08561104a4355fba3322cbca538b2aa6bb4d74abb55f98a3e18bc2d795f784321572afac4c92a3251b40e9812902f202f400e835907560f3aadad5b52aed57ce9f2845eabe34aa4af7d3d50b2d479603691e4abdb00c4215556183e62be21dbc39b076d53561cd833d236a535439e81610f0e558417a464b85ba192aa6fc41b099e537c8db55eb8e9a1d9aaf4d26f0709579e6c5853eabaf11fc24083f509dd562e00d802d2bad54660c1818529eb0144094540585324f9a9d3c54300b6081a858c39b21614b5620993a6a14b429432052b18c464ac21dcc4fb07714b1e31092d5276543c608581429f2f501427f4861a7ca424a19ac42706f20cd23bdc3f1074d0cce2d8948483e70ccc0f988610ef62ce458f8ae909a24484a018b2c8ef753d419981f32a32218489084e90ef62b7c58b8b151de313441cd841b29be424a3bdd5e507361054268934929ba53343a887470ef62bac8858b2e8ef7441c31d8533258e562c878907b02ee05d40b8858d1d023bc47cb877b01ae1a347dc55e595c656b459255e38ea21cec8da54f5866607cc430910722422c0c56e8b0729ea2c12af0c4d51d4d577e02a8186abbb106c267910aabb72bc457e8af515de0e6c8908af3023642c2a8cc86103e60ccc5788afd15ea1344a8c8aef073653749a494cd0ea22bfc57d873b244e552c24395d9866e46d2a8cc5a52a3144a68948070abaf04a4ae255d587364eca982c2f5260a0bc2adac01b005a56d2adbc35f0a8d2ad60fb83370a9521860f995d521e2441c1998b4316122c645a28ae5058e2ccc20a839b10c22d043199117090e046c21b873d0e6e1e1c850874d156943c6adb859f21e2151402d9238abab07cc1998161220e2d0c58c8b0916662b941cd8415058e4aa4430875116821cec3199117090e1e0aae9c5b10c561962ae8c3f10749573e3d787790ab94df6294956690ab046c9be48498c6e21220f9d10703e6215459e55cba9e2565e14c917090ab2c045a38855162548861c0839490ab2d5c1cd887510e24884268859f299a2d4c9dc8f1106be0d3cacb90f30be617ac0b385c7221d07ce199910703e62ccc58b8b3915c60b1c31284950c821e9c85087a922ae1ce4378885110aa2c1cae585f9082e106408d94bd05a60cdc19f95cf0b7216c459b954b1675573e2cc865b04fe57360ed86670dbe0922ae5c7390f0557260f2934083e7441ca9281f28cc319843858346aafb14a42a35567870253c2a54c2472acd218620a8861048e52a258ec59f1e2121362cf854a90930e042b941f3ab9657241998b1f0736187c2689349299a2c8458e8849109a167caa58f1106be0d3cacb948903e643ccabe82eeab970ccc58155c986662c62335c1630d7219aa87dd0fb0c81571e1cd94dcab8b060c0c380eb0145570e20a90aaab831004adfc5b10bc156f61cd950ca6cf10549b35333a66618faaddc2c905dd512e315944aab730b1c31282d6ab6f18442969576ab6b04a4ad255b3a33244bc5cc50bb817e42eaad3c083003e567a0f9c1f32b4d56c68408fa109f6422aad7d48905dd56b626a9402ab4f569cacb55ab810600a4abb55a98a3e) (q (ReplayFast.packedGroup 6 0x16ac32a4851838e481204ac09510a22c040f98ae1838e130c90248598ed253ea428c1f3094b18d4252911689734ca40f94095812a21445708b0f195e31346658413067a136c21a87370e9a12e40b08858961f21640b08b0f29aa2cf2587cc35185612cc26d84b90ea21ceca464ae1812a2c8c428c1f30986520442c816110a22ce45ea8be3082a136c25c87510e7646d419e8b0e90a32bd44288bcb29aa2f12428c51910b2058420d84db10a2535425c87511eb22d6a428c41b10a121660f984c32b1655da04ad5ab03e6130c42c8b01038e2b842d0850f166613cc06483f107a607cc2d084c3038e143c599809521a52cce0b390ba95c32d5c59e8b310c522b842d88b58965318a48ce8658963718a43158b98962f1334a494b078e3a1cb257dc6332aa521660f984c329022162433c41b1651216642c886703e62bec5ea486783e621644338afb882a130ca5a947f099a069c98284f302c205bc1f884b9079e4b8c3a8486783e6130cac18bd710ce18742d88b1515c3136c42f865902c21efcb0782f4930b091cad24867aaa607ca42fc62909b6106c995865890b307cc261948115e9215e05e84f290a7457c425485197862f545ae8bcb21561464ada466b95b62bec57982c70c623d642bc85af23f61e143cb85e12b4a178c10c95ea8967105420d8c5c8883131c225442f892632521a1d3d5215507ce1a1842f03e62cfa217c42f093607cc1a1842f09662cd422096108a5f125458d44dd891e3152259c3432ac110be0f9834308822d321a1c34316860d0c29782cb0592184c21784c70966121c22584490242216c42f9092896719ac21784c70a320d0c297861310b2216c5728b3310be189496d864108361ea4593915709662d14ab98b09073655342cb8b410b5a127c894844a8967146496d8585297212cc26e466b88820d0c5a3442f885e55bc1a19618885f55bc1a1851916322b94aed8b32868714bc16582c90c2611042178343098e19ac243844b0892048424d8989130a424a335c42f0cd6110430f8afd2c2a2ce2335c42f08822d5a1a1c42f2ade0d0c24a8b1e868755bc217861f167221a44338b1f15d2105426892db0c82146c28e87a90f4e1ce43a790a1236a10dc9b391390686045c0cb866a885f14bc16582c90c2611045a48ae125b210bc24d861f0c825834263885310ae4b12217cb490a3210bc24a861f0cbf4854522442f969214bc30382c526ba146430f921525b6197c5228415162e2cec217890f160d197e30f86410f52455c95b87a721421ebc33b874f0b0a16c4a5c865f296652142f084d709b2214417d9608a58b127c962535d8a32187caaa52d996922b6c28c8625242a2902962c44b08920484849c34d00652b865a4852f058a4b14b03849b0a32187c26894b9242a4b645758ae12ae6106c56e877707361d4484952d9a5b6106c52352c5969214649ae861f242a28fc523948b14892d265a4956f098e1464297844115da21c459e887509a218ac9268b13073653349e18b530b5a57ec894c2cb05921844306812100660e0c2b64b498a3214bc162844115da2cc459e89718c62133c20d879f225114be9628b432c3e1464b0e92c526ca56ac96c957f293e216c21084c70c3615ec5a08637093e18544b884490a5e04845a452d9ac3e4b1428c92d92c35587e9628441168d14c631b86150a5e14c2b0ed2c516861464ab792c50c3e586e90a8a4aac33126458c55ff89b6166a8ced19d08bd4b16962849b2bfd585e2c29503259557feaff92c52c2e134430f86410b3617e490a8a50ac2f57fc96285190c3e1344a5c92150c3e294ca8f8641148a1eacab994f70736290ab0ac6412c1b1344b065613882a166e3d487a70e9e42842cd84b8ac23134430f960d0c81583e12391572b4958363d387b121421d8c89c850105f206d4a0f52afa9760be41788161255d52ee30f94baaa7f54fc29d55ff967257fc962560b84f258260739152885f19043d48739067a10bc21e5607967257fe30f8519242a2922ad9cb1715c62c94a45c41325b54d76247849516294b16220956f2bfe522c30d842109a24d740b084d116ae2bb428c862b258a091c17782f90cba1efc3a792e10736493458952c589a257f45ac957316260e6c96292e0a6bb0bc417a935d05f2091c30e86370cba1efc8ab8b5716a616e4ad2548babfe1104ad98161291556ce26882f105f256cc3e08b5715da2cc428c960588365802a45cb310836522aaffc44116794ac624792b0abf7127c4b855958b0e2aeaab7d5fb08822d1c220959516ae1464aff860715da2cf420a96010ea21e143e0956f0cbe0e6c5ac890f162557fe2208b3d082a1344aff816126ce580e3a8873b10a95806163862b0eed57fe1788aed05f20b1c3159363225d4eee19e93bb28cd550626895410e6d57f62d895d322b21662afdc44103e62d32af9d1b1080d57ae07386dcabcb1464aedc41525b5575e9c987a8a55f4abc99e46e184ea1b8296dc62525b5522ea45851916ad522ea458aed2b6b3d643a8559588822c8a859c63d21664e22594c6311651563e9bb843aa66f57ac99b4b2982722ca2ac0c631058e17faa8dd59101a154666c59466965357cc25c444183e611045948b3ea4d308c40ae4b2988822ca45a1475981661d642714b29a24211045948b33164e146426d841b16122b941cd8f5924d1) (ReplayFast.packedGroup 6 0x8c2b885ad12a2469492790a70f520be40cf915711160bec45389850c1a18dc177890904a6137c70882b51bf6037c8bb498580d601b42b885ad0ae650243088985128125564aa80c9018e1742a07c29d062125564aa963512b658c44a4858100e258c44a485b300da01a48908f5d281e41dab1ac9552c62252431093870f4e42843d786770ef21ea48ab858b1d4e529c0cf805d12a258ce2d986212766147c2cc943d290a0f942ae81df01ce1b82b18c06b00da15c2b17c58b0b1225544a0962d8b3e58ae1ad93b8a96b1304a5a49118c4e2442984c27b26114c9604e9324ac531304a3f43658b520d92458c5a511614d5e06c93569f73035c7dc56078b4e581aa18c0ff11f504c6030813087a308c4a1843cf87a2194c1e750d58ab243549fb5627a22a07cab12c2b3055a0342b11c7690a7d58868c283729f330ebc7cc561f851e4d129dec1c90629471e8e385ea9c0b3b6470281491e711eee3dd93bcac3b1344897561b819603342e856198c16183408855a7817e030418295a6ac2b03a405143538a560d4c2a156118ace1852b07c1c72511582620a843aac0f14b41018544abd706240c28101263552e6abc94b91975579629695aaabc700cc0b4959eabb713442cd55b5abc65372acec49b182941b6ace8b46a00340046e3906d1b45536631b94d8ab67020c04282f4ab57167c2a2558ba7da17c2a61c0872985560e0d982f0aa47033ca91556f85f2429aab0c05b0a8545960659164aaab4fb492b5523817a0aea9d3c61103ce4e9a950c02d2541540e3a692e0a9870c940194da9a9863a8c6d4814d1d2953ee54b821918d9539615a8270a98737246dd81531e1937260a381491b91215e05c8856a847508c991540d852e089a9b2c29b0ba940a625994c318d12cce5998dd3281a3ea27f1c10b0c292cce59993649e6b17542f84e119b7e116c7084dfb9e6a116c8144deb9bf63f8c1208dea9bf708dc11c8dfaa9ab0a6411350a58c3e4292125c285049519f630f867ca973135464953d5a9ca4f52a47cb690b722d9a599c23b045e378a1e9cb3307a5522e7049021046a3fdaa40c4c7212a00cc08f844aa7cb02749cb53d598a6136c62f537389aa134455153659fba50346f9533780b204a237ec6fd0f814cae261923ca653040c08286149637187c58d529da53a3f7411c8df2a64b13241ea5317904e160c4a452e38202061294ec2370482378a2abc5570ce1493ea818dcaa28b0c049275115898619521e9c3d317b12cce24c8b32962b126458a409583e6130c0098487222a0252867d215153d428e1fa83948973126425c4b3389262f2a58ac49318a10e861d090ce961f321c2468cb087a712345f340958026121c0f984c3012a168448785130a16181c0df930502de0f4c1d0d29d0742436204ac013090e07cc8948095002612645784adf8b12294a335c49909262c5225cc49318b102565808013090e07cc04a84b90986182c306932b089512e62439324812b2bf425c851903e6130c599947f296a183431981bf099a4d9485184f302de033c1f883cf060a0d641a582ef21b6091c0eb80950a322b7c20a866b15fd2b7e59d95fd15c5025659095fd15bd004e0f98095161e004a7b3c63108360e6c26d8b2327ca12da587c4a910e307cc2d5c4c32229004e04a85ab002607cc261861310e21124225863b05c20b24090835505960d3486d83a520a22c3c2eb851320ae05b40bc922507b63d9c7388f39262e036c1d886bd0e6a1022587c61b09862c3a597c48124b611ea44ac395007f4c34865401390e202540f993290b56130c99b81f30c36243c26186550bae4d9431d84f525c606fc44a82e1165e4c14a3284511db2523c79c816f084645141ae80f909e6415c0308e710752436c82383d900f2036c01f905103ae0c7c009840ca6bb1dec1e25337a7164cae44a8512a653025430d81f309862c3c438809503e644a626183550dfe114421184c30a26142c0bc90d9079d21c604a84a903e5197e12391288b57025430d81f30986197c2d5890f2652184c30682c90896048499282e110e22c4ca91905116ae0e6c59e5329960207cc32f809509864ca4a32843f08a14ca60f9889525c707cc26185128b5716ac5804895837e05b498245ab8cbe16ac30693248b5707cc04a84c3247a197c2d590a3112a144a957d337215544a61cc859ca17702ec05c8304a14707cc98290bb037e4f1a44ac16d11291c7e28c85968cbf07cc04a84ab1601025689492e30bae197c0f980950c3e2c7c59c9493099a4abc1629329082a18f485187a90f4e1d3c97e879f214212dc19e833b0a2e44e4143871ea653162452852af8c3e4abc59c52e38cbe07cc8948095163e187c5aa85850c7a1ea439c874f16724b6620a84370226071c261818302c24dcc9e34b2389b62c8a962c4150826324232fc51903e644a40e380950986187c32f92c52bca5552962c519240a56ca32fc61f0a32197a4a1c2f9128547ee09c8f38a2530254578952515e944261468304930b261417750938b1229f27acc41508262f6a5a4c5b126624ef2591c41b22112146315939c812b02545a481f309862c8c4288b0096470b145808b2316ae07cc0e384c30a322c6c59e84b30ce217fc39b8755086e044c0c1816126e6524a5a4c1f30c1a554a5a2c2dd0c912d0e0e384c328fd2cce2579324961f))))) (q (q (q (ReplayFast.packedGroup 6 0x161c679404180821b149ab539fa73e034272ec2351cb941d614d85d09e7341d40ac814d1e711f1eac781590f8d563e6ec814f1b6552f60168122a94f16244d25329a652048a93bc4bf24ed472e8e582a2a94308e42aa8662a8df0a0c38d5309836205128a8c27b22a24c2236ec1db0db951b60a38e34a88301f413a9152a06b3fb416a9034a877013410582072853169c2a1542781de068c0e9541983d60a448b8540f81fe46a409f53a1a922013405d90caa6c751b4991c1a303054c5e0258128a61f0fbc19583848eff154c9fc86d30efe163a966d2a706e64ac60058011041948ee11f8d9ea3d30c94ae851cf87da0f8427f51bb80c2018c16d45b78b6e135c32c519581fe050a586c29904552c2e0d78144960b1ce4a464b038c4247a256ed195160a2b745898a430b0616242c58b0d16162c44aa5833706b6256c5815195a32a290a8cfc3db0811465656e8b130b0616242c58b0d16162c441c086370a52552c8ca8b1c95bb2b748908b04a32b0d7c8ca8572961318d4250911695bb290c56e91bb1612467cad68b02a377554c8cf8b03082618243198b0d0afa16045858b110b3e208c2a2833703ee046c163958f05a5467e52184ad244e191c586860b0c1215f487b8b0aa33312fc966518b8c4216e432c5177a6c6197242cc5b110b24e22897d0a7225e52128a5c5b126721c7c1d785e0a25f0be4a07509fa12a11227a5c3df033e582a792c7790f853ba62d6950e9c2310a4240484ba94e462c4254e0f8b62187c28f91a5214e493c3d487af033e455c3bc86770ab60194b194dfb81ce0f7c8a9485b8a321db43c3885b0a7536f62d8956f062a0a74a42498580b6530a4bcc75f0f7e13fc2ec865892b7122c4c2495180d2567c0838032929315642a9904a928309dca3749338ed21ce429f82d1087519d63158675225d2486178860705e6021485c85a92221245e0b9816a9227017c8e74905875e515a479c385006208a2451c3dd08b24922449c08505220342445c3e3063e0dc2441c1071b79213e0ce923a8f8f053478d446981be01ca062c4cd0a0101c603884690f8e46ec06247c986b6169c9dc40c98e1e0d1a062c4870f9650543d390a10192031427887c9090e1f2c06480c509e201b403584d50cfa41247fa85ad129215c444947c980d613543e491988f8f11a40388487114244d43d390a1109e241433e85ad2a1e245c965891288d311a43e589330f8e04e406480c509e21f2c03488f305c63cea3e3c89912661f2a2abc6290cea4662234c921123101c606480c509e21f2c482807108d224643e385568f9325047fa47c79106126c6fd4557893652ea234c905019203142788469019203142788e0f00e21f2c05b806b00d2155c24890071ea605347cf81d3061a50ec816455780da01a479d905f08b24122234c7cb091e01a47a98e0f029a1f2c2478629233d017602e84690c761aea234c7cb08d2126c23480c9018a1f1c27785568f8f12443e5446980ba11a435d45578c3a246431b932312f2127c2ab46bb8f9622ec038863509aa2282234c05d0042005431d8469099a1aec4509323093e0b8409487c68d77017423487cb099e228a10dc21b0ab911a6234805d016e03140e9863b00d6008400a82e11c02084c09488a10c6e22bc24f89491fe511a602e80b7018a074c31d80c900d2019c22984f105c204ce79d8f4b1c0d017670880c908d2031427889510f96222c31d861d00ba04cc3e48641297619f43d882870ec6140427f81b703720f8435087190c7215341ba82e3283104ce31d861d213e52ec33e87a7050e1d0c35d8b2302651aee034895b110d04ce84f87a70e86106c958845f02661aea708c88b09361f2a6fdc06b00d2401c16a8f5292b70b8c9d0495585f252ea4a8c46912091176209845c92931564a50494180d20b5479d493389aa01c2496c11b1d2924860388905920a1f2a445c4690f96222c038890589aa1344482488b88d20324062806b00d2246417189211e4613c4445492185c620f4234806900ce2484493cdb904723cf2490c9190272226248dc35b104523ce26a891888d311a4462c0c9018a127c46248e7892a467a234c0c9018a11a4462c4ef264511a631b86350c3a11a446289790aaf226416387cb11fe01b40358021002a04a449c811b09a2215420a8ec11dd2155c39b48c58c3a121c3e586410c6a18dc47988e71236583430e84870c821ea439c86090c02238c499811b297a0cdc411890f12420cf4462491b8042005409580c5016e0734484c2e3042523ce479951f124d239e3e5857f0c3a121c32087a721421ebc33b87790f52455c02e914b1d4e067c26896331259229e24f9428911701b40358fed08b63fd2413d30f00e51f2e413888b0f96256c890890900e201b403580690272239c9148647284e229c22a8f2491cf1f2c4ad91211212222c09c806b00d2019c010801511ce04a408d8e991d1e08e46cc48a78f96256c03580690c66509c79186451e4d216ead281f7048e09aa3e5c7cb262e25544a0885b1236133492785ad2a1e229a48dc7cb12921884991849f11ce547c48d49418f964c5c4a486210c7e1e9c85080c9018e01b4034890912a217542dc92bf1eba116c83b47cb92aa1f2c2c4962f1282239c6fe8529104651044848337130b44d48a087a88f97175c3e580c700da01ac034806700ba) (ReplayFast.packedGroup 6 0x205e00f858b102d1ece3d981c71076223c00b802702461f8c466c4bf09524bd2447c01f0c760b8c05a80172196009c3d981c70246368cacd830b1d9609043e9483b92be20ec3d981c7003e16143f9483b907625aa3d9c973017e02d40e981cd12be007c06180c101020214ad9959b058a183430882f9061613bc9c68269129a49d40fb85d1119a044c2b7820f05a6187c37786f70df21ecc16b91350936223a4b9c0bf016a07cc0e6495f817e02d44af81d3039a4dbc0f9495f92be25cc40b801f0b1222b24c4c4a928c925ce0e3895f003e1f4c2c487f292bf167c4af959b061617ca4afc59f0c3202fc05a9115039520ee41d801e917f15bc563401f803e24f400f88bf003e20144b9895f1bbe45f49b7898d010a566c18593b1131243fc46d4ddf803e21d24c1c39b2bde12da420c08701020d5c1e7401f9082030c015801f22420e12468c23904823aea00fc8410186007c04380810056009c00b80850052020c49293a30f3a48a417a959f070e04a43088309060e0f3c0c087e127221f8c103854711a124963198b4491a3234449249739082030c0158973094a2bec1c2497d8c2656ca1eac35507a925de2d490b892e722fc9c2880492cb1834308856c92b300dc3de484192b221044b9896505b925ce05f80c112ca021404183050c92183417b4965803e02fc06180b501824e7c00b80850052020cacd82f50c1a1924183830922fa4e4410387d3125708e4120823f1f4d210606180c1017e007c05a80850106201445f938503e60bd49b7939f125621044c649599bce2594acd80c1017e0214041830505ea2564306897d0c920c248be87f692cb03040149171010a020c49582f492b3030406185d50052089c70985551bbd253604080850b4e09b2495c60d28e1249604080830302021c7588ee10a6e1fca468c081266a234246cce2d0a6e38e2468c08701020f3c46848cd8b962332468ce3f2c5e3b8a466c8d1124a23342bc88d8924b021c4928959130641f449b49258af225144b290ff124923464bb894d12e624ac87f88d09bcf02d400b90ca9bbf030406185d5018200a411380871bce02146ef8def0aa225ca6efcddf0b2637bab26c0c3017e13ca709ce130aa637927c3cf8705a555c62d28542aacb168c91e54ab93ca4e044c95427aaca4f229ecc35507ad45be2d383672955350e07680a09a171864a1c48ed8c3223b2684d203062d340e30395b299fb038406f8d5c99f747b42b74cf7aafe2cfa478d16f154923b613082088d2723b40aa8d3b090e23b434984992c9a126c0ab815511e2044c3278cf724164824077967119f659acb2c965527b2072c0678cfd2c4a09c267ec61928a133ee30c861b18d607f454b4cf782ae23b4687469382ae05540a581130c32185c30d96512cde046cb348aa118f607f408c942719ee070c3498d6f061a33ec6858cff0412016c105803103ca4ec41b44cfba19648240278d4299ef194467e81888d270cdc30d86170c3231ec55081fd2ce2341c67f8309061a3424349816f238233ecab88d028d27341413c861b0c2e19443278cf701b2022c34986eb190a0f5c63482a721fe307ab38d2091a91509e30b82e71a5e34e4a138d06acdf044cb35565182365942b35c6172cd659b61738d6eacd7071cb078cfda41633f2b34c6170c36046c639551bac4a546ab33c6510a152c0e1688b02ac9b186cb2688deaccb071c286515fa2be14e29ecc65127b20342b2cc61b2cb212644fc566383b2598613b821eacbf1c44385565da18a222ab2dc3c306d1596630b8a14acaf033432790d2acab180430281a7034611fa9ecc4e527b1594e24d8c6caca3185c30d8a06ac9f046c50348f18226194430d88f0ac9b1804302806900da120263aca370af228f2481cfbd0bd523b6476811b0c2e186cb268c5c91db121c08d88ec91e349d43f148ed8c32180c30086170c36193c3029655120623c463d88ed0b06162c63a964f2ca231e2481c6030c02185c30d864f0c0a15f42c48587190223fc4819653190d595630c86030c02185c30d864f0c0a207c54c8821154216142bd8a9f1536594e1c09651890215b423d81b107f2172406885f301e20e52b27c6190c360e0463a564d8c32186c62a85891525592e28b8621242945460739150aa530e04a94510da21a233aafbc62f2bed592658694790bd9591e7fb8f3d05aa40ea999c51f0b5e15fc9995645834247c2b21c29d10b549ce30d927286630cc41d552fda5fa526ab20c25105e9587e2d38270ab07169c2a24fe581de07321b0c4c506c211227dec3f92c3d3ebe0d695828aeb3ebc2ba8dda9f5f3ebc11a82311f793ebe7d7823b1fc93f9e140827d04ea3f9a0ddc4fb0375119623293e6ac7f078c94d4dcb89a2372a87ec623099e43f28cec629233a1972b0ac4c302d5427e263909e80930124b0a563d80b21122b1dc41b26fd58e62d88598ac6f18949c3507587f241d2b1ac5a50a9558ce263844eac6332ac2468c80a1c70c6c2aa828321c521761f5885cac5f0ecc56e560d81aa01cab05c19101ca1a827dacfb51f8e40841178ff69f6b3ed411e82331fb93ed67da82371f51563e2628450a1ab0fac0ec831b21a92b1e563958f159a2b642bc8ad2958f582cb068acb0afe2b1a573c1fd15cd58362bd858515a1582e2c185890b163392ac7d58f19da1604673558f8afa)) (q (ReplayFast.packedGroup 6 0x7c7de8e43051e0c6c07783dd1a220c34160944f0346389c22d83710e261c3448283c51c7916369218e41071a38e418d8e47054e154498585d91c661c5c901877d11b2163431d91bf1c69490e1b58487071e013c866523181ce177c206521f9c820e3471c521180fe38f41538e4707e60e9a8d0c22f0549467ea9e858e86630fc4198518d80fa4be2889c2371c8941f62ac83eb230a46441b9801127ed3e9e0738285046a21727c4c1a71c851c1e1758e3122ea1b4c3838f890b893bb62a9823722ea1b4c3838eed1f13164c785d0e71c793bb69218ee387c238fa745c5db046e3a2c03e807b1c620bac7144e8b84ee018c8c649378aa6000449b44739c7e153413b80011a221a5c1ee83e107be38ec7238e43077e38ac0a68e27036211ca000c001001249b21dfc54d034e0fd403685691c5e391413b8237003e3a2c0688e3f01de363c75883bf1c793ac603f83db0d2d11ce1c08472877f0e0407783f5247e0efc1cb4e8b9c8a15a4717823704ee153414a8e3100fa077c8ba820d0da61cd40d383f5070213c427a8e3f0bbe0f6c2078e3d07830eb41d143bf864657441df8d11078111ce0a084730212157a72ece5d1c691ede72282a78f6e1774073827b054d1ede2a885dd01ce0f7437486ed230a1cd498583750f6e103418c831f09aa0eb471e95d11c8539a61ee8e3e9cbb062c72e8e2b243e041c0a28e29032e38dc18490bb264d39760c6880b1c51395e7228233240638b2709c5d91c7d379e27e84f71ee5378624c849b18d5377e2378475227d371e7c48dc702a23c2a6e9c15102ae05647454dd19cc246849f04dcf823626ba6cbc41b130527b626483cc92f74cd4771492b92563bb41d98e3e92570ed41d78e3c91fb0384918896a911f00c40f795ab06d121be06d83b107b62086437808a902f0ad440b884113da194430c8617056a168c16f8d39111e23f41c693552412482c4af8dd11b9e20846a78d6907ae14dc11983b51511223e15a861705be27b469c91471a5e223c69180670d26116422b8d671ada069c1fa892a911f223c4bd49ed902e223c30d82b510824c5c4f64d5786364c2a4f6c2b50c2e0b7c69188171082223c2d181471a5e27b40aa88fc9a2b186490849ed836a19448e28d5724160e346e78d6d0a1e34546b4818907ae0ed427d89ec9aaf185c173497b8c364c5a486c3dd28bd205e30b82b505ce205c12b888f0c360adc15782b512f6365c468890d029234ba486cd570102017c90981a307b2072c0b78d691a6a0c1407080fb1219371600d80a09b2f05e46cb497b902e223c30d82b51a7253d40a988d092e70b4469148179b8a038440b803b0c2e0ad41738dd101161a3c3418073047e35ba40bc973056a205c6e8494580b60da240bcdc512e625ec12a88170c324dac4a2888f056e0abc15a85d71bbe374c1da8dcf8c2e373a6e9c0e10c2e186c3c7869505ce4c6c6e94ddf81c2186430b861b00b60da41d6878f0d2a0b9c99b8dd391a21cd40a484091a5e0f649094dd18c2e0b9c68a4dc5856a37126e7c2e71ac9371630b82e71ad1365e028812a931b015430c861b1319364e1d7896b0b263646396871d073d2636192965a92f70ad44af4973856a09844afc617292d251615a895f128925ae1d7919e92bf223c15a8617292e186c0a9931b11a1251630b82e71a7124de14282390d2d24ae30c82b70b4647cc8fa808126d9223e30b82b505ce223c49580e11ad124ae0108027126e47cc49580ff1a5e223c30c94771a8200ec15b82b5128a25360a68d38928b0f642eb927b03a6345427a808b1ad2497434a4937911e1864a3b8d41007624ac07f8d2f0042009c016861b055e03340a681271a724a040bc8d631a2a45c406a808b1a9e1a3c11882d523225172495c88f056a185c17388d11ad2038402f80f7004e194415b82af0292054c6978d39020e484c0d18d3507b2072c0c382571aae0c14486d1691ac523f630b93f091a3185c1738d22911f006415b82b5111d22e62458aa6911f432c420486fa3621022420c61705ce341a410c6172cd9205e018801d26e120064008fc71fee08c47044801900208e41198dd290033ea411f8de28ffb0bd40d582ee8fef046c50047f38fe61fdc6c982371b211fde11c82411cad1fce7348e5d1b2d1fbe94e948a8fcf4eac6e28dcc8fc308cc11c8ddc8fbf1f7c7b482391b811f7e11f82331b851f5e88987d71b5a08d476147d791a208dc6cf45758aea1f7c49587d70aea1f7c4958dd08fbf15d411e823f046637823ebc2371b9d0efe1df91e88fa7168c9ca47b38802140a1eac413091610da00fc01f07aa020404187d303021eca3e9c3d5004e005c40047b38fbe4dbc3eb401f87aa007c0408027002e020c3d9858b0fc204a40c087d28fc3007c3d9857f10421fcc40b8027002e048c3f687fd0fee421c466835b0fc21fbc9dc839b0802194c4bd90bf0fcd20b61ad93071ca91fce00f87b30b0a0f548be87f29043007c3d9858b105a1264410482d803e1ecc2c28027002e205c091882d0936124c4a2938b121920b6243882d25e6194c1ad80c300564ee41c2838e905b121c97a481787aa45f2400d17d02451ece1ea917d10010f564af88170f66021c040886f105a23f426283d4905b257c40b801f2a4a24da40bc7b3003e16142c5884110591ece3d9895f102e22e241dc35b217d) (q (ReplayFast.packedGroup 6 0x38bc0c58e4504721a5c14193f71c6d1dfe71f84650f4201dc717818b0efe06840d28d8f1c5238dc03d828323a61a5a232c0e101ca11923d0c54d00ee38bc06680cb1c8a154c2ea8e4683df38fc03b8e2f00c6062c06680cb07ba1e8471381af035206c40d18e371c52390c715828300f603944828d8f23b2175c0f78e472cde15342e9566f8cc6474e11c8e4483df24140f78d8e920b38fc1ee87a11c4e06a4714807b031601dc7178063034638ac07281af1c6e0a0c34d91850362390c06680cb23b2175c9168e4108aa0dd4968854d0ba6391a276c4ed120a391a3d0ce3f07ba01dc7178063031659bc72087a11c5603948e9845b1c8606cc0d68e371c520a0c03d869b230a05346c7922d871a39149168e38a3a738fc3d08e2b01ca0f7403b8e2f00c6062cb398e37035638a403d967523a659d471f87a11c5659cc71b81b31c8613ec1ee80e500ee38bc066828504fa391c7188375230a1cbc20685d727e559d603b92f31c5d59ce71f87a11c560f7407280771c5e0a0c979800c8f4338fc1ee80771c5e1dfc0d081a7034a363c7148e431c6e038422d87a0acdf38fc1ee80771c5e11640a78e2b0efe06840d28d8f1c5238dc07087a0a7ef06940d793f6926f08e41428936a9e306c40d393f7a7ee389a909c6530be53e2607180df08cb38ac2c68d8e80ef119403b8d8e88cb3e240658d1103de53c4723822b2426159c232545f87be38fa7c4c0cb22e202e400d90cb1b1e517c715966f1f11517ea2f8e26acdf078c716803b03d638c403e966f031638ac0d28e3704fe38fc070967187be244ab36c3e92cd901de0659171017201dab37c0b9019645c400d81e32196363c716823f1c8913b605c80cb29e2363c865801b09da23668b88e2e89db3904a788d8f0b1a38ac0a78e270352060405c90cb009a38b40278e4511b208cc276899f2afa2682276d4f11b1e39042c68e2b029e389c0d48e2905063914031807b09f2062c066854d1c7e039427691d91c6659ae2eb8482920b06c472181af120953c6720932d02b2068c71541ef9c8a53c471581a303de4cb2a78c1591c8207be77185ad019659bc717966b1c4e45c4115921303de11b4a78566f84720a140c5966b1c4e068c71580dd126d59ae0a6966b1c5559b622d8374acd7069471b81a72cb559a6a488e2cacb7195c7215659a83201f47184eed80da007c0689313052e0a347188e2f1dda38cab2ac28504720f641fa83ef1c8638fc71e80e11d621364206565181c2244aaf7d0cb1b1d4ff691f80f4a78b07ac7188453006200a401182811c8e49f48688e4308b638ec2b4931187ee0e1293ec27528ba38ca921d4191c61487e1f88e42a42745c40168142a423497411f91478f3238b26e8c0f32425224e18f83728b1b3744449858d1c7537464498e3b1c8a482471692111c7d224e3bf8e4511264824716823d26aa38ca449ce450efe019c0778dd11c86069c00f83f501a20a6472391ed1c66176c449920904d217c45294dd1a28e37428dfc6571c8d451e3bf926d108d3746723877f2622241632b8e368eff38bc72280ef120a391c6e88e332406432c716804f04662364709877e9ba3451c71d8e450bb608dc90483891c5a23643bf49059c5e39146e88e33046e451c71d927d24120e2446c82691c7e24142ef854b0b3e294a8a3ce45046e16362c692431c81163672292091c7e0e2c716858d1c7537467228dd11c7e0e2c8df8e3a9ba338bc72080671c8a007c7de8e43051e451c71384571c7e46fc71d83f724fa4a049938e311c6e06840ef82d51ba238a22c6c58d2486487a988c29727fa433293ec3f701de019c04293c5052a38dc06892130506069c0d08e271c860b54988927d0d4e456caf781d9043a08cc722527da4fa58be1c58e40abdf482471655638bb63912a9ec2991c8e033c06586571f1713cc721400d8336018416a80070d3645ec8c8800d0445001e00380091f15525e229854d070238ec03291d2a3bb17748ee424b87ce092aa45c5df1c7d51c60a68e269fc705040848fe2a2c34584039545f829a363a8f5d1eb09e1517607894579b1e514e07993f7829a38aa9f8c14d27c304fc713529d88a6116c94e5285833a06640c98e271c524a1471553ab8a9a0dd29cace450bbe0a7406981b501ea4dc47139453283205147148e2f00f60634031827723b24e1623b8e42a3b30f7c8ec537181de4dbe715936d8716053c720532780ce03c40684883a512220a985c07d04fe1a6a1dfc0ab015e0f741ed83df07c238ec71e8e431c8e021c9878fbd077e38ca983d1c51c814be60d88140a5eb0dcc979c5551c894b7601d925ca53b0504713527587c2391a936c1e31c5a467c03b49059c5a38cc1348904a33f07bc0f581f701e238cc13483891c8a151c46c8905847a2932386c1a5289d163e1868e348b1b0c6c1ee801f0b1a46fc29b8e3301ce177c8cf85551c5e0a642c783710e1a0fcc71e896b25ba2412386c0ef00ce484c0688e27034e558a2c7c537008e0c6c389870d120a515c71e83ad0b1d484611f823d1b1e46fc719458f8e321a2438b877d24ba363c2c691bf07e638cc2ef92110b1d49760708072a423154472385551c5e0a6403587190d12461400f83dd00ca039c94592111b1e03bc068818b034a1a6c13c8e36a33f467c1b951bf9c6a490c720838d1c72480c716858d00ce) (ReplayFast.packedGroup 6 0x49d209dc27d23a604ec0394221846a4fdc09dc0030439043617b8e27005e01dc68886e31c6e04ec05480af033a063c0ca86a31c8638ac7148e330b1a04340878d8f0ac638bc11a916b070a08842af93211127224c723516b85ee1b4e233932c84431a8c719827d005e01dc68883850a9a157c1108e470da6177439a91ea8ac70a5c2b1413b8dc638dc17b8e2704fa03dc0178021004e04ec2298f8b070a363c2a6932d029a0e1c7158e391c7e3914940803d08ca0efc8b546e385ee389c13e80f7005e00840cd86e308a60e142a68f8b1b1e4cb40a683871c5638e471f8e45077e00f423286a322d71ee47198e2f0bbe09042b489130be220e23dcc23900021ee27c5c58d26dd1a8e17b8e2700c209f407b802f1f160a2c14682891c5e38dc718819b00fa1a8cb3c869a8d4b1a949ed4f8b85ee389c010802700ee1b7e068932728ad158e013802100ee034417b8e27005a34440ce818f032a390c7158e29252204342b1822687c70f8c71986df1c5e0a2cb0846df9f160bdc71382d503be0f8c719819b00fa018413e80f7005e008401380770d461b7c34d824d0b7e391c14787a128ae03421f1c2f71c4e066c03e806104fa03dc01790e71c7a0f8c71782d51f161a8c34d83db1c7d3e2e1fa83f7237e390a351c6a3232204ec91a93da87c709f417b8e27033601841f1935b0eb600b44238e47126e15348738e451c7a176c2c985c4926f00b411443e3926e0a641f14eeda516391249bc02d0cd3089c2b483e39dc6391a17bc27d01ee00bc0838e2900f60f8c77682f71c8e0a3c14c8e331c5e3e240318669126e38ecb3d8e4327a238f498c83e522d524de1f182f71c8e0a647178937052a38c40ef827d003202ec1478e331f164bcc10f4f8b846a57ba49bc3e305ee391c14c8e2f00c6041c714828f1c663e2477680cf00f609f401791912d0a1a6a334c3e305ee391c14c8e2f052a38c41478e331f120a6c71b80cf020e38a408581091a2215342af8e3b1c8a08dcb4342f787c619a47198107051a0a2408482f68cd3042c084802d1a2224dc71786691c76158c1144669926e38bc7c48f8b1b1e50940838e290212042c13e802d0cd208a2a12c2411c893e2e1f180bb24b124de8898f891dda0f8c0838e2900f609f47c58e4307da24dc6c796770b1a38ac0318f890d3e1bac8c68e310526509471b50ed8f6e38fa49bceed126e39127c5cee300c63e2477681071c5201ec13e869f0dd63e2c71b90ed1b1e16347159425aac61e8a876ceed00c6041c714807b04fa1a6c1f180cf005e43b483e8e3aa1db11dc1c2854d0d2d3e2e7c48e8b1c893bb61f180cf0176041c714827d0042009c0548199031a065c7218e2b1c6e43442c69281052e391c6c78e331c5e08d4776885d1c753bb603b88939dda39121f1c3e31c7a224ca564e5d8b1a21746c743e3a84a391c1f38027004201dc44980d101a658447178063020e38a403d810904fa03dc1f18e3b1f1643b472e8e429f17509472383e7004e008403b889301a2034cb088e2f020e38a413e80f72cfe3e2a1f1d4251c8e5844717855907c5509644996751c6e042c084802f1a224d942a6855f1c765a0c1f1d425004e008403b889301a2034cb088e2f020e38a413e83e3259a0634715858d0cc6363ab3fc06300f63972a12c0271126584471796811c89224e08381092cf2224c17a4e5d833202cc35c9318912739741ec96111c5e018c0838e2900f609f468880b30d361ae48c2967f1c8e224c1f78e3b0ab25a2418d8e39005e00b412983a90b525092b44c3d906e5224e0838e2900f609f41ec96111c5e018c05986b92cfe391c34d918501ee38f498c8e4307ea38ec2ac8892acff03dc1fc83f32cfe390ab43c19704fa00bc8c6968587c65a0e1d58e3cad0301dc11b82391c664c9c6c7567fa63238f2b3ed3d11c7959ee23b9310acf3119471f565b88ee596ab3bc5531c8959d608382f90ad7042417845638ac615ac30a46699a224bd472383eb0a9a01ec72e8668ace700b4113427d84fa09ccb08c02d22e14bd62b0961084fb09cc0108027005a01dc717828504ee09f47238e331c624bd412991f30ba14bd671782851c8e0fcc71e83f71c760c7c1fc8e4304fa38c41418e37016203dc1758e2926321adc8c292f4acdf01dc0a04d9187c238f449589050b260c746c851d983264762b2ac553050a08e410f86d30e6a5952b17c5931c6153c61f082870d3551c61f5855906e54fde11a8468914738ec45185511c89228e71d831b07ba0dcc8c2872f0f4a1764722458f9c7238ec18d83dd00ca021c232807707e2228c723858f1c560e4c03380f1264e47b48fa828d1c5e38c471b855903225884985458f80ee163407983910a0e163c0e948a387e201dc147932707250f0638c8e39078238ec1ee88a32492389c22984552612390a9b6d2311c890f0627e84651c8a177c1e0490588ca38f449583db080d1e861fb8077051e4c9c00f8e448eff0a6c276c07703df0c1c18241b180ee09cc13d93271c6501de71f807707be390c0d894f11b1d06c60f78e3b2c5e38fc03b83df1c8606c471381a7029e38aa1e0c3c1081d01de3bf8e2b00ee363c2768e37035e1e8471344ed80ee363c3bf8e2b03de38ec3d08e27071606c42768e428f4307bc9b68e3a80ef1dfc715807700f638a40d4947080ef38fc23287a100ee)))) (q (q (ReplayFast.packedGroup 6 0x3c48fa8e3122ea1b2c8c481df049a16fcb3c918c8d0b163471580070f46464c71b456384ee0f742aa92310e5e46148c8924688e70fcc14793268853001cb3743e39c5601dc0c9818d1c8638a41f8888309d50dde2c68e2b000e13ec27e93071c850bde1ee922a8527163471583dd07f2390c27d936c84fb38ec717827708ca0f643db8e4707f2390c94292f3259907ae72383f91c86075c032846507b207ac71892850dc1088e71985df1f120fdc1f78e471c7a089c0f181eb1c5a38c411e918e83df51e41fa8d111c6607bc1c28ddf045107be232803106320c8c1958e391c7a0f6c11694d51c62391c2ee8d928277001c03b813f2659044611a8f8908e502ae00380772cb60502006c19326a5001e01780ab1c76001c1ec9684800f001c0888e2a800f02ac71d83771c5e009c010800d1c8e001c7218fbd1c6604ec2c68d8f25e6250209dc00d1c8e0ddc71780071c86008401381111c5616347de8d8f046a38ca088c00d1c8e1a14b3c83771c5e02ac71d82f71c4e018413e818f029a1a6c6c7814f230a158a006c2f71c4e00641118e33001a38ac0a690eb1b1d003609d81ef000e390c01082231c66044417b8e2706ee38bcb3c827d015638ec2ac800d1c6e009c2c69345061603cc6c783f12a460b0496882311c7a175c38b8e2d0eb60954b1785c4827702ac71d83771c5e1564b3c811105ee389c13e813b031e39747154223815638ec1bb8e2f0ab259e408882f71c4e09f4889813b031e38ac2c68d8f1f4e38fa0f7c11106ee38bc0558e3b05ee389c13e967903de391c2ac800d1c6e0a3434b41ef82220ddc71782f71c4e09f407b829b052a38dc718819b05aa47fa088d679015638ec17b8e2708b2390422983771c5e001c7218021004e04440c7819b1c5638dc2c6850703de363c72382231c7e3e9c719934506164fba111c0cf247d04461bb8e2f015638ec1118e3702220a34149829b1c6638c4723807d03be156488993fa82230ddc7178e35044638dc0558e3b00ee4bcc08891130d4504461bb8e2f022238a413e918d0219088e0558e3b05ee389c1bb8e2f05aa0f8c723868525e60bdc713827d00c21a6c8c8918506ee38bc05582231c750f8e1bb8e2f015638ec17b8e2700c209f42ac8429000e390c017807f21b238f21bbd611126e0a44718807d04fa0a2c7198f8905ee389c14b8e370336525ca9e41ef87f248fa003c02d000e38bc8b98e37000e38bc17b80ab099a0444714810f005a08a48b8941b2a79001e17b8e27000e0b540f78e36800f02ac71d83e31c8e156417b8e27033a116c13e80f72cf2001c8bd41ef86ee38cc0558e3b07c6391c2ac86a500ee07bc71a46a5815638ec17b8e2701ee0a241468e311c6e0b54352884e87c70ddc71982f71c4e06740558e3b08b60444714827d01ee01dcb3c868522f60f8c16a8e2b1c6e0c2c079816903951a16017807f2cf90f8e1bb8e332cf20bdc713819d015638ec22d827d01ee45eca3682d50efe38da1bbc2f71c4e06740558e3b00c209f47c483771b1e163471583e30d42053c38c8563a45a39021f1c07d1c62044471480ab1c760bdc71380f705d638dc16a884f0e024a3a1bbcf8905ee389c0ce80ab1c76116c13e823525e604ee95392b106ed04460558e3b05ee389c030827d00f6065409d8e330ac63e242a6811123aa390a088c027027638cc1f1802100ee3e2434280d105ee058401780192912044209dc13b1c8e0bdc7138021004e01dc14796790dbe1a1609d8e4705ee389c0ca807b015638ec030827d07b20fcc1fc86a11c7a390c38c86a68ac704ec72382f71c4e065403d80ab1c76018413e8e331f121a1435087190ac60fcc1fc8e3d1c861a9e18f845b06e1158e03b813b1c8e38cc1f180270042158a342ce3307c604ec7238021004e01dc1ec8563a7da03421f1cf890276391c0558e3b005e033c14d8e372d0a0f8a09dc0ab1c761a5c342813b1c5e0bdc713828d1c6e0b54b3c85628d0b59e40558e3b0d0a1a5e8768e328d0b0bdc713813b1c5e158c71a82d509da38da2b1c0ab1c760fac17b8e27032a09f403d80610d421c6434f915b027638bc2ac822288531a7c350915b0e32088e9228222827700b409d84291f1251247194429827610a42b1829707c638da2b1c13b2ce510a60558e3b005a0faca6a8e4682230444214885687c70bdc713807b032a03dc13e80610d321ad4928413b85ee02ac0b0813b053258421e0c3f909e504eeb0c89650ada183c08840ab81560bdc713813505ee389c05583e31c5e38d416a8e370782363c2b1813b0a9a09f403b86850d2e1a8e0f78e328d2f0f046c785630276153413e8f89046a000434b4685851a0a4c7198e311f1208d48c643e3805a0894a0c91711c6638c414b8f8907c638da334c3812a79158e71f83db1e150f0617b8f8b1c4d04ee17b8e2702763e2c6c7413b81560bdc713814d1c6a38ac49b8e2f05aa480471b410d85d638c2055c2f71c4e018413e80f701560f641fa83ef07ee390c71e8e3f1c8e067403f84650d4245ec39a84571c820e1c71c8e450bb225aa055c2f7021a437434283c11b1e02ac717813b1c664cb41c38eed1c7104ee01686a3051619a2055c3c11b1e043486e86850d4e456c13e8221027638cc05586a28783043435487350b1a0e241c58e2b1c7e38e472084fd120a0f0471986a30f42) (q (ReplayFast.packedGroup 6 0x4fc471541df8462076401d925d04021b1c34340ab8156153415480ab003e01dc2a985551c8e38ec14791e4821b00ec8b040ab9c6a02ac08680c709d904360d88d8f00d638bc11c806d1c7659e471b82831cd2198a055c1b11b1e02ac11c823f228e38ba055c27d1c8e007c0d88d8f00ee077c1498e2f0ae20a1408680d12cf20a3471b80ab1c4e066c16a8ee30f710a4e0ef801f00ee47b41bf8e3b1c7e1194149914683bf077c154d4791c5d0a9689f8226852706c46c7803b07b2001c03b929700e638f433f83f10e22390c94e837483bf09f4723801f0362363c03b8285021a47d40688e312cf20a348ba8e3722da19fc0ef8e3b07d6198a0efc1b11b1e01cc01e80ab1c720e1c996410d850a06c46c783d92cf2198c71d83f507de38fc7218e3d0bb23ac4b2a8199033e077c714810d1c6d09f600f8077051e034471f81b11b1e0fcc71e83f71c76478438c8689230a01fc1fc8e4307b21194147827d1c5e48440d88d8f0076451a13ec1b11b1e001c03b934f1c6e4fc4182830b1c5506c6197854d055206c42c78e32836338fc154832f0a9a0a9471d81b11c8e391400f806700ee0f742ef827d053203441f982931c7a1cbc18f96208553391405d80f11c661a5c71782a9047a59a2154c32f0362391c34b8e2f0ace158472280f11c6638fc1528e3b07ba153403b8d110552389c1bb92310e5e46141ba84531fc50aa634b8e2f1c8a03c47198e3f0bbe0a9471d83dd01a60cbc2a680650b1a38ac0338007031e0aa4918872f0e661cac8c286eb06e60bdc1ba87a300160c7c71c8e370e3638f402793c529850aa619781b11c8e38fc0788e3301a615341528e3b1c8a163471584f509f6390c154827928d238da154c18f07ba019415487110e36002c1b942a98bbe1b941544697854a38ec7228e3f07ba03c471980d3017a02ec197854d003e1634715968104ee1a8c2b1432f854a38ec722801f0b1a38ac1978e2f0aaa1a5c05d80bd01a603c4b408e331c7e158c13b83dd0d470ddc78792cc8d2f0a9471d8e45065e38bc2aa81b11c8e007c2c68e2b00ce01dc34b827d1c660a3c2398e3f01a238f41ee83f9063e390c1b990c30f4909f671782a51c8a007c0338077046e1a8c068827d1c7d1a8e7228237054a38ec2aa81b11c8e16347158295053638c471b917521c21e8a34bc2a51c7639141978e2f0aaa163ca458e328b1f0a9471d81b11c8e391400f858d1c56019c03b828f08e638fc0688e3d08ca0f741fc831f1c860dcc27d91850e5e101c99a83e3809e432a197c1b1161a391a152c1b11c8e0a942c783e31c5a0cbc717919f29a90cbe72281b11c8e1e847198e3f0bbe0f8c716832f0e661bac7c4827723410f8e2c78e450362391c3d08e33054a38fc2ef80bb26b238bc11b832f0e661bac1f1432f8b1e39140d88e470f4238cc1528e3f0bbe3e242c68e2b065e4c449b887a50d0b4e14713458f9c8a06c472387a11c6638fc2ef8f89003e019c003854d0ad238bc13b82370b1e1ba437691910e6a087c0eb81d91c5a01342dfc033065f0c8c195832f1c71163e2c78e310362391c3d08e331c8a15a47178237054a38fc2ef858d1c5601dc3d193951c6d163e0d88e470f4238cc72285691c5e08dc2a682a51c7e177c8ba91910dd20f8e34293711c4d0a960d88e470f4238cc1fb8e45003e1634715806700ee03441398299052a0a6c7178e311c6e08dc0ef82a50a9a087c8c886e929161e8a152c58d1c5606c4723829b1c6e064414a8e3100fa1e847198e45053238bc11b806304e63e2471f85df0f461ba437291910e3647dc1ed83df05aa38f47218e27065659ea0d8ce45003e019c00381b10a9a154c2a88e2f1c7608b47188e3f08ca0f842ec82a51c5a01340f1803306320c8c1958e391b2638f2152ce450362154471d85531c5e153415280bb233e089a152ce45036215342a88e3b1c7e17641f084650aa638bc1168e310502007c2c68e2b00ee0e241c58e391c8213f42068d910e660fbc37591ed1c6608f415241b1836238fa126c27b0d3506c60d88e41049a38ec72282a71c661764232858d1c560e3471c82f711464614721872f0b1e0cba0d8c5bf0fea093471d8e450bb211941f58065003e1634715890d0e5e1cd48c2837306ea0c7c229845508b238f47218e2707c60fc40d886a08b7f093471d8e45054e38cc07885d908ca0fac2d6801f0b1a38ac03b857123da16fc71c838d1c822434397918506e60dd418f8455243e38f22dfc24d1c7616b42b88e45003e01dc1538e3301e247b42ec84650b1a38ac17b88a3230a390c39783f1065f25ac71e424d849a0dfc1268e451c7e17642c68e2b07ea390c27d832f19b20e2c288432f8b5a093471f858d1c560fd472184fb065e550c2d18b40865f55d4287424d9c8a007c0338007049a16fc7198237047a38bc716804d03c600cc191832f287516fe1268e45003e01dc07891ed1cae38ba126ce45003e01dc1268e2f0b7e38cc07891ec8b7f0934717926d0b1a38ac8b98e37032238fc1f08e450bb60a742d68e3f0be220e441a9150849b391400f81b10b1a38ac12680af0322063471b8e291c261c1a126ce45003e06c42c68e2b049a38cc7c485db0b7e1e8c71b8ee31d1516fe0318e45003e019c00386e90dca4644952821f27f238f40eb8e2d06560134019424d9c8a007c0d8806700ee) (ReplayFast.packedGroup 6 0x3e042ed8f9c9d63177c2ec8f849d171264ace4e6984d208b42ba4e5d99c2125c6434e5797a616e45ea427f850609fc7ed4e478b7219f2722d59b22211576313855c8ac708dc2b14e438c52557a04ac5330129004e29980129c8312a48944e3f846a4d42688c4bf1a2138f61ee924888e7095cad04087810e11ca71dc0372c1938e61f993f29c6b00ac71a4e378b465392372c1790dc91bb60b686ec86570caca714b238c522c8a125c063049537260a58dc89c6b005cad34e3389824812718c209041607949c64e2f81d64a7a716c057226503d613080f487cb0f941d784fb1ca62c1c3d64e2b8982144a714c03b047e4972713c59f0b8e0dfcaa84e23852e08aa709c33d092a4bf24f6c4b7073227b2702c4d5282d37be2d192729bbf25dc0f94dc7a79a369630586468cc3145c29186609b27089c9b0852d0a89364615c93008fc3168c15a87e129c9363e31994ed280e3c4414c94909aaf0e5c91b8394877f069c1df4d118956112a62ed3310c7d2e4e0898b92968f12fca4c447b870218dc210847a9683130cb324b298a2e57da586c49323f52616a06822d05dd25d64ba8cf30b7233d24bac5b10b6633c24a0cf8f1e7e0534705455d8a3e16e42ae47bb832606443dd493786ae208a481c9030be5245e07981d2921b120407f8b2e920b04e416d48fd84560a5c17748d98b0257e2451cf791e4605346f1434387360d0c2cb48938f2e1dacafb488387ba1022339c0650ce5213e24790b29073131c0c447e18412082c2d191c28f7311ac97647b7895204a23dac1b30f6a51a41fc92068f6b130ca3445e98bd219523d1c11b13ad1e861ab96348f330f7496640a581d602921d5c3ab079d1dfe2d895a48eb70e8c1c8473387ca4c7238bc18500a2060a383c05700a6061a380d20d26ca0bba376c101034205aa372c0eb0dc7014405046739aae0fac33946df8c52557c59489750f8a051c6d246dba5ae151a369c4010bc11b1e3b486f1279614ea35ec6bd201e3f641188e248d7b1f846f7823f1f611aa62d194c48d4f0cf429c46a58a5256da351c5f7086d1a5e1c094068d0b16a413846698b4617ca331c3810b7f128c23e458f805e0074091458d823628122b3cb59168e100458944bba88a12ec24c849b18a5158624c965289db021c1f893428977511464e9445092e3172232cc8d09aa32d2214d5f519710fbe70283ef1d22055c6dc43ef82a2052c6d143bfa1be13c21bbd54d0a3e54ea1b9cf5b1c46052478142ab856a0c42153c39b257a12ea14dcf391b8d0a561aa958e8523169c2a4427d8c12182c87b424d883657fa124c5891549088e17c90a48443180432a421d866e256a0f7d2030be507ae0de8171028a58620d8c5a903e505962d493e482770a6c9a34111824e400207ac0ed00a6028c85c91808157040448b407781c60932004c3df01b60ec425a81650d7a1ae43908691073a0014046400781ca4982000c0091c5e02ac7138007000249f492140099c6a001c1418e3704ee38cc18382dc800f02ac00080b70362363c0038e691c76002499083bf07be1b4c72140098362002407a8000801302ac713945d0001001e00380ab1c4e06c46c7814d1c6a480471540078156389c00081b11b1e001ca298e32800f000406981b11b1e017c0558e271c6e066c003869b23221c6c33f80091c5e0b5411040098362363c004803b1c5a078c00080bb22e100260558e271c6e066c0d88d8f00be000406980070e3619fc05d9491022238b2003ce370156389c00080bb016e001c03e807f001238c471e813b1c5a07944c28e3903d601dc33f916d03de524471741ef85aa08720f5c001017606c46c7823511b101de00081b11b1e001c03b803d264209f209dc0ab1c4e38dc0d88d8f0476596471782d5101d04460d88d8f047600040698072815f129c17340ab800e01dc09f400183de38ec00080ab07ea4a1472140ab800238fc0f78e3b00da07ac71780ab0362363c03b80af1c4e066c0ca819d1c6e38a47219313010643447188e470bba088c3da40af885202bc71b800103de38ec03680770222389c0ca819d1c52390c04190d1112504460f78e3b0362363c236813a815f00040f78e3b0336067c3424001849238c404280af03de38ec03680ab03d638bc13b81b11b1e08d47c4805f00ee044434d807f1c7a0fbc06882951c8e0a442a68000852307ac71796770fe9092605780ab03d638bc13b81b11b1e3e2402f807d0d3604460d88d8f015607ac71782351c7e1a0c01e8e3903de38ec1c3813a807b00f492e40af8362363c148932d049207bc71d84671c7e06c46c780af03de38ec05581eb1c5e0f6c71e8111261d0a460f78e3b000e01dc0a084770493517c7214223800e01dc09a93e083df38fc05581eb1c5e09dc0d88d8f046a3e241ee92f30cc507ae0f582991c8e02ac71f85dd07c20a44718807d052e38dc13980c100d63e240d88d8f044638b40f182490f6e38ec1538e430cd207ba153c1b11b1e017c003819f2ce21c6c01a872b0b7d09260d88d8f284a02aa111c03b0476076c039867f0db609220f5ce3f00d602ac14e80771c8a007c06882ab044638ec15381eb044d0aae72282ab06fe38ea155c54d0362363c05585df04823e241538e4707e638f48f087170dd60aaa055ce3301563912197c03d11f90aa61449410852750643cc826e84fb))) (q (ReplayFast.packedGroup 6 0x39b41d883af1cd539b681e83b51cd94036737904f076640fa7efc2e3230d3f3e0d784849f7b03b41604f4190164d8a0d5c1ab2b453cde08d8b369e43027c1e74f0f8392144a785c1f31355005600a90269baf00546eb4083802a020a716c0151c593c0e00a8f0e9d7700547854903802a240a36dc0150db513b600a84ec9d5700549eb4531802a14c209dc0150275398600a951a9c27005496b4e01802a536a6fec0152cad373600a909e9b430054ad74939802a4e7a493c0152c49246600a8fbc92130054af148ff802a530a473c0152289238e00a948091bf0054a4448c5802a567a453c015275d226600a9344912f00549404891802a47ca443c015254521fe00a92ce90fb00548684853802a443a421c01521a5034600a80d080670054019483d802a425241bc01521351dd68ab8774905f5134009481fa1920252406c5170c5a214a404c5191f9d1f662fc86a68f9f16a491e4539867a384c2fa85f7273614e23e5d39329351c360fe857d1fbd12f604e9325030e0e6425e421d8b52027413742138cee590c2f140af87364c0a038c02d2bd901b60d0816d039501a60ed808b235e3982033c30b0e190176079949c804703fc0a0401580463c0c00a4025ac021f02011c015224201c2010d3772a0d00560128071004a008c0108015118a04a2012c05d004a207c2549436804b008c0108015085a04a2011c0af00460b8c10981c70049008e17187cb00ba20f403880230936019c24f881f00da01a410981b5101a189486088e70f52133439c884280cf02bc034806707de0c346d4402580ba1f3a011c7d900ba02bc0368067004a00540118809072a0e4c354821d106e207c417820b06d21a143e7482f890e21f439f87b10c824f3c30e9409105d21f6243833728551f6602e883c816f123c87e406b9faa386c118900680bb02dc035805d114e01c2062c22f1a0102de03580b7018a06d43e5887f1132221c30f84d111cd031605b81b500d61f2c06288ff092e24e43ec8862818b01ac3e580b72182126c3d88763018a21f403840c5836a03143e5487d80d61f2c05b81b5093643043d8876310c61ea439c806d00d2238c421c84308221e0a09ac135033e4da2421c05d09091f9610c858128951f663af873910a902de010801502522422035c0af016e1aa40358067002a008c1718207100102de05b88990fb21f9444880af038e225c2c5806900ce210c17182130536403424384a912ee190c43f95d710f91f9626186190caa169c42144399d7636841188eaa816f0b8c035806900ce373425184a90fca02dc48c8139124e3c8a05bc4a90946121c035806900ce425c05b843902723c8c11c8db88fcb008400a85070252084a21cc487212e12a42518069016e049609c8f3c816f1ec435787a90e7213d4036806911be37f421c87e5024a3cdc16a80b68fcb04d479d819302b510e6057806900ce044c80081c70fc9049627a80af00d2019c010801508723b6c0928132816f02bc70080b70616406a6fec06d00d601a40338f231fda378c7fa8135029210e61f484389b9b02bc00a806900ce0fbc0108dcd053504960e381249b9b071c09148bb891a43d2457c5b9295d22868db8ecc913b36d41178db28fbf08c479047578fbe3dd46e682311efd138e8b6867f27ed10e689384e30eae46149248371082e10e243bc0a30301204e2d392728d0b027434246bb8b4e4caa10ec49f095201c2063c445266d02de036806b00d240d47a040af843a02bc06380b700d6019c40982c10fdd087643b88af11761aec00a8023041658b46fe954b113a087445048bb815e01ac0338801102521de35d88bb10ed47de28b95cea3eb12fc28548bb815e01ac9c788128d7722ec057864d0d761922330c5210cc102be8fb91ff23ea02bc45051ffa84601c28fdc23b1bd147de1738f0380ce12bc78151f588a601c28f6c0592bbd47ae308860d0c2615cca028964a3cb0d5cab851dda22e47563048546a3a7131c22851d18b5e420e84185e0a1ef182430584ad21ed473629681e30a89470e1d8878e942f285c26d8a0aa10b193c2f550318bb2177c8184083810652927d1cfa309fa4212205d18f081546fe1da804306360bdcb2f83469c9b01e403f8e4c801b13ec00651a19442136c50a43eb87d60dd28cfc39b296d464e1ed83b1080e463e8d8808ca31b12a48c4c4bf08a1409e84a844e88af116422b9026a2f733546768ceb269233028b5c41b1799213e311884ea2c316a40ea51518916125455250939802424c6075147816a432a899c32506ae0e92894c3e10bba1032889c513034e142a351c7390d4544463109332a1db014c10550e180e638ec01c8000a1bb53a466e50c387e60e9285cce3d253249fa6ebc0851bad429603d91d0801b0f6c072800d2399420e1d78596a0574f3c95a95a89f633ec44d3857b13413ec62be8589146d3e9e7d38f9b09ee56c27d3c4f92b612e365c6848d09322e625c6cb8109262e327cec3e123b93e3e84185db20553e2e0d781a3062645927c4c07d04ea1a6a787c5a71e1e581c9d74f8587e64faa458c42502450d861b0860f11613e0620085e69eb712548934f398a3e57da6ccc14f1b313c3e7878542825700bc00e812a9e1f4b5c102854a9e17581ca9c4f0380da0e52776c0df0db906560cb81951e8520c621088309dc716cc3694eb19d62) (q (ReplayFast.packedGroup 6 0x21fe96284348cdf188c3128b968cd7160c5dc4669897e223a2bdc5891585088e1c096070a52572c34b41d18cd61aa40e885a3003e088c78183530b8e17cc15791ad04aa00644b280cd26c5088e111857a8b93127c97845c786b62132111c1d10cd6168c337861b222a409a0e8c22303a219ac49a834b02ca0f1686c83c4849351cc923422383a219ac00f86a904463c0cb038019005e092406780cd060a2422111c2230af715ec3354249a70a088e335801f04463c0c7138b1d12ca19a2111c1d10cd6007c6e285c70b9219a415b8223090e21fc124486f80ae0602111c66b0d5218ec0e885a30cd2205c88a8dc50b8e007c44882a9074e059c2d682df0bae088c31d801f05e20bcc8f5825706f6237c01a84b120a2415c4378e709b8b542c335496585964e52154c38126ed074633581d1017202f493041d1a736033c33581d1019a1aa418293930f420d5c49b861105de1aa4154825b2a8e0f3a337d39b019a033c33586a9060a171c1bf91f312ca506417741d1a736033433585a3003e37140e88487253a17ac42183f7240d0746335801f273e3c0c00c80a12736033c6e2822b019a168c354830507b2175c31d82df03a213d42f5884307ee0fcc33784a326e119be7389057208e41447f9905f206e01e406d83b100ca0a0c33741d18cd64e6c354801f273e3c0c00c802f2c0e033c066830503a2432c31d82df003e254408846698cd219aa9cfc66b273637142bdc6a90af5371606785a30b8e47cc2f891711b8a0a4a9b8d3710b0627829cdc66b0b46007c9c98f03059619a48e3939516394e4e9c994d6a72b224412a87fca7271aa433553858cd6168c8e35377a6ee4dfe30391eaa6ef18dc7d787fd04a220dc24281af10160bc29b8ca710cf229ba9b7c47f070e1212755c62126dd119623284d129a519ae33586191d564a662cf9626a4bb10549bf466b8cd615ec755925d12ab524c2d584cd090e18ec171895525d149760f98eab8cd63aac9bb93010b3e17ac8e383f707f216b430c863b05c6555490384870caa14249b8521f89322f4a2bdc57b24b9444e5d48495170d3aae7558583131d3aae33589b89bef014c94c466ba70a19ac48184c7272646642548b4722260714254889506fe13ca481c4c7111f18dc1c0849f08422434afd466ba70a4e4c2618df7270a4e4c261888f090e144c0e28487112a0e04335488fa70a4e4c31d82e30412240c447801315f1223e00f9187272a0dfc8f9822526aa006c4474903a70a18ec171801f0b4254444818fb3237a171c2518eab243e4e5697482b911cd223e4478392a72707cc9c2537184460c4a124c48726e209229c2d3772c5a552c58e833706be081c0f18697135e256c4d846978c6e1a5a9bbc9b70b12263a9b8c38111294dbe311862517294a3e947826aa6db03ac13653698b5249e29b2c2e325d1413e273904ea6c7168c6d0826d055e0c129adc12700014d4e08d84990c82446c3d4853726a31ce4a155347838e07ca97cc0ff25f14d16080937486a30d44ab8534381da1b8a113c22d044d4cee990858318fd4cd649393bca50b014c02b8188980f4a142c58583180d4cce2d39114937307cc4dc53318932126c638532da366144a45dd1b511762a8a88dc6410f521ce4378911b05a54c8654d857f153d4c7646791ef0cb54c6624c849315252d462c18b50a44300c491045318a8e152c3078530a50b4a1453e53138b4e3aea952c0cb01720afa942c57f14f148b62658654a44300bc00e91490b4e4b5a113d2a5044d426684c858b22a3454491651ff894648821b3c01906ce47fc942530782020bc28ffc3530c32007c2a1860f0c1247fa981c61924a54bf69878894a5e702f46ab52d7803e229c7098542a5a305a478152cfa2924a469488894a59b046c9ea52b5a38e17ac958c3f711294a7624c849b25394a9e2cf91c6a54b0a2c13552a38176028294ecc6d0b062a5a94cc09f2302562a948d3110bd5407e80f82371fe54a3eaa4826ca50b007c2a5854506ce384a93ec61124f94a061d594e1079d49f69d3854483a302f406681d09c8f2ff45ef8bff0926391a053c49309323152024c0a700920e5a93ac4990926315a936c34d11c5498600f92608af715ec2c48a78a4c3168c44885f2a4bb2ff42c18a769f6326dc31d8fb0a48f55a46595245893e0df444a52438ac215ec6f0523f8172562291ac1f3213945061ae83970096114226ed1410f7d0926124922d0b121374635522d9526123c54b4249aa9e122c24a8248a457193c2f95207a40e225290fd16509e543b613590ed04d9484640b9164a41b58f42255207a8c64816909850a9207007c2d094eb120638aa900c61f2b0d47fe716844e90ff130c43f8512a3e7171c1bf8570a36f549455c4f0f9e1e0342849c63b212546be24d8493193545162688cbe92f313549bd873912f1443e26395fa802b047c00a50fd8c3e134433e85d921f5434e26a848f0cf94346517858b133d427e63c858b153114c63298448884f109c298509b8b5a55ba827c4bf209d425619b8831893a20c2827c49d0a1540fe04e84c90309155e09c8556a06b04e426d8674a01b07dc80642138b62084a25ec4c90979409e6f781f2a0371d9c3c095a4a01b0cdc99d4f998ca609c27cac1a302893c263e38dc11ee205447844dc18f8e37027c8cf911f323e52736d00d1cd7) (ReplayFast.packedGroup 6 0xd9a092c67917bd011e31d82e503a2131c48681350a9a04945ef86250c7a1e9c3d491570ed24adc9c493c9008e057e28c86f90c4a0b1c96d921523761494538413583a204d453c8be117fa2fdc0fe884e826b0744312863d0f621d8c28f82c706de06dc87c8503026a057c26a8bde82bf189431e87b10d5e086c58180e102bd0dbe53a921517e906de31281d1037206dc10d8bdf09aa391a10dc7a90ed24e249e4804722ae4adc3d787790436147c3d381fd2ab607ec4088a71083e10741b7916696d72d9c5b593cf0b5e40ac3d782470cee4eb41354b498b622d24a5992cb1e973d2c2f0501f97860e6c5e64f9d822652fa7c7d51f17e13d060e886250c7a1ea439c811b224e2faa2b5c14325da2c2c2b54ebba1661464a1381f7066e197a726c14525da46549914877828a4bb48ca80b9034621da33cc67917a138ce8238bd68b77147caad436f8a3e16ec1b7855a8437147c2de821a9c1f20f412893e88a73125429c481f8992207a6fec0e722512d460728b50837703940dd4a41817a29021a8c52b06a1368603d8e4c888705ec221812683d705ec0f5482780be209a1bbc5b906ed364e13d8f9c9a1313149ec4c078516364a003c193000d00260cc800890bb49d4b184285850a21725a8c3dd249506ee0c981ba92a3566c4a84ab58b06383a520c0c31bf9256eacd8da0921b46547a0465f843a197c99248bb8b4a15123eac5a324ed1a9602c83688cdf18dc1c08421093e2cba335c1491ea919061c185768a4b107c292457b890e144c25d4367896241821a9d16b179509f61c086370842243497841d183a215ec33796070b4e190413e83530d4a19ac312836726751a962bf858b14ca189454d83678236126488d8ab50d490d4e00f835b098e0d4c1b3801500651a963ea866b0d4a4cea3eac57f0b16299454d86a58c4a1264a5f46418af619bc2d396070c82074400f863b0a521f2411193b91e223aec13e833706be0d3c352909902d20b2c4849461229a0b8c258901f0faa296c4ad90968cdf19042bd81d10c7609f433781f30d4b2c3417186a48fab22ec39f87b10fa9256e3d487a70e721d0c45d8a97152a57745494837a4123422337cb510afe162c52746418af607443378a410b4e301c41693b904460cdc3208bd712b62f92320c61f0af6162c41b86410f521e9c39c87431176296c5498b23152929060e88aff0b162902337c57b03a238cc2d38c070f92088c9dc8f8f17ae19bc8d78337227621fa7c7c57b0c760b94719858b14ea421c3e4822322a212c4536840120ad38ce0e881f313ca162c4c74965a0623e3a3ccc1c709864b8cb07457b83a215ec3cc8e3304fa2c344b285ab0cf2128c81b4e3383a2424c3ccc57b03a216142c5827d159229dc3cc8aa7161a19e484f4b0d895216aa3ccc1c70c762b1c2c585850946240c7198b41213e2acc54484cd082a0e6ca9046fd895239c4586457b83a215ec86c857b22b912f619b84bc8d971bf4467457b83a218ec56381d104fa0b1c365857b093643043d3874321fa40dcaee91eb0b121e628f5c1d1197d43f686087a90e721894481896526a6215465f46cb84fa16142c58abd0d9643043d3874321fa2a9caee8ab2a1fb161486087a721421ea48ab87390c4a0e0431b890321fa47aa3ccc6250c821e9c37c854d192204e489182db050610a432087b10ec61e9c3a190fb0a02118c07281b70f3147ce893886324464d9a8f5cc61197a1e0cae985b1119e10442fc84cd0b320be42428247235b202c179515d8b161614531442f893610ba365c49b157919962d88e428a4b1be409c912305b60764141821f0d961994292841d0ce1450634b959726f943d62498c10906f162c0e89319106e126499050d1961a2f92828c981256e25a2823c67917c920de251937d07024a0c44a46a58986421c0e39187106e3c4435292b9251206140808128906f57ac94282c384c20b0a196c031065a20da5a8cb5114a540de5568589194539c60a19195084a519256ec1451616068c189447b893e11ea4b2cc790b122a7a3ead415212e29722bdc57b19a509f60e8827d20a240da13ec7d503a22b7425484bf2282259413e90d09b8b0e6c7a64add8a9a07444b290d115ba162c4c782230b4e46b256ec1d1137a088c2d3915c92cb1614a53427d8952186c466852904fa4ca23f8c4930932316a3eac9650b1615fc4d087d512ca162c3f890870f9258ac329883b15ba26d42008dc48fe325942c287f08fab411c3ea89650b0a074484390d08fab411c4b285850b1607443ea87f1131e088c84c47f183a243423eac9650b16264416386250c821ea43d787a70f621ce433b90a10df21d8c8dd87f10faa169c9dc899704460cdc87a89988fab1f5456e89bb136a100445587b3032616dc46785b11ce11fc64b285850b1627bc51184010fe125964b291eb03a226f43e49036a3d725940e889bd140a28a44e984950c4a19043d48739208e169c9dc8223066e43d45094dc5936226ec6e2899ca35b265c4cc91ad134119ae3358a68a35b44744ad515d83a2281450989a512b6160c19b93b9146943665d9858914d1411e82390518afe162c4d0504783a240de51a858313491fc616386250c821e9c37c91bb0f621d8c85087af0cee26743f88a2d21f616dc28188cf0b621364738c2fb22ba17926e2c5b12b2525960e894a7145d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41e42c9901692f750cc118942c884f53642138032925724ac4bd8ee093bb36741178d9e93833e4c706814d1e8d1bf637e8a6a844b090411c902d044a401a4c9cff302a23c8a4b2d6511226035473749339266154c2aa904c92673fb42a88ff8921b416c82183b51ce923fe7d08e1d029a3d5245ac2b1060e094c17748ad844a45cc18a48a1914250d46ec82351f7522867f091fb1f59224e44982351141224e75f81491e4d21e681c8f3b05aa3fd22c9c5932119213e05d80cb039920c612a95c887cb12d41f2482d9be2387c2c98e14902b423c80c859320f51f6665284db19811f564b2908d205e177484047a388b64132214d5f508511bf609c8aae8d5f2a441cd8aba8d0b296c09c8a928cf341d428844299936136c214465fa09a3fe42aa9066897b224c369448b8d0a4ec449a816503ca021402d832512110f562fc843a87a71f64499436789161f2a1a9d127236a044c25e42e1810a020413742818a3e16e4afb421ba56e1c7c95582812b99057e7ac835280ef14648af40478cce01da00ac047002a12645ea815f002a126c0238bf90cd212fc4188c0510760cdc9e08bfe82bf00542498be3008f011c00a849916ba005424d8493008e057c5af8b63097e20ea0afc0150936124c02381d116be2d8c5b28831249a19a419b8b5b291e02bc5b04125866e044c8e94047802a1264092804715e1049609280150936124c023815f097e20ec579415f8436131c4ee4125802a126c249804703a22bdc312863f0f521da45798831066e4f2457c4047808e005424c812513ad04d62d3882c824b04d400a8493008e049425f883b13b1049609a80150926011c0e8862513b204944ef4135802a126c4ee8047802a126c24c862503a218ec023813507a62f3c31f87af0ef253245e886190446513490f88d917ad04d602380150936124c31d82e10c4a074430d84c7026a18fc3d787790436513441d87c902be23645f0421b90762f7209ac62503a204d431294c917e9011e00a849914de005424d84930c4a07442638a7514e20b1c41d8046826b0b1c0234125a12a4ce2023c63f008e2f7c1ea8830808f18fc3d4851926721e7c19b821a802b011c5b48015008e278a00ac04715fa011c00a8bff0c4a204c5ea951f17dd00560238015181629ec0e886250c7a1ea439c86f10ed24e040fe96230bf2541c19b878302262f54b19861308422fbc1268be2802b011c45a81d10c4a18f43d48739024a2ffc427801517f22f5442a8bee824b011c0e886250c7a29ec3d486f10c4a0744163921503fa0b4cb1185f90226046c19b8bd50faa58cc5fc86132bb62fba023c125008e2b6a092c125008e2702092c04703a204d40928b650b4e190c3d4881316ba046c351911b03ee3c445b54135808e21e431d82e503a204945b2801516ba190c08d87a90d46446c0fb86ae824b295c28c81fd2a7d011e09a89ab008e04d409281d10c4a18f43d7877906ce049c31d82e50f463b721b3c99311b21f244f0415f897e12a441d8e7121a1011e02389e5026b04d40af862515e2547c57a415f824a057c0dbc6192665057e0db8135024a074478586250c7a1e9c37c82c723761ebc3bc87a90e72057c46c836704462f4c5fb885517d90d9e31d82e506cd057e31e87a721421ebc33b815e836f011c09a86251f1e2f5a09ac125098e18ec1728135036e20ec37e8af2836f204c092415f902a2d2209ac12510263c2a092c13502be04d4092804703a2189431e87af0ef206dc6008a7711b22ff209ac1d10c4a18f43d487692712545c092804703a2189431e87af0ef204d46008a7711b22ff40af81b78c760b9433486fd17bd04d60e881250c4a18f43d4876927920cdc9c481f70a32455c09a865f03fa189431e87a90ed24f2419b8519036e4b6c10dc4111ca904960e88047024a189431e87a90ed2277c28c94aa824b0744023867903a2189431e87a90ed204d48ab812502be3aec10d415f9e822f42092c1d1008e057c312863d0f521da471994f9024919e6312863d0f521da40af863b05ca19e242dc355126919e62639061093e243479e813917ca53e45ef415f8c4a18f43d48769026a1ebc33b91570f4e29f440a8a770a324e249e48ebb03fe086c53691d102bd011e33c80470b3e18ec17281d120c2216c41685f3094646f40938edd0fc622b48b29523223205149938110915b416c2cf85f309ea186435782611e06494c99f8e75005e036c8c983a920a9216e33c81d1008e26ac31d82e513264184357885b2c5a088c258485b8c760b94a3a938f13c119e6023859f0c32445433c484f8c325132408c121023e384a33cc6791e15005626385c71e060d6cb038205002919e602388112b3219e2408c63b03a20b9402386af963a5794114853320c221347e38ff7071a38240ef905a8cf33c0c0b482cb28c24c02292c93511fe05921b7d53310b5011e02389df0c4a011c0e8863d0f521da4a8b9388808f0744312863d0f521da409a804706de3d045e8836f0c4a18f488183d5915a1e9c85087a922ae240c1a6835d17fa237c829436f8c4a18f43d48769026a455c28c9389279207dc19b865f04374f2419b85190c4a440c90a81b794de1f2c536413595f253049c440478b461894023813524e6049209ac5a303a218f43d487390ed24e2493b81fd05a229bc1ea8a70808f074431d82e5008e) (ReplayFast.packedGroup 6 0x2b1c6e78edc8a633ec431e87a90a6226da297c52f167d14c63b494510a7d10c606d91928833125451243bd8c1e2044b1942918522524a1bbc61925310cfe2d3861924590a462669294808f14c40238813067d011e0238e33067e169c14881d106ee0ef478891a50c3e444c3d795050b6619dc62e85e1053a13dc1358bab048e44421dec047052238cc19f83770b4e074432187a90f5e1e9c8ab867721420ef419992cb296616c414e8279033e4b4c2f0826b05fe039c1ef82470e064bac059887b073622121decb890c3e547c5d0437797162ef45be8bad2b7a2e8a19fc53103e60a462988619098650e44d68531002a071c02381d115d636f457441f986be0d3c48440478a620cfc2d3927306ee14c402381f9067e00542eb81d10c4a18fc3d390a10b4e0ef4148957d0c2214b429595b308320a74138809912120be498e8ac12c3a2ada20cc63f0f5e19dc2f38333082f2b042008a8c877b074431f87a721421ebc33b87a922ae1c942d38337082e02240408099077a0d3c78888df0832405c546441988020eec560839b15610ef62f083bd0b622a3220bc3370bae07442d3826f04e20214128829d18ba229c1af834f1e2205a44848b5b061612647ce818086ef011c0fc833f002a1aa454f8ad5151e2ae4ade8ac2867f07e40f9853083f314c430c84c3287226b402381d1002a294c8298a50808f07e42988047102607ca0fcc531002a2c34023c0471c6614c451a85a70c3207e488a81d11e2218949c387af0cee1ea48ab8b5b18ba178414e8e4704d6387c1238c19216e318a023c499008d07e67198047146a169c29882c70c4a074430c911514f63c440fc8c8318ce31fc1cd837683f3125466e8cb92a6e3362023ca35198a0a442948515163e0744312863d0f5e1de43d491570b4e38cc0238c7d16b6091caa28c5c808f0744312863d0f520b1c51a8cc5052214543cf85290c32169c2988b1f222a105481b80471866387c61840478832105c31282c703a218f43d386f923761ec43b187af0cee1ea439c87250de218ec7e0833f08620b4c0fc87b31f021b4c45592bb0326473c0235037996e387c65a4fc1887a0b441718fc0998b0cdc58f8a350b4e07443128e331e22581c2e58229198a2d6c62e8fd9045e403a662c6250c7a4d443d44b1f946a38cc0e886250c7a1ea42d382c7206e0cdc14885150a521e7c0e886250c7a1ebc3bc8cc5082a2c7a662ccc90502331281bc5a703a2189431e87a90e721ebc3bc8b1f236a33241408f1119892c7e0e886250c7a1ebc3bc8c8305023c4463f4a358a6207cc00a8b930a6238cc00a81f3038e130c31281d10c7a1ea439c874f146a2ce458f853125b2005251acb5516222c8451a8b3a963f414c58f4b39a0a62ce2719ce3320171aa400a4e338c324a6429849ad935a14c25c9c4870b5528d6ae18b93224d26b62cf8619222914c62988a35163a579411480150c7626b415a8e37250e40dc4c849ad935214c651a8e33002a14c451a81d10c4a18f43d48739109a1aa419b89ac9c6700542438b1d0b3e364495a4a359c66274c2988e33146a28121bbc21906ed28d67198a39058e07444de85a7143e10548058f111469415e1408a349c6738cc4e889c3132226a44e4839b1c1a4b1c4e74e338a62415c0e886251c65415e31290572a3e287282bc1d1002a414e31d90478b6240be171912e9c6718fc3d78779140626bc7198e0d8b4e3c424d6c9af236a26ca298c35b135a121c29849ad86b6502c0e8902f06b6171c4d4898f2afa005431d89ad05c638347da49ad853a189431e87af0cee26d44de85e7080226b281bc2e3166540c60d984f2a05f0d6c2548530a05712644d7440b81b6102a448c6371c0117c638088910be131f65ad8599171231f4afb8a9ca0374d0418382eea02f414c5454fcf994a3304675963b188901c6038913e9f77161c51e4b27964e41b27d0d20b240609b27c9c04f219a144a7c7d09d25de11fa6fac4b1112937967d58de5045e37d27accc4519820e6c6754f47a0364e227a0c7072b893ceea0c8f269e3f336c2c08ce09e1751e418a4ee19522161c6274ebb95ae161c67a4e6fab2a3332161caa118f6161c643405380a60b0a1b3ca4d148629141b38a469c8f31bc2008c1a9c67265c50088d913891dd61cd87749c2b29842008a58976338544fc841b13f52dee0e88bb117122eac29c8b7a8eeb4ecc3ba88d89c3f58dcaae88d89c3b2c2c0a281a32591282e24d8a0a9c2b10542098a0899571cdc37c82da9417124c5054b9999562e643168bba995718bc3188caa964f126c2498b269c1b51e461ec22b052e30f26edcf751e3e05346ed4dd99dba3cf40a48e08987b213c18a4c0b87363072602cc73067a30fa600cbb30272328a5ffd0a31aad2ff639e839b27fd2fe619e92ae97db31ec24b8cd48cfb473c26b867c8ffb032c12987fc8d4f0cf4a6786a68b7f0de42df4b6b835e0bc25b4c48700252d9617787fd06092c3e3f88b0e8ab7033ca8e453b8a2e156c47a853a96b7539ca774b03817602f42e94af78b62321a56dc4f30a2129ee61e8495183927864f0842894f3126487a4a778c1a184c0d98fce94db13a4a5c905e94d70e8c1c74a579902125c66d49e598f2449c65f49e39c123e340a68f3c93c32784232857928e527862328579248d0e0e1c1937e8cd73bfc3358e1c8b27)) (q (ReplayFast.packedGroup 6 0x4a543d487a707da1da437886f9271214e45bd82c72b72541c8cb90b50a7e46ec16c82150422011407c851b0b8a1e2c333814b11f21f2c46a443d8c760dbc15a8fdf016d0dbe2998355841201c218ec495175502de00a81d1016d084e2608355233212a472a918d0a260cc48a783ce816f0c748d287030f5e02dc2d48213087a16a41b7431da34a1ec43b187a70e861ea43a78739016e27443fc87fb058e1c145138a1d063a280c92695dd14210c7630f8495082a4d9c7ad94dd23e646d433880fb023a0c7435b851d0ccd1c168d287a90e0602dc2d484c10caa4da450191ab024e2c1424c8d2709462842381d1a50f521da42999451271226ea34fc4d5141102de0e880b71386189431e81f7216a14644f940b78c3e18f40fb81d1234a42d43d485f90a321da4378874f13a214fca8383d3066e044c50185c9231a28745088a27016e0ebc9da467d89b6365a21dc33d087518f603880148b6f22ac620459b802e0342298c57d165114be87b86468a0312444bc4437816a4cd2216c0bd2489107e07291d8883b07cc4de434185964c1a033c28d00cd0ce63148e0485ff13347d340f591da03d2166c519130501c60e88071149210dc8d287a90ed2187c023852f085a0bfc10d8a7b03fa48549c4853f0d8e146c28e88d511a6011408a9100843746943d786770f52455c3b4861f083a146499c9389242a0cdc19c870306822b0c41a82cd0936440c3cf8aad09aa107c87d83af043510768d287b10ec61ebc33b841d0a021b4c20085b3093622ac90084cd23f211ec6614501898e46943d48769158207f429f86c7066e044cb1995fb0c2632641268cb6883b46943d487690c3e2b540fe92150a7e1b1c2fc83370226440cb1984290c26166c66442ffa34a1e9c85082ff186e310c62085b11b9630ba17fd1a50f4e42843d786770b6e0bfcae092cb157a133455a8ccf08f6092217fd1a50f621d8c3d387430df2428430f8cd312d2259c298849b252a493c8c5867d0a0243ec1438ce50f7606e4b05869f0e321c1417f82c71206328c600910b05b6118c20e94708b6f33a466884010936480465e448f9882328424788aa8a5f292403891a50f521da4297897309b346943d786770f521da430f83d30c7a1d648d287a90ed20f4c31e87a721421ebc33b861f153a27c447c88f71c8e07f490a849b1f0216dc36990fb0a7e1b1c28d851d04f60a8426c8341022a459a3acc5192b82433a297c61f008e14bc60b951f185d14be8d287a721421ebc33b87a922ae1ce430f89ad0a5e279446785b10666570496592d30bc209e449f819f07fe1014a8f948d0eb1279666995bd197d14be2978cd0935b31ac63c95c118ed14c68a28cd280e310dc5868a49234a1ea43b4853100e225ce53d81fd27121b1c08d8c1a80e318ec21b8fdf053a01c42988a49234a1ebc33b87a907a625cc132960f0f320b8c0899515266e1b1c1d481fd1cd6179c54f497392e6095cb0781130d8e07f454e8213153d14c60238a4900e210dc0e391a50f5e19dc3d487390c7614c47ef829d135a25cc17182650b56583c3cc84870226545499b89e5075239ac2f349ad8c7626b24b9c4c30caa09bc30382f505de05cc18389731a81292e61992f7150918f663792f7152d14be65e885518ed10de5248437234a1ea43b4863d087a14bc4f994f914f514be8d287af0cee14bc8d287a90ed253e4513849b0802480450e463d949210dc8d287af0cee011c31e89ee8a5f2674ae089a2886f29248d287a90ed2011c21b8a4b0a5e29ec0fe938913e529ee8d287a721421ebc33b861f151e2a3440d8819119e0cccb0b85b11e9514be8d287af0cee1ea48ab861f087a14bc8a589a2887b187c4d294c9147110de52491a50f521da421b843d132a07f49c491ab0d8d10f65248437234a1ea43b483d3140a265ca7c8a0287a71da41e94437808e27bc02393d3234a1ebc33b87a922ae1ce44ff8a2f093210f421b85f90e0628b2525ca2d20a628ba524c0710c760b8c15582f91dd2429a51ac2eb26e9127624e85aa8a732b045468539153927c666e8c4b0a72320a4d6c4c3038e095c0c282eb26c92556171831686df0ad41b747038b62420a31eca23145e57045164531988236f4621452f8ed207f4363853f022614c2038c1d100e1106620c858515bd1066526858b169501c631e841900e214bc4c78a4b1486240c8138a4714a629242478401240118f602387030a5f011c20c852f0c760b8c0fe8fc688331064023863d0e0746943d48a4d0ed2290c52283d3867a0f4a20cc0710e0646943d48047083212a431d82e30cd239c40fe8f171f86052c3634703808e25543814885867a14fa381d1a50f521da44db945128b614fa038c1d100e21c0c408c1f3131d1c0e03880470a5e46943d4876903fa465c9c48b4e8a5f07cc4db407180e214bc31ecb0d131d14be0388b0d0a5e187ca6489ba8a630cdc8c6452f808e106658689b686cf0b8c188407180e2011c0f98fb106ce14bc4c789af2c9610621b3c61f0c7a1ea43b48531136e26bc19e9451129627c2038c63b05c601c40e88291a5d20be414840718c760b8c02381270e06011c7d8863b008e0b8c093861f20562044251863906ce01c4a3c8fc71dba3fdc57382190fed01c625180711f6921ee115829706212046093863b05c6373c76c4071ac9208a432780708e07) (q (ReplayFast.packedGroup 6 0xe9418c87910a9a1c0204bc0ed1fba09d47ed827b1ff203a46f18ff1012e0f0c9618feb166600f2459cff51166339c8738fee9b5b3de403780b91b6d339e7f883df0172339c397872d0d061c743468dad1fba03b407980f11cb23de46f183b112ae3af46dbc15911463fcc23680229b5b3fc413c82751fd23f6c6d68e591b6e3fac6d883891bc536de72984b51b670bac7af4db19c7e38ea6d6cfdb1fe203a46f18ff71c523ea412d90ee99cf3fc40698407076239640768d991fb922ce7f88ff507be339c72c80e901da03ac7ee8cf11bc6017c7bc8ff107be034c39590a502b2228c7af88b31fe533c66cc8ff099cf3fc47fa83df01a601e46788f2300c206746734d29870e3fca678cff11fea0f7c06980bd017602d46788f7901de37446f18fdd006e34a403986891b531cd46ccd2311fed34a66f18e3f1fb933ce0ab8ebc8863378c01b84311fe133c67fa819300f23fc41ef80d319e2339e38d872b080e0eb41d88ce699e3017c6f1838b1fe60554a078ebc99cf0e8c7f74cdb80463c8a663c8a302a611ac97c8ebc9903008c75e4c4992ae3af2604cf791bc6228c0a986cf1d792eee694865496a7185c6ef4ac989da059252bc5cb20cd28de2b7857307ee4fca3ddceb91b5a08c47614217981228dc5a98ac91bde320415a82e30236085c8c381b519b6295c3dd8cc695a7093c1364ac9946e2b24678936519e6336c5dd839915a52eee6798bbb19b52b266798ac919ce33c451b861916a6169c88a8cdb15a60e645ddd349198d2b4e5a98cc721fe05946244ac999e62eec31582f919e2233c3df876915910f5629e873f07a92b26a7c8ad290b72b1c833475d933e2b2c55e8aa710b61d7485086651591216e5658abd154e135442d8a89092222aa42dcabd154e216c54c84890e0a2aca6c7c6290b6253ca3d1d0650f463cfa594d3d30436593a3efce7520b63824831890d006e0f7c205459b8fbe228215dc50b0ca617cc15d850b29d647d42618d8f1b320e3c1d18d9b024e18f414e9463056a0e5c03792872196006c00e88470f3a593c173892b288e3b747688b291d790aee28585111b32366c32985f3051e0e5ca3182bb0382166c8654d9b87ee0e3a6cccd99017a4ac26ccc50b0ca617cca75850b0a22130c8fa81271b1e18f4b33828f28c6225419183890f3a3664a2780d10d5221d26ccc1c103460b9c1f74d8f8a22599c90294631b1e016c901839506460a3c1fb808300ce23126cbd05b267e41542188e749b1f481490183969a4f13548c18e42999312942578bff2969188631091f72a5916f600d94bc873f16f41cf4cc58bb2102264cce132ae131f61fc850e98bb31247538c4e989708246a48c41aaf62d3261bc91b0961309e0e890a6870700ac1c184269803106c26d926a97434ee41c38d8e9727046c9dd4b7b8bf64e0245dc8bb008d1b2e0e8949e85af18ac36582d696d307441994b4b88aa116c7aa4b3f923612ea594c2330a6e2b34b1a8a90963f08cc4d34b0783120614080931695d7530457c4adf8466435255bc4a71411259e23681428dbf122426a84130dbd11d630c896688df11d423781e89497292c5838e5294f70ed486282f694970f6c1d787ac949301f49d24a27a4663d02504c143028a006405c90ca88af40b422b8f3308aa3cba3efc7df1412289c1178de508b236d2513cdd508b236ca504cfab047608d478943d182ae0f444f9c1511d1d279606589e493e336a46e989f11b9205546d849f19ba636646cd49ed9faa40b41179006927f12342488a968fbf24fc22c8f150fbe36da4f2c0b90581270e7638df102923caa4d6c0cf23cd25a648b80cb12d119ae3eb866b135a052c0ab8db7046e36d24d6c8931bd208dc6fc466b8cd6052c0ab8dbe92f35064a3c826892e7298409c8aa492d303cc160444da90e11323fec7fd02d655da4b3c5a5215924fe6f28fb692071774214469d87f21a7247ccfed07d23fd247bc58d0b661fda476d2ed28624dd2461ceb11f363e942ee8f8291833d648bd48b18a9220d472a469f89a21a7a2a4c5a70a5a080c2a448358c1e45bc41e47f9a6da4a3a3e5c4d1225a449a3ddc8632256449a3c5c33713d91d667dd89a68e0b24d40b28337073256d2381c5b11e8d1b1e3698bc28d6f4f741d445f5893e164c1d045c5898e04848f696328b2704841ae96328a73546421d44dd89ba390a28dcde71fa11366042808104d9132612895ba887b032c06685d4874349b46e642d98dfe22c414a421b808a005204dc4c90136504a108c16905e901160e88044824b1f542c995b119b9011605b8045024a18ec1718d6f12ed049609281f3016d049605b8045024a02742d483a12925049605b81c7008a2da4715404580e207dc05b8045090e0844a4f85f50c7e1ea436381252c450846022821104361364745421b808a2e4c05b404580e207dc10880b705b2190c3d4876927121b1c089853f066e0114263844f0c26108410d8a4b049a309a10dc21b016d0dbe01894c6808b01c40fb821105b2190c3d486c70ed21364a9f853f0a36147402281150236230c460910085b314cc03880b703ee0d5432187a90d8e044cb07826724e618ec05b80710a660d540e384c305c657ac1309186842b0b2c1784211816e14cc108861b098e44dc1aa42118bae18ec1b782b500e20d9c0fb82f9087a14cc30f91a5214e) (ReplayFast.packedGroup 6 0x396403781b502b23fcc19781531d7a228c07f80dd232a259c2298fed11f2003401b924924821c4a005c06f036a05647f9832f1fea064c0a98ebd114603fc06e805f181206bc0d48f5f232a259c47c8fed08a601ec7f480cb00a2020400581f100660c641b891850d3609e47ee825704a5002e7f68fdb22d24c2c0079442800b002c72c80ed1fba02447fa80051ef23fc427d83df011a36a4360408d81223fd40028f7903763fc2005c0911fea00147bc8ff109f60f7c069800b080e1cc435f81ba80173fc41da8feb1fe202f41d683b127d63fba002c0050d1e02e405d80bd110e39640778de3006e3fc4069927f238602347f58c811fdd00161a28ebd017202ec05e88871cb203bc6f180911fea00148c2814902ae3c8c7f9810911f6041c2298fed0016222c081434581de03cc0488ff50dda3d7c0cc87ef000a02e405d80bd110e396403c80ef1bc600dc0798fdd1fe202447fa83df12ca09e413a8fe905d23f6a193d1b924fd041e084846d11f5040e0838fee81d30ed4af9927e8123215c04880ef1ef203a47f6846708ee3fcc0a78f2281d3040c7f580e91cb2010c7f883b508a638f4389868d07390246002809108a6040c7f58ff11bc60c9c7f68e3d0e261a3405e80b90176228c4438e59076a1e3a193c46708ee264a081c3271fe611ac791838d000a378c0a48ebd0206031a193c487064e378c0ac899302ae3de49128ebc864f121c002860d0c260c9c1c48480864f00143068613021211dc59740918212496a003c19703363d7c4058f22800b001c72c80911fe600146f180eb02b23de2003c0051bc602447f980071fe202e41938feb1326055c1a28ebd1fda11dc0114327878602d405e800701760e7c7bc8899000a378c0488ff31fe202e46a7899302ae3af401180ff08f211c41938e2d0b850f0e0038ff1075a157a1cfc0051bc602440ac8ff286631a3493f8ff0800b03a472c8ff1000a3fac1da80911fe603bc7bc84fd01e23f74069927f0d2a1cd41e1840e800b00141c48fec800b03a472c80911fe6001c7f883311fd6107c7f883dd01de3de40748e5901223fcc05c8b510e5e1cb48c2868d12ae3af41ce800506e2114c22c8cda873b03a41cf8e58866303bc7bc80e91cb23fc406983b50086463c5a840919fe2034c0488fed066239641ce80f11fba10c47f583b500863fdc2ef88830e5a1a341cf4431871a0e761988e591fe202447f683dd000e02f405d80b51bc610c47bc88991fba16441ce45c39fba3ea404b91b926ad16461d68007066239647f8855f87623fbc1da91e91fd510c60da832e883f0eb41d891e91fdd0e7e069808c8663001c07480eb065f3de46638de28123001c7f8838708ce3fac7fb80911cb203a40768de30fde3f7494585df0d0e0cbc3be8fef261e15340e88590812302f40038ff7070e3fac2338ff101a60ed40488fdd01e603c46f1839f07b63fe4198930f1fde59ac4b543db87c23312198cfeb1fe20ed400380d31a9e157c1988fef07b6101c27a923e873f3de4396868d1b5a3122048c007011202f4233829d07164ff2003cff1017a02e405d8ff507be001c27d8f7901de221c0798de31cb23f74048839d9fe2034c7fb8db10bbe475a048c00700163fb405c80bb017a3fc47fa84fb1ef2221c72c84f71fe60ed41c38fea801702e405d80bd1fe23fd427d8f79110e39640058fef012202e405d80bd1fe213ec7bc88871cb203bc6f180f31fba1e3c347831f8d0636c2005cff109f63de405c80bb017a221c72c80ef1bc60f7c18f83b123861a3c34591850e12222c267839c800f3fd44598fed000e39640058f7901de041c2188fee820f03bc6f18ff107be034c08384070e5a1a343c741079fe202f4048c3ad076a4fac7f5400b80f201947f883df01a6064c005841f0d36041c6f180f107863f72005c00b1fe20f7c2e18de301e23f7413c82751fd23f6c678872d0e3a1a340488fef063e0ec43998db281233fc40698091075a0ed41cf45c380163fc41ef80d3020e1cbc20383ad07620ed47f7839f9f0a3faa083c06f036a3fc405c918502b2228c0a98ff31d7a03fc01184531c7a00360638fea801701947f883df01a63fe40058fdd01e603c47bc8de3020e3fbc18f83b1080e0034397872d0f221c741cf41079ff2002c7ee80f11bc603cc7bc80651fe2041c53d87a50e5e170c3c84a7b80163f740798f7901e2378c7f883df01a602f42da8a7b1fd61e44397840719030eb49f54791817246141f5966d08a63c8c0a98c80820f3de47fc80791fe2107c2ec8ff6801701e40328ff107be034c05c827b1bfa1cac38d90a5033a3d7c7918107027d001e4598fed00ca3fd47f880ed01d63f747bc80071fde01fc0058ff904f6177420f400b9fea3fbc03f80eb1ef203b47ee80651fe2002c7ed8275083e0f0e2ef8ff680173fbc07680e91bc63fc405d800b012e096c96040979bc62ccc96e8fa880173fc41ef80d3017a02ec33f86890e221cd48f0840d0a9a175c2e7400781da3f747f883df01a6001c33f86890e221cd400584071bfa0c641d690c31ff1001e0768fdd1fe20f7c0038d9880173fc40768fdd1bfa3fe41ef80d3081a175c0748de30f221534581400781d63de407480651fe20f7c069872f0e56461404b8007214a002c4518f5f06e2114c976409781da3f740748de31fe202f413d8ff9012e)))) (q (q (ReplayFast.packedGroup 6 0x1fdc7828ec91d9e3a947618e9d031a092a069d0cb16060b8c06440a5a242013486582e707124e8434b8b030192036a046d3a10d2e0134890808d0712029406980db21960b9458180c881b7005410b40d3a242480c9048954819302a400240ada00642242ac906e815740142aa90708153252432f40a5811a15040f740979e3e2b12048c5b30b622b3a046d3a100da00bc34b804d2242482c86580bd07560e94901920927420c5c9058015010f085c0028e6d152208645bf406da2420b8a033c511024901967828f5d0296423202ec1d1042e29542c08b58801f02ec1478cfa801b0f741da800e80172f842be8bde80130fe40684007824e048c0828448800b3fc400380052416378a002c009001a001c0058f79000a01740e6850909823fcc3718cf280bb0034003800b1ef206940d180871e46073c0a4831124f63af2004c00d00123fb41ee800700163de40028d4f00ba13d404381cb00da01946f180a900ce0014006800b1ef2017404381cb00ca02a40568d4f000e01b432a923304ca3f7459991cb012d021e003920b00163de40d18f23001a378c4c981491d7a12a4093406580ba13d400680091fda0f74003800b1ef2353c0e0806d1bc603840328067a29e0294ab68ebd075a006402a8149080e3fac791872f063605048c2845306e101966a78007001a01b46f180e100123fb41ee80652466195412f826500cd01b694390c90da10176003920b00123fb40058f79000a00340e681a31e46069c7fa845b03423d7c03d81a51fd2062c86f81cf109e0f7403280071bc603840a48ebd0dca453c93d83ad05563f746c982791ff21a6c2e99185275500360048fed07ba0194003800b1ef205e40b7817d1d7a3d7c0068de30292055c7918ff300ba021c0368392810f06647fa846b09d101b66f180e11a9e195402a800523be0f2c9af92b904be019e7ee8b3328823f6a02ec00700163de40bc8ebd001a378c0ab8ff301c205bc7af817d00123fb41ee8065000a353c2838ff50caa066402e8feb00aa477c1e592b90146025c7ee825f0d063e247ed405d800e002c7bc816f1ebe05e475e800d1bc6055c7f985071fea066427a81491e46068c01c800901f601ec7f6805d00ce3fbc25a8a4a80cf002c7bc800702fa353c32a800d1bc603840bc8ebd02de3d7c07d80091fda0f7403283c70e52289c7ed8b3322d2019c7f4405d863603841ee807312264f8c413868904e60ebc6d38735110e3fbc20683f30b6a3fe2006d20b000d0026003920b000e002c7bc8d4f1bc600240068ebd0dca453c2d4805d00a2439202ec9932a5e01668a7805102f21b948aa921c801b002c7bc8de302923c8c0d181571fe611b40a24009800e002c7bc8d4f00123af40ab8d2880133c0437240079cb2002c7bc800903423d7c0d38ff500da024479180071fd6378c4c981491d7a111407e81a51fd2023405f800d00c2036c6a78059024e05ec0de91690bd201747ed406d800e3fac00283e280130244791808d000e3fac72c800b1ef200247f989931bc63fdc1c4806d1fd20a34185830480db3fb422c801f001a018406d8079033601b47fa89191ff224cca78918507d501b67f680db09ee01640438fef0762597202cc6571ff100260038feb011a02447918e5900163de40028d4f071a378c0a48ebd00b2019c055891700da141c7af8ff501fa00247f78325118902ae6a7800b1ef2001c7f5808d01223c8c1c68de302923af4033844500b202ac974812c815702340058f7901223c8c6a78005000e3fac1c68de302923af40338fe90336018472c80db039a05b49568f5f01fa02ac7fa83df22d23f6c12c81f28157036c03c8005070e3fb41ee91691fb60a246eb84ed1ff23fbc1438715263d0246046800b1ef2068c405813f005e006446281a3027e009c185855b112d023672c8005000e3fac1f18de3006e3f7406d93151b61010607f80c680234cc472e400f81b62082003ce5900163de46a7800f0022001c033959a800f002c7bc800d1bc6017c1da80db00f2353c0338fe9008249fc34a868d0e6a1eb420484f50bae25a400391f10316068c34c8f23132609fc0a482591d7a110c32a400780163de493f868b1fd200346a781bd124e001c13f828704b23fe432a92ad12320fcc0b88ebd1fea3fbc3598f5e800f3fa406d8079000d01060058f791a9e019c7f4800d1bc6017c1da80db00f2001493f868b0d2a1cd420485d7057e09cc003c0070e3500460078de31cb200441da868f0f1d00467ee831f1bc5003e72c83b50086003c00b8019009a012c7d48ebd1fee14dc0468fdd1f6a4d5c020868f00220322046c3b5008602340488fed0e1e0e2c1a484331fe50246347927e811b0ed4021800b1ef20dac18d91bf068e24cc38589190e223fd471e845b08a623ec791400d87c20f7c7fc89191fe9002e002800b1bc60034791814723923af2007c005219500360058de3000a003475e81551fe649641c68feb238a3fd41c58ff111f2039427d80e924163962006c00b1bc600143c6400b836a01bc0a9815911463af47f980ff12ce002c03781b51146003c5b5806f036a05647f9832f02a63af445180ff0282003472c849f29e9003647c8fed01fe0504229800c801f01bc0da81591fe60cbc47c81531d7a228c0d480ab1cb23fb4976845301fe00360638feb24920cc4389400b8016) (ReplayFast.packedGroup 6 0x2e621cec06f12f50e3e31485008707160425e4379856a22d21b8cde117d909f624f827c86cf02e421b400d808600321a9ca7d06ce0d4c2548a9e86cf16ac4d2435386ce2ab41a98a6886cf26948db8ad915aa104c30b8a5312ee1aec5348a8f15960b1c318833d0a3212349ce4353934a071c26183532c1e060c905880b2002469c4f843538226127454f84a515b20d4c24c873f224e2ae21a9c7b115b2126484b43498a5218642d3960700ba0e0c4484347882a4e64b044345aa822152198ca27030d0cbe12a85f280bf156c38095b300bd0c9628f9382863f0be41b3431982923d42056c7390e9e02b2180c8f505010bfe1a793b8857b10842fa42ab855e2b4a010c11b004250aa147cadd1d2109fe10c800504a751e443d424b8b6615fca42423f81aa4c5487042278b62349a0f8c1fd157507be0f989be83972184aee41ad86b612fc46684a900ae001a0d4d419229a09aa099cf9516160c52085c8e70029017e9ca85ec80bb55842a2405380ba167c98081cb00a6480c1c6884c80a7175c0d4930300ba4c042cf85eb051e06b49e384f5168e072c257805300be128c30c81ef03e2381c4d3823f047204cc7e280051f160504084810b25ea4d820f8c5d703524c0c02e93010b3e17ac14781ad278e072c257805f094646820f7ce091f1a054c0938edc80bf011c0e888312406416c70490131f1a418c07287a500be0f7c0c9872b1492524400240538bae0adc09381ef008e074402992031b2e50743ef41ef824e175cb278edb1dae3b741ef801f1e06006401780a121960ea407e8da31daa00dc1d8840a835b01742cf81cb095e0b8a02ec1ef00ba167c0f882270b3e03340d681b32602471c58e825505e5089ea7f81ef10ae01742cf83c110fa06b421e8b1d025a0bca0f8c857108507be272805d254e139c2cf88430be603c48ff405dac9a167c2f5805d23fe068a0e7c2ef05e60b2cb0a41cb857617aa0d4c59f0bd6066497d41a38182030c2ea41a186060c520ccc5090a0a0aea040c2df010104b60f2812c831b4afc792855c83172b9c51f4173988235020b8c6550c0e0bba096c25326825082040c081000904961c086370cde127c7084107892213544b04105898e20ea081d2d5291903f6b27935a81f7093c18082f281d3014408081730245038610c800481b744ac45540d39d6e3b041188daa815b10541a940ab93a616cc4e74091812247ba054c0a918de02ac8908c52815702ac636851f170a0b1c31794fb02720b6c37d80d30f3d02ae0568c71170a02a41638a972242314c31880ab210e31ac62f858703fa106c4048c6e815702ac63740d38836317a055cc1501522e148908c530c66445c24380aa815b2f3c0548b19170a0ad4913848718de44847d98c53182a02ae7b38c5e815302a46358c73008a2f3a054cc7303a22c6463980a9008e2a5c1018b850b4e1894475863f0f5e1e9c5e78779214227f4637828118da02ac63888cf05f207e49dc40ab856a0d9c6c88e2711cd02a658c952713f9025e28c86ca811b06947f2408981122bac10482e71f8d022620c8b0081071d6451840818152085a03acb070d9201d4041406d98aa125c64a406780ba020403395ab0a5a2c74114806d100102063d080472242295403386a914fd019e89087a1008e02040338a548103020430c86370d2e4df414c93e700ce441402e961b23fe184c91a82f481031e84023912112ea017404485cb01010226033805d2906120ca3c86bc810302040448e2504763f62044c241047a3772040d0331bfe08fc7df4067a2421e84023805d2c0e502cac185a7066e0d7c1a785150a52085c11380670112020456b8ad915221abc2d792e70b2d019e2d396072b0614a41138047042e1824308851500ce587c137829d048e020456b8ad915220234ad485af0f0e455c3e187950bca3a9c313865b0802133417c809705e22424251851103423e3a046cad915ae085c2d7947b0b3102064ba85cb0d79019e042808110ea169c137405d80da01743d080472242019c04685472afa502c2969449281a0c44580408da41601743d0804722420f8c07880ef2c3e0c5c5804067a416019c02e87a1008e448434b8005011a432c1f1854b2816194c41d804b01562c1c0568fb514a902b69a382bc8157593c7568b1f1db9023610b80bb017a03c42e78fb501922a441c483a31cd9019e02e884d06be0234865405d809a451c02e804d00ce364486540a585fe3e8cad8406780ba019c046c0f12601019e02e808d009a384c989806724ae4c02033d4ff00bb023402690cb016a384c05285430ca620ec98980bb258232649d08697017a173c90492032416448430c80ab071e144c1bc83a3006611bc583805d03a240ac033405d92ea159c02e90888157034c046804d219602d470980a50a86194c41d9313017632649d08697017a173c904920b22420e2c251931b015a25d42b380ab211102b622981d1015a036c0e885430ca6062447b8eeb0ab23b0a06dd06b20ee42e474440d3811a013486580b51c2602942a1865310764c4c05d92c119324e8434b80bd0b9e482490191210c32085c06984a31371034e0e8838f0a260de41d18561006611bc03340a5811a013486580b51c264c4c05e80b92412480c9d0869722420e241ad88a7071a079499b80a5160644cc069821703a221c43fb8ef302d6)) (q (ReplayFast.packedGroup 6 0x56471b8a12842b4bb410a8142813f445c30483c32242560c04f43c380ca44841e189b08873014c26543c3a18e51d4032852f024e44841e1830d1f2a482433543c3a22e18242d38543069e0814297960700ca049c890829513e22c2c4a842d98b02086480742958b4e18245048fa12406021418a931305d65862050c3c3222d027e03289b080934484032920b0092027c116822928ea08aca3c801b01760282024d1170c124794024958325e6552204fd20b00ca027c3cd9477230244840a1866a813f482c89080650872027c23c829500a20b6223cc065218e0e46093834593e20c341a2409fa416185c0a18145003200bc05c80cd013e0e142d48e9f072110e69058065087201546a185748873482c1cb406380c651ba1d8c439045a08a411583b122c6006c95141ed845a07b447e415782ae224a1e8c11b1389028604f91630141052e6f481550296370c7ca8db4845f283c032c22f2b1a08bc913806522422e541638c25222e182424083d118ae046c1ea8c9f0b3e208c1a7929087ab07f419e82d30de61bd43b683d487a308bc9138065224237bc595434587a22282117d557045e019430b91170c6625dc6548c250602327c2c381fd194e21642d58401192d0c0630b8977184a14bc35d8c57192e323408d8344845f019488b8633165505467118f0a80db54541cb86a5266e4d142a2406590e201b42a690c702a2482c8908a09222e182423c8483045e0c340789203031206041f195830816126418085810b66019224ccd9b28d508be2a6920b07620c5490495830602172c2c085b3201e3f64117903289070c24183818903020bac9c644799412153490583b100da47248d990e9017a564458182f90b5648fc23c848324e654541c28ffd0852160446187d50b66053c7ae448383ee01b42a685a706de0e147fe84291096092223cc271146a09a21c1c51f07050d1624b84010f95056610c82c70c5e145c0fe93810ece1dc437c86d90dee0b6c12281492a0d0546036854d2242056432985a71c9a172c18085810b663d74712815121190c065cb8ca3195a15f40fe83011295056688b912100da153486392732656435c1a2830d28f205645cb842918b6326c10c8497200d05662c080a5172208647bf8ded02b240221a2d1172656185c86b923d24e625dc304912100da153409984d908f239a41d88493262607ac18a87e705f2120c5cb8c9118b60d1464d44838b021f942418b9089270dbc4a2839688f305fc0be89f080db153489084790ca65924240806d056a38741ce849302fe19aa249c2b50a9a194cb24839d0aea0cbc9c6448391fe13e40ac8e20873b482c917827080db153424084790ca644841ce806c890302ec05e82b91e690e762a690cb003a4a42036c54d08f2194c26385f30572431c183830d2242445cb2484c30c12183424095ab0eae01b497682f080db1f1c1ce81fd00d912062a69121259d11e6ab2847783e64d1ca3f4471a196355a1cec39d1b8237a410c8ae688df09c40268e3088db51dc98d446786220954177445999b2333c8868cd6833306642f7442f867a579c21d43eb883610321b0c1fd0432244209ad20b009a1f82053c0a7043604d4217848706c20d6c31d8b271416080c10284c7074225f42244135814e116409a848706c206b424983ea88b30054053821b168e071c2498a0c87d716ac57940a787d6086c05343eb897218ec25d80530fe22c540e88b8d0c4a18fc3d487af0f4e455c3bc86772142126424988dd1526236442e908714f20e6c1f544518d3e285a21ecdbb1e4e0e242aa8f4887a310e41e8843d02962272222cf31029237e221cc43913ba08ec11a8ea8887b0f44a1744378ebe1d8439c86ad12521a140ad4431836a3afc0a381531e4e37a44059270883f107c2188f77047a3dfa218c233045e3e0a20fcf6b1ed208dc7ba440f96ea14bc5d3841f08622d8c530857d1752103c91380a9090e2e4c5d5443193962d4c21b8431015210f49138ba8887b2dd419e853f0ee21bdc28b811b05a617f4353443796c6185c20784a701522e4408d937b0e7a207c3b6888516e910ce08d85388863103c5b1441f83fa2982207cae5008a2ebc530922903fa2ea42be89cb0c362eac9c487670f02409c4bb8bad16ea16bc1928b9a881b12447cb440b8ca64f7a204d4e919ad101e1a8836e880b122426e43eb8c3e16c496588cf0b2e4bac2f085e3033e149c20283ff0dc1001e003845086c30d8402343cb8236265a1e3ca5914be29949978a670b7219f21e0d6290f4248241e043c38c1247921a9c73f2b010cc64d28a6915720f1c56583c306a60cc454f84c715aa14643158a8f158613441cd93c3039647bc4478aac86630f0c1e38331022618ac1638acb151e0cf456a8519068e2ae21e3ca530662044c53482c70c560f1c0fb95070dde1d3456a85a707862a3c1a98ac324e62ae4ae38a9e878f2b542d3835307862a3c5618f1124e62b4455c8a9f0a3e134420a839b24d50f0e1a98ddf220e185c565821b15b10cc61a983c30c3626946ef83c7155a29a41e189a502720d4c56184c71c9a186c26a8ab909d2537c74b82d102c20cc478e43c78786443c4d243c394d20f0c56c8a9f0c4a046c89e8ab8878729a41a98a9f158656b48908aac87832bec66443b1a8ea25e21d7c35b11610eae910836e821304240a1439f9d56) (q (ReplayFast.packedGroup 6 0x1440248003244e01b42098069291a0b1c39b81ed14ca070c3a1809308c23c9c2aa8f54812701240288003244e01b403482c7023628fc22986bb12e6297c8588a6680db18b43188a6480d3046ca4687410dee0b4c0fb873f082614cc2ff851503ba56ac19880690272036c6858a3e80d3046ca4687410dee0b4c358815b02ba037401d82010d861a04039405182ae012452c8a81058e18c409c841302362c1435586fb0e8a056c0ae82db08be118406e84cd050a2d0436f8a8680070124229856b020e055c00182c71512012431880d901463c34028833100d2038c19b806d0af2445c3198a8a80db2a3428c915f08362a12034c2c71032206c3188a810826046c58286ab0df61d143ca815d22460b6c22f846101ba064414183e922a61a6ca50907d0bc501460ab80d90006290c04980511bde04a44968a8080a3055c001809301b200740348a8102363a5498b86a5072d000e001805100d337bc438405180d2000c049815701b2028c02484530086489c88b8609090204dc02b931700a201b209bc9f124160f8c7258f45076629ac7a640698006024c024845302ae010c91380a300d204dc99b89f109020f8a09bc4c71bde11da034c0030126012422981570086028c03480e3a90e4fd2034d227025201a44f8409382ae489c051917d005a006401788e3242e0e5c034c4812195010e0a18e1d02dd000e05181570092114c198800321e24bb48ca8143028a39349848a09026611040c0802f01960334261921708e60e942e88f910086385c41684168087054c74d8efd1dca3bbc1f28ef68007036405190c71e1a01a41838f3101c604dc0018f1b0316482c0bf825f0dba3caa001d0c701b20c1c0518f0d1e62038c001914d245e3c9c6dd817f04ee099c1a340039e6202ec0498e4b03163c6ca488f2704ee1ef41518003008600dc3748f452322087c21e8f548317392c79881f722fe3cec134413781b204dc198406986620364034813784123c6c2d58f4f080233da034c0a3062a036478682b3026e062c78d806904e636ec0bf80dd04ca09647258f2b0116076c362427387c647248e98e9502362a62034c0a3062a0acc08380d9009201a490583e32392392c8e98f452c1e0cf41d98a95039602a2034c0d901460c540c58f1b056604dc7868f431b7603740bf826504b2392c0348f2a82ff028c4f880d902ae49cc91e95150d4a05fc7a28e4b07661d6c7a6418b856651dc917826313e249cc98d4137806a432c6dd803b006e3c6c1308e4a820f036405181570092114c5318a590316070c0838315259204dc19881ff01b63c6c131923c820f036402481c308a6055c0c58a590146185c0838a61289a19e453383310b623d5a09bc0d9014601240e18f0d08a6055c0c5813714b20c54964833101b648f41328e4b0312035c04591c90d1e36ec3418e3a81b7131c2618a5f14b6298426780db10a9070e229856a831708240c58f1b028605be00c8876826f036402484530172051409b820903163c6a09bc0bd017202ec0ab8a59014645f4024845302dd0366051917d02ae0124229813914b204dc10480d9017602e405e816f9cc2041c53090311681036609b94770412055c024813914b204bc051922f13e24c6c26392731bde098c198831501b2144c2074137809204e40ab813715f60f1a09bc157009204e452c812f0146114c4b98107062a04dc07882b3031650ca09bc0a3009204e4531815714b2114c4b98107062a45f409b92c9066210040b78f710f660b4421b8ea324e6048412c95bb074105be52c8147029a385c1f191c923a63b9419e8a5a826f04e4097818b28663dc48e48147013d041e06c83310d5228fa06cc2f90092100419c40a3a18e055c02484530c2e0c241868f95037a070c0e380a3032a04e409b897301b2041c0be816f247a097c17941078092114c86381c70c2e0c241868f95032a25cc09c81b51c6e0cc40838a6681b3296440780610c2e4824117827301b2365473c80df04f2454c1fe8e8484e748242228ecd204a05b4b1f929b1ec63f840f286cd2021036606c827304ee09e4a488ffa81b303643de9153006e0ff470b41959e863cc413c81951e3648246dd822f068f2564725422f84ce0ca20cac27922f2392c90581790652097c6dd8eed1385028e2298f950412542478d8f431e6233dc13c91791c96482c0b780a31b763c1c01a80df00f6065448983d909a613ac7a941578c2e441c4bb881f1499027e1048e951d6a019609c818a80930124aab809f00ca055c8838aa682af027c0328617103d052e427822a813f0124aab8a83013e2a9c55592271552052c5529373299a0e6c551414b93321aec523409faaae0124541809f15262974555814b058e0cf408d85190c5e0d1c551414ba44e2aa204fc0492aae29741638065013e0cc4914852f15522a9c317814b15062aac28b85790b5e055c9fa8337015e2a8a0abc4110eee2a8c3c2832482970124aab80650dfe42f4523409f80ca0124aab84c72aca291a032c0492aae2662024d227045e431c0329121013e01244e38219078651dc0a194750f3611e44f8814b061a055a23cc22f00ca448404f8049138e08641e19477028651d43cd8d9f13e63afa1e1c1f700de271c10c8159141908be890822e809301948908049141d05662be86d4809301948908049013e271c506857d1362) (ReplayFast.packedGroup 6 0x98c10581e303ee01242298e4d0146000c0379209245e0e2418a923f05f201344f08457046e3df4794814f200d013688b861d0146014400180a5081e116416382191f0d001e027813724160134901852f1c621e6c003843f089505660f381e52a6243ca09bc04f072e012422991170c6651d409b852f28ee050c0abc003218e27c4186866a826f1e6c223806b8a8248f2027c04f089a013c09b80030092114c8ca858f0b7a01ac90591c921d2012c8d980bb017a001c913852f22e20e14329827128a205b40ac8f6f08aa3dca035c52f02ae01242299195000604dc784816b03fa028c124806b0922288a0b5c5bd1159055e86385bd0b1e012422991950146000c186884f21be45c491383850b35013e8638157060e0d7402783410245013e02790c702ae05ac0018049060e0d14229821482d7489ca3c415782ae028c88b863318790456913811482af055c027c1370146000c0248453241628241c4804f07c6489c2978481087e433405d80f10456107c18a82f902da09c4329844b022605ac0b780a513c208f422b416f81460144001840f03fa334c3f28cce82d7000c20f813701460144024815902d6103ca8382c70dde1be4891416d826e028c0288003009251440ac816b081e04e478e84551e3105ae27c851a82b327b478d845b1f9904de0248453014613a2084c7db241a4b9422540a38146194c0ac92ff0092114c09b8a09241601bc25f84c3024e2bec028800302d6215c1f190cb003a498cae8810903fa049c9e9892b13dd05ae0b581c10a2105ae051865302b2012422990c7026e482c57d851106120c340e490cd04e2225400c801d070a58540678e4482b304dc0248453241248bc05c80bd15b504de57d804908a62ffc288813715f6012422981c902b2045444a4159a18e0c340abc575000504de86380a3097e130c093865315f60144001804908a651d409b830d03920e5c44a84930be61f5c1a7931107a21fdc47b82d90b1904de02484530a222bec5ff40a38146144a090d22f23b90466119923a81472bec001804908a6431c18681211a16055c0518119022a45242ba40a3a18e04840ab911704420c34024845301462bec09b41579f2648248ee4137800601241cb854103da166a090c12103922252090d0c7061a2bec001804908a6045408c801d06de43342ba41198126142a08ac22b019e23ca084ce8d07a21fdc9e9821902b102860d38fe480db3bf47a981471f3d014602884c10f9e012422980510982028c03680a102122beca5a96290392084ca288115261e498c00e834b1e4104560938dcf1d1904265a1805081473e54984850c81430f04028406d87820822028c0a300a202841044051a44e028c5a9806d00a201242298115021204642d095110572225494883f7003a11c208cd0c728f20c1c024945108a64a940a280d91d6a3f2c7d68f1b05aa0f42084c0a316a601b4028804901b2042208ac5a525fd042600181091b9e3b3411e8efe8213373c75a40dba1e2042430a40a380da16a43e780a301b6431c88b84070c1247941cb936b28ee0f241ac80331c620794083c30712b5036e024845324164824901846f052a445a051c5a90092028c905827101e20f8c22991170c664bf490583ce814716a45a9806d00a2012422984e925fe028a069d41928f209aa051c0030092445c31980d327a6028c2be87f681a718cc001804908a6036c1d881fd28f2092406940db80923ad406cc48d092202a2051c45327a60f448d581fd0c620b1c28c93890ece2ec4338409387ea1e72036c05116a6049a034c127241646cc5834051a90e1bfa001c04900060144034849100da13143e78213133901b60248051245201b4297800301260b1c4cf89a1132a266c4d1851707363002049c003132101a60018093133a01244c8813908a601a48ca899b099e13a47a940938006266c001898f00a212fc0248003132204e42298069232a163c3e7899513460ea46e24069a18e000c4c882c700920144229899b00d2046408a8093133a39c425f8d112312184c2128f9313e20c240e0816b05e1024e09c86310fa21f34aee897103961d2c190867b22460b6c14181e10cda456c10f85170a5e267a034c99b132204e42298e95261239c477e84cf133901460248453000601444cb83cb024e523439b86f9132204e416391231d2a0be410a40518006012424689968007012400180510b5624fa028c4c700a2112c21f91d280a304840288049000648a424880691066299455f83a1058e2d0426691170c1a19d452782f904a20bba034d0c7024201a4184816d2b360e8401888c480d301a40249273000648a4036852f092245f40a880930146106c55840a3957a145c08980a32ab60cc437785a319ee541a051c579058e145c09080d90146457a06cc2c7082220340fb8e0f2afd028e19b93f48127131c28940698092000c24885ab14c1014602480030922114c2d589728007000c297922703da01a408980a300a2024c2188f7a80a3014454a8a5b058e0124229868501b20be481a40d98092114c10a8f548147431c028804908a61a1430b8309061a3e540ca8a448127014452d82c7244e2a6c02484530d0a01b40494069a44e07b40288a5b058e2a6c02484530d0a01b403480a30127024c20d8a9481473c9c8ca8ebe812715542a7874880d33d548ca8efe80a3))))) (q (q (q (ReplayFast.packedGroup 6 0x39f427d88a881c7014403c807f1b42059c2778e81114a134445440d980fe01e40a381551c9211ac73f40af81b201446d08175015d036602880bb074e03341f883a9065603640c284c72a2903660ba95651152038c06c40bba7de0e9a05ad2a911dd014605a80510b46027403d807f00fa4d747b082570be5014645b809d115201fc05d807b00fe01e495980510e46540c49740e3916e01fc03c92b300a21c8c3a6891481b301fc46b80bb91aa4d2446340b582ee02be30b825d0ca90296b198423075101b672d8e870ab239ea035c06b00da028e2578002810f0974995406d9006261c439806d05f201ac0e3807f00fa226c31594b11316168c15a93c70f6a17ba036c06b0986071c03e88732592342c4c5883f12da161c0fe8703130d01ae035806d127601ec03f807d010e240440192e10ea61e1c813898b25d6261a036c06d010e000c03f84ad094e23840e58880813f4ee43fa408780fe01ecb0192a880db000c03684a7120d01b603688e50fd60974939406d8006121c30b807f00f2046ca46873d0e821c9c35888890fd604e4a018ddf02b60ee4463406b92ba24740018487111a01ac48584a125be02a2035c003090e01ec26d886680a301fc03c807d22864aca026cd251a42177469540299d963cb40a48df2804f009c23d86690cde049409e842d09dd009e01395fb00da0d74051812302022c2404f806b008a085c313834d066e186c89b88c512ea0be40148045042e1d9c63a836c8053428432d4027804e028c036835d069a01340148050809b194c584809f00d60114051806d06b6493402682711c5e2552026c2b5010d00a6016806d06b60d741054027814601b41ae835b0052009c02640a39bde2c2404f806b008a01b41ad808792ea172c171885a80d7027c354806d06b6027c584835d069a127c9268421014a028cafd84410ca623040e8863d1446126c04384d911be51dc0354087810e4182051c5cb013e2c24036835b249a186c22380a305c62b1c833897524aa01c2051c0a5161201b41ad924d118201b405180a5013e0d741a6849f249a108430d80af016a238c05f8aef09b102d60f48070815f028c306811f013e2c24036835d069a56cc01982e30dda0c5a051c06d16120d6c052924d01462302052c06d013e0d7424f938b097e142c82784e5014a048c084802701f63c3a052cb0d013d028e3cd863c813f01b41ad809f0fa6168c1ae834d093e10840518441057a047c46f825100662d9407482aa81472c24037409f80da0d6c5848337249a00546068217181e2f246018bf30b5e15e40574093816e277a043c255020d01b6036864b220601ba036c49f2aae01b41718837072d01be00a89e680db024c325827d217e194c92685c92206021c9a1826f045a024c24f858f00de0e8cae883a50eb601b423e406fa68618f40374093810e172424f82b323920e5a043d0bf0ca6440c92685c9093e09c494386e30dca02e4367955705c60a6a037c2df010d01b605e878c806700cc46f964080d756cc028c1590065013609195fb0ca6082c1704049899207ca01fc127003e1f8c76e40099a461952003c1a70011000e913806b218e0124051800701b2114c0268a0900a2000c01f830d01e243a405a84e900da029426a806e807f013404f90cb007e0074049930c807f013404f90cb003608a400e80490006028c00380d9245e01ac22989ed007e4c4405d403f809a027c01f40bb8faa10a204fc0490006028c00380d900d6114c05d923f160608ac3ea84292116401c11b902c80d701ac071804d2416045471b80490146001c06c84531412000c24091c9013e048432981350afa11dc3fb41358242194c026806b09020124051800701b2482c08a8e3708a628248e4809f08ee4f4a090c04d0902432c00e804908a64a42071c0490146001c06c8453009a282407181391ea9038e02680e3022b04d410440e38092028c00380d9009a482c0018e3715ce3f5a05ac3e3024101be054841300de333c61c81fd023610ba037c62d00de2e9ca4682c702720864655406faa6a1dbc39f948c809b431c024845300a2001c026806f0006124c05a8395072e0c8c352834480df04541ca404d809a028c0038003218e01bc0f681f3016a0e42026d6070b4e445c91e86092b0651d402680b58092114c0a280cd1aad013602480a3000e0364026800308a6055c093817b09d223fc05282251c350296214858108c901be003804908a651d495081432636055a026c04d00d7445c30488230b3e0124229834f1b224a42027c1431c3a4a82026c397009a0c8c1ca404da18e014400383970926445c306800306d2006c02a82291c6e406c2ba4007809a038c003404d809a001c2639117087e1834304863304421104906804f24160f8c87491b3069a02d4ac8937502a2238c17581f4809f001c21f8441023e131c906834d000e131c88b82210c661824306804d0146000c02484531aae0e5406780bd21b604540fa857504b2409c15f404d800e131c026948700d61122026c00701c60dbc028805b244e082c0f181e503ae001c2638617041207dc02484531c9a028c00191170c3a08846f7923304c601343f98bff0b96114c1d4804f00de205480c8e211fce478a037c453085211945a582490b6614ea027c9e11bd5013600384c70412016c91391171bde10fc22081130442) (ReplayFast.packedGroup 6 0x118a092cc650b62319a091c613058a4ea42274121840a0d94023405180a22d2208ac0510cc104260288672820f01448b3410180a237ea07dc051026103e6028934e81d7014435040b380a202ca074c0510d35038e028866681b3014410640d780a2454a041c0831ad5035619e81fd07aa17ec2fe853d1b1610ea069d47501a5032614b828b061d02d610c818c8143468c25b409b866e1012047d519276d023608d911a8117091c3fc40838d26348a031c01124860dc42bc8216806f20dc9058029062e0acc1f190cb003a012c01b86530b520624038920b075239b44fb4037a4160c5c15990cb0096006c1f1803700c600a435480831dba3a847568ed100023b5c56382330a6e49fc06b83b50a9a00148df86951da61cd442383db1dbd020e90583170566432c02583e3006e018c01480831a12026c5944083805201c40418fc7121a07f4622408380521aa40388ac70a9a046c1619277004e022c1c591d30105022e27494b91f8a39cc8249059208207f48df406380521aa4198920b00c60c5c1599203006e0f8c865804b003e0c4c0458ead1da2000476b85370bb20ed476f8a8910fa4584a2a8abc8117046c0458071134e20e4550408b8b52342404d83ca80c7018c2a68f8d01160acc18b408ba41639d41f190cb2086012c76e81551f724184347838b230a416c17b904a80c7482c0318f8d1cea0c5c15990cb0032012c76e8155028e3ee48308f3d0d22471435f905b0376418a031c0290d522b1c18b80378566480c1f1940a80531aa432493a3000618d43048487006e00a418b831328f20acc17c800500c62adc32692032196560c025808b06621d742bc808c811708cc7b68f17028e3ab2031c003095e192431a8add00520c4c17c8317006e000c24393a30d52018c04686a92746192431a803700520c5c56e806328f2001411c8db90b96382c04585d91c05022e65481391771018ea3c80050aa6172c4a04029806e4e8c354802904a6018c3f783310b96022a046ca6515522afc09c855709aa17f48ce40638c92000c01b802900c6098c30b86550a12435c31a8add0c124e8c354801f011a4c4c22181eb2c8a5862046c0030a12110c4f0907280c74e8c12986490c1218d400186a91002560c19880a30eba12b42bc8aa915362afc08d838e805300a401b86490c1218d400193a30d520e3456e8253241246ccac184ad0c9a0e2c04682ad011e001405090df0ba6032403187f71d5a3b4c56f8ed0811f0c2c002801f037a4c9c27489e107b221e481c8fc52082412411990e2811b03bc865920906220e74134808d0ca60bac364408b8116408c2ef905c811717642ed901c80c71e8c8228e7720ba42e48264029a4164e8c1298029100209843f740298d524e8c32480370662028c30486350c2e2b7401481bd034a0c4413095830eba15e44d0402981d607340be832902f2342c13280290b9613a44f085db06e500de02886490c6a000c9d18add1e7a018406c80e304a6001401b80eb00c6486c831808b033a0c2c3f7902104ee37ec82d408b806e038c06c86490c6a2b74188927b1bb1018e01b80e32746094c06c86170d5208bc400809114ad00de02893a301c6094c00280b51c120364324863515ba3cf403080030d5239d401b80d501d20acc156830b2076566c141819b0c9a023c0de808b1cc21a2c1ec8062811f39d490d90df20c6174c0649067070e0fb4486808e81d3382406a8037000a1fbc810827705461ba434193f681c7014400180d9071a410c324863515ba3cf403093a304a648248d9920b000a3f1c76e933f1cea0e2c82d81d901f2412c93f831b23b50366324863515ba3cf418b8f8d05660364865804b028e3b7206cc6490c6a2b744f140b5816a4e8c12986490c1a18d456e89e30616591c5328467100102d69d182530c9218d43f78a65155204e40998f3c815f2a5404bcc6103fa02bc634809718c902be6308617016a02a44fd881f015d02d62578003179902be6328a9509ea175c052858703fa2162052c0a918261004633409f81960c0c0b381a103060614490934d05e5021e51e85b1147501fe200822680fb4af492e407b8afa54d203cd4b91ffa085a035c4d70b82493a028c05100d601e430f805080f318fc0e8805080d701ac3d49157010e01e482887a90e9e014403d807f00fa011405a892280fb1ea43a7915700a2011403d807d1246258cab988cb215617e49bc40798f52455c392809f0d5201442cf80a5015e01e4096804680f318642cf865500a2029405781d100fe01e4741859f07922f1c1589420815f01440e8807f00fa4052052d4950789027e43685a700fe01e403e87ff2a4e235c4c083bb0b3a0cdc28f809e810f01ac3d4808700a201144b18051008a02943d480871052186405791150ff502be3d4872500fe01e44a992b30ff6549c46a40a58f5221a4043d15728f901ae00a805180a201ac3ee406d89520e82028c06b117a01ac043884516a60364057805100f201f43bd806d014a39941d3805100f2000403e93ef1cc6062472784fb098e02ee08d80a8814b0bac05d818080db014406c877b074601e405780010c2e50741d483a7014a03341f993ef0656060407182ed0d6e18cc3fa822d259a01b2071c07900fa399c73286571cbd03660288079015e000403f80e327de39440748e8101b213a2074c07f00f2)) (q (ReplayFast.packedGroup 6 0x194430c861b0412003c060895f061a214c2bd908518fa12c46a340238c2e006432886190c3602e405e80f101e603b42bd815105720acc0968041188234dc67f80f702a6008c68f40418ca21864327807107ae1064328864f1a1e34ec6c38153029a2eec0208d3282a303cc07880b90032185c1738d391082054c066802311a1003e30c86030c02185c9529483057e05640078ac682931c64075412d8c324dac493820881ef186430d8153029a346c2368d2c819b054469740c18c32185c104817280b333e40a68d1c803301640b59483254a04b430b82e300320304683828b127205dc0798d3880330064301889f1091016600c860300b24d54424405982e20f640668019070204b415982ad0a9a114c32886190c06180430b861b0c9e18141718d671a0e05141ba87130d6a05dc69c830b1ac603dc697920f287e052434e83f11592002414995150d4a016207bc80b027e34d407b925082ef19443278153029a00243678d2e82e304b415982ad1a06185c49382e31a0e05140de83131a72497c0a68d2e828b194430c86170c36193c093814482df180c424416da636046c004416b8c32205c104861702aa35bc6a081d1188104b60b5812d102e193c00c8603051a3ef4149884882d704b440b89ad00321944301864f02e250649f9952882d348444f2415f8c32185c30d8b291a3501d6303828d05120bba00cc0190c32185c56380750032055a0acc6190c2e312a0abc6170b9625d46c64151929a341a065c617158d01d600c861903a2172c6c680cb106235240a8807503fa024203ac5b900e905460e885cb1b1a186410d815119c5032e00c861b03a2172c6c68b5b0c32032c0ab8ce319de187c8d28b4f0f520f4c6238a33043a403449a41578c32086c0a8c5b119c9032e2dc80ca821716cc51c40cb8c32086c03ac5b319d1006640b8019003e068c43588650b72363200cc10b0c9e01d400c80cb237a4c9a065ca4102a250fa00cc10b00ea43ac00c813e80eb0334065810b0ca2186430b861b0c9e055487591a92416002403a8b2882ab185c171414596520022085c10b028905461fb9084828b205c096c61904122bac4af410b902e51e4060c6170c3208241718d071a8200146208231008a293205fc4970e09022e3c28085882a5802040c54d04fd01e610c8ec280cf0ccc2d88dbd216e0a74045405f882a13443c591b480bb49948488c5a809f0c6470c402ba24200ac02e804f00cd017600b859f24fa00ac980805d00bd019e00b859f24fa00ac980805fabca56ac30483790c910176980802b0a5e005c90192a12636017493383072001017600b859f025a49f4177402ba602005c2cf802b180e47349dc8b1d06be081a015c59f00564ee4294814480574c0400b955529fd005eb0386a900a6186402e80170216581c30c80530d52017400b802b06923ebc2f883f929fd00ae30c80530d52581c02e80170b4e48fc0158faf108500ae02e80530c321aa4b03810b002f021400b802b018201e405f80c309e1017602e806700ba02049c8834902a2093c02f802f1e05017e9c882050d52169c46f805f12b5054602e80810b4e0cbc9c886a916ca042e1658f0281030814b0386a90c320abc12a8b650c261834308942900f20c8c24285cd235901e65b286110c1a38044ad80bf060901762d3808100ba50a42a2834f00f24534a0c895a80f301e40408053123624dc30c84cb226d01e6040942900f2042c0a2c633244e0e1c2b9410b8b4e50a41a7805d0d5238d446f8f0302d20bd4127960703f2389c02981450172042c16f8b3f186e29b20a2c6a9060901e60409429069e169c02e85450d5201e471a8f0311be05a419782f480f30204a14834f123624dc2d3805d2c0e1aa402981510ab642ec1c2929f05560c1405f88df028a01e20a8d429069e169c02e854512b6095498040818b4e184404082ef065e054480586a90b8e1e840a289e682a3184404082f12b664b42040c6a90ab6184429486090c3257a404040798e0256cc05c810b130a01e2040c5290c221c04ad986090d52169c2f682b7180e042c5a28080829f2f840a789b9192e329c0a88c25191a43fc3548ca8829f028c0a74151829e185c6ef8a0e829f085c0a78045193d053e595814f192e18642d39115141d053e0a78c9f02a22cac2d39273141d054610b8c57092a053c64f8b2b073e283ca93804703ee02320a7c21b042d051621c9564826f00545ec8b5d22422f2c3188a6f029e051457d8bd3026e1f0c32c84db179904de09b8bd70ef223645ea4145829e00545ec8145026e44845e58a6f17ae02a426a8e430f861f1433b876302a2121c4558bc3220e275a0a8c13717ae445c913860917a647942c086c6829f04dc5eb85b117a905165e8813504362f6209acbd1028a2f4c57d8135028a489c5e9413596ba02a42538134828b2f445ae813717ae0d845374137829e02a409b84d1179904de09b8bd9028a2f4c53785831cae493a09bc151026e2f420a8c14f0152054426a9121179505465ea814517a62bc44eb94cd2a4e407a09bc14f04362f645ae814517a6275c1638b53026d053e537814f17b2014c5e881452c962f4a0a7caf10b46185c88a89d6828b249409ec01517b104de5e680a922422f2c0af8bd50c5a133c28f901f24d504d65e582c7179a25c428c8bd48267133c20641318c46) (q (ReplayFast.packedGroup 6 0x559c2b792ed161e4e840c3804d04e2373a01ac023090e001c00c80090ca2186430b861b0c9e0e242f6956b158e36346b08d810bba3e4c0084023800e002432785ed0046001c00480351b12357c6c385db0072008c01a8d87000e006430c86030c02185c9d088be806b006430c86030c9e0e3401d943b006a082201dc019071a001c01e803b1b1900f600380190716032a01dc019001235846c085dd0dce35d46c080090ca2193c1eb82711a320ed45884023800e002432785ed0046185c6c38619158e001c6c480091abe361c2ed80190c0618042b793a10073351c11e83308047008c00380090c32185c32780390bda55ac01d84f50a0e2b1c00380091b1a34cc6b08d811af234ec030818f04f637f407383dd0e6a03aa01dc039000e55ac00c80230012193c2f6838d0c2e186c2588453007603bc0d381d300b236346998d611b0235e46ba8d6f00c209ec07383dd1c7a0c248c280ed1ae500ee003956b0012193c2f686190c2e2b1c00380091b1a34cc6b08d811af235d469d827b07c201840738e3d031e052201cc38b0031008e0118039000e002432785ef0032186430b838b1af255ac5634039800e002432785ef0c0219443028d891abe11fc2858d85120635fa011c00706d650fcab580231b1234c46c28d8708b615440a7402386d650fc30b861b096200641b5838d000e55ac004864f0bde194430c86170c36143c077803923662b1c011839d1b9e2eea01cc007001235c46978d6d1ad235bc6b28d5904f606740738108806b07947d040238032185c905960f05cd006e0e8924e800f055400c80091ab2001c6b7801b071648ac6b485df1ade00246ac80190c32180c3008617158e0cc42b9823d2742350200dcd6b1ade006400486190c2e186c30284bb08a6020c98b80ff241e48ac03140079ade00246ac8d69003613d400c86190c2e177c003838b071a359c6b28563000a4e846a0853703a233b2003c0091ab235a42ef801f0036006432885130a1603bc0038299000a08dc19840198032006e004922a8033006400480230a9a00ec01e801b1a0a35546a68cfd22ea45b433f80090c32186c2b280731a7e00d401c94770252348200dc03d0076008c2a680190012186432780c5041243b40eb804119fa006c6a882772cc2464437482a28037002467e864f0c32082487681d7003651dc198854d0ca2186c2ef805500e600e40948bba80ab19fc343916d0dd6598415182751a95010601e80cd066100f600c804100aa00f2020c0090032016a01dc019001200ec020805b9a9a01d46b04041807600640208055848208d46a940418076006401ecd0100ea343a01dc03b23820794946805b00ae00d41988041019a00f411f8d16807b177c6ba803d0d021a3493f8d18808300246ae8d051a26356c193803c8077008c2a680190012186430186010c2e186c32780c1066203146ae8d051a7e353401d81d90ae601046b0827102de38a40ef837b0cfe161429b916d05862abc6ad821f00aa0e1c05883691abe0eb424493e2818b00640608331018a033668685df1a1d031600c80c1066203146a885df1aa50316011801901820cc4062803b0a9a138cb3140c59a8a177c6a440c18182031467f82351a79031611d80c4818300246828d3f04623532020c0230a9a006400486030c0215bc2b985750662010406085df1a1a35446a28cfd021a598a060c6170c320cc404480090ca2193c69f8c4106aa161471c83cd019a0e1c6af40418c06180400c80230ade16b400485750a9a343c6b08d811aa635240ac8cfd2cc64644853924f07be03e2011c0190c32185c5638d0f1aa6185c30c8ac71b0200246b08235066217742e58d8c8033002430c86170c9e083c0118ac7045a343c6b08d8100323524135823b1882294c5278a4d0bba188200cc0090c32193c0f180188047008c68780230082030407886170c320224104854d2ad616b46c08d7902b235241ee8071047600ec1d6929321a64f8a020c0f1004615a46878d811b1a1774198823b00823522060c0231a1e008c6bc80f100461534004864f1b020e4c07982711a92263401d80c11afa47f48f040f1804600246b040ed833603a2011c155001235642a6802301da176c2ef8d830ad235dc1c980f101e7016c68a40f18482002467e86190c2e193c6a2803b252e35ec4c6827108323102076c02304820cc2011cd0d0bbe002430c864f066208f40118cfe819b186430b861b158e2b3454c83811171032e30c86030c02185c2b68ac6818308ec23440b995ee321203ac009047208dc68240598c32032a020c0090c32193c011c1e3283200668768208801f2a8419e8a908013340c004815503a235ba004c00902d2003c18681bd0289003e007881702aa0302007c00902d2008c0078155006e0c4c0d780cc8013185c01186190082310440b807501a20b040048019158e055a00cc0230032194430b861b06fe55ac63e8df48013205c30b86510c32180c300861b0c9e0c346b78ac705860dfc08d8573001249ec14940418c2e008c32886190c36193c020881700ea0b0402c830d1ade3504161947702d9016603a86170032194430d857b0082205c30b80230032194430c861b0c9e034405c80f528ee48bc98d95eb0282057cb2780588173006432886190c2e186c6a48d47158e12c41bf8c7d2ad5010601186170032) (ReplayFast.packedGroup 6 0x2fc51840ed8a0a142415d950e81d7129c00140db89a2004203dd041207a12d47b2400b97c6036c005802b17be2bcc2d180eb178a27640398def00222f7409b839b067a1344ada94cd090e489c0a7400b97c629c40768bdf01d62f145f2807b0b0e002c3ca95c117b903b64ec8be317ca03ac5e280ed17ba43fc00840ed95e6169c99580da81d72bcc06289d88017036c57d800a81b700545f3407b8ed2036c03d814e807322ac3698f8107da09ec01c40dd892e046c3e540db8e721bc40fe80db17ce18cc88b8647090e04dc3c1811b0bfa0b4a06dc1fd0ed216249c48be280172f7c0fe814f0016465c5f3400b80222f7c06d81370956002c0898da528c9002e5ef800b03fa053c4a587710dee541c5af40db829e10543868b5e800f001c06d40d9800e0a9206bc0071fc50336003882e8197001ca2640c5800e25da060c007121d02de00391368163001ca2740af800e44fa052c00727cd025e003926e8113001c30a40699b8e01a2041c631120901d60038dde80d3001c0348ddf1c8201a693c85a50b5201a4036c21b136d01a693c85a9137d016e1719062808b046c021c6a3223501060038654807b0cc482b89d2807322ac3d980090326035a008c0412242010400880430a6614bc0229107000612bc01e803900b616c4647405b8082010c299852f008a00448838003095e00f401c8c2119122e3c59280231546323c1c18300807b01040018487005600f402d86df014a349a02dc041002202a45cd805b196a018c28f8cb680c7104c1a9948c80b7008c0f9403d808200ac01e8cb90b6232da01ec0410006121c01584d5007a1d143a387390ec213fca4680a4807b1354020802b0a66016c03185b3007a319c962910a80c72e7c8928c6280b716b43148041005653b41b5845d0249011602080430a5e2f6c09b804517d21b7c020802b17e216c45f740458082010c00886bb15e9010e0208043095e431c0218041095e000c16e4043800e01040318003095a121c02d801100862e6c5c78b8309aa1b7ca0085ad0e722b8c3af881f09fe543c5b984011745010e0208063000612b4243805b058e010c628811b164a2a8c06a8b371842528c6484043800e18ac16380410006121c008804309aa138426f93d50272523408d8413160a1cdc35586fb103e19c40ad815d22460b6c616851d0a2e037417d83d501b1010e31580410006121c2748043015204e40814043ab5a001c0088139103e011454a804303fa3c74354820880c713a4020801117b62fa45b084d5092204e4a018135098e12b47268f5280b701045f58c8b000612bc2568cb318c256b45ce4045815e319a020c041008a0052026c59300d90116020804500c6016c008804d03e6014c59d404d809a016e00895270b4e01cc02d8a8500d22ac202dc5a70022016c039c0072229016e02081d1234a1e9c850805b0022549c02382050406169c30f8075119230cc55a88cf00e630c203ac04103a246943d390a100b60044a938047040a080c2d3861f00d2247c65b8ab5119e32d4039c2f905fe2422034c04103a246943d7867700b61004ae0806923f2029ca80406980b601040e891a50f5e19dcae08401287a330c498834880b7001c02086a90022549c02381f70b4e187c88a8cb91026016c6334063800e010400880630986071c59a81d1197a36f489b8cbe80c72cd46598ab30082187c0318cbf270e162c3d787a70cee4284020861f002232f4ae08333119e30bc14e82f90915018e0038cb30082187c008890f204e01c463081f700b712540464055a34a1e9c85087af0cee187c4678b692b7e574c17e82fb0201013602081d1167101060268cc103e22fcc008805519762b84665804d1982010461a805b18d240a4219405b80aa32ec586801080ab010461a804d1982332c02d8ccd0802015202dcba5167a01346608041186a00446f78c6928ce1dc437b80598236541a02ace6f10b101360038b3d0022005c6668ccb008230d42d391151976100449e804d2b7e1e4c8508665192601541a4821680ab001c59e8011002e33340208c350b4e445465d840119960134adf87970ed62aec46c8ba4809b001c55d8b3d0022005c6668ccb0b62169c88a8cbb127a160410b83492c564ee4649809b18d101060038011103e441c660403d973a00ac5d1403b800e42ba01ccc8b0056324201ac59f0f42421c1ab83511bee4a02008c9b313b600443548a1e8023004451089db136600d450c899b0006121c4e482c7095a3cdc04b4035939200ac2d38a1f133628742d880230b96286c06982d88047169c00ccba10005004650e89b30fda02dc50c8017143e169c4e486250fd22da42d881d1249e309c31f819f05f20bec3d487af0e72455c33b95bf07be04040738ab501d6286c39085290242004417f88de8023001c3f682ef048e0944b1c92eb084e17e47298451014e10d493b89fa8013039c0dc8502800f008c24380070032002432886190c2e186c3278605002201a42f7803508a6483c3498ac7177500d632780192416194401a861b00d20f5c00380090bde008c30c86170af62c3c25d80ef009a0e740448355038e593a008c6510032186c03480070012193c2f680230c32185c01c8ac71b1a35846c08d6f17761774173858d00222b8458740398ca2006430d80692416001c004864f0bda008c30186010c2e)))) (q (q (ReplayFast.packedGroup 6 0x156024805f002a00f401a805503a246943d390a1011a0744024805f002a00f401a91a50f521d3c39c80550b4e1aa411190872772029c19b8011085221fc02e405580aa088c05340558d52074430f863f0f621d8c3d487390446421c02a80a91906306c9ea88aa80ab01b4008403580be00d40f98049007a14a445d804500aa1072022d14103c61a5a021c0110736553201ec0ad009200f4a93804703ee074402f8017234a1ea4378809100a2011402c9507063a010a02cc05f01220124056801703a2469401e9527008e07dc028804500b21e9c37c87af0dae1ea430f82cf023a045c063879f0a42148c0598bbd19ba25fc10c911f00d6090c12282fd05f6037c08340b380be024402480ad002e07448d2803d2a4e011c0fb8051008a016430f82cf0f52031c3cf85230a42045c08e87af0cee02cc61d8bab129e1f94a1e824b01c60bf417d80e707fe03a2059c1d1234a1ea439c8495086a02cc469811481671ebc33b8ee280b31ea43788059176d01160e891a50f5e1de43d480b30182125402240c7882a0042060ccd921ba3ce45d640b3a34a1e9c85087af0cee1ea43a786f1018253a42f185e105420a7c55a861f128e30e45d492cb119e0ffca83819f022e02cc00886b902c6570a060d1a50f4e4284046c0db259500f60e8805f009202b400b91a50f4e42843d7877900a2023401e8ab52596036c512408d83a201240568017234a1ebc3bc85cb1466042c04640ad80be01440f98035012726e44dd8ab5137900d602f81f30092167c01a84cb0081024602f809103e626ba048c1d100be46943d786770ef202a40248051002e2d6c04980912a4e02b43698c831e7231fa056cc191e72306a048c05101262d6c0e891a50f5e1de40484093970e2e2455a8b8a8123280c79c8a00811b0744028863b024e0b8c76f87f723560a041e840718d5207ca033d2a10a5a1ff202fc07100ce017c4d540718092014c02f8067137a074431d9047137501b62d382232772029caec4067802a01242d3805300be11d400892772a4a074450191a50f52455c502806713d1017e02481b700da017c024804703ee07448d287a7214201440388afd011a0a748cd82f9162e44e2046cafd03a246943d387430f5e1b5ca428243049616b41078b4f0d2e524c0538b2d0ae21334574813906d604c2038c06d00be07448d287a72142187c5b488cf053a0be48cd801480db01242d2807280bf012402984c300be12a42d58afe80bf00440e88049008e46943d4874f16422c445aa95c302c203ba02ecc0b00b901560e891a50f4e42844d889b50cca26ea024c055009201b202ac04900aa086c51640558092086c02a8a2f03a2012431d85b1205e024a02ac055016e074400a80ed2a1e426c96440558092086c511804900aa086c06d801b0b5a543c4ef4055809201540e891a50f4e42840088dcb0b62086c51740558092086c5114049802a074431d804905c60a42024c1f3043607448d287b10ec61ea402a804919d2334400884d100be31dc0348027091d017e10d8495015a16da024c01103a246943d390a10c3e005410d80550c7601246698b69119e0a7418f4049843607448d287a721421ea400a80551b9653442d882f9009202340388c4300be082cade86130b2631e2046c21b015a01a463c405580aa130c05b80c104360d5457c405583e6015400a82b5002200540e8863b063e534202fc7ab0436134412694f72c26017c0138c230736328202fcc770736305a02ac1f30d52086c5fa405180be0154063808d03a2005c8d283310f5e1e9c33b90a10122039436980f12b7e13dc028881900d22072078ca9d00d22a32072c0c700be005c198808d0b4e03c2048c05f018e07448d287a72142005c198808d0b4e006c96580e5012103c604885b101cb58ac54e408d80be039402381f700aa125430f808c81cb017c063952700aa125489a87b10ec61e9c85087a90e9e1ce43e6801109a254348f993672402372c431913907ce1ae40cb828701ca02ca063c05509ea204202fc0f10022031c89a87b10ec61e9c85087a90e9e1ce410d805f151220ac02a84f509a248046e58863297622ac1fe840303220a1c19880b30d7247cc8138a98818f126c02a405f80aa13d410d80f5226a1ea439c874f133e06c4008805f018d03d602a821b092a031a078c21b133d03be383923880ab005410d8055157a267c0078a4c80ab03bc4c78a3f100e0ddc19881d100aa2942077c0150d520cc4077800f104a29840e88055158103be00a86a906621f344c881d100aa268a063c069153102b624a80ac817f2f045df90ff16fd02e613682eb0301003e0db800e8097321460f80b90599003e261800f24161e64b07932d00961eda007c00f01463f7a007c5ab0986071c0208265030a00440b0960f0f32098c15a80a30076121c25184a911da01c404f80c7017e27040078dda817f0b0c75d919f1dc1003e0fb8071013e07f4007409f9462300c0778b4d19aa004404f8027017e31ec1b8811b1eb244c204fcb4d19d6004404f8cd501e228c40608ced269203ce1cc816481e31f64652809f19aa300c4608fcf0eaa1f147748e42813f300c04f8a3081df2d3404fc4c3038e010404f80b719da33ac2d89365176a0b1c17c82d70c56233c3e186771fbe25bc14e8927060e098c63e85e3159a08cc7e440bf98f6) (q (ReplayFast.packedGroup 6 0xf203ec01f02c2005c04f803d0a3201d401e84d1002a18ac163804521fe16c4ae9885f0f7e037c3a78027267a039a022c0c1073649ac084841501e2009c022401f82c21aa406280dd0d52005c04f803d0a32007c3a88def027a0214048401f87364b84a2c95c301de009c0544017aa4e005c00f8e3500220224409803d00fa0484080801b01b901f606e803d027a0e6c1a480f900fa03a2044c011002e007c71a803d2a4e028404440b78b6204c2050c0dd026256141a4800a8113004400b801f007a549c02ec1210202037428f867d016e022200fc011002e003c01e9527003e1334274802700ba0e6ca6682230241017607b83490242147c31380bc803f204c0079527002e00f400f860d0c3a56cc02e83370186088cb0380ff017e07e41cd82f901f2028432e40c3807a0484080851f003602f605980e501ce0b1c20a84d10f3e1efc08b405d8c1250a200fc01f002e1534080800f007a549c00d80c10166017407280b589a2160405a401b873602dc00d94cc803f003c01e80172a4e169c09080bd040608149dc822305fe0cdc1d480bf0736007c07c907a803f4ee4294801f25ae07e4076914d146d02fe06080b301ce037c2d88404817b38340904089826e009c005405980b2169c061808908ea003c0908011007a0e9c28f85cb0202033c15980bf04e209ac17c81a9250e091c05e86270b320e6c3c38fff11d21f0c98e40cf80b2169c06182e10112010406788e7283d033e0e481c111ce034412781ce8187016400780d70b9606b4093810105c63b7a05ec0c100ba1f94072408980b2035c08180d9017a48bc06183af001e049c00884752a9203f40679359007a0f6427a81010b963bec7628daf020e3b9c1a78089075208e477a839b00b9041e1da927f23621eb2081c121007a147c0618059075e11d400784cd09ca004407f8101130602aa06cc0bd019e016423a85a70202172cac1860f0c1214ac02080d907520fec1be854b08ea003c94f83e3070e1af47cc85110ad6041c1868f3e8113016423a85a7001e035c08085cb24ee0044782803d02560ea483f839b0155016602c8089001e2b1c06b81010b963c14096879b1fb1022600780ac80b30484044809f02422b1c08e894b00b21d9c3b9853100cd02262d98088803b0e1491b802f003a1b6a06bc0a3028a035c08141458986071c2878113038e130c0c185ab2c1e028c3dc920b05c640020a0c6a9022904d62d880c081af12fc2548513026a044c4c4860f0c164634254835d27162d1c0e481c101ae432c1f74135838e044c0e08309231a0d741a68989213a2312098c0e9001e0252096c1fd013d04962568002821318a460040bf817a0d9a05bc51f0c4e0c941cd84150f0a57c4a7e952a81630d2409040938182199401e408f84121eeca2880739b3a08e4754405580aa01cc354902700dd015635485a300aa024c135826f055e0b8404780b126ba02fc04c8b652212184453b88df06460cd2058c6a900de01cc02a82f9002e00f404f851901620bd4049840b016d02c616280b081271aa404781f7007a005c04f80110126058409e80dd017310545fc40938d5201bc02a809305ea02e404c886e81db0b2c10840b9802e0b2410540b18022042407f8b1b22ed023e06280be80ab02c400b809f007a091c17c80550242189c05c40558126015412b82eb017e005c0c284c70d5201cc01e809f22120aa404740b9915e0482058c2eb012640fc05f40578c4e22ba02ac6a900de005c12880930b46015c35485a303520b7c7da805480af096c1058057017101ce2d18073017d023e0768055026e037400581fd011d024e0d28093055e1aa405840bf8d5201ba049c093034a1aa40e986a92175024e2d18199016d00f601e8092802b005405f404b802a012a04fc015013d048e00a81ee810f005404340fd802a03f2090c015042d047600a8c40822f005462e4115802a26fa086c0150585042e00a8c0482130054a5c4107802a1bf2081c0152c9d040600a897481ff005425940f9802a55e207bc01511b503d600a880481e3005465840ef802a3272076c01517f503a600a8c0e81cf005460f40e5802a2dfa071c0151625037e00a8c2a81bb00545e440c1802a313a059c015187d02b600a89a6815700544fb40a7802a28aa04ac0151479024e00a8c0c812300545b6408d802a2b12044c01516b101b600a8b0080d700546704067802a2bb202fc0151781017600a8a9080b700545984059802a295202ac01514fd014600a8a14809300544ea4047802a281a022c015190d00f600a8049189a004401e8045001e337ca65804700a233d420080dd190a009c1f58cae80a300540248c4d007a01140079027002e321404f811b01aa2b5a024c03d018a0112023c015177d011600a8a3a807b00545ab4035802a0254883809e803713440544015806a005402f804903a218ec1ad8069008e07dc01e80450d52009c31c91a50f521bc40288451002207448d287a70e86029c00d80ab164628442d88a1280a3131c09195b30a920ef441a8088808b017c0f9803d009200d4034804706b6017c02880930b3e208c93e8066807b012401a8069008e017c0e8863b008a00f422884e900b500f602f8049006a1f240f9403580be01540548049007a00d42d381d100b2029c32187a90e72031c88e843480b300f402482230069) (ReplayFast.packedGroup 6 0x1342298047004e049c00a80370146012c002803f00523b744d085550aa63b4c76f931107ee00bc1d581431d5a00740328e90806f014c0098047004e049c0288ed30006028c0268453025e116c76d923f077e04441c6922f006e0124a288eac80a7011c0138127009a114c147404b802a011c0a5804a80a3004c0018015008e009c093838b1b463b7412082391d9651e4002404d804e014401d804d1525014608d8013002a03ac0a78051008e009c0938053142600ac506857d1db9014e00980eb008e00540a7802700a2049c2c08edc80a3004c02380eb1331013600a8027029e02045c0404b819208aa024c01323aa1922023c0130052004c05181f2807b00f40094041abba004201ec0a300e900ee0758012806b004c00186452aa62672019c7bb023201ca018c041004e00cc018858c8067009c019858727a6342c6e74033802600cc3e780348067004c0138041017603ac019858d006a342c8d593d329f21d9c3b490a10f2a1994ae089ea806b009c6e74033804e00c62d18dce804f0494009401f815e22b200bcb7b166d00569d18013803e00440098015006200f43548035097e00ec685809f0a32005c06080330ea2012a00bc013004e363cac280170f8100d601a8013004e016a01ac013004e005400780508067004c01380f12c0a017a00ac1230d5200540194013806200d400a8012806b007c01880130bae016406b8035008e03d402480ad00760b1c05583d5013e004401e958506920142018c0350229004e009801f02820132009c031003e013435480530025013600f803380660252025d3bf0079007e00f806e804b043c2154015802a029c02586a9010e00f4024804d00a2390c3df915700aa027c3bf801121fe00940558069008d015672187c10ed6169c05688d9024258ac9dc809b008d013600a8049014e012c3548087007a009c023804d002200969a484d1082a165401295d2809b0054024862b01ea01343c387c301b61962026c77f2b5202c404f404b802a01ba022c65b12861792013c027008a2c2400940459612009c0828114802704540188015013e004c24385ab00d900d600a806d006700c42d58487002a00d4071803d00ce2b840088f6700b500c600a81f2805b106c099401f802a01b200bc0e52c0a037a00ac03d003e0054007802d05d60be4008816702c2005c04f9109276200c40198027163603741cd85b1119e456438f40338a3203742d8839b2be204da018c015001e032c074402d802a003c01680270022011400a800f005a009c00f801102c2005c04f803105de0b1458d803b007a14643bb875121560372018c015004e007c00881610196005c04f8247007a146401d806b0f121e1c3aa87c32156037c6c780c0805b004400a800f007a00b400b809f0a32007c0088161002a003c065813d016e0d0caf880f301b900b620a8136803f005400780cb002e027c008802d05e60bc412382510c260b14165803d0a3200c403587850e7600cc0258027003d012e58d8777008b106c005401f898604a400f81868067130c00780990b8a061c089813d082a0132018c4c30b5202740c381d50a4a0d8c99b402d802a00ec00a8031008a005c04f800f007a146406584cd002238d401684110c260bd4123825100d620f43c4804b0eaa497406e402d802a00c40228017013e003c01e85190196133417c80111c6a00cc076802d048e01ac3c287870e761f0c02a85f70cb90156025811b009b10ec06e40458366003c26180990e0e015c9824033802a032c0078031036641d40088e3500664c142ad83050c1a184427982970c82017401e4031802a003c71a804500aa171401680330062013202bc2e9221209a2016c02d0099015600880150986032c00b809f00aa16a404e818703aa4e5c0898337266e0e640768247007a4aac3c287650e764f24b04810c80ab00540078055027a005400b800f013e0cf406e4055802a003c02b81c500aa01140088e350986032c00b809f260a156c18282e5058a183430882cb02760a5c09f803d074e01ec8f6936f06d20c8c58d80ff0aee2b1c03b406b8b324de409a4057802a130c0c1871700aa003c98282cb0251015602282f9002a003c71a84c3002e027c0df81af03561c5c03588df00660bd408f803d048e015402b8663024101ae00a85bf006200540078e35009a015600880ff163600540658017013e00f428c8055058a1e7c3df88cf0261015600b809f007a2c6c00a80cb05ea091ca5780b70079011617c80150196003c71a84c3002e182c307861305ea091c127825100aa586c0df8717215200cc022809714e501563098015001e4c12022c03d013e04840808627295d007e12f8040802b004403a801f002e027c01e80150d5201546f7804507360372022c2f3048e14649558091011604da00ac03d00ea005400f806b00be03041cd84d1002e027c28c862b008a17f416293b505e21d5417c87c52c39005603a801f002e027c01e85b1002a02cc1cd95850e3e03bc3c280270eca1cec08580a928ce0b44b044015807a005c04f851909a243fc03e80df004e039c20a8015048e57f4072401589a2175c17982f505f20b148bb862b002901f687f85d7083618a404987bf22ae1e7ca549638803f01f40468075002e058400f807d025a01ac04f80b3010a009c07c82a70079021605980a90172))) (q (ReplayFast.packedGroup 6 0x824759800d1d5d00460078011003f007435489a8803b003c00389d28023004c0018009003a2adc90580eb004e003c0938007003e00ac2c680010022008c1da8e930272284a011c00f000e27d2008c013004e003c003802b0b1a000c004920b066e121c008401f803a007c0114011879e0e6489880108047004c075800f000e56b4509401f804e003c7d986a928b50076013800f0037006435489ae80130024009801b0c265064075802703da0bd419680248037004c051800f00060074322801f109e0292004c027001e006c0048019056a26ba004c00f004e049c004800700461634019802f03ee00b2017c0130146003c0038a28805b003c00389d30026009c00780070b1a03aca8386f50e7e24a450940238026009c0078127001200ac15a8dcf011d006e00980270146003c0938009000e1f5c2c6921300610066013800f000e281200bd451001f004c0518013001e0314ac680070839003e0388013001e009c0048007002e1cf43c380191716046c06a8bb303e6008c5de80431771006600b87410dee003c0048007004e0b1c00c80a901760f540168cd28033004c00b87410dee1cdc3a18007004e006c00c802d802600240038003003a046ca8381f7083a342c2d3940b2b0638341c6861101a600cc2ba8175060e0bc200dc0130012005c163800f000e00b408d83d5008e006a016c013002e1cdc3a18007004e0066075804118b5005e00b8018803703ac65140198026001c0138b8b02364dec0758b96802f004c007801101d6009c00380170152326c05d937a802f001c013885519063bc462d400f8026009c0038071183a046c00b937b001d005e009800716fa0b1c0138c1d02360024023800f81d630a2004c00706620024354898e8013001c19886a903e6004c00383310056000c24386a9131e03345264007801e00248838007004e00bc2eb81f30b4e004400c8b5b002e2a0454e801b1535005e0078009220e00bc0f985a70032004400b8007004e02a40168c1b016a3062016c013001e002401781f30b4e00640088017000e009c0548401005a03ac62c8775029d005e0098007004e00bc0548003001e00248838b6f0802121c00880eb17124d2c5c0400f800e009c4e28013058e003c0138009000e00bc05489e9002203ac8f289f90a2a25c2007c007004e26bc1d6802f004e0cfc004c03b0012001c013802f0152003c01e8039138a0b1c00889710a32280a007c009000e009c017807513fd002600980eb000e009c00b802f182e02a400481fd16de3044007863109aa486472340178012005c01a8007004e00bc0548401006d00e6003802713f100de009858703fa2164003802701d6316201ac013002e001c01380eb18a9005e0098007004e00bc0548003090e005c03f8c76802f001c013802f01521004007c0090b0e07f4229800f1fa6009c097846d1df2013c0a392091f35003e004858703fa3f4ca3b81431ea100260098027000e03ac4cb8a930026000c2438007004e00bc0548075150201fc54e40078236004c00184870052001c2d38009002e03140088415001e449c39e87370e821ce43c386f70ebe00d400c803709a222aa01bc5a70bae00dc5d48cd72a0e0e6c0fb95830812544a01bc0372baa2eaa01ac0130006121c89387410dee1cdc20a85a7006a2dd40118037187100d6009841510aa1cdc3a086f701d61d0c85085a7003200d401b95e116e100d60a795dd16f1006600c8012802f004c2d38003002e03ac5d089cf029e0b1c023948c802f009c09396070bae15342c0822900f227442d785cb1e0900260098009006a005c01c80110046268c42a8415134216ec39b40398026169c062801110aa105401187370e8200e454540358026169c0018487006a003c0088415224e008c39b8741157e00e637b8036806b00d400e40178012100400885a710aa105439e87370e821c9c37b9507006e07dc2a58e0d066e0edc56740098026264400780c50022008c5308a5914ce21545fe8a64800f004c0148003090e031c3c18007001e031400b80091c2a004c0628003090e1e0c39c875f007e03ac3a086f72a0e00e420095ad150500e600788f100c614645604009802600a4003800f018a000c24380c70f06005c39c875f007e1cf433b8009002603ac063803914ba0e3c53040398026000c24387830e821bdc01c82c72a0e14d442840398a6e0cf4a838a588013004c0758003090e009c77c85e10bce4654a8a846d04f63d443528fd300c225cc83481ff03f600e48e78009067603ec52c403f802603140078003090e2af401f8a88802f004c062800f0e721d7c39b90a10e7a19dc3b68003090e005c025804901d6011c6118c9508021ecc0da8ca10c5616c4022404780261d0437b82d30d621cdc37c8003090e011a024c0130006121c024404b802603140078003090e0b1c024cba716ee00fe06d88aa800f004c0018487018e1e0c39e876d000e0b1c4c880171399001e0098003090e031c3c187410dee1ac439b86f905a603ac009801d004e049c0018645007e01244c8899f00c604e429a8515000e3a62024c0130006121c59b89cd008f04e49348082807f004c001848713322cdc5064037aa0e5564aad402f8146004a014c0130146004c07581f3135226d4ad689b0803b00540238027003a1fdc1e580d707a2012c070401d8026) (q (ReplayFast.packedGroup 3 0x34000800b0012500c00c8487002218b4a46873703da42843a1800508ba1564721400d8026006c000c001001e00340f680e08037006400384d50015004e00c84af002500668638012802f12b4009400180022fda005c001001500460008b66801f000453a400d80022d8a004c001026d001e253801280070b74000c027001e006c0098007001a00240008003090e0082006c01300561aa400b4009801e007a000c00f004e000400382b5135e000400382b50051001e0178019000e56b400e400180220002003c01301d6003c0038a128003004c00180090716482c0518027001e049c00380bb005e000401586a919ee) (ReplayFast.packedGroup 0 0x3002a004c00c8007002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37164 : (runProg 6 (evenMask 217) (s37164,get4 s37164 0) p37164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h63 h64 h76 h84 h90 h91 h93 h100 h104 h109 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37164 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4112 u14 14),(R Z7624 u104 104),(R u1 Z4 1)⟩,⟨(R Z887 u22 22),(R Z5016 u14 14),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2044,(R Z5640 u32 32),Z2044,Z2044⟩,⟨(R u121 Z2949 121),(R Z6841 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4331 u91 91),(R (R Z7844 u104 104) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5138 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2239,Z5781,Z2239,Z2239⟩,⟨Z3352,Z7024,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z418 65),Z4583,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1581 93),(R (R Z5245 u22 22) u32 32),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5978,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3609,(R Z7170 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R Z699 u94 94),(R Z4711 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1799 100),(R Z5464 u91 91),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2673,(R (R Z6682 u104 104) u116 116),Z2673,Z2673⟩,⟨Z3801,(R Z7439 u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4152 u84 84),(R (R Z7695 u28 28) u116 116),(R u65 Z25 65)⟩,⟨Z942,(R (R Z5034 u14 14) u109 109),Z942,Z942⟩,⟨(R u121 Z2112 121),(R Z5717 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),(R Z6881 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z295,(R Z4434 u32 32),Z295,Z295⟩,⟨Z1201,(R Z5155 u84 84),Z1201,Z1201⟩,⟨Z2271,(R Z5803 u117 117),Z2271,Z2271⟩,⟨Z3390,(R Z7072 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z484,(R Z4626 u109 109),Z484,Z484⟩,⟨(R u1 Z1678 1),(R Z5274 u22 22),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2521 57),Z6126,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3670,Z7216,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4916 u14 14) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1898,(R (R (R Z5484 u91 91) u109 109) u117 117),Z1898,Z1898⟩,⟨(R u126 Z2812 126),Z6737,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3837,(R Z7484 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4184 u84 84),(R Z7745 u28 28),(R u1 Z41 1)⟩,⟨Z989,(R (R (R Z5060 u22 22) u32 32) u84 84),Z989,Z989⟩,⟨Z2166,(R Z5739 u117 117),Z2166,Z2166⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6897,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4513,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1233 u84 84),(R (R Z5174 u84 84) u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u126 Z2388 126),(R Z5826 u109 109),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3475,Z7104,Z3475,Z3475⟩⟩,⟨⟨(R Z541 u76 76),Z4650,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1731,(R Z5293 u22 22),Z1731,Z1731⟩,⟨Z2605,(R Z6362 u28 28),Z2605,Z2605⟩,⟨Z3715,Z7258,Z3715,Z3715⟩⟩,⟨⟨Z794,(R (R (R Z4953 u14 14) u32 32) u91 91),Z794,Z794⟩,⟨Z1956,(R Z5506 u91 91),Z1956,Z1956⟩,⟨(R u63 Z2842 63),Z6779,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3883,(R Z7523 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4231 u22 22),(R (R Z7764 u28 28) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R (R Z5095 u84 84) u91 91),Z1114,Z1114⟩,⟨Z2213,(R Z5762 u109 109),Z2213,Z2213⟩,⟨Z3317,Z6976,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z341 7),Z4555,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5213 u22 22) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u63 Z2420 63),Z5850,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3524,Z7146,Z3524,Z3524⟩⟩,⟨⟨Z599,Z4675,Z599,Z599⟩,⟨Z1755,(R (R (R Z5435 u32 32) u91 91) u109 109),Z1755,Z1755⟩,⟨Z2652,(R Z6526 u116 116),Z2652,Z2652⟩,⟨Z3760,Z7337,Z3760,Z3760⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4986 u14 14) u32 32),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1987 7),(R Z5620 u32 32),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6807,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R Z4080 u14 14),Z7584,(R Z4080 u14 14),(R Z4080 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4122 u22 22) u84 84),(R Z7628 u116 116),(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5021 u14 14) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2053 u36 36),(R Z5645 u32 32),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2955 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z247,(R (R Z4339 u91 91) u109 109),(R (R Z7848 u104 104) u116 116),Z247⟩,⟨(R u71 Z1158 71),(R Z5142 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2243,(R Z5789 u109 109),Z2243,Z2243⟩,⟨Z3359,(R Z7036 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z427 65),Z4594,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1638,(R Z5261 u22 22),Z1638,Z1638⟩,⟨Z2493,Z5994,Z2493,Z2493⟩,⟨Z3620,Z7188,Z3620,Z3620⟩⟩,⟨⟨(R Z704 u94 94),(R Z4716 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1848 100),(R (R Z5469 u91 91) u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2681,Z6698,Z2681,Z2681⟩,⟨Z3808,(R Z7449 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4163 u84 84),(R Z7716 u116 116),(R u65 Z29 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5039 u14 14),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u121 Z2125 121),Z5722,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6885,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4443 u32 32),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1207 u32 32),(R Z5160 u84 84),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u100 Z2279 100),Z5808,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3430,Z7082,Z3430,Z3430⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4631 u109 109),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1695 65),(R Z5279 u22 22),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),(R Z6162 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3677,Z7224,Z3677,Z3677⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4922 u14 14) u22 22) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5489 u91 91),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z2818 126),Z6744,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3859,(R Z7491 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4214 u22 22),(R Z7751 u28 28),(R u65 Z62 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z5065 u22 22) u84 84) u109 109),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2183,Z5745,Z2183,Z2183⟩,⟨(R (R Z3119 u116 116) u128 128),Z6911,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4524 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5179 u84 84) u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2394 126),(R (R Z5832 u109 109) u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3498,(R Z7116 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z548 12),Z4654,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1738 u36 36),(R (R Z5299 u22 22) u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2611,(R Z6394 u116 116),Z2611,Z2611⟩,⟨Z3722,Z7274,Z3722,Z3722⟩⟩,⟨⟨Z804,(R (R (R Z4958 u14 14) u91 91) u109 109),Z804,Z804⟩,⟨Z1968,(R Z5606 u32 32),Z1968,Z1968⟩,⟨Z2858,Z6789,Z2858,Z2858⟩,⟨Z3939,(R Z7530 u28 28),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4239 u22 22) u117 117),(R (R Z7810 u104 104) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5099 u84 84) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2221,(R Z5766 u109 109),Z2221,Z2221⟩,⟨Z3322,(R Z6990 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z361 71),Z4563,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1484 93),(R (R (R Z5218 u22 22) u91 91) u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5857 u117 117),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3547,Z7155,Z3547,Z3547⟩⟩,⟨⟨(R u93 Z631 93),Z4683,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1763,(R (R (R Z5439 u32 32) u91 91) u117 117),Z1763,Z1763⟩,⟨Z2658,(R (R Z6550 u28 28) u104 104),Z2658,Z2658⟩,⟨Z3776,Z7398,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z847 65),(R Z5002 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1995 7),(R (R Z5625 u32 32) u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2908,Z6814,Z2908,Z2908⟩,⟨(R (R Z4089 u14 14) u109 109),(R Z7588 u28 28),(R (R Z4089 u14 14) u109 109),(R (R Z4089 u14 14) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4137 u32 32) u84 84),Z7639,(R u1 Z17 1)⟩,⟨Z919,(R (R Z5025 u14 14) u117 117),Z919,Z919⟩,⟨Z2083,Z5708,Z2083,Z2083⟩,⟨(R u121 Z2962 121),(R Z6867 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R Z4346 u91 91),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u71 Z1167 71),(R Z5146 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u12 Z2249 12),(R Z5793 u109 109),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3376,(R Z7043 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z436,Z4603,Z436,Z436⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5265 u22 22),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6030,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3642,(R Z7200 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4906 u14 14) u84 84) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5474 u91 91),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R Z2691 u36 36),Z6718,(R Z2691 u36 36),(R Z2691 u36 36)⟩,⟨Z3825,Z7464,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4171 u84 84),Z7729,(R u65 Z33 65)⟩,⟨Z973,(R Z5045 u14 14),Z973,Z973⟩,⟨Z2145,(R Z5727 u109 109),Z2145,Z2145⟩,⟨(R u57 Z3034 57),Z6889,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4451 u32 32),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1217,(R (R Z5165 u84 84) u109 109),Z1217,Z1217⟩,⟨(R Z2291 u76 76),Z5814,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3439,Z7089,Z3439,Z3439⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4636 u109 109) u117 117),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u65 Z1703 65),(R Z5283 u22 22),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z6218,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3692,Z7244,Z3692,Z3692⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4928 u14 14) u22 22),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1928,(R (R Z5495 u91 91) u117 117),Z1928,Z1928⟩,⟨(R u63 Z2827 63),Z6749,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3863,Z7500,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4221 u22 22) u109 109),(R Z7755 u28 28),(R u65 Z66 65)⟩,⟨(R u93 Z1054 93),(R (R (R Z5069 u22 22) u84 84) u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2188,(R Z5753 u109 109),Z2188,Z2188⟩,⟨(R u126 Z3205 126),Z6940,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4536,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5184 u84 84),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R u63 Z2404 63),(R Z5839 u117 117),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3505,(R Z7129 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u12 Z555 12),(R Z4658 u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1744,(R Z5304 u22 22),Z1744,Z1744⟩,⟨Z2619,(R Z6430 u104 104),Z2619,Z2619⟩,⟨Z3737,(R (R Z7285 u104 104) u116 116),Z3737,Z3737⟩⟩,⟨⟨Z808,(R (R (R Z4962 u14 14) u91 91) u117 117),Z808,Z808⟩,⟨(R Z1973 u104 104),(R Z5611 u32 32),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6795,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R (R Z4051 u14 14) u84 84),(R Z7558 u104 104),(R (R Z4051 u14 14) u84 84),(R (R Z4051 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4246 u22 22),(R Z7826 u104 104),(R u12 Z155 12)⟩,⟨(R Z1128 u94 94),(R (R Z5118 u32 32) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2228,Z5771,Z2228,Z2228⟩,⟨Z3327,(R Z6997 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z366 71),Z4568,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5237 u22 22) u32 32),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2452 u127 127),(R Z5864 u117 117),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3564,Z7160,Z3564,Z3564⟩⟩,⟨⟨Z682,(R Z4695 u117 117),Z682,Z682⟩,⟨(R Z1787 u36 36),(R Z5455 u91 91),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2662 u116 116),(R Z6566 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3783,Z7407,Z3783,Z3783⟩⟩,⟨⟨(R u65 Z854 65),(R Z5007 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2018 71),(R (R Z5629 u32 32) u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6825,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨(R Z4099 u14 14),(R (R Z7592 u28 28) u104 104),(R Z4099 u14 14),(R Z4099 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4145 u84 84),(R Z7685 u116 116),(R u65 Z21 65)⟩,⟨Z926,(R (R Z5030 u14 14) u109 109),Z926,Z926⟩,⟨(R u57 Z2093 57),Z5712,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6876 u104 104) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z290,(R Z4362 u91 91),Z290,Z290⟩,⟨(R u71 Z1174 71),(R Z5151 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2258 12),(R Z5798 u117 117),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3384,(R Z7051 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z4614,(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨Z1659,(R Z5270 u22 22),Z1659,Z1659⟩,⟨(R u57 Z2512 57),(R Z6094 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,Z7208,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4912 u14 14) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1871,(R Z5479 u91 91),Z1871,Z1871⟩,⟨(R (R Z2741 u54 54) u61 61),Z6731,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3829,(R Z7479 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4179 u84 84),(R Z7738 u28 28),(R u1 Z37 1)⟩,⟨Z980,(R (R Z5051 u14 14) u117 117),Z980,Z980⟩,⟨(R Z2160 u58 58),Z5733,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3069 u91 91) u127 127),Z6893,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4460 u32 32),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1228,(R (R Z5169 u84 84) u109 109),Z1228,Z1228⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5820 u109 109),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3446,(R Z7093 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u12 Z503 12),(R Z4642 u109 109),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1718,(R (R (R Z5288 u22 22) u109 109) u117 117),Z1718,Z1718⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6310 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3708,(R Z7253 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z4932 u14 14) u22 22),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5500 u91 91),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u63 Z2836 63),(R Z6754 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3875,Z7516,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4225 u22 22),(R (R Z7760 u28 28) u104 104),(R u65 Z70 65)⟩,⟨Z1106,(R (R Z5091 u84 84) u91 91),Z1106,Z1106⟩,⟨Z2198,(R Z5757 u117 117),Z2198,Z2198⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6961 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4544,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R Z5190 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 Z2411 63),Z5844,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3515,(R Z7133 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u12 Z564 12),Z4664,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u100 Z1751 100),(R Z5310 u22 22),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2632,(R Z6494 u28 28),Z2632,Z2632⟩,⟨Z3754,(R Z7290 u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4982 u14 14) u32 32),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1977,(R Z5615 u32 32),Z1977,Z1977⟩,⟨Z2884,Z6802,Z2884,Z2884⟩,⟨(R (R Z4062 u14 14) u91 91),(R Z7566 u116 116),(R (R Z4062 u14 14) u91 91),(R (R Z4062 u14 14) u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4320 u32 32) u91 91),(R Z7838 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5122 u32 32) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2234,Z5776,Z2234,Z2234⟩,⟨Z3337,Z7005,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z389 1),(R Z4575 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R (R Z5241 u22 22) u32 32),Z1553,Z1553⟩,⟨Z2461,Z5958,Z2461,Z2461⟩,⟨Z3572,(R (R Z7165 u104 104) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z689,Z4702,Z689,Z689⟩,⟨(R u100 Z1793 100),(R Z5459 u91 91),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2667,(R Z6646 u116 116),Z2667,Z2667⟩,⟨Z3789,(R Z7413 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u26 Z866 26),(R Z5012 u14 14),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u71 Z2023 71),(R (R Z5634 u32 32) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),Z6835,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4105 u14 14) u117 117),(R Z7596 u28 28),(R (R Z4105 u14 14) u117 117),(R (R Z4105 u14 14) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4115 u14 14),(R (R Z7625 u104 104) u116 116),(R u1 Z6 1)⟩,⟨Z897,(R (R Z5017 u14 14) u117 117),Z897,Z897⟩,⟨Z2045,(R Z5641 u32 32),Z2045,Z2045⟩,⟨(R u121 Z2951 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4334 u91 91),(R Z7845 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5139 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2240,(R Z5783 u117 117),Z2240,Z2240⟩,⟨Z3353,(R Z7025 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z421 65),Z4584,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1582 93),(R Z5258 u22 22),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5982,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3610,Z7171,Z3610,Z3610⟩⟩,⟨⟨(R Z701 u94 94),(R Z4712 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1805,(R (R Z5465 u91 91) u109 109),Z1805,Z1805⟩,⟨Z2675,(R Z6686 u104 104),Z2675,Z2675⟩,⟨Z3803,(R Z7442 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4154 u84 84),(R Z7696 u28 28),(R u65 Z26 65)⟩,⟨Z943,(R Z5036 u14 14),Z943,Z943⟩,⟨(R u121 Z2117 121),Z5719,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3021 57),Z6882,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z296,(R (R Z4438 u32 32) u109 109),Z296,Z296⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5157 u84 84) u109 109),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u100 Z2273 100),Z5804,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3425,Z7078,Z3425,Z3425⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4627 u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1689 65),(R Z5275 u22 22),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2522 57),(R Z6130 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3671,(R Z7217 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4917 u14 14) u84 84) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1919 u109 109),(R (R Z5485 u91 91) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z2813 126),(R Z6738 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3840,(R Z7486 u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4194 u22 22) u91 91),(R (R Z7746 u28 28) u116 116),(R u1 Z42 1)⟩,⟨(R Z992 u28 28),(R (R Z5062 u22 22) u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2175,Z5740,Z2175,Z2175⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6898,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4515,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1234 u84 84),(R Z5175 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u126 Z2390 126),(R (R Z5828 u109 109) u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3489,(R Z7105 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4651,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1732,(R (R Z5294 u22 22) u117 117),Z1732,Z1732⟩,⟨(R Z2607 u116 116),Z6370,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3716,Z7261,Z3716,Z3716⟩⟩,⟨⟨Z798,(R (R Z4955 u14 14) u91 91),Z798,Z798⟩,⟨Z1957,(R Z5598 u32 32),Z1957,Z1957⟩,⟨(R u63 Z2843 63),Z6780,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3884,(R Z7527 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4235 u22 22),(R (R Z7766 u28 28) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1115,(R (R Z5096 u84 84) u91 91),Z1115,Z1115⟩,⟨Z2214,(R Z5763 u109 109),Z2214,Z2214⟩,⟨Z3318,(R Z6977 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z342 7),(R Z4558 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5214 u22 22) u91 91) u109 109),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2423,(R Z5853 u117 117),Z2423,Z2423⟩,⟨Z3525,(R Z7147 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4679 u117 117),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1756,(R (R Z5436 u32 32) u91 91),Z1756,Z1756⟩,⟨Z2655,(R Z6534 u28 28),Z2655,Z2655⟩,⟨Z3762,Z7349,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),(R (R Z5621 u32 32) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6808 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R Z4084 u14 14),Z7585,(R Z4084 u14 14),(R Z4084 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4123 u22 22) u84 84),(R Z7630 u116 116),(R u1 Z14 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5022 u14 14),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2054,(R (R Z5647 u32 32) u117 117),Z2054,Z2054⟩,⟨(R u121 Z2956 121),(R Z6847 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4342 u91 91),(R Z7849 u116 116),(R (R Z268 u14 14) u22 22)⟩,⟨(R u71 Z1161 71),(R Z5143 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2245,(R Z5790 u109 109),Z2245,Z2245⟩,⟨Z3372,Z7038,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z428 65),Z4595,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1640,(R Z5262 u22 22),Z1640,Z1640⟩,⟨(R (R Z2501 u104 104) u128 128),Z5998,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3632,(R Z7192 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z705,Z4723,Z705,Z705⟩,⟨(R u100 Z1853 100),(R Z5470 u91 91),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2684,Z6706,Z2684,Z2684⟩,⟨Z3821,(R Z7450 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4165 u84 84),(R Z7723 u104 104),(R u65 Z30 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5040 u14 14),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z2131 u109 109),Z5723,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6886,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4447 u32 32),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z5161 u84 84) u117 117),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2280,Z5809,Z2280,Z2280⟩,⟨Z3433,Z7084,Z3433,Z3433⟩⟩,⟨⟨(R Z491 u90 90),(R Z4632 u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1698 65),(R Z5280 u22 22),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z6166,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,Z7234,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5490 u91 91) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R Z2821 u117 117),Z6745,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3860,Z7494,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4215 u22 22),(R (R Z7752 u28 28) u116 116),(R u65 Z63 65)⟩,⟨(R Z1046 u22 22),(R (R Z5066 u22 22) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2185,(R Z5747 u117 117),Z2185,Z2185⟩,⟨(R Z3120 u128 128),Z6913,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4531,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5180 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2396 u109 109),(R (R Z5833 u109 109) u117 117),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3500,(R Z7118 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z550 12),Z4655,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u100 Z1739 100),(R Z5300 u22 22),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2612 u116 116),Z6402,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3724,Z7275,Z3724,Z3724⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4959 u14 14) u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1969,(R Z5608 u32 32),Z1969,Z1969⟩,⟨(R (R Z2872 u117 117) u127 127),Z6790,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z3947,Z7535,Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4240 u22 22) u117 117),(R Z7817 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5100 u84 84) u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2222,Z5768,Z2222,Z2222⟩,⟨Z3323,(R Z6993 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z362 71),Z4564,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1487 93),(R (R Z5219 u22 22) u91 91),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2449 u109 109),(R Z5858 u117 117),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3550,(R Z7156 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R Z647 u109 109),Z4684,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1765,(R (R Z5440 u32 32) u91 91),Z1765,Z1765⟩,⟨Z2659,(R Z6554 u28 28),Z2659,Z2659⟩,⟨Z3778,Z7400,Z3778,Z3778⟩⟩,⟨⟨(R u65 Z849 65),(R Z5003 u14 14),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),(R (R Z5626 u32 32) u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6815,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4091 u14 14) u109 109),(R Z7589 u28 28),(R (R Z4091 u14 14) u109 109),(R (R Z4091 u14 14) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4138 u32 32) u84 84),(R (R Z7650 u28 28) u116 116),(R u1 Z18 1)⟩,⟨Z921,(R Z5026 u14 14),Z921,Z921⟩,⟨(R u57 Z2086 57),(R Z5709 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z6868,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z287,(R Z4350 u91 91),Z287,Z287⟩,⟨(R u71 Z1169 71),(R Z5148 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u12 Z2252 12),(R Z5794 u109 109),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3378,(R Z7048 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z440,(R Z4606 u117 117),Z440,Z440⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5266 u22 22),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6058,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3644,Z7202,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4908 u14 14) u32 32) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z5475 u91 91),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2735,Z6720,Z2735,Z2735⟩,⟨Z3826,(R Z7466 u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4172 u84 84),(R Z7732 u116 116),(R u65 Z34 65)⟩,⟨Z974,(R (R Z5047 u14 14) u117 117),Z974,Z974⟩,⟨Z2151,(R (R Z5728 u109 109) u117 117),Z2151,Z2151⟩,⟨(R u121 Z3046 121),Z6890,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4455 u32 32) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,(R (R Z5166 u84 84) u109 109),Z1222,Z1222⟩,⟨Z2306,(R Z5817 u109 109),Z2306,Z2306⟩,⟨Z3441,(R Z7090 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u12 Z497 12),(R Z4638 u109 109),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u65 Z1704 65),(R (R Z5285 u22 22) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R Z6226 u116 116),Z2560,Z2560⟩,⟨Z3694,Z7245,Z3694,Z3694⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4929 u14 14) u22 22) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1931,(R Z5496 u91 91),Z1931,Z1931⟩,⟨(R u63 Z2830 63),Z6750,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3864,Z7506,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4222 u22 22) u109 109),(R Z7756 u28 28),(R u65 Z67 65)⟩,⟨(R Z1072 u117 117),(R (R Z5070 u22 22) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2189,Z5754,Z2189,Z2189⟩,⟨(R u126 Z3207 126),Z6947,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z334,(R Z4537 u117 117),Z334,Z334⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5185 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2406,Z5840,Z2406,Z2406⟩,⟨Z3506,(R Z7130 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u12 Z557 12),(R Z4659 u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1746,(R Z5305 u22 22),Z1746,Z1746⟩,⟨Z2620,(R Z6442 u116 116),Z2620,Z2620⟩,⟨Z3738,Z7287,Z3738,Z3738⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4963 u14 14) u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1974 u104 104),(R Z5612 u32 32),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2876 u127 127),(R Z6796 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R (R Z4052 u14 14) u84 84),(R (R Z7559 u104 104) u116 116),(R (R Z4052 u14 14) u84 84),(R (R Z4052 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4247 u22 22),(R Z7830 u116 116),(R Z164 u36 36)⟩,⟨Z1129,(R (R (R Z5119 u32 32) u84 84) u109 109),Z1129,Z1129⟩,⟨Z2230,Z5772,Z2230,Z2230⟩,⟨Z3328,(R Z6998 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z368 71),Z4570,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5238 u22 22) u32 32),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5866,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3568,(R Z7161 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z683,(R Z4696 u117 117),Z683,Z683⟩,⟨(R Z1788 u36 36),(R (R Z5456 u91 91) u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2663 u116 116),(R Z6594 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3784,Z7408,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5008 u14 14) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2019 71),(R (R Z5630 u32 32) u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6829 u28 28),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨(R Z4100 u14 14),(R Z7593 u28 28),(R Z4100 u14 14),(R Z4100 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4147 u84 84),(R Z7690 u28 28),(R u65 Z22 65)⟩,⟨Z935,(R (R Z5031 u14 14) u109 109),Z935,Z935⟩,⟨(R u57 Z2095 57),(R Z5713 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6878,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z291,(R Z4363 u91 91),Z291,Z291⟩,⟨(R u71 Z1175 71),(R Z5152 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2261 12),Z5799,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3385,Z7064,Z3385,Z3385⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z4622 u109 109),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u1 Z1663 1),(R Z5271 u22 22),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2515 57),Z6102,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3661,Z7211,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4913 u14 14) u84 84) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1879,(R (R Z5481 u91 91) u109 109),Z1879,Z1879⟩,⟨(R (R Z2743 u54 54) u61 61),Z6733,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3830,(R (R Z7481 u104 104) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4180 u84 84),(R (R Z7739 u28 28) u116 116),(R u1 Z38 1)⟩,⟨Z982,(R (R Z5052 u14 14) u117 117),Z982,Z982⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5734 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3071,Z6894,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z321 71),(R Z4462 u32 32),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),(R (R Z5170 u84 84) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5821 u109 109),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3447,Z7096,Z3447,Z3447⟩⟩,⟨⟨Z519,(R Z4643 u109 109),Z519,Z519⟩,⟨Z1720,(R (R Z5289 u22 22) u109 109),Z1720,Z1720⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6342 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3710,(R Z7254 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R (R Z4933 u14 14) u22 22) u117 117),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5501 u91 91),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2837,Z6760,Z2837,Z2837⟩,⟨Z3880,Z7518,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4226 u22 22),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z71 65)⟩,⟨Z1108,(R (R Z5092 u84 84) u91 91),Z1108,Z1108⟩,⟨Z2207,Z5758,Z2207,Z2207⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6968,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4548,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5209 u22 22) u32 32) u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 Z2413 63),Z5845,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3517,(R Z7134 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4666,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u100 Z1752 100),(R (R Z5432 u32 32) u91 91),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2634,Z6502,Z2634,Z2634⟩,⟨Z3756,Z7291,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4983 u14 14) u32 32) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1981 7),(R (R Z5617 u32 32) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2885,(R Z6804 u116 116),Z2885,Z2885⟩,⟨(R (R Z4063 u14 14) u91 91),(R Z7568 u28 28),(R (R Z4063 u14 14) u91 91),(R (R Z4063 u14 14) u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4325 u91 91),(R Z7840 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5123 u32 32) u84 84) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2236,Z5777,Z2236,Z2236⟩,⟨Z3339,Z7019,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z392 1),Z4579,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u63 Z1571 63),(R (R Z5242 u22 22) u32 32),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2463,Z5966,Z2463,Z2463⟩,⟨Z3574,(R Z7166 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z691,Z4703,Z691,Z691⟩,⟨(R u100 Z1794 100),(R (R Z5460 u91 91) u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2668,(R Z6654 u104 104),Z2668,Z2668⟩,⟨Z3794,Z7419,Z3794,Z3794⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z5013 u14 14) u109 109),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z2024 u104 104),(R Z5636 u32 32),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2946 57),Z6836,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4107 u14 14) u117 117),Z7601,(R (R Z4107 u14 14) u117 117),(R (R Z4107 u14 14) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4116 u14 14),(R Z7626 u104 104),(R u1 Z7 1)⟩,⟨Z909,(R Z5018 u14 14),Z909,Z909⟩,⟨Z2046,(R (R Z5643 u32 32) u117 117),Z2046,Z2046⟩,⟨(R u121 Z2952 121),(R Z6844 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4337 u91 91) u109 109),(R (R Z7846 u104 104) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5140 u84 84) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2241,(R Z5784 u117 117),Z2241,Z2241⟩,⟨Z3355,(R Z7027 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z422 65),(R Z4590 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5259 u22 22),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2484,Z5986,Z2484,Z2484⟩,⟨Z3611,(R Z7172 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R Z702 u94 94),(R Z4714 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1817,(R Z5466 u91 91),Z1817,Z1817⟩,⟨Z2677,Z6690,Z2677,Z2677⟩,⟨Z3805,Z7443,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4161 u84 84),Z7701,(R u65 Z27 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5037 u14 14),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u121 Z2119 121),Z5720,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),(R Z6883 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z297,(R (R Z4439 u32 32) u109 109),Z297,Z297⟩,⟨(R Z1205 u22 22),(R Z5158 u84 84),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2274,Z5805,Z2274,Z2274⟩,⟨Z3427,(R Z7080 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R Z488 u76 76),(R Z4628 u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1692 65),(R (R Z5277 u22 22) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2524 57),(R Z6150 u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3672,Z7220,Z3672,Z3672⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4918 u14 14) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1920 u117 117),(R (R Z5486 u91 91) u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2815 126),Z6739,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3854,(R Z7488 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4203 u22 22) u32 32),(R Z7747 u28 28),(R u1 Z44 1)⟩,⟨(R Z994 u28 28),(R (R Z5063 u22 22) u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2177,Z5741,Z2177,Z2177⟩,⟨Z3107,(R Z6899 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z327 71),(R Z4522 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,(R Z5176 u84 84),Z1235,Z1235⟩,⟨(R u126 Z2391 126),(R Z5829 u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3491,Z7106,Z3491,Z3491⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4652,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R Z1734 u36 36),(R Z5295 u22 22),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2608 u116 116),(R Z6382 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3718,Z7268,Z3718,Z3718⟩⟩,⟨⟨Z799,(R (R Z4956 u14 14) u91 91),Z799,Z799⟩,⟨Z1959,(R Z5599 u32 32),Z1959,Z1959⟩,⟨Z2848,Z6782,Z2848,Z2848⟩,⟨Z3885,(R Z7528 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4236 u22 22),(R Z7767 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R (R Z5097 u84 84) u91 91),Z1118,Z1118⟩,⟨Z2219,(R (R Z5764 u109 109) u117 117),Z2219,Z2219⟩,⟨Z3319,Z6979,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z343 7),(R Z4559 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5215 u22 22) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2432,Z5854,Z2432,Z2432⟩,⟨Z3545,Z7148,Z3545,Z3545⟩⟩,⟨⟨(R Z625 u29 29),(R Z4680 u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1757,(R (R Z5437 u32 32) u91 91),Z1757,Z1757⟩,⟨Z2656,(R Z6538 u28 28),Z2656,Z2656⟩,⟨Z3763,(R Z7354 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4988 u14 14) u32 32),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),(R Z5622 u32 32),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6811,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R Z4086 u14 14),(R Z7586 u116 116),(R Z4086 u14 14),(R Z4086 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4130 u84 84) u91 91),Z7631,(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5023 u14 14),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2055 u36 36),(R (R Z5648 u32 32) u117 117),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2957 121),(R Z6861 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4343 u91 91),(R Z7851 u116 116),(R Z269 u14 14)⟩,⟨(R u71 Z1163 71),(R (R Z5144 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u12 Z2246 12),(R Z5791 u109 109),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3373,Z7039,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z430 65),Z4600,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1649,(R Z5263 u22 22),Z1649,Z1649⟩,⟨(R Z2503 u128 128),(R Z6010 u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3633,Z7198,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z707 7),Z4724,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1859 100),(R Z5471 u91 91),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2687 u36 36),(R Z6710 u116 116),(R Z2687 u36 36),(R Z2687 u36 36)⟩,⟨Z3823,(R (R Z7451 u28 28) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4168 u84 84),Z7727,(R u65 Z31 65)⟩,⟨(R Z969 u91 91),(R (R Z5043 u14 14) u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2136,(R Z5725 u109 109),Z2136,Z2136⟩,⟨(R u57 Z3032 57),Z6887,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4448 u32 32),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1210,(R Z5162 u84 84),Z1210,Z1210⟩,⟨(R u100 Z2282 100),(R Z5811 u117 117),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3434,(R Z7085 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4634 u109 109) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1700 65),(R (R Z5281 u22 22) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z6178,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3690,(R Z7238 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4926 u14 14) u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1924,(R Z5491 u91 91),Z1924,Z1924⟩,⟨Z2825,(R Z6746 u116 116),Z2825,Z2825⟩,⟨Z3861,Z7497,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4216 u22 22),(R Z7753 u28 28),(R u65 Z64 65)⟩,⟨(R Z1049 u29 29),(R (R Z5067 u22 22) u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2186,(R Z5748 u117 117),Z2186,Z2186⟩,⟨(R (R Z3123 u116 116) u128 128),Z6926,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4532,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5181 u84 84),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2401,(R Z5835 u109 109),Z2401,Z2401⟩,⟨Z3501,Z7124,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z551 12),Z4656,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u100 Z1740 100),(R Z5301 u22 22),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2613,Z6406,Z2613,Z2613⟩,⟨Z3733,Z7279,Z3733,Z3733⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4960 u14 14) u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1971 u104 104),(R (R Z5609 u32 32) u109 109),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6791 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R (R Z4049 u14 14) u84 84),Z7548,(R (R Z4049 u14 14) u84 84),(R (R Z4049 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4243 u22 22),(R Z7824 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5116 u32 32) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2224,Z5769,Z2224,Z2224⟩,⟨Z3325,(R Z6995 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z363 71),Z4566,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1490 93),(R (R Z5220 u22 22) u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2450 u109 109) u127 127),Z5860,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3551,(R Z7158 u104 104),Z3551,Z3551⟩⟩,⟨⟨Z679,Z4687,Z679,Z679⟩,⟨Z1779,(R (R Z5441 u32 32) u91 91),Z1779,Z1779⟩,⟨(R Z2660 u116 116),(R Z6558 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3780,(R Z7401 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z851 65),(R Z5005 u14 14),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),(R (R Z5627 u32 32) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6816 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R (R Z4092 u14 14) u109 109),(R Z7590 u28 28),(R (R Z4092 u14 14) u109 109),(R (R Z4092 u14 14) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4139 u32 32) u84 84),(R Z7676 u116 116),(R u65 Z19 65)⟩,⟨Z922,(R Z5027 u14 14),Z922,Z922⟩,⟨(R u57 Z2089 57),Z5710,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6870,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z288,(R Z4351 u91 91),Z288,Z288⟩,⟨(R u71 Z1171 71),(R (R Z5149 u84 84) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,Z5796,Z2254,Z2254⟩,⟨Z3380,Z7049,Z3380,Z3380⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z4607 u117 117),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5268 u22 22),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2507,(R Z6062 u28 28),Z2507,Z2507⟩,⟨Z3645,Z7204,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4910 u14 14) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z5476 u91 91),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2738,Z6727,Z2738,Z2738⟩,⟨Z3827,Z7475,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z35,(R Z4177 u84 84),(R Z7734 u28 28),Z35⟩,⟨Z976,(R Z5048 u14 14),Z976,Z976⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5730 u109 109),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),(R Z6891 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4456 u32 32) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1223,(R (R Z5167 u84 84) u109 109),Z1223,Z1223⟩,⟨Z2310,(R Z5818 u109 109),Z2310,Z2310⟩,⟨Z3443,Z7091,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z499 12),(R Z4639 u109 109),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1706,(R (R Z5286 u22 22) u109 109),Z1706,Z1706⟩,⟨Z2564,(R Z6254 u28 28),Z2564,Z2564⟩,⟨Z3696,(R Z7246 u116 116),Z3696,Z3696⟩⟩,⟨⟨Z758,(R (R Z4930 u14 14) u22 22),Z758,Z758⟩,⟨Z1937,(R Z5497 u91 91),Z1937,Z1937⟩,⟨Z2832,Z6751,Z2832,Z2832⟩,⟨Z3866,(R Z7512 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4223 u22 22) u109 109),(R (R Z7757 u28 28) u116 116),(R u65 Z68 65)⟩,⟨Z1103,(R (R Z5071 u22 22) u84 84),Z1103,Z1103⟩,⟨Z2194,Z5755,Z2194,Z2194⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6953,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4539 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,(R (R Z5187 u84 84) u117 117),Z1358,Z1358⟩,⟨(R u63 Z2407 63),Z5841,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3509,(R Z7131 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u12 Z559 12),Z4662,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u100 Z1749 100),(R (R Z5307 u22 22) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2623,Z6450,Z2623,Z2623⟩,⟨Z3739,(R Z7288 u116 116),Z3739,Z3739⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4964 u14 14) u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1975,(R (R Z5613 u32 32) u117 117),Z1975,Z1975⟩,⟨(R (R Z2877 u117 117) u127 127),Z6799,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R Z4055 u14 14) u22 22),Z7561,(R (R Z4055 u14 14) u22 22),(R (R Z4055 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4248 u22 22),Z7831,(R u100 Z180 100)⟩,⟨(R u7 Z1132 7),(R (R Z5120 u32 32) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2232,Z5774,Z2232,Z2232⟩,⟨Z3333,(R (R Z6999 u28 28) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z386 u104 104),Z4571,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R Z5239 u22 22) u32 32) u109 109),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2454,(R Z5869 u117 117),Z2454,Z2454⟩,⟨Z3569,Z7162,Z3569,Z3569⟩⟩,⟨⟨Z685,Z4699,Z685,Z685⟩,⟨(R Z1790 u36 36),(R Z5457 u91 91),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2664 u116 116),(R Z6622 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3786,(R Z7409 u116 116),Z3786,Z3786⟩⟩,⟨⟨Z859,(R Z5009 u14 14),Z859,Z859⟩,⟨(R u71 Z2021 71),(R Z5632 u32 32),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2939 57),Z6832,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4103 u14 14),(R Z7594 u28 28),(R Z4103 u14 14),(R Z4103 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4149 u84 84),(R (R Z7692 u28 28) u104 104),(R u65 Z23 65)⟩,⟨Z938,(R (R (R Z5032 u14 14) u109 109) u117 117),Z938,Z938⟩,⟨(R u57 Z2097 57),Z5714,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3018,(R Z6879 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z293,(R Z4430 u32 32),Z293,Z293⟩,⟨Z1182,(R (R Z5153 u84 84) u117 117),Z1182,Z1182⟩,⟨Z2269,Z5800,Z2269,Z2269⟩,⟨Z3386,(R Z7066 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u26 Z460 26),(R Z4623 u109 109),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u1 Z1666 1),(R Z5272 u22 22),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2516 57),Z6110,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3663,Z7212,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4914 u14 14) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1893,(R (R Z5482 u91 91) u109 109),Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),Z6734,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3833,(R Z7482 u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4182 u84 84),(R Z7742 u28 28),(R u1 Z39 1)⟩,⟨Z983,(R Z5054 u14 14),Z983,Z983⟩,⟨(R (R Z2162 u46 46) u58 58),Z5735,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6895,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4463 u32 32),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1230 u84 84),(R Z5172 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5824 u109 109) u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3449,(R Z7097 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z532,(R Z4644 u109 109),Z532,Z532⟩,⟨Z1729,(R (R Z5290 u22 22) u109 109),Z1729,Z1729⟩,⟨(R (R Z2585 u54 54) u58 58),Z6350,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3712,(R (R Z7255 u28 28) u116 116),Z3712,Z3712⟩⟩,⟨⟨Z787,(R (R Z4934 u14 14) u22 22),Z787,Z787⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5503 u91 91) u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2838,Z6761,Z2838,Z2838⟩,⟨Z3881,(R Z7520 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z88,(R Z4227 u22 22),(R (R Z7762 u28 28) u104 104),Z88⟩,⟨Z1109,(R (R Z5093 u84 84) u91 91),Z1109,Z1109⟩,⟨Z2210,Z5759,Z2210,Z2210⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6969 u116 116),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4553,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5211 u22 22) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u63 Z2415 63),(R Z5847 u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3519,(R (R Z7135 u28 28) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4667,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u100 Z1753 100),(R (R Z5433 u32 32) u91 91),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2635,(R Z6514 u104 104),Z2635,Z2635⟩,⟨Z3758,(R Z7292 u116 116),Z3758,Z3758⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4984 u14 14) u32 32),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u7 Z1984 7),(R Z5618 u32 32),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2888,Z6805,Z2888,Z2888⟩,⟨(R (R Z4071 u14 14) u32 32),(R Z7578 u28 28),(R (R Z4071 u14 14) u32 32),(R (R Z4071 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4326 u91 91),Z7841,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5124 u32 32) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2237,(R Z5779 u117 117),Z2237,Z2237⟩,⟨Z3341,(R Z7022 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z398 1),Z4580,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u63 Z1572 63),(R (R (R Z5243 u22 22) u32 32) u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2472,Z5970,Z2472,Z2472⟩,⟨Z3575,Z7167,Z3575,Z3575⟩⟩,⟨⟨Z693,Z4704,Z693,Z693⟩,⟨(R u100 Z1796 100),(R Z5461 u91 91),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2670,(R Z6666 u116 116),Z2670,Z2670⟩,⟨Z3799,Z7420,Z3799,Z3799⟩⟩,⟨⟨(R u26 Z879 26),(R Z5014 u14 14),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2032,(R Z5638 u32 32),Z2032,Z2032⟩,⟨(R u57 Z2947 57),(R Z6837 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4108 u14 14) u117 117),Z7615,(R (R Z4108 u14 14) u117 117),(R (R Z4108 u14 14) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4121 u22 22) u84 84),Z7627,(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5019 u14 14),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2052 u36 36),(R Z5644 u32 32),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2953 121),(R Z6845 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4338 u91 91) u109 109),(R Z7847 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5141 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,Z5786,Z2242,Z2242⟩,⟨Z3357,Z7035,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z424 65),(R Z4591 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1637,(R (R Z5260 u22 22) u109 109),Z1637,Z1637⟩,⟨Z2487,(R Z5990 u28 28),Z2487,Z2487⟩,⟨Z3613,Z7184,Z3613,Z3613⟩⟩,⟨⟨(R Z703 u94 94),(R Z4715 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1846 100),(R Z5468 u91 91),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2679,(R Z6694 u116 116),Z2679,Z2679⟩,⟨Z3806,(R Z7446 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4162 u84 84),Z7715,(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R (R Z5038 u14 14) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2123 121),(R Z5721 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6884,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z298,(R Z4442 u32 32),Z298,Z298⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5159 u84 84),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u100 Z2276 100),(R Z5807 u117 117),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3428,Z7081,Z3428,Z3428⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4630 u109 109),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1694 65),(R Z5278 u22 22),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2525 57),Z6154,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3675,Z7223,Z3675,Z3675⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4919 u14 14) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5488 u91 91),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z2816 126),Z6741,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3858,Z7490,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4211 u22 22),(R Z7750 u28 28),(R u1 Z45 1)⟩,⟨Z1023,(R (R Z5064 u22 22) u84 84),Z1023,Z1023⟩,⟨Z2180,(R Z5743 u117 117),Z2180,Z2180⟩,⟨(R (R Z3118 u116 116) u128 128),Z6900,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4523 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5178 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u126 Z2393 126),(R Z5830 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3495,Z7114,Z3495,Z3495⟩⟩,⟨⟨(R u12 Z547 12),Z4653,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1735 u36 36),(R Z5296 u22 22),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2610 u116 116),Z6386,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3719,(R Z7270 u116 116),Z3719,Z3719⟩⟩,⟨⟨Z800,(R (R Z4957 u14 14) u91 91),Z800,Z800⟩,⟨Z1960,(R (R Z5600 u32 32) u109 109),Z1960,Z1960⟩,⟨Z2857,(R Z6783 u28 28),Z2857,Z2857⟩,⟨(R Z3915 u91 91),(R (R Z7529 u28 28) u116 116),(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4237 u22 22) u117 117),(R (R Z7768 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,(R (R (R Z5098 u84 84) u91 91) u117 117),Z1121,Z1121⟩,⟨Z2220,(R Z5765 u109 109),Z2220,Z2220⟩,⟨Z3321,Z6981,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z344 7),Z4562,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5216 u22 22) u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2434,Z5855,Z2434,Z2434⟩,⟨Z3546,Z7151,Z3546,Z3546⟩⟩,⟨⟨(R u93 Z628 93),Z4681,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1758,(R (R Z5438 u32 32) u91 91),Z1758,Z1758⟩,⟨Z2657,(R Z6542 u28 28),Z2657,Z2657⟩,⟨Z3775,(R Z7358 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4989 u14 14) u32 32),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1993 7),(R Z5623 u32 32),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6812,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R Z4088 u14 14),Z7587,(R Z4088 u14 14),(R Z4088 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4131 u84 84) u91 91),(R Z7632 u116 116),(R u1 Z16 1)⟩,⟨Z917,(R Z5024 u14 14),Z917,Z917⟩,⟨(R Z2056 u36 36),(R Z5650 u32 32),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 Z2961 121),Z6866,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4344 u91 91),(R Z7852 u116 116),(R Z270 u22 22)⟩,⟨(R u71 Z1165 71),(R Z5145 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,(R (R Z5792 u109 109) u117 117),Z2248,Z2248⟩,⟨Z3375,Z7040,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z431 65),Z4602,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1653 u94 94),(R (R Z5264 u22 22) u117 117),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6022 u116 116),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3635,Z7199,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R Z5473 u91 91) u109 109),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R Z2689 u36 36),Z6713,(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨Z3824,(R Z7452 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4170 u84 84),(R Z7728 u116 116),(R u65 Z32 65)⟩,⟨Z971,(R Z5044 u14 14),Z971,Z971⟩,⟨Z2140,(R Z5726 u109 109),Z2140,Z2140⟩,⟨(R u57 Z3033 57),Z6888,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4450 u32 32),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1212,(R Z5163 u84 84),Z1212,Z1212⟩,⟨(R u100 Z2285 100),(R Z5812 u117 117),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3437,Z7088,Z3437,Z3437⟩⟩,⟨⟨Z493,(R (R Z4635 u109 109) u117 117),Z493,Z493⟩,⟨(R u65 Z1701 65),(R Z5282 u22 22),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),(R Z6194 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3691,Z7241,Z3691,Z3691⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4927 u14 14) u22 22),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1925,(R Z5492 u91 91),Z1925,Z1925⟩,⟨Z2826,Z6747,Z2826,Z2826⟩,⟨Z3862,(R Z7499 u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4218 u22 22),(R (R Z7754 u28 28) u104 104),(R u65 Z65 65)⟩,⟨(R u93 Z1051 93),(R (R Z5068 u22 22) u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2187,Z5750,Z2187,Z2187⟩,⟨(R u126 Z3204 126),Z6934,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4535,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R (R Z5183 u84 84) u117 117),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2402,Z5838,Z2402,Z2402⟩,⟨Z3503,(R Z7126 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u12 Z553 12),(R Z4657 u117 117),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u100 Z1741 100),(R (R Z5303 u22 22) u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2617,(R Z6410 u28 28),Z2617,Z2617⟩,⟨Z3735,(R Z7283 u104 104),Z3735,Z3735⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4961 u14 14) u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1972 u104 104),(R Z5610 u32 32),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2874 u117 117),Z6793,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R (R Z4050 u14 14) u84 84),Z7554,(R (R Z4050 u14 14) u84 84),(R (R Z4050 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R Z4244 u22 22),(R (R Z7825 u104 104) u116 116),Z141⟩,⟨(R Z1127 u94 94),(R (R Z5117 u32 32) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2226,(R Z5770 u117 117),Z2226,Z2226⟩,⟨Z3326,(R (R Z6996 u28 28) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z365 71),Z4567,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5236 u22 22) u32 32),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5863 u117 117),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3563,Z7159,Z3563,Z3563⟩⟩,⟨⟨Z680,Z4688,Z680,Z680⟩,⟨Z1782,(R Z5454 u91 91),Z1782,Z1782⟩,⟨(R Z2661 u116 116),(R (R Z6562 u28 28) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3782,Z7404,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z853 65),(R Z5006 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2016 71),(R (R (R Z5628 u32 32) u109 109) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6817,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R Z4096 u14 14),(R Z7591 u28 28),(R Z4096 u14 14),(R Z4096 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4140 u32 32) u84 84),(R Z7683 u116 116),(R u65 Z20 65)⟩,⟨Z924,(R (R Z5029 u14 14) u109 109),Z924,Z924⟩,⟨(R u57 Z2091 57),Z5711,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6874 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z289,(R Z4358 u91 91),Z289,Z289⟩,⟨(R u71 Z1172 71),(R Z5150 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u12 Z2255 12),Z5797,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3382,Z7050,Z3382,Z3382⟩⟩,⟨⟨(R u26 Z450 26),Z4610,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5269 u22 22) u109 109),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),(R Z6082 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,(R Z7205 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4911 u14 14) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5478 u91 91),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6729 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3828,Z7476,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4178 u84 84),(R Z7737 u28 28),(R u1 Z36 1)⟩,⟨Z977,(R Z5049 u14 14),Z977,Z977⟩,⟨(R (R Z2159 u46 46) u58 58),Z5732,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z6892,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4459 u32 32),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1224,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1224,Z1224⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5819 u109 109) u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3445,Z7092,Z3445,Z3445⟩⟩,⟨⟨(R u12 Z500 12),(R Z4640 u109 109),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1712,(R (R Z5287 u22 22) u109 109),Z1712,Z1712⟩,⟨Z2576,Z6294,Z2576,Z2576⟩,⟨Z3707,(R Z7250 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z4931 u14 14) u22 22),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5499 u91 91) u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u63 Z2833 63),Z6753,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3868,Z7515,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4224 u22 22) u109 109),(R (R Z7759 u28 28) u104 104),(R u65 Z69 65)⟩,⟨Z1105,(R (R (R Z5089 u32 32) u84 84) u91 91),Z1105,Z1105⟩,⟨Z2196,Z5756,Z2196,Z2196⟩,⟨(R u63 Z3231 63),Z6960,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z336 7),Z4543,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R (R Z5188 u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u63 Z2409 63),(R Z5843 u117 117),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3512,(R (R Z7132 u28 28) u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u12 Z561 12),Z4663,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u100 Z1750 100),(R (R Z5308 u22 22) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2629,(R Z6454 u28 28),Z2629,Z2629⟩,⟨Z3753,Z7289,Z3753,Z3753⟩⟩,⟨⟨Z811,(R (R Z4981 u14 14) u32 32),Z811,Z811⟩,⟨(R Z1976 u104 104),(R Z5614 u32 32),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2878,Z6800,Z2878,Z2878⟩,⟨(R (R Z4056 u14 14) u22 22),(R Z7562 u116 116),(R (R Z4056 u14 14) u22 22),(R (R Z4056 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4318 u32 32) u91 91),(R Z7832 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z5121 u32 32) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2233,(R Z5775 u117 117),Z2233,Z2233⟩,⟨Z3335,(R Z7000 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z387,(R Z4573 u117 117),Z387,Z387⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5240 u22 22) u32 32),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2459,Z5954,Z2459,Z2459⟩,⟨Z3570,(R Z7163 u104 104),Z3570,Z3570⟩⟩,⟨⟨Z687,Z4700,Z687,Z687⟩,⟨Z1791,(R Z5458 u91 91),Z1791,Z1791⟩,⟨Z2665,(R Z6634 u104 104),Z2665,Z2665⟩,⟨Z3787,Z7412,Z3787,Z3787⟩⟩,⟨⟨Z864,(R Z5010 u14 14),Z864,Z864⟩,⟨(R u71 Z2022 71),(R Z5633 u32 32),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2940 57),Z6833,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4104 u14 14),(R (R Z7595 u28 28) u116 116),(R Z4104 u14 14),(R Z4104 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4150 u84 84),(R Z7693 u28 28),(R u65 Z24 65)⟩,⟨Z940,(R (R Z5033 u14 14) u109 109),Z940,Z940⟩,⟨(R u57 Z2099 57),Z5715,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6880,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z294,(R Z4431 u32 32),Z294,Z294⟩,⟨Z1189,(R Z5154 u84 84),Z1189,Z1189⟩,⟨(R u100 Z2270 100),Z5802,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3388,Z7069,Z3388,Z3388⟩⟩,⟨⟨Z473,(R Z4624 u109 109),Z473,Z473⟩,⟨(R u1 Z1672 1),(R (R Z5273 u22 22) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z6114,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3668,(R Z7213 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4915 u14 14) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1894,(R (R Z5483 u91 91) u109 109),Z1894,Z1894⟩,⟨(R u126 Z2809 126),Z6735,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3835,Z7483,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4183 u84 84),(R (R Z7743 u28 28) u104 104),(R u1 Z40 1)⟩,⟨Z986,(R (R (R Z5058 u22 22) u84 84) u91 91),Z986,Z986⟩,⟨Z2164,Z5736,Z2164,Z2164⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6896 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4464 u32 32),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1231 u84 84),(R Z5173 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u126 Z2386 126),(R Z5825 u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3472,Z7103,Z3472,Z3472⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4649,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1730,(R Z5292 u22 22),Z1730,Z1730⟩,⟨(R (R Z2586 u54 54) u58 58),Z6358,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3713,(R Z7256 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z788,(R (R Z4935 u14 14) u22 22),Z788,Z788⟩,⟨Z1955,(R (R Z5504 u91 91) u117 117),Z1955,Z1955⟩,⟨(R u63 Z2839 63),(R Z6762 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3882,Z7521,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4228 u22 22),(R Z7763 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R (R (R Z5094 u84 84) u91 91) u109 109),Z1112,Z1112⟩,⟨Z2212,(R Z5761 u109 109),Z2212,Z2212⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6973,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4554,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5212 u22 22) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u63 Z2418 63),(R Z5848 u117 117),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3521,(R Z7136 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4668,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u100 Z1754 100),(R (R Z5434 u32 32) u91 91),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2651,Z6518,Z2651,Z2651⟩,⟨Z3759,(R Z7322 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4985 u14 14) u32 32),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1986 7),(R Z5619 u32 32),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2897,Z6806,Z2897,Z2897⟩,⟨(R (R Z4072 u14 14) u32 32),Z7581,(R (R Z4072 u14 14) u32 32),(R (R Z4072 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4330 u91 91),(R Z7842 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5125 u32 32) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2238,Z5780,Z2238,Z2238⟩,⟨Z3351,Z7023,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z415 65),Z4582,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5244 u22 22) u32 32),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5974,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3579,(R Z7168 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z696,(R Z4709 u117 117),Z696,Z696⟩,⟨(R u100 Z1797 100),(R Z5462 u91 91),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2671,(R Z6674 u104 104),Z2671,Z2671⟩,⟨Z3800,(R Z7421 u116 116),Z3800,Z3800⟩⟩,⟨⟨(R u26 Z884 26),(R Z5015 u14 14),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z2033,(R (R Z5639 u32 32) u117 117),Z2033,Z2033⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6838,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4111 u14 14),Z7622,(R Z4111 u14 14),(R Z4111 u14 14)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37164 ok37164)
