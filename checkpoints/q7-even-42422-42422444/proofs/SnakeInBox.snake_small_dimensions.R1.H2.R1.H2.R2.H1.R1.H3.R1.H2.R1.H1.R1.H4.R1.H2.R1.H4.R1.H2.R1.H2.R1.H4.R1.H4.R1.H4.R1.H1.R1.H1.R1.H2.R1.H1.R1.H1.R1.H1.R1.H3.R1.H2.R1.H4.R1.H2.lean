import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s24060 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1105931) (lf 548869) (lf 548869)) (node (lf 3288637449) (lf 9150503904843137646664) (lf 3288637449) (lf 3288637449)) (node (lf 53331750412365) (lf 6494001588452941152268) (lf 53331750412365) (lf 53331750412365)) (lf 16040878283)) (node (node (lf 112710479126669) (lf 963886877818667092) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282388627) (lf 9150566962934502342742) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 972859988789985302) (lf 135804250415303) (lf 135804250415303)) (lf 991349)) (node (node (lf 1237015) (lf 1026906483658801180) (lf 1237015) (lf 1237015)) (node (lf 5033746499) (lf 1071938082556772360) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253801626) (lf 7969741125347505913888) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244303)) (node (node (lf 1302559) (lf 125355869110316) (lf 1302559) (lf 1302559)) (node (lf 48933703852103) (lf 891817184522125320) (lf 48933703852103) (lf 48933703852103)) (node (lf 1153045214564909216) (lf 891813893100847152) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3391829))) (node (node (node (lf 1204363) (lf 10470121500) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 125357748158536) (lf 59926403964941) (lf 59926403964941)) (node (lf 101553901350691461298454544) (lf 693635708891643924) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1974509)) (node (node (lf 1695889) (lf 1117010364392734806) (lf 1695889) (lf 1695889)) (node (lf 101717107957911) (lf 126458467762266) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603593) (lf 972878684648833046) (lf 48934106603593) (lf 48934106603593)) (lf 1117028512710705334)) (node (node (lf 5972959255) (lf 9150539909450900865052) (lf 5972959255) (lf 5972959255)) (node (lf 55530505183301) (lf 882790193923571720) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832853197) (lf 765703198936973348) (lf 14832853197) (lf 14832853197)) (lf 3490077)) (node (node (lf 12819095707) (lf 8265060179407863906358) (lf 12819095707) (lf 12819095707)) (node (lf 50033081294923) (lf 972888576092618760) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859747) (lf 1071961177267748926) (lf 1859747) (lf 1859747)) (lf 3408225))) (node (node (node (lf 10000375941) (lf 1026920779659116598) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 8412697194487219961932) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632900) (lf 891813891221798932) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507192058031)) (node (node (lf 3288473609) (lf 15301927012) (lf 3288473609) (lf 3288473609)) (node (lf 2039993) (lf 136355548954736) (lf 2039993) (lf 2039993)) (node (lf 6510288969) (lf 828750302701420570) (lf 6510288969) (lf 6510288969)) (lf 1007677)) (node (node (lf 85231410240267290920763402) (lf 819749694074175532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111478853765) (lf 12348325896) (lf 117111478853765) (lf 117111478853765)) (node (lf 12913148743045081579550) (lf 130854232637476) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3359035)) (node (node (lf 15100813457) (lf 125356540198966) (lf 15100813457) (lf 15100813457)) (node (lf 44535388872717) (lf 7453151215494289850380) (lf 44535388872717) (lf 44535388872717)) (node (lf 13208400238163494748198) (lf 891820483728162884) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342703))) (node (node (node (lf 106507) (lf 1026930675263766600) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 9150548947436481200212) (lf 16040583343) (lf 16040583343)) (node (lf 990909030104334484) (lf 7969687076654419230742) (lf 990909030104334484) (lf 990909030104334484)) (lf 1153054011731837104)) (node (node (lf 10403111059) (lf 8043555121041219354652) (lf 10403111059) (lf 10403111059)) (node (lf 12819308721) (lf 76971182751752) (lf 12819308721) (lf 12819308721)) (node (lf 1117015867454570696) (lf 765696604417376282) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3162371)) (node (node (lf 85837127663781805736280084) (lf 9150503889449974857772) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821732469624815622) (lf 972870983906312200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332690018337) (lf 7969786164642314584102) (lf 53332690018337) (lf 53332690018337)) (lf 3342663)) (node (node (lf 1368103) (lf 1117009263874179130) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 6272586616372495335436) (lf 5436465227) (lf 5436465227)) (node (lf 16712081639) (lf 1071975465952673872) (lf 16712081639) (lf 16712081639)) (lf 3506553)))) (node (node (node (node (lf 548883) (lf 918820094950866972) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 8412670170690432434248) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 909828289194442764) (lf 53331750395977) (lf 53331750395977)) (lf 130857723248842)) (node (node (lf 112711552835717) (lf 1026937272333533268) (lf 112711552835717) (lf 112711552835717)) (node (lf 1458324) (lf 123159664394326) (lf 1458324) (lf 1458324)) (node (lf 118211661586583) (lf 747680006884605974) (lf 118211661586583) (lf 118211661586583)) (lf 8121147495)) (node (node (lf 5838725143) (lf 8265042150715703230492) (lf 5838725143) (lf 5838725143)) (node (lf 13624713411) (lf 747680004065902600) (lf 13624713411) (lf 13624713411)) (node (lf 6510321755) (lf 891813892027105312) (lf 6510321755) (lf 6510321755)) (lf 3227927)) (node (node (lf 6375612447) (lf 900819985864540214) (lf 6375612447) (lf 6375612447)) (node (lf 44535120437257) (lf 1071961172301299720) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778806339) (lf 7969849220534656024624) (lf 6778806339) (lf 6778806339)) (lf 3539285))) (node (node (node (lf 1597587) (lf 1008900883591462956) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 136352864600136) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933443) (lf 6125039689778361270292) (lf 5704933443) (lf 5704933443)) (lf 16175177957)) (node (node (lf 1302663) (lf 1080983766665396314) (lf 1302663) (lf 1302663)) (node (lf 101717107859607) (lf 9150612004428334268512) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769431) (lf 7305793441184017317910) (lf 66526963769431) (lf 66526963769431)) (lf 1693419988264583256)) (node (node (lf 5972860937) (lf 8412697168098940895260) (lf 5972860937) (lf 5972860937)) (node (lf 55531042021381) (lf 87963346403336) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101304989) (lf 972868784883023908) (lf 15101304989) (lf 15101304989)) (lf 3260711)) (node (node (lf 14966841503) (lf 8265096208204882935862) (lf 14966841503) (lf 14966841503)) (node (lf 120410416455883) (lf 999917870841004040) (lf 120410416455883) (lf 120410416455883)) (node (lf 13134604257418382426148) (lf 972885284000301124) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3539297))) (node (node (node (lf 1105927) (lf 1116992772206690358) (lf 1105927) (lf 1105927)) (node (lf 4228243495) (lf 8412724216084984234060) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400518164) (lf 7305793440084505690132) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1974385)) (node (node (lf 5436219409) (lf 1117019160485757030) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124558541550665754) (lf 8255045640) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441764553) (lf 8191075029336124031002) (lf 119311441764553) (lf 119311441764553)) (lf 761917)) (node (node (lf 120407060603027) (lf 954857684640153644) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311429) (lf 118753161674760) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025162959) (lf 972886377069330468) (lf 123710025162959) (lf 123710025162959)) (lf 3522875)) (node (node (lf 2885984291) (lf 136351656640566) (lf 2885984291) (lf 2885984291)) (node (lf 121509793849541) (lf 8781316788803793485836) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577847527) (lf 999906875724660804) (lf 16577847527) (lf 16577847527)) (lf 3482023))) (node (node (node (lf 1155211) (lf 954875280248963148) (lf 1155211) (lf 1155211)) (node (lf 7583703057) (lf 119860995244116) (lf 7583703057) (lf 7583703057)) (node (lf 52232775720983) (lf 828750302432985110) (lf 52232775720983) (lf 52232775720983)) (lf 1007715)) (node (node (lf 14161240211) (lf 94568469331996) (lf 14161240211) (lf 14161240211)) (node (lf 12416589985) (lf 720657306387382280) (lf 12416589985) (lf 12416589985)) (node (lf 52232909905947) (lf 7305793443383040573466) (lf 52232909905947) (lf 52232909905947)) (lf 3326211)) (node (node (lf 88521223397517) (lf 8855392013067104190508) (lf 88521223397517) (lf 88521223397517)) (node (lf 127008023060679) (lf 891809487940616200) (lf 127008023060679) (lf 127008023060679)) (node (lf 12986944728738600517664) (lf 909828290939273254) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162443)) (node (node (lf 6912598055) (lf 14362001466) (lf 6912598055) (lf 6912598055)) (node (lf 5302214727) (lf 7453178237092054122508) (lf 5302214727) (lf 5302214727)) (lf 16175112393) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 981870490002604060) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 8265105225299742343240) (lf 11745468587) (lf 11745468587)) (node (lf 62127843418129) (lf 5682272796012252938260) (lf 62127843418129) (lf 62127843418129)) (lf 130857051963562)) (node (node (lf 7527046280383705464964) (lf 14228185172) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 30239992635415) (lf 126458199326806) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571270) (lf 828759098526138390) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7986798647)) (node (node (lf 819742003734659206) (lf 8043699236229295472668) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161600707) (lf 882787994900283400) (lf 14161600707) (lf 14161600707)) (node (lf 6510321749) (lf 1071957877122252832) (lf 6510321749) (lf 6510321749)) (lf 3490073)) (node (node (lf 4228112407) (lf 7822320307239519846454) (lf 4228112407) (lf 4228112407)) (node (lf 12101460469257547055112) (lf 999906875724562440) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15504023779) (lf 7969903263730184568880) (lf 15504023779) (lf 15504023779)) (lf 3359067))) (node (node (node (lf 872488965) (lf 918834388870463542) (lf 872488965) (lf 872488965)) (node (lf 129754184655018) (lf 8412670172889455689804) (lf 129754184655018) (lf 129754184655018)) (node (lf 14295916739) (lf 7969714097152671875092) (lf 14295916739) (lf 14295916739)) (lf 15906676909)) (node (node (lf 1695903) (lf 1026943869403299936) (lf 1695903) (lf 1695903)) (node (lf 7010591510958326464662) (lf 136354475212896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901719) (lf 7969885235038023893014) (lf 8120901719) (lf 8120901719)) (lf 17249018041)) (node (node (lf 1261056276323024904) (lf 8412724189696705167388) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 125907571876035) (lf 101165807435784) (lf 125907571876035) (lf 125907571876035)) (node (lf 8265136760400524181660) (lf 855780690384781348) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3195179)) (node (node (lf 6509830161) (lf 8265105215404137693238) (lf 6509830161) (lf 6509830161)) (node (lf 14698520779) (lf 666609713080860684) (lf 14698520779) (lf 14698520779)) (node (lf 15369789637) (lf 111063023091786) (lf 15369789637) (lf 15369789637)) (lf 3457381))) (node (node (node (lf 581639) (lf 112159514787898) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 9150611993433217990732) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 909808493958610964) (lf 117112149942421) (lf 117112149942421)) (lf 1657386792527724592)) (node (node (lf 1204243) (lf 16107266160) (lf 1204243) (lf 1204243)) (node (lf 4094124061) (lf 693631310173929480) (lf 4094124061) (lf 4094124061)) (node (lf 136903762043081) (lf 882790193923653658) (lf 136903762043081) (lf 136903762043081)) (lf 1941725)) (node (node (lf 981870491076804746) (lf 11543199788) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8412634141899923931268) (lf 891803990382395400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1008928926708973774) (lf 6494019617145101828134) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3350935)) (node (node (lf 12013854883) (lf 1008918473160097850) (lf 12013854883) (lf 12013854883)) (node (lf 130305886822541) (lf 6124994649384040972300) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781927) (lf 8781560015069509140550) (lf 16577781927) (lf 16577781927)) (lf 3473779))) (node (node (node (lf 1155085) (lf 1008918476045942860) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 9150593983432754987092) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038939215151126) (lf 720658409120333846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 111830139851395718072385586)) (node (node (lf 5704491029) (lf 8043600157037493141532) (lf 5704491029) (lf 5704491029)) (node (lf 140750240546992) (lf 101165002031112) (lf 140750240546992) (lf 140750240546992)) (node (lf 104576584816600607743361050) (lf 101165807468576) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3547567)) (node (node (lf 121506840682645) (lf 8412697176895033917484) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486430125394151096454) (lf 104465953177608) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141302345490649) (lf 1071957877524906022) (lf 141302345490649) (lf 141302345490649)) (lf 3391821)) (node (node (lf 819750800901554310) (lf 15301640250) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 828750301761896460) (lf 7449731143) (lf 7449731143)) (lf 136355549855972) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 1116978478555529244) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 8412697192288196706376) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 828744804740546580) (lf 62128917192721) (lf 62128917192721)) (lf 7584194605)) (node (node (lf 1187979) (lf 1008923973335646294) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578646) (lf 8412724223781565628506) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002144061472918) (lf 855785094336987158) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16712130743)) (node (node (lf 2214780949) (lf 9150503880653881835548) (lf 2214780949) (lf 2214780949)) (node (lf 8338874188302428700867) (lf 999881586956746760) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241820701) (lf 7969885240535582031904) (lf 6241820701) (lf 6241820701)) (lf 3277083)) (node (node (lf 10805829783) (lf 9150485880549023481910) (lf 10805829783) (lf 10805829783)) (node (lf 14564270279) (lf 972886377069330440) (lf 14564270279) (lf 14564270279)) (node (lf 1892579) (lf 891817192172601406) (lf 1892579) (lf 1892579)) (lf 3244383))) (node (node (node (lf 2483134469) (lf 981884783385329718) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 116561923440716) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 828753600833699860) (lf 14430134419) (lf 14430134419)) (lf 1648378493358686254)) (node (node (lf 2214731789) (lf 1117015861950873696) (lf 2214731789) (lf 2214731789)) (node (lf 9076653868811560468630) (lf 131956697071716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 999881586957221910) (lf 66526426865737) (lf 66526426865737)) (lf 1007707)) (node (node (lf 32437539397651) (lf 125354795368476) (lf 32437539397651) (lf 32437539397651)) (node (lf 117111747322053) (lf 972865486348091400) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332690034719) (lf 108863999754276) (lf 53332690034719) (lf 53332690034719)) (lf 3457325)) (node (node (lf 15100813471) (lf 119858981978166) (lf 15100813471) (lf 15100813471)) (node (lf 1679437) (lf 828743704692031500) (lf 1679437) (lf 1679437)) (node (lf 61029808365639) (lf 999917876880851032) (lf 61029808365639) (lf 61029808365639)) (lf 3457383))) (node (node (node (lf 73733) (lf 918844284475113544) (lf 73733) (lf 73733)) (node (lf 12819226795) (lf 131955086458956) (lf 12819226795) (lf 12819226795)) (node (lf 121510330671253) (lf 693636808403271702) (lf 121510330671253) (lf 121510330671253)) (lf 16175194289)) (node (node (lf 10134659219) (lf 16644137080) (lf 10134659219) (lf 10134659219)) (node (lf 11732412989545260630046) (lf 765688905285599240) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136904298930377) (lf 6494019610548032061466) (lf 136904298930377) (lf 136904298930377)) (lf 2105593)) (node (node (lf 18143888236557) (lf 7822338316140471222316) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630279) (lf 792726996127137800) (lf 1630279) (lf 1630279)) (node (lf 1008928926440472734) (lf 765703201487142950) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3211591)) (node (node (lf 1017911383730471075) (lf 963886874261880890) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 1062970472097464460) (lf 7453160222693544607756) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9076870067985174806694) (lf 8781650087062056714310) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408249))) (node (node (node (lf 81000833945388945089052676) (lf 13691314252) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959873587) (lf 126458065109076) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 765694402843934742) (lf 119311441748119) (lf 119311441748119)) (lf 1859795)) (node (node (lf 10537312389) (lf 100066027552796) (lf 10537312389) (lf 10537312389)) (node (lf 1597507) (lf 909808493555515400) (lf 1597507) (lf 1597507)) (node (lf 122610245001371) (lf 6272640670563140157472) (lf 122610245001371) (lf 122610245001371)) (lf 3293453)) (node (node (lf 990879889489084564) (lf 9150593961442522431532) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1646665) (lf 12348686344) (lf 1646665) (lf 1646665)) (node (lf 1153045214564942040) (lf 7969885243834116915238) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3244369)) (node (node (lf 8486322024707295297670) (lf 16643981370) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 792710503452672012) (lf 16040714443) (lf 16040714443)) (lf 136355549839560) (lf 100064618266635))))) (node (node (node (node (node (lf 155659) (lf 819740903148535836) (lf 155659) (lf 155659)) (node (lf 162730942447652) (lf 112163608428616) (lf 162730942447652) (lf 162730942447652)) (node (lf 53331750412361) (lf 828753600296828940) (lf 53331750412361) (lf 53331750412361)) (lf 16040878251)) (node (node (lf 112711552868493) (lf 981901276328181844) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416606357) (lf 119861129461846) (lf 12416606357) (lf 12416606357)) (node (lf 119311441649815) (lf 6272640665065582018582) (lf 119311441649815) (lf 119311441649815)) (lf 958565)) (node (node (lf 3691175955) (lf 1035913683047759900) (lf 3691175955) (lf 3691175955)) (node (lf 5570617411) (lf 693636807732150280) (lf 5570617411) (lf 5570617411)) (node (lf 990912328639266970) (lf 8191102054232423186464) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260687)) (node (node (lf 2214846491) (lf 126455380754476) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453641) (lf 104458973855752) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153045214430691488) (lf 972878686393663536) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3424597))) (node (node (node (lf 1335435) (lf 918828891043889196) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 126457259802696) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 6125012668180596998164) (lf 1728595) (lf 1728595)) (lf 1941733)) (node (node (lf 1302667) (lf 14362402902) (lf 1302667) (lf 1302667)) (node (lf 105015777091751) (lf 131956025983066) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882133) (lf 999900282413105174) (lf 66526426882133) (lf 66526426882133)) (lf 2039929)) (node (node (lf 5972877321) (lf 116558702215196) (lf 5972877321) (lf 5972877321)) (node (lf 55531042054213) (lf 891797393312530440) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832853149) (lf 101166210138148) (lf 14832853149) (lf 14832853149)) (lf 3522845)) (node (node (lf 14966579355) (lf 8412634131997808754742) (lf 14966579355) (lf 14966579355)) (node (lf 99739700883462732043010058) (lf 118753162035208) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1876069) (lf 891820490707484740) (lf 1876069) (lf 1876069)) (lf 3440993))) (node (node (node (lf 13221601413) (lf 1026920779927552054) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 8486484170782192386124) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632852) (lf 101165002522644) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16040911055)) (node (node (lf 5435957257) (lf 15301640203) (lf 5435957257) (lf 5435957257)) (node (lf 34638710399003) (lf 81371712356360) (lf 34638710399003) (lf 34638710399003)) (node (lf 8120967257) (lf 7010483408616565243930) (lf 8120967257) (lf 8120967257)) (lf 958557)) (node (node (lf 85232590831888008332066826) (lf 8412535047308448284716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907571875973) (lf 104457765683208) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025195735) (lf 972881979022753828) (lf 123710025195735) (lf 123710025195735)) (lf 3391803)) (node (node (lf 1008894837821505680) (lf 9150620988537844842550) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 100344827939109294114947140) (lf 666609716033650700) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911075) (lf 7969885260326791331908) (lf 16040911075) (lf 16040911075)) (lf 3408241))) (node (node (node (lf 221195) (lf 1035937874518523976) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 117661971955796) (lf 1450033) (lf 1450033)) (node (lf 990910679573102740) (lf 8191048005539336503318) (lf 990910679573102740) (lf 990910679573102740)) (lf 1007735)) (node (node (lf 12013723795) (lf 8412490002516081475612) (lf 12013723795) (lf 12013723795)) (node (lf 12819308705) (lf 972854491231649800) (lf 12819308705) (lf 12819308705)) (node (lf 1117015867454554312) (lf 855785094605422618) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3195139)) (node (node (lf 85837127663780156267462668) (lf 112161729380396) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98531217821735768226848774) (lf 1071950177184858120) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 53332689952801) (lf 855785095410728998) (lf 53332689952801) (lf 53332689952801)) (lf 3408201)) (node (node (lf 3691307043) (lf 14227767354) (lf 3691307043) (lf 3691307043)) (node (lf 5436465223) (lf 6493947545257412608012) (lf 5436465223) (lf 5436465223)) (lf 16175128777) (lf 3539321)))) (node (node (node (node (lf 548899) (lf 918820095219302428) (lf 548899) (lf 548899)) (node (lf 90067113590792198824411146) (lf 8855392028460266979400) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843418185) (lf 101164465651724) (lf 62127843418185) (lf 62127843418185)) (lf 130857723248810)) (node (node (lf 112711552966797) (lf 1026937272601968724) (lf 112711552966797) (lf 112711552966797)) (node (lf 1507476) (lf 9150611998930776129622) (lf 1507476) (lf 1507476)) (node (lf 135804653068487) (lf 7969741119849947774998) (lf 135804653068487) (lf 135804653068487)) (lf 8121147479)) (node (node (lf 5838921751) (lf 109961632350236) (lf 5838921751) (lf 5838921751)) (node (lf 14161584323) (lf 765694402843820040) (lf 14161584323) (lf 14161584323)) (node (lf 6241869909) (lf 101165807829024) (lf 6241869909) (lf 6241869909)) (lf 3277079)) (node (node (lf 2080595991) (lf 1116992771199549494) (lf 2080595991) (lf 2080595991)) (node (lf 48933166948361) (lf 891820483057057800) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778806307) (lf 7305793455477668479024) (lf 6778806307) (lf 6778806307)) (lf 3359063))) (node (node (node (lf 1597603) (lf 11543830572) (lf 1597603) (lf 1597603)) (node (lf 130304007577771) (lf 7896161338824648720460) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107619411) (lf 6493974571253223391252) (lf 6107619411) (lf 6107619411)) (lf 16175177933)) (node (node (lf 1433735) (lf 1117012563415990362) (lf 1433735) (lf 1433735)) (node (lf 105015642841255) (lf 125359358771296) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288983) (lf 7453367393773962166294) (lf 6510288983) (lf 6510288983)) (lf 206716307144792)) (node (node (lf 5972959241) (lf 8855419025868775440412) (lf 5972959241) (lf 5972959241)) (node (lf 97926681079912863791333380) (lf 747685501624123400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832804045) (lf 792726996127137828) (lf 14832804045) (lf 14832804045)) (lf 3309863)) (node (node (lf 1318945) (lf 8412670160794827784246) (lf 1318945) (lf 1318945)) (node (lf 13893214411) (lf 5534689831825006821388) (lf 13893214411) (lf 13893214411)) (node (lf 107598678076771388835266596) (lf 108863999836230) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375461))) (node (node (node (lf 73735) (lf 12214919222) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 8486511192379956658252) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530437) (lf 891794095449096212) (lf 119311307530437) (lf 119311307530437)) (lf 62129856716849)) (node (node (lf 10805715085) (lf 15436144742) (lf 10805715085) (lf 10805715085)) (node (lf 94905178115550791936065562) (lf 765696606900404250) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136903762043093) (lf 765696601867190298) (lf 136903762043093) (lf 136903762043093)) (lf 14020074998952721350716)) (node (node (lf 120407194820755) (lf 1026915279751823404) (lf 120407194820755) (lf 120407194820755)) (node (lf 125908377182341) (lf 765703198936973320) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025162911) (lf 972888576092618788) (lf 123710025162911) (lf 123710025162911)) (lf 3211583)) (node (node (lf 2886000675) (lf 13422362682) (lf 2886000675) (lf 2886000675)) (node (lf 130305886871749) (lf 5682272791614206427148) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911047) (lf 909835981749305414) (lf 16040911047) (lf 16040911047)) (lf 3506545))) (node (node (node (lf 1269899) (lf 954875280517398604) (lf 1269899) (lf 1269899)) (node (lf 11879702701) (lf 8412724220483030745172) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 7010483406417541988374) (lf 48934106488855) (lf 48934106488855)) (lf 1007699)) (node (node (lf 7748434236364146507923) (lf 819740897981153308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17248493745) (lf 81366276538376) (lf 17248493745) (lf 17248493745)) (node (lf 52232909840411) (lf 747685501624156192) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 121506840682651) (lf 9150539918246993887276) (lf 121506840682651) (lf 121506840682651)) (node (lf 127008023044291) (lf 96762392346632) (lf 127008023044291) (lf 127008023044291)) (node (lf 12986944727638820388896) (lf 101166210482214) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3195211)) (node (node (lf 6912663591) (lf 14630469690) (lf 6912663591) (lf 6912663591)) (node (lf 6375989323) (lf 7969687071156861091852) (lf 6375989323) (lf 6375989323)) (lf 16711983305) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 1026906486007955484) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 9150548940839411433544) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192777) (lf 5903633724897170210836) (lf 62128917192777) (lf 62128917192777)) (lf 1941613)) (node (node (lf 7527046286980976582794) (lf 14227767307) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638307581975) (lf 9150666042126304673878) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 792716003158392854) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7986667575)) (node (node (lf 963857191810515078) (lf 8265060165114212745244) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15235342531) (lf 891795194289242120) (lf 15235342531) (lf 15235342531)) (node (lf 6510321741) (lf 7305793446681575456800) (lf 6510321741) (lf 6510321741)) (lf 3522841)) (node (node (lf 6375596055) (lf 7896107283534492270646) (lf 6375596055) (lf 6375596055)) (node (lf 12101460473106039078920) (lf 1071964470836232200) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1876195) (lf 972874282441506864) (lf 1876195) (lf 1876195)) (lf 3391835))) (node (node (node (lf 2483101701) (lf 954863185621057590) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693907596) (lf 8486457149184428113996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916691) (lf 8191075026037589147668) (lf 14295916691) (lf 14295916691)) (lf 15906480301)) (node (node (lf 1695919) (lf 1026943869671735392) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925158) (lf 9150621013826612281444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 8191246163922941165590) (lf 53332287332425) (lf 53332287332425)) (lf 141303956054201)) (node (node (lf 1261056276323008520) (lf 9150593952646429409308) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 117111747289283) (lf 882793492458504200) (lf 117111747289283) (lf 117111747289283)) (node (lf 1826911) (lf 891809487940616228) (lf 1826911) (lf 1826911)) (lf 3244331)) (node (node (lf 10625756950164884652048) (lf 9150548930943806783542) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14698537163) (lf 6124985642184786214924) (lf 14698537163) (lf 14698537163)) (node (lf 15906676933) (lf 118759604551760) (lf 15906676933) (lf 15906676933)) (lf 3506533))) (node (node (node (lf 1237127) (lf 1105978) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 125358016593996) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237829) (lf 972858889278717972) (lf 121510599237829) (lf 121510599237829)) (lf 16175194349)) (node (node (lf 1543675923) (lf 16643981319) (lf 1543675923) (lf 1543675923)) (node (lf 4094009373) (lf 720652908340805640) (lf 4094009373) (lf 4094009373)) (node (lf 123709622493385) (lf 6272640667264605274138) (lf 123709622493385) (lf 123709622493385)) (lf 17181802716)) (node (node (lf 981871590588432522) (lf 7822320301741961707564) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670170696942895236) (lf 91264834125832) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8265145767599913156766) (lf 828755801064947750) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3547567)) (node (node (lf 15235080355) (lf 1035940071326974010) (lf 15235080355) (lf 15235080355)) (node (lf 1062970472097464516) (lf 6272568601973985820684) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15503777959) (lf 972886377069412422) (lf 15503777959) (lf 15503777959)) (lf 3506547))) (node (node (node (lf 42333143965709) (lf 1026932874287022156) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686353) (lf 123159530176596) (lf 16174686353) (lf 16174686353)) (node (lf 103367511405016791359471638) (lf 7969714098252183502870) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2023651)) (node (node (lf 5704425477) (lf 8412535038512355262492) (lf 5704425477) (lf 5704425477)) (node (lf 140750240546976) (lf 855765297221763080) (lf 140750240546976) (lf 140750240546976)) (node (lf 122610379350219) (lf 891800691847495712) (lf 122610379350219) (lf 122610379350219)) (lf 3178765)) (node (node (lf 121506840682637) (lf 119858310889516) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466154191170060422) (lf 107764488110088) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025179297) (lf 7305793449980110340134) (lf 123710025179297) (lf 123710025179297)) (lf 3490125)) (node (node (lf 1035923583015338118) (lf 1117019159478976570) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 7231844329804901122060) (lf 7449862223) (lf 7449862223)) (lf 131956832239816) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 10469212167) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 119860189937736) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553310987325458780586000) (lf 7305586274501646270484) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7315693645)) (node (node (lf 1187975) (lf 1026938371845161046) (lf 1187975) (lf 1187975)) (node (lf 11437512780695877238806) (lf 9150593986731289870426) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798001593970114710) (lf 882806692101259286) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577781975)) (node (node (lf 1543675913) (lf 112160655638556) (lf 1543675913) (lf 1543675913)) (node (lf 1613893) (lf 720660604922314760) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 8191246169420499304480) (lf 6241755165) (lf 6241755165)) (lf 3326235)) (node (node (lf 12819112095) (lf 109963377180726) (lf 12819112095) (lf 12819112095)) (node (lf 14564270277) (lf 999907975236206600) (lf 14564270277) (lf 14564270277)) (node (lf 15504007363) (lf 909831590682116158) (lf 15504007363) (lf 15504007363)) (lf 3277151))) (node (node (node (lf 4630618117) (lf 981884783653765174) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 8043744298613848326220) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 7305658332095684329492) (lf 14698569923) (lf 14698569923)) (lf 16175194343)) (node (node (lf 3288473613) (lf 15033491552) (lf 3288473613) (lf 3288473613)) (node (lf 1515703) (lf 136354743648356) (lf 1515703) (lf 1515703)) (node (lf 5973385289) (lf 8191327228716233981974) (lf 5973385289) (lf 5973385289)) (lf 1007675)) (node (node (lf 50031738724379) (lf 126454307012636) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840344261) (lf 999887084514967560) (lf 125907840344261) (lf 125907840344261)) (node (lf 52232909938767) (lf 12348686372) (lf 52232909938767) (lf 52232909938767)) (lf 3359031)) (node (node (lf 10805813393) (lf 8486511180285328752694) (lf 10805813393) (lf 10805813393)) (node (lf 44535388921925) (lf 7010429357724455305228) (lf 44535388921925) (lf 44535388921925)) (node (lf 65428391780423) (lf 1071978769453793374) (lf 65428391780423) (lf 65428391780423)) (lf 3539303))) (node (node (node (lf 139273) (lf 954873081225707592) (lf 139273) (lf 139273)) (node (lf 16040452267) (lf 136353133035596) (lf 16040452267) (lf 16040452267)) (node (lf 990910679573217476) (lf 6272586621870053474326) (lf 990910679573217476) (lf 990910679573217476)) (lf 141303419363505)) (node (node (lf 10403094675) (lf 6715389547731715719196) (lf 10403094675) (lf 10403094675)) (node (lf 11732412989545260630046) (lf 792710503452475400) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1008925627905638600) (lf 828755800259641370) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 17248952545)) (node (node (lf 33537319477275) (lf 8043699245025388494892) (lf 33537319477275) (lf 33537319477275)) (node (lf 56630687899719) (lf 855777391849848840) (lf 56630687899719) (lf 56630687899719)) (node (lf 1004422578034032798) (lf 8781415882289246978086) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3227975)) (node (node (lf 6778298403) (lf 981901273039798330) (lf 6778298403) (lf 6778298403)) (node (lf 8707854107422429315212) (lf 675616915288408076) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175128805) (lf 999910174259544138) (lf 16175128805) (lf 16175128805)) (lf 3424633))) (node (node (node (lf 81000834017446539126980612) (lf 13690830859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499315) (lf 131955623329876) (lf 1499315) (lf 1499315)) (node (lf 122610110881991) (lf 792716001010810902) (lf 122610110881991) (lf 122610110881991)) (lf 1859763)) (node (node (lf 14295474325) (lf 918820090991296540) (lf 14295474325) (lf 14295474325)) (node (lf 4765294659) (lf 81369229328392) (lf 4765294659) (lf 4765294659)) (node (lf 120410684874907) (lf 6494001599448057430048) (lf 120410684874907) (lf 120410684874907)) (lf 3326221)) (node (node (lf 990879889489084556) (lf 123156845821996) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 44535120453701) (lf 118759604551688) (lf 44535120453701) (lf 44535120453701)) (node (lf 1013431976714764448) (lf 972868784883367974) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3293521)) (node (node (lf 3288653861) (lf 7822338331533634011208) (lf 3288653861) (lf 3288653861)) (node (lf 14966972615) (lf 101164465291276) (lf 14966972615) (lf 14966972615)) (lf 16040960203) (lf 109960223064075))))) (node (node (node (node (node (lf 286731) (lf 819740903416971292) (lf 286731) (lf 286731)) (node (lf 162730942447624) (lf 7896161336625625464904) (lf 162730942447624) (lf 162730942447624)) (node (lf 62127843434569) (lf 7010555458514021908492) (lf 62127843434569) (lf 62127843434569)) (lf 16040681643)) (node (node (lf 95118293049477) (lf 1008922873824018516) (lf 95118293049477) (lf 95118293049477)) (node (lf 1507506) (lf 8412724221582542372950) (lf 1507506) (lf 1507506)) (node (lf 135804250415255) (lf 6494001593950499291158) (lf 135804250415255) (lf 135804250415255)) (lf 958549)) (node (node (lf 5838659603) (lf 1116978477548388380) (lf 5838659603) (lf 5838659603)) (node (lf 6644359235) (lf 720658405899026440) (lf 6644359235) (lf 6644359235)) (node (lf 999919527894007962) (lf 7969786161343779700768) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293455)) (node (node (lf 2214846487) (lf 131952938975276) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964745) (lf 972881979022753800) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859683) (lf 1071957878195994672) (lf 1859683) (lf 1859683)) (lf 3473749))) (node (node (node (lf 1597579) (lf 954857688062918700) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 9150666034429723279432) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839167571) (lf 7969687075554907602964) (lf 5839167571) (lf 5839167571)) (lf 1941709)) (node (node (lf 1433739) (lf 1008926172627337306) (lf 1433739) (lf 1433739)) (node (lf 105015777091735) (lf 136354072559706) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401685) (lf 1071957876451164182) (lf 5973401685) (lf 5973401685)) (lf 1693419988264583256)) (node (node (lf 2214764553) (lf 117658213859356) (lf 2214764553) (lf 2214764553)) (node (lf 55531042086981) (lf 84667764260872) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305045) (lf 855775192826560548) (lf 15101305045) (lf 15101305045)) (lf 3178785)) (node (node (lf 12819095703) (lf 9150503894947532996662) (lf 12819095703) (lf 12819095703)) (node (lf 12175202411205714526218) (lf 122052099571720) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 59930162520133) (lf 909834889216999492) (lf 59930162520133) (lf 59930162520133)) (lf 3490145))) (node (node (node (lf 13221666949) (lf 1035927978913873974) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 8855419052257054507084) (lf 4228243499) (lf 4228243499)) (node (lf 102762974708232082422267924) (lf 972878684514615316) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16040911023)) (node (node (lf 3288604689) (lf 15301959780) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 81372115009544) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901705) (lf 7231844337501482516506) (lf 8120901705) (lf 8120901705)) (lf 893021)) (node (node (lf 85232590957989897477251082) (lf 9150404810258172526636) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125908377247941) (lf 108856349065224) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025195727) (lf 107757508788260) (lf 123710025195727) (lf 123710025195727)) (lf 3440955)) (node (node (lf 1335331) (lf 126456051843126) (lf 1335331) (lf 1335331)) (node (lf 100344827939109294114947084) (lf 7969660049559096819724) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15504007367) (lf 8191246189211708604484) (lf 15504007367) (lf 15504007367)) (lf 3441009))) (node (node (node (lf 352267) (lf 1080973870792310856) (lf 352267) (lf 352267)) (node (lf 7583703087) (lf 8265123246295321624660) (lf 7583703087) (lf 7583703087)) (node (lf 1761367) (lf 6125039690877872898070) (lf 1761367) (lf 1761367)) (lf 974947)) (node (node (lf 14161207443) (lf 8486276978811053899804) (lf 14161207443) (lf 14161207443)) (node (lf 17248542905) (lf 675621309442588680) (lf 17248542905) (lf 17248542905)) (node (lf 1794139) (lf 101165405175834) (lf 1794139) (lf 1794139)) (lf 3227907)) (node (node (lf 85837127663781805736230924) (lf 8265096202707324796972) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217821735768159698950) (lf 101166881308680) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332287299617) (lf 882806693175001126) (lf 53332287299617) (lf 53332287299617)) (lf 3457353)) (node (node (lf 6912532515) (lf 981902372551442490) (lf 6912532515) (lf 6912532515)) (node (lf 6376005711) (lf 828747003226963980) (lf 6376005711) (lf 6376005711)) (lf 16711999689) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963856091224653852) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994466657705893576714) (lf 9150539933640156676168) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62128917192781) (lf 972878683977744396) (lf 62128917192781) (lf 62128917192781)) (lf 130857723052202)) (node (node (lf 6346382602072256233604) (lf 1035944471588290644) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499191) (lf 125358687682646) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 8191102048734865047574) (lf 122609976533143) (lf 122609976533143)) (lf 8121147447)) (node (node (lf 84023517546408279781031942) (lf 7822338307344378200092) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235326147) (lf 792716001010696200) (lf 15235326147) (lf 15235326147)) (node (lf 6241869901) (lf 972878685319921696) (lf 6241869901) (lf 6241869901)) (lf 3326231)) (node (node (lf 4228112411) (lf 12214288438) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852041) (lf 107757508788232) (lf 48933703852041) (lf 48933703852041)) (node (lf 6913024067) (lf 891809488611885104) (lf 6913024067) (lf 6913024067)) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 11543863340) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 8043735291414593568844) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 828750302298767380) (lf 14430150867) (lf 14430150867)) (lf 16175177901)) (node (node (lf 1695879) (lf 14630838362) (lf 1695879) (lf 1695879)) (node (lf 135802505322663) (lf 126458870415456) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882121) (lf 882787995705966614) (lf 66526426882121) (lf 66526426882121)) (lf 16712130777)) (node (node (lf 1261056276323024916) (lf 9150566931048665137180) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 112713432342723) (lf 765699900402040840) (lf 112713432342723) (lf 112713432342723)) (node (lf 14832803997) (lf 855777391849848868) (lf 14832803997) (lf 14832803997)) (lf 3457321)) (node (node (lf 6509830175) (lf 9150539923744552026166) (lf 6509830175) (lf 6509830175)) (node (lf 120410282221763) (lf 5682263784414951669772) (lf 120410282221763) (lf 120410282221763)) (node (lf 13134604257418382180388) (lf 972886383511928902) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3391845))) (node (node (node (lf 188423) (lf 12214255627) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 123158993305676) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530389) (lf 7969885233938512265236) (lf 119311307530389) (lf 119311307530389)) (lf 1657386792662171728)) (node (node (lf 11879456909) (lf 15435874315) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124557991190806554) (lf 101166210834470) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709622509769) (lf 792718200034066458) (lf 123709622509769) (lf 123709622509769)) (lf 2105581)) (node (node (lf 711654513434574986) (lf 1035922479140782124) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8412670172896167502018) (lf 101166210138120) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 122610245099727) (lf 118753162035236) (lf 122610245099727) (lf 122610245099727)) (lf 3277119)) (node (node (lf 6644097059) (lf 954875276826345530) (lf 6644097059) (lf 6644097059)) (node (lf 112713566560397) (lf 5903633720499123699724) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911015) (lf 7969903275824812474438) (lf 16040911015) (lf 16040911015)) (lf 3359091))) (node (node (node (lf 1400971) (lf 963882479503720524) (lf 1400971) (lf 1400971)) (node (lf 16174686383) (lf 8486511196778003169364) (lf 16174686383) (lf 16174686383)) (node (lf 52232641372183) (lf 7305631311597431685142) (lf 52232641372183) (lf 52232641372183)) (lf 811091)) (node (node (lf 1220629) (lf 7379517370382741323804) (lf 1220629) (lf 1220629)) (node (lf 17248493729) (lf 747678904554258440) (lf 17248493729) (lf 17248493729)) (node (lf 104576584825608357357961290) (lf 765699900402073632) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3482023)) (node (node (lf 86322065875085) (lf 116559775957036) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023109831) (lf 972874282441244680) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025212121) (lf 972878685722574886) (lf 123710025212121) (lf 123710025212121)) (lf 3244363)) (node (node (lf 88859811120685952352403462) (lf 1117015860944044090) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 720652908609404940) (lf 7449731147) (lf 7449731147)) (lf 16712081609) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 1026906486276390940) (lf 1335429) (lf 1335429)) (node (lf 11745452195) (lf 117661166649416) (lf 11745452195) (lf 11745452195)) (node (lf 53331750363153) (lf 6124994653782087483412) (lf 53331750363153) (lf 53331750363153)) (lf 7584194661)) (node (node (lf 7527046286980775231620) (lf 14228217940) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424633159703) (lf 131955757547606) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 7969786155846221561878) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712130791)) (node (node (lf 963870385950048390) (lf 8412634117704157593628) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14161633475) (lf 82468740972552) (lf 14161633475) (lf 14161633475)) (node (lf 6510321693) (lf 882793493264105504) (lf 6510321693) (lf 6510321693)) (lf 3162395)) (node (node (lf 6375858207) (lf 8265042165009354391606) (lf 6375858207) (lf 6375858207)) (node (lf 119310502125765) (lf 909835981346619400) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369789635) (lf 8781623053369664536624) (lf 15369789635) (lf 15369789635)) (lf 3440987))) (node (node (node (lf 4630585349) (lf 954863185889493046) (lf 4630585349) (lf 4630585349)) (node (lf 129753983303820) (lf 8855392030659290234956) (lf 129753983303820) (lf 129753983303820)) (node (lf 14698602707) (lf 891794094777729044) (lf 14698602707) (lf 14698602707)) (lf 1957999)) (node (node (lf 7600842271574581133446) (lf 1035951068658057312) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076626847213796245654) (lf 126459138850916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769429) (lf 909809593470238742) (lf 66526963769429) (lf 66526963769429)) (lf 16711884985)) (node (node (lf 1269787) (lf 123155772080156) (lf 1269787) (lf 1269787)) (node (lf 125907840311491) (lf 891800691847462920) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690034775) (lf 972874282441244708) (lf 53332690034775) (lf 53332690034775)) (lf 3309867)) (node (node (lf 10805829789) (lf 117659958689846) (lf 10805829789) (lf 10805829789)) (node (lf 14698504387) (lf 6272559594774731063308) (lf 14698504387) (lf 14698504387)) (node (lf 129757741859012) (lf 122058139484240) (lf 129757741859012) (lf 129757741859012)) (lf 3539301))) (node (node (node (lf 1368199) (lf 1138746) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 126457528238156) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237781) (lf 8191327227616722354196) (lf 121510599237781) (lf 121510599237781)) (lf 132507192107185)) (node (node (lf 1812111379) (lf 16644104312) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 76968229961736) (lf 1564735) (lf 1564735)) (node (lf 136904298930389) (lf 828753601236353050) (lf 136904298930389) (lf 136904298930389)) (lf 17249018097)) (node (node (lf 1286173) (lf 7896107278036934131756) (lf 1286173) (lf 1286173)) (node (lf 8412670172895966150788) (lf 972868784883023880) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1008928926708973726) (lf 7010528451209908797478) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3178821)) (node (node (lf 12013887651) (lf 1117004865827602490) (lf 12013887651) (lf 12013887651)) (node (lf 990904631520952460) (lf 6493929530858903093260) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 127008828350631) (lf 999907975236288582) (lf 127008828350631) (lf 127008828350631)) (lf 3252619))) (node (node (node (lf 42334217805837) (lf 1026932874555457612) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080961229026328720) (lf 9150611997831264501844) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610110882003) (lf 8191075027137100775446) (lf 122610110882003) (lf 122610110882003)) (lf 2023635)) (node (node (lf 10537312403) (lf 8855256896282189807644) (lf 10537312403) (lf 10537312403)) (node (lf 140750240481440) (lf 882786895388639240) (lf 140750240481440) (lf 140750240481440)) (node (lf 121510733373595) (lf 972865486348124192) (lf 121510733373595) (lf 121510733373595)) (lf 3195149)) (node (node (lf 121506572181645) (lf 8412724198492798189612) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489772093574) (lf 108863999754248) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123709890961569) (lf 882796791798988838) (lf 123709890961569) (lf 123709890961569)) (lf 3178833)) (node (node (lf 1035927981061849222) (lf 15435874362) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 7969714092754625363980) (lf 13893198023) (lf 13893198023)) (lf 136354878750920) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 10470088732) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 9150593976835685220424) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901283135817486237712) (lf 7969669061156398088212) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7315693613)) (node (node (lf 1302673) (lf 1035945571099918422) (lf 1302673) (lf 1302673)) (node (lf 105015777091763) (lf 123159932829786) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 891813891356016662) (lf 1777753) (lf 1777753)) (lf 16577781943)) (node (node (lf 5972877333) (lf 8043735265026314502172) (lf 5972877333) (lf 5972877333)) (node (lf 55531042021443) (lf 765696601867108360) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101305051) (lf 972865486348484640) (lf 15101305051) (lf 15101305051)) (lf 3375389)) (node (node (lf 14966595743) (lf 7822338321638029361206) (lf 14966595743) (lf 14966595743)) (node (lf 118760746303684) (lf 1071965570347876360) (lf 118760746303684) (lf 118760746303684)) (node (lf 15504007331) (lf 104465953325118) (lf 15504007331) (lf 15504007331)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 1008906381149601846) (lf 4630683653) (lf 4630683653)) (node (lf 3288719399) (lf 8265105227498765598796) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 747678907372978196) (lf 14698569875) (lf 14698569875)) (lf 16175194319)) (node (node (lf 5435957261) (lf 1035953267681312868) (lf 5435957261) (lf 5435957261)) (node (lf 16711622839) (lf 131956831289446) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 720660605190799386) (lf 8120901717) (lf 8120901717)) (lf 1007725)) (node (node (lf 50031738740763) (lf 131951865233436) (lf 50031738740763) (lf 50031738740763)) (node (lf 112713432342661) (lf 93461307228168) (lf 112713432342661) (lf 112713432342661)) (node (lf 105784551419033653416149022) (lf 118759604551716) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3408183)) (node (node (lf 123705863938193) (lf 123157516910646) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535388921869) (lf 7231790286609372577804) (lf 44535388921869) (lf 44535388921869)) (node (lf 61029808136231) (lf 7305793463174249873470) (lf 61029808136231) (lf 61029808136231)) (lf 3285391))) (node (node (node (lf 598025) (lf 963880280480464968) (lf 598025) (lf 598025)) (node (lf 12819226791) (lf 8265105231896812109908) (lf 12819226791) (lf 12819226791)) (node (lf 990910679573217428) (lf 828747003898052630) (lf 990910679573217428) (lf 990910679573217428)) (lf 16175177905)) (node (node (lf 12013707411) (lf 7527046286976412385308) (lf 12013707411) (lf 12013707411)) (node (lf 12819292319) (lf 101164465094664) (lf 12819292319) (lf 12819292319)) (node (lf 1117015867454570708) (lf 7010528444612839030810) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 2105585)) (node (node (lf 15944730714125) (lf 8412634126500250615852) (lf 15944730714125) (lf 15944730714125)) (node (lf 98530627489893313900199942) (lf 891806189405683720) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843297) (lf 828759099599880230) (lf 1843297) (lf 1843297)) (lf 3260743)) (node (node (lf 3020201989) (lf 1008922871206674490) (lf 3020201989) (lf 3020201989)) (node (lf 1062970472097415308) (lf 693631310845132812) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16711999717) (lf 1071967769371213898) (lf 16711999717) (lf 16711999717)) (lf 3449251))) (node (node (node (lf 86321394720901) (lf 13691347020) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466531) (lf 136353669906516) (lf 1466531) (lf 1466531)) (node (lf 135804653084887) (lf 101165136379926) (lf 135804653084887) (lf 135804653084887)) (lf 1728691)) (node (node (lf 14295408773) (lf 954848888547131420) (lf 14295408773) (lf 14295408773)) (node (lf 5033730115) (lf 972858889278226440) (lf 5033730115) (lf 5033730115)) (node (lf 999920078253867210) (lf 828753601639006240) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162383)) (node (node (lf 990878240020267148) (lf 8855464070661142249516) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933166964805) (lf 122058139484168) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445746397716005191840) (lf 8191327237512327004198) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3342673)) (node (node (lf 2617548809) (lf 7896125307828606435400) (lf 2617548809) (lf 2617548809)) (node (lf 16040714439) (lf 855760899175383052) (lf 16040714439) (lf 16040714439)) (lf 16040960171) (lf 123154362793995))))) (node (node (node (node (node (lf 548875) (lf 900805696441352220) (lf 548875) (lf 548875)) (node (lf 162730942431240) (lf 8265096218100487585864) (lf 162730942431240) (lf 162730942431240)) (node (lf 62128917192783) (lf 882806691430170636) (lf 62128917192783) (lf 62128917192783)) (lf 15235375275)) (node (node (lf 112710479093893) (lf 1008922874092453972) (lf 112710479093893) (lf 112710479093893)) (node (lf 12349489300) (lf 9150593984532266614870) (lf 12349489300) (lf 12349489300)) (node (lf 122609976631495) (lf 828753600967917590) (lf 122609976631495) (lf 122609976631495)) (lf 2023543)) (node (node (lf 3691241495) (lf 10469457948) (lf 3691241495) (lf 3691241495)) (node (lf 13356277955) (lf 82465788182536) (lf 13356277955) (lf 13356277955)) (node (lf 1810525) (lf 882806692772347936) (lf 1810525) (lf 1810525)) (lf 3326223)) (node (node (lf 4228128799) (lf 136350985551916) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852101) (lf 999903577189629960) (lf 48933703852101) (lf 48933703852101)) (node (lf 6913040483) (lf 7305766433879904206896) (lf 6913040483) (lf 6913040483)) (lf 3490133))) (node (node (node (lf 1335443) (lf 963864887317676076) (lf 1335443) (lf 1335443)) (node (lf 90673421184014633310388236) (lf 131954818023496) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107603027) (lf 720657306655916052) (lf 6107603027) (lf 6107603027)) (lf 1941677)) (node (node (lf 1695883) (lf 1026940571136852058) (lf 1695883) (lf 1695883)) (node (lf 135802505339063) (lf 8855464099248444571744) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348809) (lf 7305766419586253045782) (lf 53332287348809) (lf 53332287348809)) (lf 206716307161204)) (node (node (lf 5972959253) (lf 8265123215508996046876) (lf 5972959253) (lf 5972959253)) (node (lf 55530505150469) (lf 972862187813158920) (lf 55530505150469) (lf 55530505150469)) (node (lf 15101305037) (lf 891803990382395428) (lf 15101305037) (lf 15101305037)) (lf 3227943)) (node (node (lf 14966579351) (lf 112162400469046) (lf 14966579351) (lf 14966579351)) (node (lf 12175256455500754599946) (lf 130849266335752) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13134604257418382426180) (lf 107764488208452) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3514795))) (node (node (node (lf 107762072780933) (lf 1080963975187660854) (lf 107762072780933) (lf 107762072780933)) (node (lf 7449468971) (lf 119860458373196) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726246480931749908) (lf 999900282278887444) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1080995317645164718)) (node (node (lf 5436088337) (lf 1080990363466727526) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124558541550665770) (lf 7852392456) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622509781) (lf 7969714100451206758426) (lf 123709622509781) (lf 123709622509781)) (lf 892989)) (node (node (lf 120407194837147) (lf 100067101294636) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747289221) (lf 5369004040) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025195679) (lf 108857020432420) (lf 123710025195679) (lf 123710025195679)) (lf 3506491)) (node (node (lf 2617548835) (lf 131953610063926) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939109294114897932) (lf 8191020978444014092300) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15504007335) (lf 972885277557784644) (lf 15504007335) (lf 15504007335)) (lf 3457393))) (node (node (node (lf 614411) (lf 13422878792) (lf 614411) (lf 614411)) (node (lf 7583703085) (lf 9150566961834990714964) (lf 7583703085) (lf 7583703085)) (node (lf 52232775721031) (lf 6493974572352735019030) (lf 52232775721031) (lf 52232775721031)) (lf 974931)) (node (node (lf 12013756563) (lf 9150359765465805717532) (lf 12013756563) (lf 12013756563)) (node (lf 12819243169) (lf 693635708220506120) (lf 12819243169) (lf 12819243169)) (node (lf 52233044189211) (lf 999900282681540634) (lf 52233044189211) (lf 52233044189211)) (lf 3318163)) (node (node (lf 88521223397525) (lf 8412670155297269645356) (lf 88521223397525) (lf 88521223397525)) (node (lf 118210990497987) (lf 855780690384781320) (lf 118210990497987) (lf 118210990497987)) (node (lf 12986944728738600517712) (lf 891813892429758502) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490121)) (node (node (lf 3691372583) (lf 1117010363385823290) (lf 3691372583) (lf 3691372583)) (node (lf 7449747535) (lf 7231817308207136849932) (lf 7449747535) (lf 7449747535)) (lf 16712081637) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 981870489734168604) (lf 1106053) (lf 1106053)) (node (lf 10994520702000933650442) (lf 116561655005256) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 53331750395921) (lf 7969885229540465754124) (lf 53331750395921) (lf 53331750395921)) (lf 129757540335786)) (node (node (lf 7526974222789667537028) (lf 1117009264881107028) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638307680279) (lf 9150621006130030886998) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804116066455) (lf 6494019608349008805910) (lf 135804116066455) (lf 135804116066455)) (lf 7986798679)) (node (node (lf 118209782145171) (lf 7896125283639350624284) (lf 118209782145171) (lf 118209782145171)) (node (lf 13624729795) (lf 101165136265224) (lf 13624729795) (lf 13624729795)) (node (lf 6241869853) (lf 999900283084193824) (lf 6241869853) (lf 6241869853)) (lf 3408153)) (node (node (lf 6375596059) (lf 7527172402059630149686) (lf 6375596059) (lf 6375596059)) (node (lf 12101460473106039095364) (lf 972885277557686280) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 6913024035) (lf 7969885249331675054128) (lf 6913024035) (lf 6913024035)) (lf 3490135))) (node (node (node (lf 1089541) (lf 900819990092513334) (lf 1089541) (lf 1089541)) (node (lf 96768634470540) (lf 8265096220299510841420) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698586323) (lf 7305631310497920057364) (lf 14698586323) (lf 14698586323)) (lf 15906676941)) (node (node (lf 1433759) (lf 14630871130) (lf 1433759) (lf 1433759)) (node (lf 135802505322647) (lf 131956428636256) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401673) (lf 891795194960723990) (lf 5973401673) (lf 5973401673)) (lf 17249018073)) (node (node (lf 1261056275651919880) (lf 119857237147676) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 117111478853827) (lf 792721498568917000) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832738461) (lf 101166881308708) (lf 14832738461) (lf 14832738461)) (lf 3522857)) (node (node (lf 6509830173) (lf 116560447045686) (lf 6509830173) (lf 6509830173)) (node (lf 13758980291) (lf 5903624713299868942348) (lf 13758980291) (lf 13758980291)) (node (lf 15906676963) (lf 999907981276201030) (lf 15906676963) (lf 15906676963)) (lf 3424613))) (node (node (node (lf 319495) (lf 12214951990) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 8855464088253328293964) (lf 11879702699) (lf 11879702699)) (node (lf 121510330785941) (lf 8191246162823429537812) (lf 121510330785941) (lf 121510330785941)) (lf 1657386792662171696)) (node (node (lf 11879587985) (lf 16107233392) (lf 11879587985) (lf 11879587985)) (node (lf 4094124077) (lf 666609712007053320) (lf 4094124077) (lf 4094124077)) (node (lf 136904298930391) (lf 101165404815386) (lf 136904298930391) (lf 136904298930391)) (lf 2105565)) (node (node (lf 8043492070650799079562) (lf 1116987273641410604) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7822338331541218279556) (lf 882796790993436680) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 122610245099679) (lf 999917870841004068) (lf 122610245099679) (lf 122610245099679)) (lf 3309887)) (node (node (lf 11476983971) (lf 981896874993221690) (lf 11476983971) (lf 11476983971)) (node (lf 121509793800333) (lf 675616912335618060) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781959) (lf 8191264204709729747014) (lf 16577781959) (lf 16577781959)) (lf 3391859))) (node (node (node (lf 1663115) (lf 981896878281670732) (lf 1663115) (lf 1663115)) (node (lf 11879686289) (lf 8855446078252865290324) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151174) (lf 7453205264187376533526) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 811059)) (node (node (lf 5704425491) (lf 7527091322972686172188) (lf 5704425491) (lf 5704425491)) (node (lf 17248428193) (lf 792714901499052040) (lf 17248428193) (lf 17248428193)) (node (lf 104576584825608357357961242) (lf 792721498568949792) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3514795)) (node (node (lf 88521223348365) (lf 117659287601196) (lf 88521223348365) (lf 88521223348365)) (node (lf 7896134315035445444742) (lf 1071953475719790600) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123710025212065) (lf 999900283486847014) (lf 123710025212065) (lf 123710025212065)) (lf 3342667)) (node (node (lf 127005338427555) (lf 15033172026) (lf 127005338427555) (lf 127005338427555)) (node (lf 6375989319) (lf 6125039685380314759180) (lf 6375989319) (lf 6375989319)) (lf 1117024664420122824) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 1080949681536499740) (lf 1597573) (lf 1597573)) (node (lf 783720904639398026) (lf 8265123239698251857992) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62127843385361) (lf 6493929535256949604372) (lf 62127843385361) (lf 62127843385361)) (lf 7584194637)) (node (node (lf 81605370723245044590002182) (lf 981902375571374166) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578662) (lf 136353804124246) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076770979996205891734) (lf 8191147084731138834454) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16712130775)) (node (node (lf 963870386419851398) (lf 8855355975473992138780) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 15235375299) (lf 972859988789870600) (lf 15235375299) (lf 15235375299)) (node (lf 6241820749) (lf 891800692518862880) (lf 6241820749) (lf 6241820749)) (lf 3195163)) (node (node (lf 10805829787) (lf 8855337975369133785142) (lf 10805829787) (lf 10805829787)) (node (lf 13490512069) (lf 108857020432392) (lf 13490512069) (lf 13490512069)) (node (lf 15369789603) (lf 882809992917844030) (lf 15369789603) (lf 15369789603)) (lf 3162463))) (node (node (node (lf 1409392645) (lf 963870384875814966) (lf 1409392645) (lf 1409392645)) (node (lf 129754184654988) (lf 9150539935839179931724) (lf 129754184654988) (lf 129754184654988)) (node (lf 14430134467) (lf 81369229459476) (lf 14430134467) (lf 14430134467)) (lf 13503521126143398363182)) (node (node (lf 1140957193) (lf 1080987064931844192) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 9150666049822886068324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 972859988790345750) (lf 6510288981) (lf 6510288981)) (lf 1153058410315055288)) (node (node (lf 32437673631771) (lf 9150611967044938924060) (lf 32437673631771) (lf 32437673631771)) (node (lf 125908377182403) (lf 87966299193352) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690034767) (lf 104465953177636) (lf 53332690034767) (lf 53332690034767)) (lf 3391789)) (node (node (lf 123705863954589) (lf 8412697182392592056374) (lf 123705863954589) (lf 123705863954589)) (node (lf 8043708269824413548682) (lf 6493920523659648335884) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1892455) (lf 130854232637520) (lf 1892455) (lf 1892455)) (lf 3424615))) (node (node (node (lf 1630343) (lf 918844284206678088) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 9150666036628746534988) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 5903651740395191353366) (lf 119311307415701) (lf 119311307415701)) (lf 17248952559)) (node (node (lf 1812127763) (lf 16643981323) (lf 1812127763) (lf 1812127763)) (node (lf 34638576148527) (lf 747674506507681800) (lf 34638576148527) (lf 34638576148527)) (node (lf 136903762026697) (lf 7231871359099246788634) (lf 136903762026697) (lf 136903762026697)) (lf 17249018081)) (node (node (lf 18143888236565) (lf 109962706092076) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172896167501956) (lf 999890383049900040) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1008928926708908190) (lf 7453250308979743342630) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227973)) (node (node (lf 15235113123) (lf 13690830906) (lf 15235113123) (lf 15235113123)) (node (lf 1062962225558880396) (lf 7231799293808627335180) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 135805189808295) (lf 8191327255104513048646) (lf 135805189808295) (lf 135805189808295)) (lf 3375481))) (node (node (node (lf 80999653353768227677749252) (lf 1080976069815566412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 125358553464916) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 747680004066017302) (lf 119311441748167) (lf 119311441748167)) (lf 2023603)) (node (node (lf 14295408787) (lf 9150404801462079504412) (lf 14295408787) (lf 14295408787)) (node (lf 140749837828256) (lf 891794094777597960) (lf 140749837828256) (lf 140749837828256)) (node (lf 122610245066907) (lf 999887084515000352) (lf 122610245066907) (lf 122610245066907)) (lf 3260685)) (node (node (lf 720662262378037388) (lf 8855446056262632734764) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486466157489704943750) (lf 111063023042568) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 141302345441441) (lf 891803991053746214) (lf 141302345441441) (lf 141302345441441)) (lf 3211601)) (node (node (lf 1035927981531652230) (lf 16107044922) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972619) (lf 765688905285795852) (lf 14966972619) (lf 14966972619)) (lf 136355549855944) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 10469212171) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 123158724870216) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298487312) (lf 8191029990041315360788) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 7315497005)) (node (node (lf 1433745) (lf 1080981567373705302) (lf 1433745) (lf 1433745)) (node (lf 101717107957927) (lf 125358956118106) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 101165136740374) (lf 53332287348821) (lf 53332287348821)) (lf 16577650871)) (node (node (lf 2214780937) (lf 8265096193911231774748) (lf 2214780937) (lf 2214780937)) (node (lf 46734412161093) (lf 101165404733448) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853205) (lf 999887084515360800) (lf 14832853205) (lf 14832853205)) (lf 3440925)) (node (node (lf 10671579287) (lf 8043699250522946633782) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 111056043720712) (lf 1663051) (lf 1663051)) (node (lf 1859779) (lf 999903583229689918) (lf 1859779) (lf 1859779)) (lf 3342687))) (node (node (node (lf 4630814725) (lf 1008906381418037302) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 117661435084876) (lf 4228259887) (lf 4228259887)) (node (lf 8043744303020015894674) (lf 792714903646765076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16175194287)) (node (node (lf 2214731785) (lf 15301640199) (lf 2214731785) (lf 2214731785)) (node (lf 16711622839) (lf 136354877866086) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769417) (lf 6125039693076896153626) (lf 66526963769417) (lf 66526963769417)) (lf 1007709)) (node (node (lf 50031738707987) (lf 136349911810076) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377215173) (lf 96760244764680) (lf 125908377215173) (lf 125908377215173)) (node (lf 12913153249393488019486) (lf 122058139484196) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3522871)) (node (node (lf 15100813469) (lf 9150611981338590085174) (lf 15100813469) (lf 15100813469)) (node (lf 42336231399437) (lf 7305577262904345001996) (lf 42336231399437) (lf 42336231399437)) (node (lf 13208400242012121219110) (lf 882809985938522174) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3309935))) (node (node (node (lf 1138699) (lf 1008916276754251848) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 8412679184486756958292) (lf 16040452263) (lf 16040452263)) (node (lf 972894631594852500) (lf 7010456384819777716246) (lf 972894631594852500) (lf 972894631594852500)) (lf 17248952497)) (node (node (lf 14161191059) (lf 7822194192156302082076) (lf 14161191059) (lf 14161191059)) (node (lf 105015575691422) (lf 891789696731021320) (lf 105015575691422) (lf 105015575691422)) (node (lf 1117012018962530504) (lf 7453250302382673575962) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 2105569)) (node (node (lf 18143888187405) (lf 8855355984270085161004) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 93463857414152) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332690018385) (lf 7305703377987562766374) (lf 53332690018385) (lf 53332690018385)) (lf 3293511)) (node (node (lf 6778363941) (lf 1035944469373550650) (lf 6778363941) (lf 6778363941)) (node (lf 1695823) (lf 6125012663782550487052) (lf 1695823) (lf 1695823)) (node (lf 15504023753) (lf 999917870841004112) (lf 15504023753) (lf 15504023753)) (lf 3473785))) (node (node (node (lf 95118293082253) (lf 963886877550231636) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466515) (lf 8412697199984778100822) (lf 1466515) (lf 1466515)) (node (lf 122610110881943) (lf 82468741087254) (lf 122610110881943) (lf 122610110881943)) (lf 135255098540210)) (node (node (lf 954848892909928580) (lf 981870486714007580) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 6644342851) (lf 999880487445102600) (lf 6644342851) (lf 6644342851)) (node (lf 999920078253867162) (lf 7305658338692754096160) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211535)) (node (node (lf 990879889489035404) (lf 9150611975841031946284) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 40136939708425) (lf 130854232637448) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153045214564941984) (lf 855785096081817648) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375445)) (node (node (lf 3288653833) (lf 8265060189303468556360) (lf 3288653833) (lf 3288653833)) (node (lf 16040845519) (lf 6272640659568023879692) (lf 16040845519) (lf 16040845519)) (lf 15906463915) (lf 126452897726475))))))
set_option maxRecDepth 524288 in
private def p24060 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xade34f82b285630ac433b82b68fcb018474f47dd80ae387a3eac3e91cc1082e032820a8f93030c747442187ca10823e0c0671d2d1efe1248e8c89db1ae427645ab8d0616aa03dc06100f50836032820c8287018c0a1436180a20d8203bc06100ed0e9603383a486bb01441ae436580a20d921b1c05106c50516031814483db013c0f6410d809a04321d1c067074501e603080788f7b10346f244458d0a1112224c6850891111e342844688871a1422143a780ce0e9a353c6810d4d0b1e35d82c689e31ae427844ef8d7213ba3dbc6b91bdd0b3635d82cc85971aec16542c98d760b22355c6810d55110634284408b5b1a0c2d645a78d06169a2d4c6830b511ebe3ee87b68f1b1f743c647a78fba1eba3b8c7ed0fd51da63f687708e6f1fb439b46e58faa1b9237ec7e50df91b863f286e08ea71f943b447498ea61d22397c7530e5d1c8e3a987228e271d4c38947a58f4e1e923c7c7a70f1d1e1e3d387868ee71e9c3b947678f4e1d9a390c7a70e411ee63e487b88ecb1f243b247b18f921ec2374c7f70dd11d463a887c08f3f1d443cf477d8ea21df23cec79d0f7d1e6e3de879a8dc71f9c37146cb8fea1b2a3f7c7f30d951fae3f586ca8fd31fa436547d38fe21b2a3e8c7ef0d9519c63e986708f9b1f4433846e98f9a19c2006c6e900191b96372800c8dc71b8c00646e18dc2003216cc2c5031a091416c4e7780aa39da73dc6b91cf5391e2968e469cab1a5c72a4e3380da38ca1dbc06f076d02560348094812301a404841f180aa07c20fcc05503f107d602a81f483e701540f941f780aa07da10bc06d042d37e60368df886e3015c1b8411180a6044208bc053022d023e034808e811b01a4046409380d2024a08ac0530229044e0298112829f01ac0a7414d80d605320a8c06b02a10dce02b837286eb015c1ba436f80ae0dba70ac30f1c293abe0cc872980a61ca2756c59f00593aae0658069011e0234754c53b03853a0e36f8df09be7014c0cc81108a771b7c6f942db8a763a0c16d4ea78aea3a962bb86d29d4706742b981c286ef015c1bb4ea1886a140a3a7c79d0e9d3a6e36782f08edf1d443b747158de61f9438a473180aa3a6a381c1990169083e398820e812f1c0c04b4e65877a02f47324e9f9cb601ea74ec573092d3a6e2e681f29cc3012c0338e6106bd3a66232855a9d2f0c041d34e958eb21dae3f3876a9d27033c0e14e9180aa094405a4e8f8712106a746c18d00c6035c1498e5c86bf0f84025830107060d7a745c77508391c1e38380969d13115c2714e87866a16d237ec6fd012d3a0e74180969d0b03ec23047cf8fda1f3c33844218ac61082741c7030e9b1ef43a64e8184a639c237fc00d012e1bfc37147358f3a1cd273fc053034e11fc0894e7d81da0a223abc7d50ead398e06c82a48ec31d443b04e5b9cc6025a0a0c2c5012e396c0a0420b858a082a73dc509085614d42774e798a6a2aaa3a1c7ed0e851be639a879d0df11bae375877c9cef09440f84e758d4e1cb636587d90fda1faa392c7c90e5906ce39281b28d531a0421384bd0a161aa2377c6ef0f0d1e4e3f687928fb71f743ed47058e0a025a3c0c7ed0f0139ce0df82f49ce3068416f4e5981963962737c3ff0aad0a9602981a5054939b61068731812e1bfc39847278faa1c9a72ec04d012e397408647418fee1d02735c0b105bd1bd63f386f49bf719c43658dfb0f9939a62d4872b8ce21cac3d54e67837e0bda732c18302b2025c03c8e638dfa1f943794e618ec21bae04b86eb0e0d1c0638080968eb71f543ad4e5f87ee156a384c7d50e11397638487d50e013966034816f1cb11c663de87188e2f1f9c38b4e5b8e2e1bfe3f386fe8e4b025c72d87248e530364088470b8e161ef4394472b8fee1f32373c6e70e550a96152811082a701ac07081529cb71f9437e4e59808202323e3c09f05bd1bb637687c69caf01ac0a9473f867214ac22d46f18de21cfa72ac4cb0d6d394e0e881d30cfd38e62978e388d53110c3c386a90ddf1bbc3f04e518a2a06bc2b44e4f8d121a92726c13b02c1392e13d82869c8f10b42658e469c9310b42968e4781f6117239dc7f70e75391605985589c87148436947918e3e1e0e3ee87828e3b1e443fb871c8e231bbc3884e4180ba12bc58b4e3f8fee1e4271ec77f0f171fdc3c54e3b84e609b405a4e39837602040bd4e378d2612ac71ac10b08e138ce12c82169c6314ac317834507a538be312852107620f4a716c6a50ace38ae3ed87dd0f4538a60098029069d126618784989c4f171433f4e25814202c40e14e2380ae0dc434d836e9c431ef43854e1f86e238762e285cf0cfd386e05380ad0059386634185ad1c2f1b2c3d787dd0fdd385602b83f506dd384e35a84e29c230ffc05a4e0f81be10fa706c52707b1382e3398679092938260ce85529c0f0f9420f853f0eea1e5e3f287968adf0954323449980de0fd41db4493893219d42494555833a070c36f856f0da515462aa80b10aa1381633e82849c071a3426186a89c0318cc6ffc52f0da537f636587911bf71fdc3f44df9839e085a6fbc6810d4e16a46fac7d90f5b1fb43d64739844a1b2c39c87c90fe137ce3198df18a4e1b4a6f7c50909dd37b634084bf0d5537ae340868d0d5137a621884330059379e28486b90a6a10ac2764de58c2e144c1e14de383d6080a352c6810d49) (q (ReplayFast.packedGroup 6 0x202c62d48a99f522fdc402480b8432029404c88a704ea3334453880b0d1a3e8c40248a78dba3cc2405c06f00da3ac405380a5114e202c3128f969017202c09d886e914f187c71c88a9114d333605380a300de01ac7c985590a01316e62d8cdd17c72f8c6664cdd8432029404c82eb1e6209d262dc0a5004607c410c809900de01a4036806b17c2316c6698cdf1996088c66c82eb05c209d43698cdd0c56338414983bd10612f8e034806b043e086c5f14bfd97fa08746984f958d1a3bde3408e7499db1b7c3698219014a028c04c862104ea2fe616f82f497ef01a40368bf702b233b2454c0691c722044454807504ce077c5fc4e39859e1aec340850d1ce934966958b3d03fe348200cc06900d600645a1c529037e05ea00cc0a5004607c416786bb014e028c00c806900d63bdc692852f1c7205f417482e305da03b407d86d30c2618bc7ca8efd107e2d0c4594f95814a008c0f8883511162d0e0ef8b429dfb144477e4ef7859e1aec30f8fab1dee1b4429685231f5a3ebc037806d1f293ebe35d80ed1dfa20fc452868d0d513bde7d5861f059e1aec340806900d605f407680fb1f5a3bf441f84bd1dee1f4277ec681096a1fbc3e887871df93eb63408835110e1cb63968e029f5701a403585070a2e144c0be80fb110d349616786bb0d0201a4035883110e2380c3ed88750fa2141c288817d01f621aa43ac06f00da187443a4b4380da33347d482c51a4a2d0c0ff8d309f5334b463c82931a413e9e25b8fa5884e110a7cfc06f00d6147c7cf4fa3827620ea608cc11175605646094fa1884a12942214e3d8a321a4c08584a501e211c471e8442999b01a4036806b17ba332c10e8ccc9f3f10bc2814f9d8da205ea7cdcb1d03fa334a7ccc293160607f462c45c38b8619fa565c7d30dda19323f4c6bb00da01ac1658acb0fd13e5e75f860c90eb3ac443a4f958c1e1f8e33d828885331a3414c86a50de21f8a421c06f00da18744214f9380de01ac75048439d62210a7c8c835096a20fa377c6ef08853e3e34b86b69f1b008405181109f171bb43e94f019e021f427c4c6810d4a1f643d687710cd216a27c3c15d17e93e1612b81cf03e53e0e02180909f0307540eb867e9eff1e4c7bec7a10ad13b3e1838ece9ef7148479b4f798ac215945d24f778082033411480909eeb066c05a4f738a4e0f2c3694f71819e3dbe0ce80b49edb36a41c48db29ed7093c13a86210c11361e17482e31b0d3d7e30a8f4290e7014c7af4857863e215c1918872863f0c9418f88609ed30ef41dd8bbc9ecf193c7b2c6ed0fbd3d8e5e2812317553d863088625076d00363b7800c9ebf015c2494f5d80620ef403c4f5b89d60e8a7acc6f700f13d5e3d287ee9eab01b412c80b49ea712647a8c6250c153d3e12e81f09e9b039c72b46d587ea1b5260dcc1d183e11ec60d4f4b845a03340484f4985e605c43694f478a5e022c0bf4f4584a60b7a7a1c5870b513d06212849f088539a62c38e689e7f1b643694f3d8a4a1b4a79dc5251de13ce6292845a9e6f10d427f4f3581b6053239fc42f0e7d3cce217845a9e63188436946d5861e0dc21abc6d50da50d361a6801706ad3cbe3e986ed0ca13cb602183cd06120d3a795c67b0b693ca63c387ee9e4f1b5c3694f258a1215a2791c51f085e117276fc3b11dbd3c863c087ad0b4e19b42204f1f885e118278ec69f09353c6e19f8f19885a117a78bc6df0af13c56216845c9e270d142da4f118db61b4a787c7830e893c362c986089e171b7c0df82f29e1314841d884fc9e0f1c843f74f058f0e1f843524f038f2a3c063c184429dff1b7436947a38f421e8c3c08efd8fb6110c33386a49df7103430b83c49df3165c2ca802c9ddf10bc27e41bd8a163bba0dbc1bd036e02d277bc7db1bd53bd607d82889de71cb43524ef18dbe1b4a777c42709e139c612c8e709ddb01a406580b49c7314bc71c80b500d205ea775c5210a053ba6183839506dd1f362df87b90f992e26021808e96df1bd43ac4b6797122d9c1268b6e9dcf16643044b89848208fc5c44ee58a5205fa2a6c54d086a13f2730c63307b5160605085991cc115ee2c086cf0af53b8e073814c9dc3067c0884edf886a14742a184fc9d3f036c0cb816702991236183848d1d3d3b7605e803b078201ea758c6231d613ab60d485589bb716847564dcb9bb60f941f78dca9bb7376c1f18dce9db713942ad431385d2033c72c816f008208b40478ec10a563b5a188c52d0da5083e18983110cfd002e0328245041e1c1c005876106b9050603282450281083e0328245058a083a76cc7f3069d3b5e17786d29dab0bac3694ed384f60a12768c2750dba0bca767c39706e13b3602981a50169197e32f86d29d97069c0884ec98c4a183a763c2550cb209d2381c0530e053b1631586d29d8718b411a4e1183523842760c0ff01ba0a1275fc6471d7b16643074ebb899210b439f4eb985f60d7275bc63d01693ad631382349d67044c014836e9c2309847084eb18b26183a755c6210c1d3a7e1fd836e9d2f0f0403c47e98e821fa2747c02b06a13a36236810c9d171bf47454e6184c2191a70fc09d05bd1fde3fb81109bdf06943944de58c4a1b4a2d5ce170b551fde07182868feb0c1c1a947f3861a0c2c33f42b7856e044a3f8c7730fdd1fb6241837587320dd23f5c6b50bed1f9e020816f1d55) (ReplayFast.packedGroup 6 0x15c24982bf106e01740f5885d0bca22727cbc05300aa35f45ab812319193e4605b8f911b693e4e44e81eb106d3e4605680a900ae014c2ac85570d2e3d6621a84969dfb02b405480531dfa3e440918f5919453e4605680a91b723d6636c8f8f0ab13bf605680a90db23e3c2ac8b7c9b772dec0908b0e816f3bf405b8dba8e170c7c3858af100a630b608c8b0e8e17014c598831f863e047c0928c18863f30b408d8c68821b07b4385810c816f02dc35a8d50816f02b4054855709ca1564265809b00ae014c00f800f03861b640aa85230da60b047c88c4302de059c311835316f236ac64f8c0b19ca369c01880b701ae062c1bf814310b61c6418f8f589f23014c5bc811b193d343e08f8d0e9d87014c58c8ec316753bf605680a909a215646dd4ec382322bfa5c3c05316320a4c5c34ebf80aa0b046b74dbb8d6a36d26d7cdaf0b7a36ea75ec6d30a5a14bc1a74e758a461b4a732c0a90136070c71cc0fb051537ee02b8053193a2dd408f8d089a5f07fc0fe8d2e9b0320bc0f588629ab718c46accf2b0509355e00d800f0c5e1b4c297886a9aab0154029827b056935460298c9f16f2047c6854d2580ae2dd4690c1fd1a7133e602b8b7519db07fc6c04cdf8cf219f40ec4247817a063c0ae84eb1d2e1c541234cdd8a4605fa3abc7570ed9336e1fe8370999f0f34399c309076d091e06a815d0285083601c82470392087c3728733041913de27b8e569997394c0f84317862e19fa62ec24303d9316e0c8810c97070a3414982df170506de0db8bd6902722240788812804701540f9802301692f963ec87ad0b4d2f6e34f867e97af14a42bf4b5b8da222ce0bd8179008202423b9c3b107b50f0e1e187730f651fc613f80f705111ef628987f10f7922be319808b046522961988343005922560218094911701bc0368ebc910f2ffc1104883969a35941bf8d6690ab2d6c110c22110a922063c5847090eb14640788fa0909f149c36f8de48443213c11088d890e30c8c02e8b7290df077c2d6486b81fe0a2a427c84f0da2006436c80a5014601bc036860d10de1964435486f814e0294037806d1d7d213e36c86d3109e006405280a30cba21ae16f82f0909f1b6400c80a50146026416f827505e1210e2688f8e907f20fc5ed83bb17ad20fe1de83bf195920ee01181f0906b01bc034862f07b120b6076828a902b19f4143480583860bca3f4cf570ad114062678f8e8443213c7c68019105a140440288151f3e20843f482211e762292110c681014a01a4036802300d6143c09d8279059e1aec66d8be518ba0884365874905920a4c0f88cd48fd320b42808019100a208413c82cf00d201ac30988350a1e04ec3f48be5043e333a41ac8151f3e22ba40ac895105a140400c8805106a208428c868d059e1a0435d883b102a184c73a481584f21a3416786810d7601bc034806d00d6183c33c85850a06205403a8be5027622ba41dc06f00d218941ec48358da20064037806d0c1e19ec142481590ea21ac6fd842710dd201658e8b0b110e20fc13c868d0d021aec25e88050da2141c297852310e22294213806f00da3ac430788b30b0a0c94338c67110231e1c22048059616221c41f868d00d201ac0be80ed199a1aa4452472d8c521b4a280c82d00321cb440285011f3e0b3c34086bb00de01b458e88110a12380c3ec87710c3a3ac440a450180322014340806f00d6208441a85070a2214244418e031f26140428187d7110214cc211878b1c6d20d62ae82cf0d7620ec25a8834907701bc0368fad0c3a3ac44454835859e1a0435d806f00d237ac3ec87710c26187c43a88318a5e0f62402c55d059e1a0435d8843100a2c747c888350a221fbc3c387a50a2201a40358831035605ec0bb852318b520c6288806f00d215ac2b4853319ba14bc29188311076109c665844099bb1444037806900d605f42808c5b81da3e9c41d472d8032337439688351f3e20ec09d81550aba028c04c806b18b51cb628a8cdf0d0220b416786bb0c3a1cb2670c6210c8d337e037806d1d62231266ec515105a0b3c34086bb096a336466e868d0d4a1f643b8861d1189337642180f11df93366037806d1d61334e1e0844899970f041dd8c0898b7070c0d78cc0803300645ad882c980b01a4036823497ff01a4036863104692ff6034806d045d2fde269845a97c701a40368ec296b701a40368eb496971b7c2928b438c4e1b4a596c6d10465006600c8854963b01a4035852d01f605f2585c06900d62d0a454c68d0d4d202e29284c71e29077631b879d0e09017e61381591761006616088d91f1a0064405805f014a008c0f8806d1a42077458e8d2a83bb01ac0368ccb014a008c0f882e105d222a202fc0a5004607c410c809900de01a402f806d03ba2f8c5858c831696355c5ff804d0402354476382e105d2356c6aa8cf91ab20fb41268e64961701a403681fd18b62c2c56c82e105d22d6c596829302b220125f1c06d00d63e6a58ec1ff1679202e40586d104320264037806d163a3b1c3064b1d90161b3c05280a317f201a41718bf717c5202e40582e917fa2f8c052802303e201b40358cd319b207fc58e4bfd85d2029401181f100da2ff46028c5b169608046a84c5b83fa07ec5ac4c05814a008c0f8806d1a492ff617182e900d22fde1628bfd043e086c602480b9f1a0b0446c801919da))) (q (ReplayFast.packedGroup 6 0x19cc24b48b18036003c6ff80fe8ecf1d9c3f0465f882a02dc05580a900aa014c5a98b150cbe2e8c25f84b3094e223c4508ddf0d3e2e0c424465f882a0de405b8e8909c611544588b6b15a2197c57ac5f90bee16442da4ad18156026c32e85f90c6209d2458c05503f62d4a432c41506f202dc02a886511623a245688af506fe07f46ba4af580ae01540fe8d7695a31054568837f00ae351a568c86511620de405b8e89082a3512463c5870b4d22c64588385082a015445ecd4d03fa35ea458c4c1082a015c6e948858d36377a432c41500aa30f40fe8c36902f326c08f8d068e2b0dfc6d3441586f202dc02b8715082a2dd41c68d571b5a205c7448c40902f1c5402b841516ea014c08d8c9c882b105440b838d06f202dc05680a909c215646eb4415902e0e241c687150806102420a841306f202dc02b805308ca21944428fa91d1232a444ec11f1a252216054809b00ae0154029801f001e070c0b3817105da0b8c43786d30c4a0d446548d7310ef36f43df8ce890df1b4c317862910ed219640b8389071a1c541bc80b70152026c02b8053110a21bc0e182ed113a046c6588ca909c6112c432489d8e2a205c029838d110a21bc054809b05da070c1bc80b700ae07946278c4d08ea138c432c8650a5a22362d986d2910b049408f8c1a90df015c0298c6d023630ba432c0a90136007c00781c30a5a0bb423086d310c718941a848618762182240bc4c1102d217e27c8556902f015c38a8b9900aa2d440298b13080610541bc80b70152026c2708465102e2cd40e182e31702064414982490f7e2c8c0b4816715be2bdc03080d31cb9205e38a805700a62c4c05b8b9906f2138c204881710be046457b485f80ae2e6422a885d035e03ec404485d8c563bfa40bc379016e015c38a8b9909c6014c5898413023206bc57b80fb102d211e319808b07b91c562098715119d210617686d28e2b1b741bd8383016e02b4054871517222104423855690b714b474248478a3e3cc2420c37b07060e045c7837909c520f618083a28e2b0de438a884110792116054801b1bfe053a420c0b709c520f600f800f06f21c541a787fb070202b40548dd71c86155a38ac3790ff60e0438a8dd7015a02a42ab882f8a3e1b4a38ac3790ff61c52403c80715d22b3c0ac8ae6900f201c569815d1635201e0af815715a11fee00f800f0c561fe62d983508e2b114c369470b9aae2dd2371c6e3107911be30e886e83d309c417b40b79f4202da0f2c05703ca0e0c1c48c4883cb015c57b837b15e9040e029870a816f3bf435a80b7020607940f483830712015c0298c9d1b46046c22b8c4083d3079477e810309ae132c35a882f10ba042c23780fb03d111be42f80a90136014c0e18807035e31a20f4c0531cca0c7a0f2cefd0d6a01545a68efd0206135c26581e5105e07a442e41e59dfa040c26586b5016e015c0f2841308de07a442385e1108a0d6c5ba41e9821607a2237c89f0bc23e4a0f4cefd0d6a014c58741e5907a219444c41039dfa1ad405b801f001e1c5445e846f03ca0d4c081885f110a07a445841039dfa079426d8465016e1ad445e87f90b6e1784081882f0dc7104c4234103803e003c1a9805700a601240f18b0f16e62dd408183e305f60dec1b187fb10b621843ac83290dc51fe600f800f06a6015c44688410ff207ac5b98b7506f6218a3fcc82f03d30c8c5b941e5816e22f477e86b509a217b42f2839b1f262234463889d0832101c42088650ff221140f481e500a601245878b7302120414194831d0dfd2196029810b161d11be05b8715117a3bf435a849d10ca136c2f685e51f2622344638425108207fc0fe86151efa21143478f5f0f561eb43c587c308de16f43274f7d80a6042c63e4865816e1c5445e8efd0d6a127400f800f09a20d4c7d7885f10b6218441787fb0186014c02481eb03ce078c02c81fd10c6178443284070c2a3df418e8c7d1f63041c08186fe9efb144464d8f21023e3df27d7c0571aaf0e0c1c48da28e2b3bf435a80b70e2a11942688faf1f62015436c801f001e35941a98d57069d3ec606180a90136015c02a8053071200d46438d67023e046c1f182fb19fa30e41ae81c302de1d640aa8c030dea3a5a7d7c05516993eb65b780789d7f007c00785b306a51c5677e86b500aa2d3475f80ad0152154c2728efd09b60e6c02a86b5016e014c64380c30152026c02a811f0236359402c8cfd1872070c0b3816f02aa33546018e9701ae062c38a81429f5718c43694f9f83fa07fc7cf82e91a69375e02b8ba90706375a7d4c05700a60e0c658811f1a313e8e21284409dfb0b0477e4fa18d320af46aa48bd8bba179c45e889d0826231e42381eb118d357e02b805516a2349e69382011abd3d6634b8dde9b03015c02a8381071a2d425c3cb87093e12cc42e4b8790be128444c48bd8bba17ac6c04841908207ac45e483783f607f45b640b7906e2e1c05b80ad0152015c02985591eb2155a7cfc0531f3732045a4811f19e93e5e02a805316aa3406645811f1a013e467c88899098221727c8c4ab095e217a6efc05700a610b424b488d911a07ac4194b87815a02a434b8558906f02dc6ef8053106e32e244ec83d03d622d241bc057106e11ac6ea483780a602dc02b84931f223e5c44e8ba900a62c6415f883702422e1c1718b3a913b02dc7c88f9700a6) (q (ReplayFast.packedGroup 6 0x202c3fd8efe901722dc263889e899f00cc00f800f06f20d4c229865f06b60e0c00685630c4a2104574435b899e0d6a357c6490bf1133e32f803306f2007c0078457069e00fe01f86af0d66137c76f88ad0cbe00cc22b800f003e0de41a7803f0d660c6c24e8891099e23523fec05700a619e4339849a8f3f14d445146b18da61acc27146af9d121acc01f44cf899e1aaa32fc03300ae197c22b8af118820e0c621465f80aa197c5bc88b91ad5197e00686b106f2197c019853300ae014c1c18af110161e7c2bf86af09be119c142479f9d7e1ff4369453f8f3e14fa358c0570d6236aa405c01f001e0d3c01f85770ffb1abc27146b180ae2bb45ba465f86f200cc02b86cf08a61ac432f8ac318811ac622986cf15862bc232fc6d106f2007c007803308a60d3c3678521108a0f24006853300ae014c1c18c9f1b62339423684eb050a225c233c67d0cee126a14ac68b0d4900ce14a800d00ae222432f86b108ce00cc3fe880a88cf14cc32f86b110e60de44318b87070a0e04233837d10fe11645c6486380aa218c1c188bc8d6302a404d81710385197e00d800f0a52149407f4295801a015414a865f11621ac45b68b5503f62d22358c8990a6621cc1bc84671f2221cc358489980ae14cc4398053172e2e64589855f08d22264358c5790d62131445048b180ae2c9440588b1071a07fc6c648b180ae202c0ff8d8e9113015c44488b1189a0e3462548b1870a0e0c629488980ae306c57b4295852a197e02b88890cbe0e141c18db28cbf36b41c68daa852b0034175853305d215f41bc853310e60a5432f8f9110c714cc439805316722e8c58b856308da226232fc05307060e1468e811f196d0a561bc853310e6015c0198f911f52374a019c53310e6015c0298b3517323de45898469113100361bc82950cbe003443186df00660e0c1bf838511622e446d98b9f85d2160a458c8b11b8d2e464318033001a2c961c2838300aa35ec0ff8d9280670a5432f800d10c61b7c02b880b00660e342b8c1fd1a8d00ce405805706f2014c024801f001e36b46588dd30712030c6e188b10b0635240198ac30da61fec2d982e906a215c46c783b91ee618cc1e8823d1b9a303c1f08b2496bf098c0ff8d5e90c7003432f829506f2015c44488631732202c5cb838717161b7c02b8b451162014c5898b970092007c007858315861b4c3fd85b305d20d442b88b6907723dcc1e88633019208f45ca8adf07c200e4592c22316be1f92431c88906f201544318b5517460dec5c788b116921b7c2c182e916492d7e0848826964b07ec5b64b0190021c02431c37907020df45c686df10c52b160fd8b6a90c722c400f800f0da616cc4314ac3803e003c56148b1803e003c22c889d8a4e0d3a444c05716ea2dec1c08b7890af18b43694571910a3d642f7403f88ae2222006c89d0cbe0a541bc801f001e2c040068ba506f62e4422b834f007e1b7c458400d852a197c44e8b0106f215b42b8800d06f6007c0078857158a2dca444c03f1161215e36985af8d6a0c8631086230bf10836318862d0bf100fe22b8ebe801b197c2b8856d0da622745bc86b506f200343178c2e801b2c0444e82950cbe2de41908457171a0bec2638053162a01545a9809b0092003c2d784e501f6023c5a38ae1007e071c030800d173e13e459285fb0bfe035c5d3820d16bd003603082fb00920fa41df886d0746041400645af913a0a5432f8b790642131c05680a90ab50c8635a85710ada0de426f86d3050611f423a8ebf0cfe2e342d78c3510ae21a41908888986b16bc617c62b0bf12c0644e80570cbe2e6c1bc8b009707142c7d24b0180ae2dd435a85710ada1b4c5a2805700aa2d445688aff83f62da2579c0fb1039227632f805700a622741c4837f1baa32bc2b9811f1a2d2bb602b8055070634946b3489d852a227432f4aeb80aa35d40fe8d4495cf344c1c18d14958b115c561c353069e18bc458489d86f2015c029801f0036003c44e845706a60d3c07f862f1bfe15dc2b88ac3023e32cc1c18cb89587347c1c18d1a913b015c0298ac307063714654857311392b0e6e48cad0ae6047c68a48b983fa34ea32fc65f117521961bc85f88ffb07f43fe480b80ae01546bc8d811aed1ff66a4838d1a8d0a5614a805700ba2bda267c50b0fb21e04224435b80ae2bdc02a8c3b03fa30d214ac05d06b60a5405b84cf18350a561ad8aff0cbe2e0c232837915fa11d423e8295101615b42b88864852b2b1402a8aed00a62b945618af106f201243fe88b915f60f8c5738af305222c0414a85b7185e2bbc02a8aed03f62baa617c6590bed0a563fe829511692bce06380c915d20ba45774ae780a62b940c8818515e60b8c574429595e2326c562805515da014c5728ac300920a4414a8b0104ee170a1adcaff06f20d6c05b8f9109c22bf21adc05515da014c5728af1015a01246178ae915f607941f180c711460d6c6368c9b189e01840338063159e2be457384f9199d326e02a8aed049208f457982e115dd313e0c287050dce313a636c05515da071c5754c4f821607b214ac7010eb60d9400483050606397414a8c36852316f412587010eb60d9400483050606397414a8291186f1a9437487d6985f15cc60dcafd17070e0457d486595f6079475f86d28cbf157420a886515f6157420a8865168e219432f4b1b8cf2) (ReplayFast.packedGroup 6 0xd6c08c83cb0ae215d42bb86d3080a105c35a837906410f2e35a837909c203b41bc80a901361ad4271842d08c214b40e1857086b7003408c800d06b60f2c006811b080a0d6c02a8b53168e0ba456244158a16109c22043cb82362cda1adc00d023200cc1c18379082e10141e584150d622b4c35a835b0dd51b8e0fd8b2a8d6302a404d801f001e070c17686b1069e0d44359c45311191ac617480550a5e1b4c1e88ad715b607ec56a441580660de420b8405041a10542bb86b28caf1fec2d985f8882b0de4106838300aa2cac35a86e2879700cc1c18379082e1014038865708a60f2c35884d5082a1d9c7188e0d0ff617e23b3c05516560de400f800f06a216cc59481fb1daa2cba20ac45306f2007c0078577082a01c43128e0c8d63114c1bc86b105da1ace36987fb0b661ad42fc46b188a60e0c1bc801f001e1ad435983510b661ac2359c07106f238c41ec87fb10c90f2e20b8033080a195c229837907960e0c1bc86d30d660bb4375c6af165e015459581fb16511ac61bc80710d5e2ca411b8b2f044620a420488228797007c00783cb0ff1197e2d98ef08caf01c41c1837900aa007c007834f1d7e195c1e4865f0d6a1ac459586e396521abc0fd8b2e8d6315dc7b9465f86f21ac232bc3791d7e007c007834f1c1a384a2fecf570ad516be27c814e899f10fc33f4417801a046c20b444d82be055c5f54417882e047400644178066105c5c7837b1745112e3178dfe882f003408c8b3900aa2d5420280ed06f202a404d801f001e2e8c20b81c305da0b8c5c282931d7a0de402a80530da23afc3fd845d0dc619d415cc67d0571105e1bc800d01da101408c8b39015a02a410682ed0af21b4c75f8f231e2a156a20ac88d06a11016416800c86b7007c00783cf080900ce019835b00ae01546908d6686b700cc20a82e906b51056019841500aa015c67f81fd19e50a462ae8290882b00cc092800c880b114c1a744038a420f621adcb5f00ae357c069c1fd1a6500ce02b8053162600345ba803301a6046459a42918ac61052123caff1689034e02b82471732014c58980d306b62e5c02b805316260b8c5c0819100aa2d441748b69047a0a4c14880c9080639743df8061164605a456f440380ae02b405483e508060f842028b9b172a22dc2ab84f3114d0d6e02b8247173206fc148c05500ae2d440298b130152026c00d8ea317360ba41718b6917022e5c06483e50f7e0534591424780ae014c08e8b128067003402b8053162600cc08e8b98841b007c0078525113900ce02b8b97006600340298b1316ea0de4085811902122cd42ba85770ae62e6c35a86d3041a0f9402a805716a20a44123823d0492361a123c35b00aa015c5a880ab009200743808727048e085c5ae435b80ae01940338b5d0bfe2e52148c05701920ba45b442478396090c1bc81ed0b6e17dc31485f483cb00f412340bb8cf21182019c05700662dd201fc6a50ece0e42019c46500ae0de47c88b9905821382006c35b007e015c375803f06b602ec0068057082e15c40198b970ac622ea019c03f06b6079401986b506f2112c006853300ae014c05d84e109c6113424d869b0b5e105c2b88465099e127402a83ef0a7e0a441bd8563169e2e4c2de88b4852301540248b53158e2b245d385bd116a23243ff81b1052116be05680ab0c8e188432b86d28ae3015c5998b3706f62cd220bc35b007e079401980a90176026c0e1837901f6384a05dc35b007e00cc00680a900ae014c024855d082e197c405857101762e2c59a8b1315ee3a940c98b970fce0f9456f8061007602f41e082e916d208f420f87e50c9608745ce85fd16b902ee2b8837901762ccc2d78ea481770bec1bd83ef0ae202b405580a90092079429f8b37032611b475287e715c20ba45b580bb0ec20d942db85bd19c22e9a05dc061047a02ec383480b86b600fc02b86ea8cbf0d6c01f80570cbe1bae5ba8b7306f62de232fc35b007e00cc00683790ae21ad40d585330afe1b3436d8af48ae3006c00785250a5203fc0f2453f80a62c441bd8b1483cb079457d441786b600fc02b805516a22d3c1bd8b5286b7015c02a835b082e0e246bb841707120d6c02b85708897006c007845501fe14a4271441786b600fc019800d06f2015c6d18c490d6a105c2258d130aea15dc369805700aa35cc56881ff1b15112e02b8053023e32a220bc0571b821ad41f280c300a632a41bc84e108ca105c08f8ae6882f015c02a8d7300a632a4054809b03860b8c0b3887686b70e0c1bf8aeb007f01740198379082e003c00f803f06a216cc1a7845708a60d6c006805315ca11b477f886d113e102c57d4417801a14cc02b805300660de400f800f007e0d3c225849b0cee115c144403f86f2197c019841708ae00fa267c0530312064c5824417882e2bec019865f0d6a105c29f852706f21abc2678c3e8d5f2b4476a453f882e197c0198afb06f21ad42678c3f15a23b542298e12899f01540ff8c3c882f00341ad83ef0cbe00cc1bc805307062b9423684cf068a105c2ae8e12882f1abc1a28c9b00a62b940c983b906f2012420b841f017a031c5678ae9079e384c2bb886e883f1bac20f4417882e14fa357c06100ce2b3c1e68af88a7f326c0298ae50326012429f8706899f0d6c1c1865f00661ad4006805315ca11b41bc801f001e0d4c26786af08a6)))) (q (q (ReplayFast.packedGroup 6 0x38f613e827f005938d619b8e3485430a8433f4e1381620dc25b2ce1316c938d607d8e2a9c6304442494e2b8fe20a2413e802c9c2f14442898a389c2708040fd8b4c8f3f22ec3cf88ac897314a478844b3896612f425c44b3945229f42598ab09a2b12dc68a4b659aba34bc5b24d3d9ada2dec0fe8d3c9c1b05cc3694e03811620c234cc6991bf137fe2948f2681bb037406f867e9bfb2c3c1498b709bf30a041594de78a5e39826f1ce5702ed377e29184fc9baf038c24b4dd58c2e312a6e6c6171ded37263138dc58a523bc2506c00f003e015c1aa839c898b131425e8a0e8977283425d84a51429283653084af1419124624b8ecb092136f618383729b4732b43524d8d821632826c5c4251c692e763418b9c9b0f13342c14d838a52160a6c0c2c105e535e63b587768ab702842ad4d77884e10ac5304a8589622a126bac4a914bd35ce36e8e3b05ed1ffe34d867f0b37166c3ff488191021f5a6a3c4c91e291e36215878c8f6b1d4c379478d8d26042c29a878d09dd1cbe3da872f1bc50af615e82849a8b2a742858a729a6714442848a689a4f04d40bc4d1f8a5e347a692c5870f9d348628484ab1efe379a54acaa31cf62a5268fc62b06ad1ea638987a88b7f07ac2df478d8f1a11c268ec02b087d26ae4d5810b14bd346e19284150b5b2e1c2d64d17892a125c1fd85569a2b13042558a04942312ec2528a109a2714cc2384d078f1a379a67fc39f19e710dc1b3831899d3130c6674ce183d63232113c209044d336e133864e999f10341338876998f0e7c1e94b95873e2e523e5c7a50f9510262068409141532ce21585351c6d32c636682f6926704d449946e18dc21d541954b698d162da25a7c4270f6d02460bc817d01960242573c01500560d3a538c9fb0a26281a25cca73097e283a256c4c314e50896133822487530ea41e944a787ee1562250c4a115ce2d3c25344a1895a12e425044ad94ba29c42568a068973128c25c8a10894328742508a86995f35b45bd81ff1b05129e53084a7141932b63468689138932a608982b09937138422d4c9381f614b463fc46118db19f41444c5d849e033413a4c55896213145084c538166028413a49b18d161a344d84c4f83760bd2626c13509e124ce0d581788f2b10b4499478d8f1a1e525c9c42b09d92a6e29a89b49267132c5c9408d80820334046492d925a2a6c2878932925b142428a892c98971a047794c498d3619fa621cc43149a146c49a4c438a26145448d4af78c5a2bda620cc410a12143c48f4c4194ca145448e48118c3a1dc23d9c8110f652a062128a80924f14644934c3f8b2e16d2493c50b0a22249a61ec3251e4125be4a3810b12dd30ee065808c8f0f1e1c3d94c358b0e1a246fb4c2f8d360da42484c1b8d121a9a18bc315062d303e25184b515092fde2118442945f16d42f4834e9227244c517890d0a26247a517c5150a3628ba489c5170a22146448947878f0e11225f5c3f90cc12aa67948448893f2aa424f8a8a97cb385c2d44bd78d2a17625d3c69b0bb12e962b48e2b0d4900360068866973b18545af4b9b886e00b25cac13503792e4e34b84909723111c5c3c7870f652e066fe81bc96d7067c070814e96d3128c7794b5f8ee22d763ec86aa96a32a2450f89bd021639025a7c4a9097e28125a3c4390cfd2d1679087d8966b03247454b339eda2dea592c0f10d512c8e36d857e962b09bc11b4b119c561aaa57fc5d90bca0dba57dc3490b692be60cb80b495ef09c43fc4aed8c2a1b2a575c7d90d492b9e25984b5093e284a570cc3118a6158c62a4141831a05023eac0c30fa9208e168882295bf142c7d347738a421dca56bc0bd1d2d2b4e2128e3c841709141054421818e10823e0c3e90f812b462928bf68fcf0f843f346eb83461baa2d7c1a30b5d211e297884683d31b740f44ac98332044a563c5111e812b160708ee095871a0470146578c463c3227bc1a309ed171e2e386568a031b5c280491184ae37e2464c3ff117b096c05a48b987f611ec77448b7881a159a45ac4d30af122c60df8bd6913f132422d489d83be18747a1489984a207da444cf610c1521de3288f650d5521be33e82b486c30bec1b0486587fe06a42ab41cb83963172431c92505a227a242fc50b0a32145c488444d889a3e1c66348458a4a117227bc0e909ed210621784fe905b068c79a4829817a0f9c3f248238a1e3932405c67f0fe61ffe2ce802c8ff7144425a8f888ff31b7433047e785fa0eec1d147678b96336a069cd2703fe034a375c3f710bd1ace312859f075e1822358c5290d5f1b6c42b46578ce619e4729857184a207ca202c06301ae062c37f435b894a12ac2588a7085233bc40e1420d8c36169a019c6890b0e2f94353400d80a600cc006820d05220e141c18cb68523014c58b838116290836029800d080a00cc02a820d05220d6c5848b0505d22c341e5c1fb160d0d6e0298379003e003c1c183cb06b631c41a7835105da1aca1e5c383079602a404d80530a5e070c63843cb86f20e0c029805519121ad43578c7f03f6324a148c00d00660a441c183ca85230034029820d162a0a4445d453f83fe080463b420d801a1014019837906b61ad432b8033001a0d6c1bc820d1de1105e13d82888797014c02a8c8903fa31fa1adc0530a7e0dfc1c18cac864314ac230400d801a046c0068405082e) (q (ReplayFast.packedGroup 6 0x130c5354c758ac6381a240c48108ee19fa245c4870916394a638cc710abe31d2686cd0d1662048c6344c139bd627025eac123025204ac609421d843a087c10d8bd4843b2f3c10e8c7a92f325944bc4d2d8a463512695c52f07a5205e40b8b7298a334ac62883bf178534ae1e083bb178108ee11d8d2b047e34b211dc23b048a34c27fbc5d90be920a61e088289feb1ddc3b583a49fe73e1411a4ff199fa321c08f8b4c9e07109c78184ec9e7b1aec4e54cbd885a3122613c40d0ad5309621284a308850ad631782b49843109c5f9c0f108852fbe36d8f3c889b113461242b58a560d1415a4bed867e227a5acc4d310892cfe313888a857b09ec15e405f80be308256dcbed197a05746134139885613ba09bc13702721bfa56cc15d17dd2b5656c8b3f15aa086c56d4b3f843a087c59f4b3d8ec22fca56ccad9167a088c5ac4fef886a14127f1c5911fc502ee295834501763c4a772c02908763bac77284fc9fdb24bc28a8a9c9c1308d4066808e8c9f185432747bb89f23822378c6f10f7515f60df857c9f5b02f47be83bd1f593fae2618a6c9fd32e9c1b485f88b7f1a442df4fe7832e3a4a6ebcdd709213f9612e81f103a20a127f1cfcb0bb13f8612e8cca905b3bac41684fc9fbf3c8457542ab8cfe176472982aa9d1f005474742ab84ba0aac0f84f83808202527b0c25d0546332a706ce77188b09f4142476387fe311218ac43506290e3e1c7876308292cde0f58f60962738341e886311f0503160258b128183030406280c9166d2c4e026805116253f7634585351c593f6e28e8529029d1d5e17e83a50eae0caa7ecc04508b5379e2cc8de6986314b4230489f885a227a614c63b1dcd2f7e0af815717bd2fce0c380c70e0d2f9e5f3815d02ae2fca5f3cbe702be3312611cc23176530965e28c2502b230c2611cc2302b230a27afcf5f0ca120ee41d80b49faf07fc6454dbb9b7604ac08f8ca09fab1b7c7e9c5250b05346668c812b023e325268ccfd316192c1e583812b1a313f4e0908b6c960f2d240908b069f033e0410b4fd187ee1cca630cf811c652c0e5818b27023e318262fc18718bd2c0e09581211605264e346868b13250b2613c82c89dcb068c0a64c17834e045a577cc171dca2bba5f0c06500c62f827e7c11917713f366b382931b313f2e0e7825703e12b5e0708ad69f930fd418783768fd70e6c3f5456787e60f9c2b34ec38c463b0a7e3c3f30c713f1631682309f870ec47754fc181b204527dfc25f03ed3ef60d281169f77098c3284f258a6a3c923f4c5150fd13ee628c8fb781e21122725c0fb1c953ed6562849a9f670fdc1db4fb18cfa19dc24a497992d612dc4bc4965898612f44b24faf8c4a3cfa7d4c2d10ee13e9e15d8ed29f2709c47c8c6dd05e917f616885fc9bbb0fac1f283f31bb93e260cb814c9f0f05a40cb814d00363bb27bfc5d31d9d3df61f4830106b9075e10b81d70c113de607085ae9d1b064c7464c17824a047c60b4ec38b26182a420c51f10811d8e3c087629a33047c6404c3380ae014c639846d1a31307e0298ec31ef230cc08f8c1e9ef3046c0928c748f7b185c3de4dad9b5a11b46504c99993211b46cc4d0f9946343c5be4f738d3e228a7b6cda10b7a366245bc513116d3d9609d8e7a9ec309e414b4ba58a2212d45d24f5f9eca1a9a5bacb4d0b7a2dd2268c4d110e53b2e21286ef8dde1a9234ec69d1aa9379e3108eca9883022c6f348b18dbe22c2493c92718812bee3198afa9e2718bc78947738c4a1dca616c51d18593cce28f8f329eb3036456443d7809a3ec2005c18d00150f561eb86d107a9204634188109eaf09bc13580b49e83011471480fe9e53134c2be4f27808a0d3a78ac27f050d1e46287842701e2110c3c88822988b09547b84b15988a2dec08d8ca080ff01fc58a4911808601140bb43db8c1624442ec42b580d201bc1ed410f821e0ad2040c08107b129c62918a709dcb049408c8b0c9bbf06fc7724a719bbe140c2a681a3016927fe53885110a2e27fa788c1971cad3c366b181fd16e13bf621b83189de718fc75e8660985b150c79b431f863e2cc46168af0872301741c84ee18d721aec4f54e35869638d276fc33708621182765c63b0c152d1e34d8b469c2f385c539851714992fae0378bea9d7f14442b54ebd849e09543054b51849e085a56bc19f022512e625c86dd16a100ee01d8ad69d4b0f045014de38342395a25cc6dd0c5212e43694beb861200b225cc62909722b8436e85230a5e378c0b88289051619ec17485b51d4a0c245f583b69bc718a425c8ae10a5e148c31485931d4a16d41848e29145e0edc07c8de29d4b3a9432b4de38162378a752c6290b26393400a802b145d2bf67528c3115fa047c60e4ae184e208da25cc6290dba2d4425c8ae096a318a41884ae18c523a2c291852f02ea05cc14484b30cfa19dc33d827f04f616d42718043069e0c1c2488551022a2d445708ea59d462c5c0928c729d47046408d8b389d2f10ac4dc4e8b8c523bfa18ac315076d0ace15a82b3034a044a2adc09d0ab5129e25385029d130fec1b84e859cae05e25afc68116bd39962c985b497b709ec5ed4d77875a0f4a15bc2b705612a066bb8a8114cd35160a384fe9a5f0c1c71e4b6596ca2d046978d2298ab130c62a4d339a663512730c2b501ca19fa726c60f0c7e085a720c0f50059) (ReplayFast.packedGroup 6 0xf7c1258bb905d20b845d78bbb030e1f545e083f7178e10847fc877a847b02cc12b82750cba08f212bc3df159e012c00181a7043208f41158bb5176201940e48bb905d20b845d7817f177602fc0c382450e0a1cd4105900c847b3b545dc41dd800a16dc7d3889883a313e472b41cf80060742011c02307fa073c0ee402383f2069c01141f99132033c5d78bb903e70aa408f8baa83db04ac5d78201019e2eda0e9c113022211e424282a0838f097c2e6802281d70c1c5c740e98c4e08da003c29f1771000e1b98bbf1ffe000c002c74d1765000e00380030abe2eac12e8bbb03220012001c003178e001c12b8bb500ca074c1288bb71ffa157c5d5804d04ba2eec0c887070ede03a405980d1004e069c74c873081d303ac5d68373177e139427c87c11781001e0038bc306e62efc2af8bab01a2009c5678383047a16dc1b1875d1c4207c41468c5b0545001e5e18003178e03ac5d68373177e157c5d581d3004e11942358bc502122b3c08f8baf0ae6001c5e081f30fa9001e1fb87ba8007009c0018bb3038e097480d80031766071c12e855f1756064c1b98bbf08da03ac5d680e901ce074c06880271d1a1c343b081ed1cba01940338007176a2f041b285b703f2181c156867e83e716dc0f941c797760dcc5df80d10abe2eac0e38e8d0e1a1d8438480031766064c236804d03a607b472e900b2039071e0018bb3051a157c5d58193004e07d400281f08007157c5d5846906e62efc0e38bc90b7a157c5d5819308da074c06881ed000639720e3d001176e157c5d5819306e62efc23681d301a207b41f88e5d038e0a4c5d782e717750fc60328067176a18145e041c7a0022edc0f6855f1756064c1b98bbf08da074c0688e5d07e23f3a075c0eb17661fb40e38bc90abe2eac00d8021034e09540f68bbd038e2f242af8bab0316018c1b98bbf009a074c1ef83f907fe1c1c5e08bc717861d84180846d09160d720e3c1ed01d62ecc3f6855f175603ac5d981c717720fc614982e11775071e1b98bbf07e2157c5d5818b03a6018c02687050dce03ac5d985bd038d03ae013874f01d63ff42b88bb681d704d43a780eb004e10e412b825d176a2eec2eb848e88731d3c11e40eb86e62efc2af801b0042009c0d383df07e20fbc5e48bc704be07e405a828101d610f421c855a8e9f07b42af8bab0b6e17345e4804d06e62efc1f8818b03a6018c382879d0c71123e2af8bab00c6062c0e9804d0e0a1d3c16c43738abe2eac1b9848f0ba62b3c0148eb518a20dc275ac373051a157c5d58027016607e4247cbb308d30a4c5dd8bb905c6405a1b9c55f1756074c0688029091e0f7c1fd83f5178e2f045e1819300ce1efc72e846508d22f1475a839906e53ad656785d30c6d123e5e180291d6a0dbc2478bc71ec62b3a247c7bf00523ad41b885b706de10e4232855f1756074c068819307ca39740318003175a2ecc073848e98a3157c6284f638abe11ec7b14eb58abe2b3c628c3991ec52ef680a80b48e6339742ebc28d03e917563cd85408abf038c14441ed8f7e2f0a0e3c1ed038e2ec2247c5d50bae19fa11ec02703e5074e0e98239004e07c40e9823d17920934151448b87062b3a11ec1d30472009c39841d39766090c5da823d176e09245dd824b179208e40d382df05ce0a045d782e10c0639841578fcf175507460d38112839f3da42458bc703a2074c2408bc50abe2f240e7802b203e0dc47bf8379177a2b3c6288f53086a394c2478f6298a30f9c5e08c511d6a0bf47fa501f87ea18427b4c02b06ee3f241b983df07f62f045e38399072e2f145678bbd1ed2157c17e8ff50f91403e1f3824d0e013f1e5dd818705d22eba75ac7bf178231441f0841a834f069c56747ed976207ec5db41a7834e18de31b8bb28f7f030c567474d959e18de0fe8bb086eb0dec75c42a385462eea0eec5d303e5069e56781a717922ec41008eb5176d069e0d38bc51ec604ac0cc8bae834f069c1ba8bae834f02bc08f8bab1772069c5d982a903ee07740f885d108f2394a0d3c0b1201e047c5d580bf0302012c0d28bbb049a067c5d680630e0a1e740d38bc71f8e16dc2de87ed177d0dd6807804b0332065c0ce819b17562eb45e38bbb0e9a2ee45d9901f20420934031818101621c1c3df875108ca11b431b8bbf0b6e0dd23a6c11f175e2ee4026874d2043030c5e1474d83362eec126819d178e0fcc0cb8bad00c6060405780970e0e1d343a8901f0c6e16dc0fb8f85051a0b645da501f85d22edc3258bc29d6b02742e68ec71f0a3ad280ec007176a0d942db8f84a0370a340f8501983520b7a1d2c3fd06ed07760f88027022904361f082fd07490096130876707fa009405a40058b6e2f0c12b8bb500ca09445db825f1792013411c80c907ce192c0ee4003800600140864b358c962cd280bcbaf023e2b3a80acacf2027033c08f8baea023047c0888baaa01f0f9c5e1500d829a2eb2805c065048a1c02804cbb905522eca803c1a7022540168008bb2a0070aa45dc42a385462ee2800c1fb17613ffe1f18bc29ffb03245e14e9d9d3a2ee27fdc20117613fe63ce86369d3b3a745d78df301c22eb40c682e317753a760c18ac51759371e74e849a8b8717242e14b8f872e1d9a1bfc37f171e0e0c6e3437f86f60dfc5d14d458c3a3512703c93914ee27c43c88a9e9a8b186c4b14d31897a))) (q (q (ReplayFast.packedGroup 6 0x20fc3df8bd9078232d2486c90d1232243c42f8b689bab0f8c1f383e11ba1330e2c1819d0af131ae2288e0e98bf0f3c5c4418b8d7627e20c2c6270b42084c30541838306062c0c281911985060e62f8183031a31aa62fcc5f18ad2dbe1ba8b6f1db9232603688c89b8706847714dc18a6a285258dcb1b1c1536ee0a5854f1e6d361e21a849492930b4c4a44b3587ce2cd26c1ca7d096e2ac26c0c0af013a06940cc8ed082a7054c0bb497f82ee05fc2918de282a733740a9483d907a3a547be47878a2e0c943c3834692c32584528861f12fd258630e861b12c135de10981d89a5f0cec2fb4d2d835e12dc3c84d278d0618543b04d23881a1942690c4b51705346e49a84b5124534561fc83b69a1b04845724d0b8c2e18545294b1b9d122c6a67dc6451dcd33be2168f3899d7248c28a8a7299d329ec2888aae84930e5c2da4245849209146a94cd789fa140a073c0e702a1334634689b4999f14ac7624cab8d2627225dec61b177930862858c209937142c78143ad875a3b9241ec3e9107904361dd810c8afb1b7c2be474d8dba1d321bac3e306e9323e3198e4298bb08a462e4c7984e23f12636c4c91e352b863168ae098b7147c777472782de1c9a614c62118512f860308be082a7067c0a94b978d1237525b4c68516d119c63428670801701440054a71886a29c25c6c2811cc12e2e3108e4c95ff187c6674a2f8c5228ba34ac69515fd10160268404917b186c68d486f8c3233a208ec11d1d451f762908d76898b188477944bb898a12ea1d4c5271b0d0e362898efa871714841d443878c12183c1fe88bc870b032c5c4438188ee1f721bfc1a11ea90df633a886e86bf0d7c1bf838507020df45c6435f86be0e341c58387172d0e366e0838d17150d7e1af8dc28e171c2c6d54b538db22d4a628c25d03ed30f62898325096a3f7a588c4c3162239425a2cb450d55309e2898c26983318b418846e18b0e163c3704bd3821612125e4c10b196d056e73d815b1e492f1e0f58204978b109434584b50a221a945d287d90fae1e043c58c25023211c235ac6b51a150dce0ce83728c7f185c31f4bc38dbe360a440c8810d492f067b386a6977f109c7d284ef01da349a5dec5171879108634284209777042c2528c1c8afb14a42be41098d8e3eec17b41058212041437f4bb98b0e16fa5dbc2d30c321f421afc35f1ba50d8e36e8362844b18641124bb5954604ec49e4bb39a22329408f8b7e856f0adc0884bb194e20ecc05a8baf8a9e34b2504c6830d0a28225d6c5e909712eae1d8882d087a03fc02280410ee52e6e25e8a62971f183c3048a1184b6191a111cd151422281c2578a5c80cb0194736421d844608745e94497892e03642484b5784a609d404e8f4496a70b0459bc2850cee1ada594c6231cc92c8635d82790f9d2c5621a8f088f5f1f143d785be90871b641608842852b12a414a4af19452287c2548a14959f38ec7c84aa99a4634dc1498c7c92e311fc56b465b884a1a2c37746558cb61954369494f8db23602444c5cd1f7d218616982d1129d1fb602b8d2e8f831a1455444fd829a05440d184fc8f7f20fc655422380e2087463c8223191d1eee107836e8f3b005401380fe8ef703e407a859a8edf032c04947618d763ea23afc3eb1eb5037e06f8b9a8de32cdc37885be8e9f189c79f474d8c5a20ba39acef904bd1cc61688f0710451c9e065871b8082023a150c6d105423cac14447198db63cc2386ce3d0cfd1c2630f861b12e11c1631288608def00ac10b825b0d651b8e37b86e3165e07f467d46e384021b8a37bccef165207fc67546e78d760b44625463f881a193231bc62b0db637c2303cb570ac62d4a2ebc63f1d6d15c634984a31d95157e71e8288868f0c941064321868e0c82247c6691bed122e2cc8017002a17640f88fcb01662222242c6ab025a1c443f044798d1a26e413d82850d1a0aec4dc44218a3203c4780435b86b6108425e84c314b911ae25e8fea88d301bc1fb8f6e887314d4690442186b62a1c1ad84b714c10fc658a83f1183204a458743f18246047457843739c4a15621b1c27105e10d7e1bf838917310ab62cc85930bdd0aa623d83fb1d590a8e6dd8d0c85430cdc1a584591c550a7e13f80f50511097e31885b484af14b464d423d884a0c9428b84408123004c07a809083f30ec476441f381fa0a220f6c6331c0507765908cd703fa33420e7c3e5032a1bf20e5c2611ee900061f280bd077a13ac0a1871b0e321dbc37b83a3000201e20e3c6cf02fd069e32383f90c1d001e1d580058c4a3b9a001c007176e2b3c002800320262eaa001c0050006073c567874d176607e434d81a7178a11e47298e770e9a40220d3c005034e2b3a001cbb7000640120d3c1ed1761000e00181a720060442011c5b706c5001600280079ff62b3a002cacf176e00145e1874d176609442e98022800b001c56781a7000a2ed40368e910c6d00165df81dd159e2f0c0028bc106be1d7c37381c71766090c0e581f30faa0a3474e8baa838f08240028007034e171c0e3861083e70f8c56787bf00962ee41708bbb1f8e0a4c80587270395001600381a700de3a440024007977e08f436881f30e9a2ecc2e38ff304ae174463680070cfd095e7e5823483e707740598ec704ea2f245678bc30c92000c0d3825717662ee41748baf03e6404212bcacf0706) (ReplayFast.packedGroup 6 0x41c02480c8820f041c0ca829881e722ec288805709ba228c1ce831b1169012640083790092109c56f84150dd203bc07982ff0232232c43385df119e230420c858b0dfd046617f858f0dc2103c37f40c988ca20041f2853300ae014c02488ad0a8210d43cd849b012e1a6c02d80c9178e232a081c3cb0a7d02ae0ab884b015600740ab855509ba119402980551fe2078c0f581e71bf6055400e88bb06f201241cd88171aa20bec1b083e30eb21d6c37a803b020606c40d68b008207040c0298c6916622fc402d805902da101466040ab803a055c2aa84dd08ca127445d837900ae015402980ab0ffa235442588911bd61a3428887d90fbe1f5c3f087810f721cec3d283750c6a159c5d388cb03d604642e0853918ca340c2b58b2b020e0c0c08d875d0d52175229cc0550a72047c303453980aa014c646856319110dd66f587d70e761f7c37687b90fb21e4c3c085110d1a2004340805700a601241ba81e703d6078c465869b0936177c2f18423086a23044678441088622b430a8329063a193c0778bbf0a72193406485370dfd0dd63c0805700a604642df88cb0d36126c2118b2110a5046602a866d0cde110c14d811902362caa055c01d1176055c2aa849d09ba14cc46a846506f202ac42540d385ca1b4a055c68d112214447168375174a06b40d888011bd61f843d287d70e761f643c080ab0152012416f885305ae1c043ad83030afa3b54069457d8d76184c3668c4b05ea0b3c41582711c02233c45b887886eb1004203887910ba233a16bc27903ce0b5c14b430386ea334418184408aab014c151801d1176155426184b7111d155629f83cb1095111602982a282af007402984170576355434f87990545007636f8157003a215c3168bef015602a400d800f0a52149c07f8a0d0aea105c16f8f92803b007c00d844502ae149c2928a0d099a243c007852901fe1474368801d051219dc33d8ada888b1c640ab4247908a0a220abc15705761b7c1238b4302ae006c00785250a5203fc20b42478156026c02a8d3882af055c425421d897a03c43c340d380ae015406982471abd055e0ab8533043a127426684d311aa1a346f587d70f16228c6c58890843b111410e8ca711a908767ea821d02ae026c02b81bf0aaa0e7418d85b310262fb4450889b0d1a15f4353481380ae31cc1ce4445843a055c222809b00ae0f2c29f81bf0aaa0e7418d85b310262fb463848139142226c6f5857d9bea209a29fc05500a61b8c68c8b55160d0f2e02982e905c23e5c7cf8b1705262e1210ec44500aa014c085821d088a1b7c25884a5111e14945cf810b00aa014c1e5853f18f50f2e02a80530795055e22286df02ae21cc409857d114120960298c95162d204e439805500a6228c258810b043b2c5c7cf8c8a82af111424e84cd09a62b943468deb0fb21e040ab887f0152006c458880d0a3203c461086ef112e108c28e814d09fd055e24e8deb0fb21e0426984cd0dbe042c1cd88b1161a15fc36981ab05d22f4c312809b00a6003c0ab808f0f7e17fc3118627102608744124b0d815a026c029801f001e147429383b702ae023c3df4ae5899a1114450810b09a6223c02a80530036003c5728b0d1162206407f8bbb81e23052572c4d3111e014c00d800f1162206407f80f115c92c360ff8c7b09a60ba444786df0152026c029801b001e22c42bf881901fe3f6c29380f1011e3042222c05500a630742668b0d088a2eec4504b0d8dbe02ac04d85730ada0bdc369862704e9111624e8deb09a613341bc805500a62eec3f087110fb21e042ae805700a621fc6188b0d188e111464e829317e9311e0838ca3031204b2586c05301da03c418f81bf101911162ae80530036003c2228c47161a343a5facdfb17ea0b9c67c4c3180ae01540298c871ace2d346b78107023611161f78444983b235436f80ab01360154029801b001e0fc41518c1d037e03fc29286d317da22a43ec87ad186218c469cc27516c930c602b889b104e0c6c1ce482788de189c4134bed8a4a22165f688850be1307602980551777042c6438b0f03fa31f2409cc31102608f40ab4b0d837e03fa45ac4a51f45211633e884490db014c00d800f021603c407f8c1c8afb15f440c80530036003c45a888f01fe03c45dd48698a3a1c620abc86910da055c4044b098a3e3c7a1e5cb0d07962c2264ac05500a63f5c64a4c7b80aa014c63d81fd190933461f1835c8f3303ec26e453d89ca0eda222cb830a7a1e643ad8eb906ba10a42224cb782ae200a433c8670bc6232a48cc0fb12312d5602a820103f62d5265ac08b0c6608da61ec61b187928362f48a0c86fb015c02a805306fa3c72653c4bd112131ce2d98c718c4a2832618c4bd096221fa40ac0fb102a30c240bc053102d2fa65f48d3897eb015c02a80531f9a329a5f4c5bd1a812f7636d8660916b149445a4bd98a4a15e25b4c50f0ec11d5e3ab81bc95f308045aa48e7859e0b444734adb92820edc1fc80b3042e182a4a0c6090c1e096c7c048eb92820b4c47549198a5a118a0abc51901e2309202fc15700bd0e3e2098323071d057e0358af882af2b6c0af815717b9243e28e8525087d0fd61fa83151c29019e030806717d11d2e3458cd085b302f40638bf4828b063416c82c50e961c5c0a245618a66243c2b08c70921f32dc2b18c72907f10f421d802c8f7f)) (q (ReplayFast.packedGroup 6 0x148c0a388b290a710d45d742dd85ba0aec1b1484b885e147c281ccd701b6140a424c939130201d452948458a1a247241fc33918fd20f6217867e907735d45354839849a09046c4481d81fa2072419c5590346140a415cfd908b9209e2588b9a904b12c42618a888baf175c05a48018d76200240ec0f7005920662128420902f144c2888a3085672e34159481381be3122407c4370ac104b609689fa8f671ecc51447c783361f1c0e148038a4a200a406c4c719dd200e26385788fff147477847b393361a342fc87ff1e7a272c510890b0f66200c4058a1f0a2a3bdc36e861b199e280a405c5250e31200e4858a210d1a1b743408a0f0a32200c25986a50dce1f64309861b0f02280c7218a1b027b109c09e4803941e288425e890b141e1a3457585190f0203c42248325100520262a18d86900718dc50147ff8bf21ffc36e852d1e611ffe2fc87ff13361a3479e89cb1442283c2598a1f0a221a943ec880112ae1b740f18e011405200616788108fff17e43fec529114d1f2e36f8e728f67272c168890a8f4706fc5e141958a5e06523cfc6430c8a02d2106c20d1dcd1cbe397889c8f33130c373478d8a2a3bda3bdc13b0f191d8e21685608ebb1b4411b47358332045a0bfc17f00863d2a386c11f03fa33c237fc4eb107905f60be86ff077a0eec60346ff9b4a0f04604417d981636c41df8da6807300e40be41218a5a048237ccd191a091bd62848fdc8dc3384c394469d834a126a0dbc0a3015e06da303c79d0511175e0e085828bab03340494003800623220afc00302bd1706001883e870f000c1c3459b80062ec21bfc00306fd157e001855e8afb000c39a4469800611a206fc00301bd1596001859a8ac3000c3ff455580061dea150c0030541154e001870c8a7f000c56745398006175a012c0030049072e00181ca89a3000c77c4467800620ea222c0031ead10260018762880b000c53843db80062faa1e5c0031c790df60018e3486eb000c7154361800635ca181c00310150bfe00188a485c7000c7b842c980063d5215cc0031dd90a660018e10852b000c71d40b5800602d2016c003005908f60018de8841b38542ec41b7800602c40db420b8c663cfa0f1c517064a30f433286670f6608320e4cbbd15d5032625e80c8832b022c620817d073e31320abc59907b5053e2978fae827f04ec6108f0f059104f659085a5082904b62048a06820704f409f86fe81e7009c68e40c9977a2d7205bc2cf0fa102b61688b9681532254594409b8cfe015e0018dda80ab2ef43e14053868e2e1c11e40498f9618fa01ccf1102fd006e01c821f039201dc37c820a801f11b45b7400d800603e47204003801e02a4001800d05823e841458b5309aa3b0400d8f451e15003600180b70a6600342688049001e0a2c5a9828509ae19f476080531d3e05c407940538006012436c815705ed01261608002803f18bc741401b8036003c07f801d8dbe399a001c00d00aa000c00e88bb00ae0a543f087a50e221f643c084a908ca0124064801f09ba014c41c88330a4632da029c053021632841e58824803f141c45d80ad0152026c029801f0036003c295852d0a3e023c1db81c3029e203c41c81af1ca2042c619812d179a31bc62b856b08a607945f340c9852a1f843d287d70f1612a429a842b1ca238dc5e288030a5a20ca02ac00308ca015c024801d117602b4054805500a62124255810b019222ac2a98535163232ec6518c8d03fe137422a8c9705d2307a064c8bb0956119428f8523111e137443688188007235402b80490a0e007445d809b0036003c451884b09861a3456187d90fc21e043c987a5020614cc43980c9099222440ca88ad0a42148c047887901fe000c40e41959cfa3482081c4c30a0e38b4728881d0a5e14b42918879112222b42138415077613b2001c1af01e215ac669800280af0aec6aa8f7311aa0aec34e84170092007445d84a901da232c72787d90f022b1c448845508b2015a055c61710ed012604d801d015201240558103102a070c44f88bb015a02a42ac81950231040e0558049003a0e6c054809b088a04840e1405780ae0e72055c049114e02ac00e80a90136040c1cd81e31926070a0f1c2bb015a02a400d85590532078c217884108c203ec0a641e3815202b42ac88bb0136014c00f800f0f3e0edc0f18c1f035e03ec40688031012023c08587be853302a40568559117638bc3cf81e3183e06bc57941038136007405480490242070c45380ab117602b42ac8102824303ec77a867d08b9040e15d80530242212c2b0810b0206130c450412180aa078c0908d4f175207f46be41e380aa33dc59d81fd1a0504860298565024232e2055c4c91109012600e80a9013601240e1801d0156137400e80ab06b60124029801b001e03fc57e419580aa014c0ca81fd1fe106566788d3f0ac634ea0abc0a91da63d14179411996622df42b18b788157012400d800f015603fc14480c980ae014c23340ab8a66012400e88bb103a2c4446a40499122007446a80ab00920322079c4ff0f3d032645d8511098606ac42580c90ad21e8c07684168193015c02a80530a6603241be869f1e3a0b8c15c40c980ae014c26e88a3057636b2024c01d1176144446a84c30d0202ac0d5868d1bd62e943ec87df0fae1f843c087250e761e942b583e510a61aec13c82d701e6) (ReplayFast.packedGroup 6 0x17e42fb82ad0c462ca460788fb08160bb417486d30b920a2433b85cd15f60e1445245c9980e3d042e483c90c11102e1bd85f90bee303c59486230976137c34a8f2d081608dc44d82890cee17360ab85cd106d226e1bd85f916521a5420582ad0bee12ec26f8c070d5b174441b440b86f617e459488fb0c4612ec26f8fa71daa0f247a0840a8d2b0dec26f85f916520ab42fb86570b92301c25d8fa71d62181c3118cfb042e2bec205ce2916c502ae20580aa86f7181c7d382c10db22d4c142828b11f61ab426d867d0cf63b045948011002e17cc1bd8575038206e43a7879f05561a5470a82f116a21842155c6d917ae0aac73b82f086f70b0447d8b290be60a2c7608041002e2d4c26d884f050a19ec33e86ad0db23e9c4a78c0b04a61a542e5864305be226c1db837b02fa280a608cd67070635aa0d3c1a70c15303e70a89a38b96195a4cec99d13452f365e68db898170b0436c82f6981312ec41b4b3396661eca57cce771e9e0bd241bcaf9106e2d240ff8d3495f3358457c8d28980f01141ec4bf7969235341c18d4896c7045457e4353808a0d4a385c36f0e1638921abc4df09b615d41ab424b89422cca121c24304962d8a5facd9f19460a4c6b74bf18b9e0d7a5f6c029002e03fa5f5cec105152b1e0768283158d2f9e04f80af03852f7e0678bd3838602bc13a47bb8b9e083c70d87ba8d2b3f840598694979b286c6e08a1e95ab0b9c4704a87808a0a2a38ac7c705e1006615d80188e170fec78b44c180ba2b521bdc70b06f61c545bc432188ae0ccc19044af898212bc5434bc7857600641ba4bc59f4e3d125e1c67b06312d5e40e828694c3284c5868d8d1331281608589be935b298408589ac932326440858a0492b72ac40d7893e86f7355c1bd8b72816702cc735413f85a204fa325c10b0c9523fe0858c8691fb356c47dc8fd05151ea620981af00ba03c475f87a90265192e6528c9f0c963242470c2f716ae0bca46ec05d161d1ebe3d7863e8a1b237428d850d11c1237646e850f12b523c6478851b0a1a23fa478c9cf0a1e23ea464c8c911de14344784bbf935e146447c4bb5891e3bda09ec78102792ec635d8f94975f1eb43c085a70cda111a5d5c4b51d7d128e25181c8832b2e0c20a80ed03292bee319828915f619ec7434afb97fe0a242af867b15f521163628844974b3b7c63f834b06e92e7e54c850f1261273628989cc97372ffc6ad828506620d0c1e54b978c5e0a2457a833507952e3627c81a31cbd2e1e3178af496df2ffc14f82890cf609f45aec2ff04bd0c861908286895b12f42564b59867e07ca357c51d0d5d2d562c88cbc9197232c1424b3b86d62cd62718490965719dc2718a28911f205458e83371419211e0e489d6856b211c1ed81ec81773c4c15a888f017507ce3f8857d04be19ec0f943218cfa0c8244dc51d113522162c8888483c712d40f14b218d1632aa247c663091d1bd625486f486fb0df464948c78c2a231a58dc30b18d50eb629083ac80cf018c0334105809a041209bc063026d1cc635d87308de31a443784b198a422eaa589c2411669166e21a859a891f1af42474001831e0002416c521105925260658b128afb2ffc2be48fd808a3b0246fc8df05a2252246fc8fd059e237a586cfc11e2a045246dc2d111b50df658e837c960f18b45f74adb8d3619ec56d83ca960302140234af38fe60d56022835495a31a6c1b4842d09921242480c90115a12676191899c95d72c74572cc9314823bd256dc36b0bb12b6649c850f153d2b3e53b8511155526de7f685090a1e24d2494c5090a2a24a24d8c8f30a1e26da190c27d103a0c841e5494b96be3bdc26189b092030d04197881d047a2d620cac31b0329238e471890105a6252a471c2cf05a2238a563cbf70cfd29fe5c18a7e950b130c54248678a5a219a541ca530a3624e242fc4cd10bd051e04e814694e30cfc6494a2d89a61e8a486c5550511230608b8fbd03320bca45dc8c10a3622ea42fc4350a8630ba422c85f108a146c2878a2c908b1afc364885f108a2432537c1af0ad529b67da8fee94d7132478c4a4b970630945414a4998462f7c56c8cbe9077303c41d486781f6351a40bc81710ce29224a6c4bd14ed240e25e8a7891cb240c47282d11299240e16982cf1205291616989509487370c0d08f35050d29061a0832f079526a6529851714ed268652089a10a2e26a2520c5130a222672519cd8105e606a424d4a298cfa375a510c9bd096a26ba506c285051603e41e5499f801a0a224c1c1a9034a124a4abc1b505e924ae04f809d014206ec16f853e923b247449185171235247628c851b1471226e0dc889a922f0b4c16789068c0f09f430348038a86200a48ac34b066e00b2487c13b0595235646a89170a1a24aa46ac51b0a1e2912467cbb513ed232e19b827d1039232628d850f133d2306494850d122922ee2878a40916f18bc72148b58a32144449a414b8b82052c77548b381b2401a1ecc0dd01fd020e04183d8915b18c4778487f90fe292c28b8a6c915712f42618a6e914b18c411b488f8b2a223a451c0af013a09d2450cabd081a2ab244dc5470afd225e49d850f0a36290a448c1a91a2d223e2cb881c8ab314d4556438b87161562442c595163521fe2888513146521e64c182cf13e921ce216849a90db21041fb884a90cf145c5354147836a))))) (q (q (q (ReplayFast.packedGroup 6 0x5e2060c015001a137c07d852d00322e94186400d96a604b400a800d018214bc1868335106a2832060c20f001a005409685f9050a19dc1458a8702420d3c1858e2915ce0f6c7d381150b6216cc15181710e4e3b5c4528940801b04b400a820f057600642fc81210b6612ec125852f0692112c76a8b9705da32d47e0800d144e266c7cd86f90402099c2fd8b16801b0054096820f0bf216cc09084bb049614bc0698ed500320cd41a48b97001a071415d8fc108960bb42fb830316360a1c796816d03060c847e585d311122fdc06283370182086a19bcb6d1b260e0c6c7432182423022143c52f106213ec0bd421b850e37541008b6116ce086c032428784022e8a125c0150576083c090812d1c52045425d85f704960bb41758afd01f20a0c3568ed88497005415d820f0bf204840968e29022a12ec00c824b051219dc57e828705d2252445242879c52045425d85f70bf216cc57e81b50376303c3cf81568497005410785f9024204b42d986d30a4638a457385f70b6203e41418b1b07b6170c304412d9f4e005448c87a309420c340968d5b0442283414386cd049634ac3ee8e150d290a1e00a830d0896092e125801512321e8c4ff812d161a12846d48b7b194229846d989910236264c35282a307e21f643938781181a30941e089fc8497005409689190f46092a096c20f025a1b3457a412d802a0c34225830d041e17dc2c8801512321e8c250833706423eac3698613025a0a2413b827f022a0a1c57e82e90942264c35287d70e76266c41b81e10536042c50a412d802a1e8c10784a10bee03b47e0828706a21744513883704c604b2143ca1313320a1c5e4435193fe264c35287d90f022b1c5058a0713f62bfc4a9412d93fe264c3528f5f0fb21e040968c2514290c861078320866f0c3410785f7181e0d7a190c6d115e90c3610785f8850f2894500840d1439083e1078287061a179c1078015050e0c341908d1f06990c861608e38861b005426f84e101f6377c25c804306420d44183830c864303ec58e8333178e0c82186c4b901f6377c0218351061a105c0df86dd1d1e2be477a86770ca62fba143c20f002a0a1c19b434b8a5a14bc1a642878dba0b0435b85e70cee347c14380fb06990cde00a83370242005425c820f0dba3b141a64337841e0054296852f09720d32107c337041e00541a582c1102a136c0df8b0b1e163e9c59181a901660d821a5c0151926137a19bc6dd041e00546498fa716a612ec25c86d30cba0ab63d9835f12aa17d2107c0150a5a14a426d820f002a088e2f384b8841f2d4c7d380150a5a14a41118b3316a63e9c00a852d0a52088c36885f5041e0a2413f87b3022a0d7c2e587f905d22bf2107cb530bea00647d380150a5a148c07a855505061ecc1af85cf041e133a106cfcb106d07c657c8be703e100562ce82ad0fe21144106801906de0d2c19b801500590dbe1b7820d05820aec3d9459d86de1144106801905820aec15687b3095f2f442e6436f855a114410682c106de1b7446584ae86df167415684510dba0dbc385c4531e610dbe2ce8451041a0ab41b780158dba333c00a802b1d1e2f1c22c872c86df167415687f1041a006448a82ad041a006421884510b3a1fc416085f506de20ac77f845d005a197414186ad0fe50dbe10682c10bea1144156859d05761fc408a86d10a4a116414486770cf6202c3dd870b06de389457e480b860e1c2c3ddce7711121fe2385c5d90cb220da2cec451041a0b0415687bb00562f442fa859d1016127425785251e7219d45f78a490e15202e156820d0f7600540158bc708a21b7440584551e61202e22887bb10162f463148c3e90171eec00a8451055a08340158bc704fa0b042fa880b089e3bfc32e835f12ab174c41b480b8bea16745f8867e8f77083416082ad003211442e685f508621fc440584e108be03f414187bb06bd202e156880b08a1232e2928f308b9b18a42da867b0b2a232a228c2ad041a25540158015178e173422b845908a20b042fc85f70b66197c25783028cbf0b0432f85f8860709f4013801500320c0c76a86ac9493174c1af4955855a08344aa85cc80bf017c0fe8a4892ab006416085f906960cdc40e8bc6886319f421888cb903a0a222fdc10b12a9173610682c109ab2ca42fc420d855a3e9c142828b0cfa19dc33d84d50dba3cc45ab845508b22d4c59485f50c4218ec10644d585160ab426a85f919b2232c59444d5855a0a2c07e828504fa19ec33b867d1f4e1b645a98b5709aa115c22a8b290e9e3cfc2f982210b9a17ec70a85cb0c22085c6308be7129d17ee33d867d063217ec5eb4bcd9f9622247614b63881a2652329c6531fed2d5e7068fe105e12bee6088b4c8e171b7c39686530bea1764385858295e31c5417b489b8e2a302a34ac55106be2f32257c4af15e117361e58b56895f315425744c59ada048c643421f98ee320c10f8bd086af2ca41ed8eb0855b0ab47d3869506ae131416084df097617344448836898b3e9c36e828505e219ec26243578d2a181c156862104e219641ab8b5311351a563038fa7055a1b7457c86950582137c25d8837055a181c34a82c1140709c432c889b96a2172234ac6dd0c4207a417b82850cb22d4420544c58336131416f45cd8c421fe22e4cde71d8617d2205c67b0c150dee310863b0ff10ab61bd84bb09be) (q (ReplayFast.packedGroup 6 0x3ec0bf403f8582003400c801b00be019c2fc803f1161019e02f82c10bf209b41388067051219f433b8f810cb21722033c283001a006c03382c109c6017c00c82bb04e209b407c80f50bea197432c85550ac2071c3d9835f07ea174c0eb8cde80bf006c02f80c70156017c00d801905820aec006837d1c52138c25980db051219dc51483070fda010c0608df31f623a2400682c10036017c1be84e30576006405584b301b60a24714867714521fb402180c11be63ec417681b506da155c291888c81b70df45738e2901f20a0c268881303ea20da063c6231b8902ae594805f858217e400d805f0696229a02fc2c10bf20aec00d805f0582003403384e30f961b7c0df85290afe11d423e8fe10a8606a423d8dc500321ac44958b5b0bea194c7a6890c80cf10b442d405f8582003400d8e490f4612cc15d82ac808f0944665403f8a96152414a401b836e006416082bb001a037c00d828903e209f401f801f09c6036c150403f81be06dc59485b31daa00fc0668c5e807f0b0400682bb036e0ba406f801b003207c4144867d0cee09f41758af9008e138c59485b31daa15b428e80e7140617dc18d855d093a19ec131818304de08d40e980eb0c0a1e7c24d80670302040402f8807121600fc47788f5015623da01fc93f0d1a00fc35280510fbe1f8439287650e2208141c9813103ce031c1f181b283a73f8c24c8608830709f413f867b0cee19f45a8840b1d8e03ac04e81d30935017e02e805f1215011e0db82eb05760ba400d828904fa2be433d86770032037c0f882c1001a28a406d85f70b960dac1b68adb008e16cc0218ed50c120edc27984f50a3a12cc226818300ba242a0c1cba316722ea42b18934808f097c2ea804681b719dc514827f0bb60c2c1838ecf1d1202c40888fb08037037c0db82e105d60ba400c82c10576003414181830c0e2be416c862f003e3b5427184b30542176c138865904e60c2c1258349079e0f2407f8f6b01b2036c19b801a85b3037c00682c1003206dc175828303060c0a00dcb27170a2e8c5718b6116922ce416c815900350c2e2ed865d049616d20c1cb550305037e0db82c10bf209c406f828904fa2d44152c5f91bce17d206fc1b7058217e432c86490bea003434d82eb05d2006415d846505060c3415283b90c6e333c27184b30c0e0c2c33c80df0bb201041b6848709120a540c08321066f3e6c0fe8d0086432e8c59c8ba905b231d2186ce770b8e32f43ce42a5836e0b042fc82830cba3bfc32c85f5001a1a6c174801905760a9418685990bb10c362e28480854b0a0c34d82a5061619e421a85d90a62121c2bd430b8d36389c24b42a585061fc407e8762850f16640e3cb47101e00b20e2c733171d06de0db884f038a06dc160800d038e0a1c2fb830b051219f413f869b0dbe0aec3118b291de215b42ba851d05ea02cc15287331346126a185c1c5036e071c00684c706050a1e36f800d0c520a1c144867d0cee19ec13f872d0b6a1fe42b6857501d60bd4152849a850f18a426386df1e8216d433c86730b2a1cb43fc856d0aea1d9c17a8e630935071e0e281b70dbe0b0415d800d038e17dc34d8287051209fc51485cb06d60c346f9830a861b06dc006828904fe071436f82f5054a0c2e7d888091f66195a143c1b7001a0aec36f81c5038e0a1c181cf4116510a1e00685250cbe20320e3c5db0c52092c2da82871e820a2433b81c714510a1e3148bee838b0b042fc82c106f617d20dbc019058200340db81c50176138c30382a10dba0a1a150cb87066a0d241e5802d051203644428b470bed0a1e31788b7058202ec2718019057600342ed824b0b6a0cd41078349079600b4330828901b2124c4328e6f033a0bd2125c6790cf619cc2ca888505121b8424b420f8c56071e0758660838b0b0412582c105760714271820e838b06dc1608ccf0bf106de00c82c1057600340db82890cfa19dc13f81c509c607c40e382ed1be617e43858b0908c21b4433085f50b9621cc0ce8e6e838f0b040db8019038a138c0f881c704971b742fc41f185422e920e3c1b705120bd46e182bb04fa07c416081c509c6127433d8677001a1ecc0e3831b08a61b4c37185f50bf2194c125885706b2010c71983910eca1f7c1438ded12b50a1e260897a84970a2413e827f04960f6c75041c7836e0a2413f82f5054a0b040e284e30cee19f40068b0908c21b442fa85f90cc2172c0e3424b851209fc1528019178e19dc56d836b038f219443941c5836e0a2413e82c105760714259824b05da071a125c00d05760b040db8289038a12cc125867714520bd436e89550bed092e33b867d1ec220da0e2c2bb001a06dc144867704fe19f4791845d0d9e071417a8df31f62067468b41c58cee19f415288911f6106de0e281b68437116c36885b4838b0a0c00c82c1001a1b3436e81c51e822bd20e2c42d0fe203f42b085f6836f0b040e284e301fa1fc4006842d050600640db41c585820aec0e2820f8966181c0e3c1f1106d071607e87f1001a10b41418019058206de2b081838bee17d43968459095d04b67d382de8183071c4bf82f4801b0054060814f001904860d481b6801b0304160828b1f4e005407c80c1001a0b04785801d037e37fc7a58e811f39003600a80c10582003471c84da8183003400a80c109c206fc294801d1e16137c07d8e4b1d02) (ReplayFast.packedGroup 6 0xa2c00886df001a1404110805f05ee3abc6e380eb09a9017e00d80110dbe2b5400d828b050a09f45a886770cfa19ec00886df001a0bcc7578e9f019e371c616827504aa3d4c308403f898e3f4a008c01b1da6004401f801b00be036c0f487c706c5036e00686970db20a1433d867d0bc2215431589410daa0eac055889a811b0404605405f8036003400886d91caa23ec00d805f007e18bc6ac405f8be6006c142803f0022003400d805f0416141c36c8c8f0c661a5c2ee8f8f093a395433e82770cf6039c5ab808d150e0224145823501da08241ea839f0c0a2f5c1ac813105aa1f1c06d810913de06bc4834109823204fc084817f835e24ba084cb83084e326c3c2877f0ac61bb471f874109e20b1c08488ce827f06bc4914119823205fc4848a17027e26520bfc17f05a20b1c3a2878308922e0c1918a9882ff21c44984119940e299448f813b00ba2c7a06dc49d1c0e1ad406d89e3139605fc4f740db9c0e1a0c770811901b605fc5138183121505fe2098323119e3312098c01b051603b400686d91f1e127472a894f035604c47038ce3119e05fc0c389e313de1ea448341878232036c20983231b7d060e16882c70e8e1d2439086cb1046185450c4131826205fe5078a1f1396286c696890a8263381c09889e313ee27ac1c789ee82633b8406d832303ba233c16186150f81036e3418a7b14d2036c4914119926a29cc3c88a9c81b71854398408d801a1a5c36c867b1caa0f64145405f8db204c438a88e080233e9c008402591160a1a008c03f0036036c00886dd0c56017c10782f705e2066c04686d502320094330411981960f5207bc8e710c22412046c03f00221b7400d805f05e218ac17b819b05be1904330405f80360a2c0088271011a017c06d86d5044200fc00d828501d60f5202fc0110036003434d827104da0a1433e8f811bcd004601f805f01b603dc008806900de08841ea8bff0fe903de06d803f00360a140758b870bf102ae13682710dba02ac14a40db8036017c0068b2b0509017e01f852b10ba02ec2fc403f9f4e00fc02f80f7001a1b6400d8f8f08f6120c72a828b1d82005c3b380db06e217742e9889b001a006c14586d91caa3b0402088fb1226098c08c82e702a628240bf8aa902da060c0fe8dfc8307300c7528d6482db327c6ce82931ad5054e02e88dd16e22d3414981528233003400d80db0db239541458ec1002204c422281810432010401788fb129e06840b68183163e046456e8b3102b224220c1cff103fa1c3463e417f9e7a265c4c788ed131205fc30b82d11e5d05fe4cb8b63131d05b60b6805d1fe22ecc5b98add16f2013c0f3882882db01740a9cb7315ba2de41e0899c82632f7c47041019e8a253a07bc01b00be003401f80f70036003436c8e5511f62ca42f940f7850a19ec33e86d91caa181c34b82ab11360a2c36c8e551d82010400882850cfa1a5c06e80db088a1d3c3138531046a153c3028a6c81bb1b6476380cf11c1017e02f803f0bed017e006869b00be006c142867d008e037427184b31a79037601f85f700360a2c01f801b0bf20a1413e800d01ba0dac443881c81bb03dc006869b085a124422b8b2880bf006c145803f0bee003434d805f007e006c27184b30bf2164406e8e050922174c657405f80360a2c00d810100be0882080c10104fa03dc01f800d103a17dc33b842d06d6124422b84d48203006c142405f80da02640518231038632c201fc01b1da600fc00d800d0d2e178436e8e5500be09c414282210cfa09fc06d8067002e21aa06dc0b31c4a253a033c26d04e21b7414a83710155017e01f8c0b17ce006c36e82f103360b7a01fcfa7007e09cc36e801b00be02c4402803f00be02c4136812c80bf00fc00d827104da09cc11080b51b02019c36e800d00be0bcc27182e301b5017e080803f04da09cc1388221016a019c00681a90342037c7f7853100bd037e18a830f01be388c6304101807e09c4110806700360034080827104da09cc05a8d810dba0bcc27182e309250406006827104da088413980b509c6260a033c03f04da1b7400d80670162389409682f280cf006c033828a81d72a1c3f640df9bce1b52055cd8114660b8c24d4067807e006c138826d04e6088405a8d81001a1b7405582f305c6019c06dcfb1050902ae01f801b04e209b41398221016a360417382a300cf115402fc65d1dfd00fe7d386dd00362bc200fceaf0fed006e00d82c1007e14bc42e805f003e17e202fc03f003614bc42e80190582017c5c3833506920f2c144805f007e003415d82c1003614bc42e844b05da2e1c1a284b309c60bac172862f08ca17dc033816d079a25542fb85b7015620dc7e5888901b608046a58d4d1a9208ec67a8d43030e1f5206dcd891a0a36446c98d951b1e061c41c87d481572db45c28b39164e2e645d08ba3047e018c02883e306022cf41b240678a5e20c40bd86eb158a2554249405f807e006c297885d058217e201fc01b0032003402f82e905d600fc033837d1c52036c2948583116211d423e854b0a8602ac74240db803600fc1be82c109c600341608019003600fc02f84b900ce036c17482bb1c9238a4144867714521fb4021891119ba054c72b81a31f61036e07a80fb01f20a0c793880f0bed02ae07a80f90506134433f4067965200fe02f82e9003600fc1a5834d1daa))) (q (q (ReplayFast.packedGroup 6 0x1d2c7708ef6847b02e410fc5df001903fe55d81df130d02e614486a10172036c07f8af317da181c0fa800d0be2188443484dd06b620dc5a8834f073904267868d3681ff1a8405c828906aa036e07e8057107902e605c824301b614c445385f081b70a2435080fd01b61b74798844f0135036e12185f081730a247c180ed04860c5c07f8bed008a17c4006860703ea211408a86df02a21a8431080db0b0a0d641a7839d093a04244b08a810172110c3c287b1130e087c13981df0b510426310874b0d4a1f643d687810f26042432c860d073e292c11e8a79047722744b641098e961a943ec878102121eb42c286210ff2180411d8a4b0b52077c4b643598c42180c5a88660862f090c29287190be1090e3508243001a03ce19f8b2881b719fc21f80f3062e036a121c6230b26090a1abc68b11010096313802486ab164c6038b2886a3189c02b806d0231053604a8093002605321a2c7f306890d3e7e4834e85c71864171434f874a1832106c20d04610246291814901210d361b4827d04fe0a0c0908b0100590d2e516800c868f0d1c51a861f12d10d1e30c861712b10d161aa8288866f10342618a6e866b23ac16788da8647077c06e43218c6a2ee218acc4503e90c3624f8a74858734bc5944273858629d449b8ab3151626fc0f5827910ea09cc3bf873b05350c2e18686b90d021a943ec830b084e07243e7858713a50c2e35c89df06162762186c9db13ca128c4e7430b88563492161c2c313661a3c4e142c38d221a4c54741a184fa147c05981a084db07ac601421f93e6262c10f89e683d31fc407e81e9105e02cc02b826c847708ec161421f821607ac10f4303979a2ca43f5883685cb01d460042e384ce2f0216cc52110b90b0e4d587bf14610ab60f5810b17750aae4948b9e8093012461341f18fe22b420bdc17b03e102ae14486250a5e19f433b867b04fe02ac4a08087076200e2121c2430b690a8652d851b127d0a4e34185aa850f084c08c4273940a2a2a137c7270b05097608a835b04b909b62ff81d8829b02740a6425d89ba2bf212cc3af065a33ca125caef18562cbc08d8c6684871fcc267423d927227c45468ad9153e10ac0f941319a8a04c2046c057011a00b211dcc2514fd02ce059881c845f199406e422387fe2e3a107c8b519d5082e2768b93084e297a0f9c13b09e107c6553861912e907a6217851f01f6140a0eec68d0391075e28b89dc83a71a0425e8427186d020629783b10102166a098ca530c3e2602084c1310211072e1928b91068d071e35387d91dee204430a8984836f290422f41b38cee0da451441a1948231fa0c3ca97021627220c1c52f1bc905ee30e861512ed05c607e80de82a716bc27e413f952a2aba090c67d1785039e0738121156d023637b808c803f007c5564131970630943848a3a8213042430d861d12b1048630a861b14ad046670482308213259c30f8a308203141c6f2891281d71d2c7708c4a81cf185c30a8a5081bf08f448040ab87961bdc05540dd8d062f9206dc6211716182205cc92113c225ac51b8a67135a01d409d8bca81670ed442540ab8cf602341e540a79cf22a7a052c217034d026654b8a7d15a624fa046c3af1d91019e25384fe80bf0ecc2a6405d8d9e0bbc0bd404f8d7627c2023c0470c32185c30a895c808f011c4be861f149d011e30d861d12bd00fe3ef87d31b4603da00fcaa10a6a2a4200ecab1154a14d454b401b91d226144c08d2712a1004633b867d092a0e6424d400d9f4e0044006801b1e161b7c090801d178a3c2a006c0110036003400f804f008e223c14f86311ab62ffc702828b050a28341838677166a3cfc0b8803e809f1b7442b827103d20d8c0b98b2d036a096416f4047803e011c0368069045e006c00685f90022007c36c8e011c8e0d340238f8d00be013c04c80a3014e0294233806905ce017202fc06f00d205f442c405d869a054a027c0470bf2028c0464047802200342fc8e47003e1b64700834d00361a5c506802b0052005c21b85f30aca0dac1558efd07f2011c0da81bb0396111417840478d2e302c4a7808d04de0a6434e401f8022007c11182210022006c00f8a0d002e011c36c805d00560bc4719804e80bb007c1108011003628340158b51002e013e0148356808f0884008801b003e28340068e05111e17dc014869b1675007e00f804700361b7417882f7002206d416f825d16c9011e00d8285003e0884008801b001a17e42f986d918160bc40dd8fe50166072c56d80171419007e1108011003600341458285141a19f433b867b04fa2d4400f8047061e3aaa023c6dd015602cc32e8f48803f006c00882850cee19f414580f901ea08845068e39001a007c02385f301ba2b6a01fc94f1bde126c0d4808c803f19dc33e8b3506d617ba008cfa700221b7c00d801f05e23f945b2401f80221b7c006805f04e2088401f81b9052a152400d801f0a020a1433e86771f62371c2ba836d0e5a17d201fc00d0036004402f8271044200fc36f82f30c6e09b4280855d05160a140968a43016619f433b81811b02152c519804718c2037c0758ec1002e019c2ed87b30baa192432c8be100ba05f46878ddd16622d345bc8add0172013c121841e807f1b7c01f405f80be006c14580110dbe036c7d588fd08b207ca06dc0110036003428085f880bf006c14286770cfa) (ReplayFast.packedGroup 6 0x25347828c20836f06dc144417795d6061431380e917fa08c40428fcb02ee015c016860906120c3c1ce85f11fd213720bbc02901ea157a0a6cdc90c4e1b7c00680e917fa08c417a86050c0606e40e08ea7070a0e1c1ce40b78cf6182204cc071073e0e3202fc62700bd024e247822f1ded00567d38014808f22543b78f8301262c240a640158d460054023803f0262385c05b817703be123c0e28a73098602645af41c5891e12f40d08b5f059e275a0d0c1e303921a344de40b79c2e00fc0988681130234c435587db13e21aec05b417792f6258c0f1896c808f1a8c0e2803f026206840068177039a077c3fe81d90fb21f7c3eb87ad0e4a1e2c23785a90cca19b42c4858b03ba28e44d7889314f60c9c13382e31ebe080c1f3841103ce011c45883d7104e344c53141dd83be0c9419489a710f6296425e826705c621dc101820707ce079c061804711620f5c6898a3e83b31aac25e88a9135d05de4e08a77129a05da0d0c6a3034107364a3896312da12f40ee4015801a08845728014838b0d2c0d0c221002905de02388b1151a14cc085842506ad05c634087710d7225ca09fc8cf027d054e1cd825e82a30664158414d8dbe14942bf8583098e156a03fc17704520bd202fc85300fe148c02f859b088a084411841378dba09c45708c7904222e241c2809d17f104be0e08538814b0e7c097403f807e2ffc052829f012a097c0068fa717362dbc17f8283179a35da097c6350cad029605280ff8bd20032075c93b16222ab2052cb29007e00345ac833b1f4e177c65680a501b712f4056c91d13c628e44918a7b0d760b446e640a5801a00fc5ff83430662157c5ac80ed1f4e177c656833b06361a943ec8781123a054c22489e3147229e449180ad14f500fe10f803e81330b3c4f1403f807e2ca204ac67b0b2a165c4cf4047899a1e8a01fcfa7007e0df466c800d06860cec19883cb051203d42688a2f008e127466c800d068600fc19883cb051203d42688a0d06761a8c656837d0c462f341cb8dc514420d6c4b288ab08d61a9c3ef872505c6099c0f58635040a195c04a8523028e39d476a811105da1b8c08f8c84812b07147e880b11c61011e01f8cd9001a0cc4506834307960a2407a84d10676188c5e687eb106e314c1758e75038900fe7d38cd90d460054019c00d06762ca200dc8f9135e087425e86650391005600a801b00b604c401f8033008d016e02d8a45120d00ce0068507123a310c44f86df063607c44018033112d011e02386bb1dee199434680dd03be251a023c98d12a21a340ef8bb4807f04c44718a8313e22ec44e0401b8036003401f86bb00b624742ef8cad008e3bda02dc2cf05a223a2023c6070c26164c59485e9014a23ec1a38ebd097a0c0a01fc91d13c6263448389d712a21a34169861f097a03c40ec401b802a10b400687f118da0cfc26480fd09a2086a00ac03f031603dc00a827f04ee27e449f8a5b130e0a8403a801b008e045407f8f83029a22545848224808f2a5c53e84250d0a272434988d3127e061c04c80f110ea12943bf87890e761e2c37487130e460b5c14d8473060a04bc0b181cd07de016402d8136807f005400d8095007e1d2c02386bb104e05c44f840b98d4a1f643c080da808f00340238827123a1d2c2f18150808f00342f18046807f09f40fa827f022a02e40768283026200fc35d86bf03dd00fe7c1803f156a212413689c081731d2c07586bb104e02e40b8c84713c503ae098803f0171036e0e4891b10ea28fa01fc91d0e961a044138ef7007e237c47287b1039222744b140b994ee2ad45468939055a270204ac095002a006c00680b90cfa09f4480874b0bc607a204ac0150036003405c867d04fa2404520827f022a09dc0fa8095050604c406d833511c6239461a81eb03be25bc64340db8e96310c77b40b983423b8204ac74b18fe117c5848507093a04c4075833511c623943528c3503d61f5c0ef873b12de0a6a00dc01504fe09f400682ff1651005600a80b90036004c04a828901b2036c07f401b81720a2406d80ed00361b740b885071e6105c63a5813102e2209c0ec423b94f208ec53b401b81720a2406d80ed0035036e59483551e82177c35040b98fe2005605c828901b63e0c08a801501fd036e06d8289017203b400685df0bc6006a0f7c9e3131a15c44f441d98d4a312c3ec878102a505c646f83350ae2218a00dc0470e96247441386810d4a1f643c0801b0ee2054e35d866b0886278a0a8c1d91ded036e1448f83022a02e400a80db01ff24fc52d8987030e03fc14b40db81b602e406fc5e30019036e05c828902a2036c00a8687022a00340b886bb03d2003428f842f0dbe037c7c481531e5107a60238c43104a252c0ecc2730d49037e4368841001a147c07e86df01be134c2a381e903de175a0b8c9f713ae254443781d8802b177c00a4151822a054411e817104490a5e03a8bce844b27e449f8aa5030e03fc09d8c5882e302e4144811502a208f400680fd0aca178c0b841d993e226344f4895113de042c25881df09a632020b8c74b001a089418b80470e96090c46488f104f21a9c3ec87d70e861cec1638297041207840ec8171188508963a58225062f1a9c139c7d900371b2448b801a844b011c3a582431192143445d88f111aa1a9c3ec87df0e6e1c940ef8267044a080c1628f988487)) (q (ReplayFast.packedGroup 6 0x3aec5df89af00b6288435587d90f022fca02dc68d0e963aec4d786df0ffe0ea44c68479035612f43c840258d4e1f843d287d70f161f6406d8025002a14ac0068ebb104a1e4c34180b7114e26dc770813f173a185443180b900b6349c0ad89ea80b723e4659892e804b005400d80db00b61b1c36486a70fb21f7c3dc80b301921b040068683029a1a0c35387d9017200943b089eb164a278a012c7d70f161cec3ef86ed0fb21e4c3c0801511f2241c410881b103e248c68d892f04f20b5c79081d3196634842138329063a162c2c3892501de1b9449d876d004a18d43268419080e043404284f0804b1a6c1b486b3030a122c1e580248167003434182d915ee178c31a80b901fa02cc3b080eb177227d2059c8f9177224ea02dc6a70fb2036c00d801500b602cc0818ee1019300342908ccd01820eb458c855e81671e043a1800d002a185453d88ab138e24f40598c21154502ce468863301820ec405989f70c1e09e410482130596170409a8fc280b71a9c06d801b001a005436e82d915ee178c08086351dc23bdc3ef87b90fb2016c07e80c914422ee448140fd935e2ee453c40c98fbe1ee43ec87810d063edc2d280c901d616fc4fa813d154103ae4c68d2d137103264de85bf1559016e68d80c88037036c00d86650cc61a344a389bd11f20cd430e85150645006e06d800d002a03ac083805b016e03f435387d9136e006c0b8410781d60054082c6dd199d03ae02d80db002a1a9c3ec87ad01d603f408186690d7e123c2d3831b1c5e077c0b841039dee22d4491878d14e503f635e86c5038d03ae06d801505b2249c35387d90d461a0c7708ef7102225b44bc894712a204f44b940db909e0052064c683120e248c47c813d125d0306044833d0ee502de1d88625085e3aec19c8c5b1f86068c1c540b3876219e433d882d051102b60dc812e813302dc1444097864a111a049c5251e51017e009805e810b018c081407f894a206202fc0a30295007e2668f168037077c049401581b600347d38015007e006c5758e17003e021404b89a710fa28e4346807f01da15c43548a3f00be291a03fc6a300363e9c144867b002a0a2c0068aeb01b6021401f8e17003e025c4d38a4d15861f643c98a591a1628e425e8b4506361a3443e86270132098c76a82e105d20bac5e085230c6a291c3058609172a01fa04cc62705160a245758177046218142f8820d069a137204bc6a315d6186c0648a7314f626bc56184c3081a1f7c43b86ed04c618fc31a8176810b036c351801f001a006c5758e171f4e005401f89c1118a294c45f88c315722aac53b8d3113e21a3468588a9081a09e43ec87df0fc221dc71687690dda1e94131826504d2041c31f8c2707e606ac04b879b010a03b432d86a90a8102160068aeb1f4e0a2433d827f018201c404283c7078a09742af831b19fd007e006801b15d6036c7d38015007e18b436e827118f22b845f18e75010a3b8400f8099097a06844d389d7148e1a3413c81d30bc6161c52a409994e626bc56185e30fbe198453c87b90641007e7708fcb0c5a1a8c4e08a771a6227c454f868d0cc220dc13c81d30d5218141cd84dd0b0a03b4679855e8037036c0068fa7007e1a04621801b003e071435387d90132296448d89d71a161d8204cc03f01b6006c00f8fa7001a071435387e10f4a02b43ef86ed0fb21fc462180150d02186c05c80eb01fa1da43138351023201b410980b3029a18fc691863504c6182404c80e881d71a047d3800d038a1a9c3ec80b90fc21e943c98289051619f400c81b7148212742648b09027e090c431840d184e1bd40bf40b9926a1d844f740ad9886294c49c8ab9066e2aaa00fc01b1f4e00fc05680db1f4e00fc4e08a5312722ae45558a77081a22a43f087a5035e2eaa00dc0db188600347d3801518f22b845f1810500361d3409b82110426007c05c84310c36117c4d38a4d1236275c523849d09921dec51f401f802a006c3a68fa7001a04145f18ae118f209c436e862d01b6310c09b8211042610c433086350c7602e477081c5003e3bda05cc7270e36387c7c9401f838a1a9c3ef87b90fb23b84340828908be09dc2648863003e161c5dc8e970f9d007e00f80ea8037041406d8c431f4e006c00a80db020a2b847d38c791f9609c436e862d134e293451c84bd12361a3458881af0172198429986e30c0a229c1088531086a18f47c385048037186c00d80c90d1a29cc491879913c5041600a8ae11f4e31e47e58be304e21b7431680db1886003401f89c114a6230c49c8aab0d1a1a9c2f187df0fae1f8455a87b90e761e942618b11035e07ac33085330dc615ac31a825b1c4a032c39387030802103c2df808f051219bc2c7858d005e27c4008829b05ae041454640db802a372400a8b4b01b5071665681f10e950536551893d16d227da06dc015038a05347d3803f015b036c056868d135d036e48e80db134e296448d89d70d1a342c25e86e681b7247430d801b064a2d1434680da829b1b7c0068ae1029a1494269826f048d053663c800d15ee096c7d385e3195a08243578ae104e2053416f82d5033602740d4871b0af60a2424e84cd04ee1a9405c830b0fb2248c534813b0e860b320e2cfa7007e1a044e0893915061a340e28ab91a161a9c3ec876113e1071601f8fa713821a3400a89390c5a1abc54f8f3b14ee) (ReplayFast.packedGroup 6 0xea025c48d1c2a35bc0008d688033002467e819900321ca461c804b090600ea025cc03001233f40cc80190e5230e401b8ac519aa05745b28111004201dc23280bd1ace01440258d6915f63eb2025c00919fa06643948c39006e2b1466a815d0222034401382e71ac606340a08d530063093c018403b9ada04a45a6401981ea002467e819916ca0b9c13d82b6801f051c60183c10636002467e8b65001e0b9c03c400f801233f403b8b4d00960f04173801904323b7437d877d0f92157401d8e93033a06646b78c87098a003c6b38399001900ee135800919fa0bbc10c8edd0de6358c03b81b5088a00ec122824d045635c43698f4908120fe40b58c391ade35a40f28cd48077358c05e8061001233f40dd86fd039e06440c68d6f190e33541fb80e115ae10147884019801233f41738d6300ee2d3402583c1017a01840dd801902aa00ec37986fb0ea61df420e864904ea228c11c86fd039e06440c68d6f021a321c66a8d6901c2074200cc00919fa0b9c6b18077169a012c1e080bd00c206ec04787770eea1df43b580b9003209d411c86fd039e06440c68d6f021a321c66a8f791ad100660dc8077017a018414a80191ae2093437e81cf032206346b78c8719aa15145b54019881219542ba80188173002467e82e71ac62d34025806103763a4c0c08707049a3b1c6b8408f8f9210742ae864917a501e66b1806b00da01bc66a8d5307aa0b14428407787ce0f946b884091add00265a6828504f60022034cd53048a0512018c061042e181410c8d7100ee093472d40098012300c0d5812b1ada040c6b78189024a30e47f880d9017e03ac6f78ac51f8204540518cd508ca359c09a815915f633546b780311aca01141e582f906120d746b4875909d61dac1d3403199aa358c01880611ade012c03c8eb91ad21d6c80587011aa609343028d70808319ec33b8457180d002633d8677035604ac6b681031ade06240928c391fe2036405f804b037601040e081a5033e335413d8fc1022a002404783d91e26115c264879511061eca004c1351ace11940318d63016202bc02080690cf619f40aa81750012075401682f915f60d743ad8701047e09346ae8d711eee19540a78f0b0c0a02e4271814b0c8d00266b38d530282402c004875b15f60d720a2c2c500c60b6c0a241c184f603aa071c0e309062b22081ccfd02062d320ddc1bb19fa033c5b241bb8356027476980ea834304a461c414787122d32081cff1024a11fc4598c3881d733f45a68ff1024a1ca461c40b38bce2eb2048ce171f4e024400d80b3043e2b3a059c0eb0166024435185f081d7020c10740b38a0e3a2c6748d330206024405981510f8a1f6c3558c1b08d5024607581a1037600342f582c1001a179443f817f041e34cc05982190122051c08986bf0d86205c15e8587113a268418a87ab04f21a440f586e90382071428b8425147907160e088ff14b90706288851311fe28aa0ddc14f041d06ce13381df0e5d068610781b3029e0682059cd33041e385c0d380b2836f179400641b393c214444f641a9829210f47e141a7876207b20d0c1a103ae27420d0c5111399061675e823082ff210c0064019803200320bbc691139100660bb857b0372070400c853882ef0a142f1857b04fe09ec0bb8017150e0e741fe83771be63ec20bbc6db0af214a45ec8bea80f30bf41df875f0f6a01e20b8c1af0a2a15aa05ac53f037602d20adc1a90591054630c8cda829b12b46c14115890604520a5c33306320dac12b413f96ee2df42758b1e814f029c546413d86d21a6c24b4127824e35e43f3412787c20eec3e4411d95fa2f5409e811d024e2c1209ecbd51a1a2ba209bcc170af1036e33a80da826b359c1f78d6e825f0d2459441198c6230fa07ac69f01e9043e1048738820f164c0d341038c6a164c38241018c323e2c66d40f98db203e417940fd86360a4a040c625010103e60a880ee81eb0a0408740ef8d3232a2075cab10a2229f2033cad700cd036e33c867d0565032652d832514f903063418e68816725ec288896c815701b40348232810b14e457b40718446182200dc07100360054041c6dd030501c600a800d00361a8c2978071011602ac29d8de50166020c1ad8084816701ac02e8bfc810b14ec00680ab0109020e00680b90a5e37940598083141902e61d7832d0b3e33ca059c00d01ea03e405c805704b22832055c52f01f620fa042c6330a5e137436980851dae0bb44578fcb195d02167a380b91f820a8a041c2ed1e8d01c6427801b001a2bac351807112f202ac351835b093a020c3ec800d0b3206cc34d867f086a02cc04240ab8d4625e404187d90f5a227423540718156020c3ec807114f62abc06089f680e3020c3ec80c90b32187431287df0dda1cdc3d6801b0a5e099c23781df0c9e0c6c1ee863500e2089c30540c98c3a1eb42d18cad047622740ef88790ff62ab2055c221003626144bd894712da18542888b4506361a344a880c90cda1bbc07680aa819309e435d868d03a638bc4b940c18a222002041c6ab0d4e1a3404140b98c6614bc76a8cb4816f1b3417a40b39a662002042c4c3097a2772041c9bd144212fc254899b1d7626d202fc61d0645016e39f84d3016d00962cc86250a4203041d883ad000a07e4109802d00be020c3cf401b802a003400d8633004a199c346874b11f2)))) (q (q (ReplayFast.packedGroup 6 0x15e3a58a850d4a1f5c3c587db0fb22ae4155868101ae1ae447180810ee22a34659817a8097213c01c805b01ae3e9c19c852b1d7624b4079801d15622a5c2558a970096184c31980f701f21a0c55d404b998e012c21c81af11ed00e65168a710a560ce407d84610866108c231849d1f4e3aec02d80d70202020c01c808b02062ac428480a3152e2b0455d8187130e27e423886830f1e015a081c01b18261f643f087930f4a2aac28487b7126615a2080c01d0036029a07cc6b90ee21e845588e51127d018e36f806281eb07ac00940ef90760c32075c0451a610396098877080df0cc42be406d80da01bc76440639986018a040c8f3010226c45db40e38a4e22b2070c045155500c6018870681b73b0c15240d983be2aea06bc0d9154a0af406b89b881b300fc0228a9e81af0a3406b8aa5036e004c0f58aa081af0a3400d803f153d004e16081b7002502d65ae85f68127139405f80930a66007429284d31e2d024e09d82d10a1e1ae427280bf01e6024c2a884d300d203b44598b03160e02d44118a8b15261c8c05e4093812604ec67380bf05761cd40c38c62812704ec66481af15621b7c04940a5881a185c594831b0f7a029456540d1859e040202fc2d300bd00c67d38031003600fc46140bd8d062bb2018c8d70db20b040db82bd010e2334018884c816b058438e813880f71b744ab80b4801302f41de800900f502fe0688341065e02fc42a8375017e215443380d106820cbc75d881d0c4e0a1a068c89f0da2301475d8a6b09923ccc1ce8367103a00ac31385a10426034206ac6dd183103463058d150c1d02fe20b842d17b6167c2d08627180a207205cc03b0031017e2c3805e81472c8454b40979f962264118408f9ba637842de8d7a811b0c942d68066810f314444c82f080af0b3c35d80568103250c00d894480f3164c0c2810680070ec40018f0880ef17b4006406989a6091a033c517012d001e321800680c71b7c2eb40618a2e072a011c7810f26008a02bc6190fdd014618a8030809b279c085898a8097341c65940459f4e006a021c7351f7a0bd2020c04107d60fcc6e840419b9e0fb46ec403b83fa2fa201bc39f03e500c60f58000804f06a41d88625080607b4040808700ae023410a81f88047109c0ca402196fe07fc6c2401996ea2dfa009c3150001003e63e8b41023e33c2005c68902ed00263da83a2800720cc2a840019ad62d34001800b0002002467e81bb001e070c2ba85271ada1c6c0d0400f800600040048cfd03360664643811b1d360c4c61c4003801e157400580031ace0f8c000800919fa06e45a68afb0186006472c876f187630e41dc80130086046c20d8d65190e1de417d81130eb611941ae40198376002467e80010016003c0dc8291045a2d92007c0031ace002467e81bb0016070c0cc8c87033a35bc236819719aa018c0cd8d63030238945f383e300a200045a68afb0186046c61c87271cb20c4c1dc83631aba2c4c11f8d710e02191c3ad80228017000c6b383e300a200040048cfd02aa05bc0b481731872335406a8b4d15f6030c08d8129190e35b40cc800b0042003c6b282fb003235bc0138d6300620d74232811701b603e423084dc8063018c3ac875b0e2e1c048078143047235c427582b907f235a2013c2e716c900660cc80188043002467e8199031e35bc00cce7f08fe03940338550801f003c76b8b64801700040048cfd02de30e45a681291ada05cc2bb86d300163594007c04307a23d2c5b2400b8002002467e816919aa05bc61c8b4d025235b42b98d6f0aee15740058d6909d6049a005c00919fa00040b986d3169a030c0b78c3902d2335406a81550006359c1f180510bfe354c5b2814105ce358a001c00d0002002467e8003187239640b787270376002c0cc8ea880172d341cc84c480072d340018d65001233f408d8129190e35b40cc848307322b5c66a811701b60e2470a8eb31ad20fec6b7850509d6286a001c001001233f40dd80031872046c0948c871ada066424180e3072a045c06d8e1d1b79000e183872702de0f3c1e882910162066426283951dd201041c04001801e359400c8c870002028c0588b4d098a046c61c804508ae000c18383951dd20d4c711837108ee16442a94003801e359400c8b4d098a321c08d8c3908ae048c0048cfd0002065c66a80d70336358c0ce8d6f16ca028c03b8181180602f40308acd1ace2bec23680031ad20c241cd83531e4e28542d88f7b0016354c3028d71174e09345118e5d1436283c2dd85b9051e139c274867080070ef437f4001803200042628b4c8003002467e800f1aca2d9400c8c87169a046c61c82e708ae01140008f0b1d8100065b2800919fa0bbc00c8c870376003c6b28b4d023630e41738d630322013460180bd038605540b38f4919aa035c0018d6f07ca00040a08d690bfe354a001c0bd00c206ec45c8d6707c605046a9824f000611a46b88d69049a396c7ae401996ca300c05e800919fa066400c8f59022e044c56b8c39051a009c01080d119aa00dc03b815d0076359c0288b4d15f604a40258a151ada01e427085731ade00040c78d69011e0abc6b1803100d1023e1738df880f3066408b82e701dd012e0048cfd00323d6461c800f1aca04a41cd8d6c8077002467e80191eb230e46018ad719aa05740cc811301a2003c6b2804b072a) (q (ReplayFast.packedGroup 6 0x254072861d000d00ce0198062812b00cc07f80628067185c02c861500660392042c06d0da501f61e188c680f715645484079816e08da02fc05f01c9013600680f3009a178c03d404d80f202fc07284c90192392402686c100bd013603c80bf008601e403d804d0992392400880e50192161c00d80bf012a03f403e404d8dba1ae40268f3080fb01e42648e49002203940648587003602fc04a842d08b6013435c80dc80f701ec2648fa7085a04f403c80f30be1017e008800700be009203dcc6d00f23e9c0f885f080f3132c5a940718a162e02037c063081a0112034c0c11b6101462f88631004e01a402885f680d317dc05085f101c618c46e486df1686164c03485b502a62e242bd875d05d22e6a034c3f700e101462f880e300a2195c29e8029002e01ba028c631142201e2021c0d9000d007e021807b003d012e034800d00a200fc0068051009603c4012404b8dbe14a40df857f01da06fc6ef86df010a027c0668c4f05ee012c15f901880971b7c0768ddf010a0334627809f2032372407681bf0a5205e436f8ddf010a033462782f701aa1ff43d1807d0142068c58582a7053a13dc33f85810136012c76d84cd01b5021607687a3037e14a40bc8dc9010a25c418f80cb01ab13dc73882a718c1032e07681bf0a5205e43d18085001a13345c68b0b0532032a042c7fd1b9206fc36f82f504ea03b429482551bbe1e8c00684cd01da05e40d182f518a63b6c0428c5d01971f8c308406981da01a400640c19b6a13ac67240bb86f20d72056c4e50a61027627f80d68127141406b408d8762035a042c4f901ad01ee2a180d680db148c06b404d8a3e035a021c51d01ad00f630d808c80130f84004403995d60032013c7ff01ad00760fe8b0e80230074008801b00190076012851b00b100460128519007d000e00682710dba18b42f180c9013a31e4108808501623e1416e80030e9a035405f8f3b01ae154400e804300723e4c0af8011004e0134670403986fe015c008c0930049000e04e808505ba03fc07285e30192161c45382710c5a00e403d82d50006149c5ee803d00da18d4378400380220274042807b0006032a03dc09d18f208440428be3016209c403d82dd0072000c02c403981fe039430d83b918f202741088085014602c42f180c90b0e1a0c5f182710dba18b400580391b9221a45ee80ad0c6a0bd40ad8ecd0af6133405d80e90e360a2413b80c10f9a07ec125403981fe0ee42f18c79013a084404280b1114e09c436e862d002214c40658f9302be067401c40cb914e14c404e8c79010a02c42f1827101fe1b74316815b06fe00e633086050a0a3fbc33a867d087613741bb83450071004604e8c790422021405888a717c609c436e8957036a056c76680e902ea0a2408e801109b902165f18084813b027404f80e705760b7c7c980cb15c1039e04f809d025a0d8a025c14901ad0016002804a81cb001455d4003800a000a070c00512b5036600280d881270014049404d800a0132064c005157d02f600280c881770014540401d800a007205ac00501cd029e0028186814700140c54095800a2582044c00510c1020e00288d280db00144d24063800a2b0202cc00514b5015e00289f8809f001454b4045800a2ac201fc00514f900f600289d4804f00144c54025800a24fa011c00506360c9455d85df0232025405a4015800a2722003c987000b00fc00280070d461b742f840078046001c70080148047009c0128045007e013c0038005156a2ae44f88621059e306c36e80830fb20c440114027804a011401f804f1f4e00340028cad000e1a9c3ec861915d627c41678057109e008a012c03f008a2602011c0450d0226a40724007807e003400a801b07720114003837901c224e402c8a76800f001435180150c6e17c2002c015004600fc0228fa7001a1a8c00d8007109e03bc60987d90fbe1e4c3768025000a18d46148088804b02441cf83b101ae029c1054007801a001c312859900da008c34d836902ae19140128527099a018a012c03f001a006c075862500461a6c01f80451f4e00341b481570c6a178c60987df0dda0222011c03f008a3e9c0068379002a006c29d80a313e227045558a7711521f643c9803d004a035c0118b4f027624e2012cb3f004e009201ec7930f0212d41dc80450a662c5406b8537004610546908939007a04ec3ab40a3807e01147d3800d002a006c29d86a301de304c05d809115561f643c980a301ae082c1cf81ed13e22a347b2893881472cfc05140bb807e011400680150a762cfc05380a3834e0092044c98102a22ae202cc4b50d561f843d287110fb21e0428a8045162206bc61080f11f7221d40b88133090a110c1f28059032610a419585410f2e1d52040c533162a035a02dc85f01ad008e28484b50045015e0488ef68083372c1f4804080a313645a9404b851a014455f402d85b2035a001c00d003618cc46c80b100ae012c3ff83ad0a42181c01685c11b76000a02bc00d003629f449f8519067a02247d38ae113922b043198089046a08240c589f9025e0b4413c8abb0ee602f406b8749121d012e06b863313f224fc006801b14fa34b47418ab080730e74006401b8036135c5a9401b9f4e213c025801b0072016c06b83390a563aec3a5810501762a1415581010d4a1f643c980570c660f4c1cf8b931519) (ReplayFast.packedGroup 5 0x12004c011000a01340278059004a0384022805700de12ac2fe4007800a013436f800d09a6149409b80a7169600141a58025001a006c02c80f3008e001c0218296800b005401f86850012001c005801f0009005600680230bbe008c31a8fa7002a00fc3428009000e002c0028649019207ac5e68ec30146015c16782c300b2029401380c70089009e02c80050012001c13380250c0e2d4405482e480473e9c00a8009000e0014072802303660322011c009008600fc3428005000e099c00580330146015c1678599021e002402180e50c6a002c0198f51017a386200fc0a301a2015a00bc0af1c89002e048884f007e145c02c40099f4e0054002800b043e0394004803f00b2005c00f80450c7e053402a401f807e016428b821f01ca02f4041800d043200cc0258dc9175e007c012873d005200f4033806103b61dfc3c4866f1c7e1d04391862700ae009c16882d7104604ec0de84ef02c60b2c1d0818900e6019200bc03f043e0394004800d0c6a005c0118029884e109402d804e80473724012804b00b2145c03380610efe161471f86270c12015c01b8026803f19943338060802f002402c821f01ca16dc002864900de011401f8517010600cc0a68bbd0f421f0c61385670ca206c40d6824100621d4431c400b80120014324803301920144048800b01ca161c00a803f00b202f4022814d00de1ebc3c3807d0c6a03b41cf86270131002e002864900a2032442a80090c62025c00b800b0029005e006863101920014324863500b205342c9806f0492054c047400b801a024400280090c9200fc02c8045029a18fc3d780490f8619b4070878108820a7c011400980121a1401f4009801600cc02b8025007e028c168800900e2213c0228057004a0b44051803f006605340d7807f0fd20204027400980ae002c01282d1014600fc0088219006614ec02287610d961f4438787a10e461e0c00b814d035e03c42108fb902e204cc0b28429006a002200bc03f1a5a015a005c6331c02022c2978079001628340158029002e0ad2005c06b00ba02aa002c06300163e9c00685e3000a0052005c03f00c600b40058045001a178c07f80e50192161c02784a500a618dc02c400b8d0a0aec00680030066028c00a8057008a09e407f85e301ca010c00f80c90b0e3d0c213800b0e5500b603184b7005a03c401286dd000618840c180b3010a01640728043117900b600685e3019200b40018025000e01d456f87850f62227405980e480eb01b4453402d80060324288800d011206bc00380571a5a00b402c807502ca1c7c3d3889d0bd2039203cc0d305da0bac03c4071827601c2019c0330006))) (q (q (ReplayFast.packedGroup 4 0xbcc0d58fa7002a0e7c17880cf000a005c00d8025003e3f240118012804b2a4421c89ba804736bc32c83f90c8d007e54d89bc8037000c005817f0db20b5417982f1019e005400280171f4e23040db808717ea03d403d401780061b6416a82f3002e01b4142867d013a3a7c145401780061b6416a82f105e6033c0058be7002e01dc13a401780061b6416a82f305e2002c71281b702fe00547e48fa7010e0d8c2b7808d0026005c00d80b91389006e0018fa700261b640bf88c1036e021c16a800b03d622840b6401794aa07ac4d3401580061b6416a82f105e605fc005801506e63f9c00b8e050125005e00186d905aa0bc400a800d16a6135c0058017015a1b4c1798be7019e17b413a828b1d8200bc116822b04320e640bf83731c4a06dc2b780411f4e2304062839b1d2606047f380870026091409f806902fa030c3f281fd17f5005e001800d16a61b6416a82f305e20a2c189839b07a90056001800d16a60e640018fa710aa00345a98a0d050a0e6c09040118b7a33b45ba400b80061b5c00684d9166d00265b88d37040235fa003cb530005001600b846880073e9c006800700160014001805100110016002800d01e6001c00580a300be0322005caeb0009001e00580df000e0034004c005003603cc0728683016a028c004400b8072) (ReplayFast.packedGroup 3 0xc041cd80bb1b2e1d643b5810c80172c3400485b703ee0004002800b002a001c00b8da1194a0aa40084017800216f41cc8c9d0023006408f8010802b00541cc8006802b00242db81f70002002c6d78a89003200442b18dab0b7a36da008c0051eda004468482e719d900462de8d1105ce0082004c0030012094c5a9800d1fca0004130802107320044001800902fe06dc00682530db209842f688c1152227143258abc8013001400a800104a2002200ac00503c20422002c00300160b5436c817f036e0bcc17881ab019e3e9c00a839f1f92001400b801b003e008c12a80131b5e0092011c003001605fc0db86d905aa)) (q (ReplayFast.packedGroup 2 0x5fc000400583ee0014084400180062d4c00485b703ee001c1cc8019001216dc0fb803b0001001e00380090b6e001400580150c8e02c41ff83fd022e32646cf400b802a00242db8016800f00242db800b000e004400a80179cd6191a00ac5ed0005004600185ed0b6e001432383df07f20ff46ce8d9b1b32) (ReplayFast.packedGroup 1 0x305823b4c00180050002002416f817f036e004c586819b15222714085801d001d00160048005036e000a000c00d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24060 : (runProg 6 (evenMask 217) (s24060,get4 s24060 0) p24060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h63 h64 h68 h76 h82 h84 h90 h93 h94 h96 h104 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s24060 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3971 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z982 20),Z5661,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2032,Z6960,Z2032,Z2032⟩,(R u117 Z2757 117)⟩,⟨⟨Z288,Z4556,Z288,Z288⟩,⟨(R u121 Z1277 121),Z5794,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2223,(R Z7211 u82 82),Z2223,Z2223⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z493,(R Z4973 u93 93),Z493,Z493⟩,⟨(R u1 Z1672 1),(R Z6747 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2345 u125 125),Z7419,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3385⟩,⟨⟨Z705,(R (R Z5302 u63 63) u127 127),Z705,Z705⟩,⟨Z1823,(R Z6849 u68 68),Z1823,Z1823⟩,⟨(R Z2505 u104 104),(R Z7690 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4120 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1086,(R (R Z5697 u63 63) u127 127),Z1086,Z1086⟩,⟨Z2055,(R Z7054 u82 82),Z2055,Z2055⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨(R u71 Z322 71),Z4614,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1370,(R (R Z5831 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2244,(R Z7253 u28 28),Z2244,Z2244⟩,(R Z3069 u127 127)⟩,⟨⟨(R u12 Z553 12),Z5019,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1724,(R Z6771 u68 68),Z1724,Z1724⟩,⟨(R u126 Z2382 126),(R Z7489 u82 82),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3456⟩,⟨⟨(R u71 Z745 71),Z5457,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1873,(R Z6870 u68 68),Z1873,Z1873⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7740 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4346,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),Z5726,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2157,(R Z7130 u28 28),Z2157,Z2157⟩,Z2858⟩,⟨⟨(R u7 Z340 7),(R (R Z4690 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R (R Z5872 u63 63) u127 127),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u12 Z2260 12),(R Z7297 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u62 Z3183 62)⟩,⟨⟨Z620,(R Z5208 u93 93),Z620,Z620⟩,⟨Z1753,(R (R (R Z6796 u28 28) u68 68) u82 82),Z1753,Z1753⟩,⟨(R Z2427 u63 63),(R (R Z7530 u28 28) u82 82),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3589⟩,⟨⟨(R u96 Z804 96),(R (R Z5498 u63 63) u127 127),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1937,Z6895,Z1937,Z1937⟩,⟨(R Z2637 u52 52),(R Z7798 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4490,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),Z5759,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2187 u122 122),Z7184,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R Z2928 u104 104)⟩,⟨⟨(R u65 Z424 65),Z4929,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1637 96),(R (R Z6726 u68 68) u104 104),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2293 u76 76),(R Z7338 u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3317⟩,⟨⟨Z675,Z5266,Z675,Z675⟩,⟨Z1789,(R Z6825 u68 68),Z1789,Z1789⟩,⟨Z2461,Z7584,Z2461,Z2461⟩,Z3651⟩,⟨⟨Z917,(R Z5549 u93 93),Z917,Z917⟩,⟨(R u7 Z1981 7),Z6920,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2697 116),(R Z7845 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4078,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,Z5666,Z1023,Z1023⟩,⟨Z2041,(R Z6995 u28 28),Z2041,Z2041⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨Z292,Z4566,Z292,Z292⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R Z5801 u63 63) u127 127),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2230,(R Z7222 u104 104),Z2230,Z2230⟩,(R u57 Z3020 57)⟩,⟨⟨(R u12 Z500 12),Z4995,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u65 Z1692 65),(R Z6751 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2351 62),(R Z7446 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3425⟩,⟨⟨(R u7 Z714 7),(R Z5419 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1831,(R Z6855 u68 68),Z1831,Z1831⟩,⟨(R u57 Z2515 57),Z7701,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4226,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R (R Z5707 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u57 Z2091 57),Z7069,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z327 71),Z4640,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1375,Z5841,Z1375,Z1375⟩,⟨Z2248,Z7265,Z2248,Z2248⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u12 Z561 12),Z5030,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1732,(R (R Z6779 u68 68) u82 82),Z1732,Z1732⟩,⟨(R u126 Z2390 126),(R Z7497 u82 82),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3503⟩,⟨⟨(R u71 Z751 71),Z5466,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1899,(R Z6878 u68 68),Z1899,Z1899⟩,⟨(R Z2582 u52 52),(R Z7744 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3764⟩⟩,⟨⟨⟨Z88,Z4362,Z88,Z88⟩,⟨(R u7 Z1146 7),Z5732,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2162,Z7145,Z2162,Z2162⟩,Z2878⟩,⟨⟨(R u7 Z344 7),Z4702,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1470,(R (R Z6011 u68 68) u104 104),Z1470,Z1470⟩,⟨Z2270,Z7304,Z2270,Z2270⟩,(R u62 Z3193 62)⟩,⟨⟨Z632,(R Z5225 u93 93),Z632,Z632⟩,⟨Z1757,(R (R Z6802 u68 68) u82 82),Z1757,Z1757⟩,⟨Z2432,(R Z7548 u82 82),Z2432,Z2432⟩,Z3596⟩,⟨⟨(R u1 Z817 1),(R (R Z5508 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1955,Z6900,Z1955,Z1955⟩,⟨(R u116 Z2644 116),(R Z7809 u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4514,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z1201 20),(R (R Z5767 u63 63) u127 127),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2196,(R Z7192 u28 28),Z2196,Z2196⟩,(R u57 Z2942 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4936 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1649 96),(R Z6733 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2308,Z7370,Z2308,Z2308⟩,Z3327⟩,⟨⟨Z680,Z5274,Z680,Z680⟩,⟨Z1799,(R Z6832 u68 68),Z1799,Z1799⟩,⟨(R Z2477 u64 64),(R Z7591 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3661⟩,⟨⟨(R u20 Z924 20),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u7 Z1990 7),Z6926,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u116 Z2704 116),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4092,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1053 117),Z5673,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2046,Z7037,Z2046,Z2046⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨Z296,(R (R Z4586 u63 63) u127 127),Z296,Z296⟩,⟨Z1355,(R (R Z5810 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2236,(R Z7238 u28 28),Z2236,Z2236⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z540 u76 76),Z5004,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1700 65),(R Z6756 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2360 62),(R Z7452 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3437⟩,⟨⟨(R u7 Z722 7),Z5444,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1842 u52 52),(R Z6860 u68 68),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2535 121),Z7719,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4328,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5711,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u121 Z2117 121),Z7078,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z331 71),Z4650,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1388,(R (R Z5852 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u12 Z2252 12),Z7274,(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R u116 Z3115 116)⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z5036,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1741,(R (R Z6783 u28 28) u68 68),Z1741,Z1741⟩,⟨Z2396,(R Z7513 u82 82),Z2396,Z2396⟩,Z3519⟩,⟨⟨(R u12 Z776 12),Z5474,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u117 Z1905 117),(R Z6887 u82 82),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u116 Z2589 116),(R (R Z7754 u28 28) u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4380 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),Z5741,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2171,(R Z7158 u104 104),Z2171,Z2171⟩,(R (R Z2904 u52 52) u64 64)⟩,⟨⟨Z387,(R (R Z4728 u63 63) u127 127),Z387,Z387⟩,⟨(R u62 Z1510 62),(R Z6715 u68 68),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2276,(R Z7312 u82 82),Z2276,Z2276⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5234 u63 63) u93 93) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1761,(R Z6811 u68 68),Z1761,Z1761⟩,⟨(R Z2448 u127 127),Z7567,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3613⟩,⟨⟨(R u65 Z851 65),(R Z5535 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1969,Z6904,Z1969,Z1969⟩,⟨(R u116 Z2648 116),Z7822,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3839⟩⟩,⟨⟨⟨Z247,Z4528,Z247,Z247⟩,⟨(R u96 Z1223 96),Z5772,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2212,(R Z7197 u104 104),Z2212,Z2212⟩,(R u57 Z2948 57)⟩,⟨⟨(R u12 Z453 12),Z4958,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R (R Z6738 u28 28) u68 68),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2320,(R (R Z7401 u28 28) u82 82),Z2320,Z2320⟩,Z3339⟩,⟨⟨Z691,Z5286,Z691,Z691⟩,⟨Z1814,(R (R Z6839 u28 28) u68 68),Z1814,Z1814⟩,⟨Z2486,(R Z7596 u28 28),Z2486,Z2486⟩,Z3672⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5576 u63 63) u93 93) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),(R Z6936 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u116 (R Z2714 u84 84) 116),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4114,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,Z5681,Z1076,Z1076⟩,⟨Z2050,(R Z7043 u28 28),Z2050,Z2050⟩,(R u62 Z2787 62)⟩,⟨⟨(R u71 Z318 71),Z4594,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1364 u28 28),Z5817,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2240,(R Z7248 u28 28),Z2240,Z2240⟩,(R u121 Z3048 121)⟩,⟨⟨(R u12 Z547 12),Z5010,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1706,(R Z6761 u68 68),Z1706,Z1706⟩,⟨(R u62 Z2367 62),Z7470,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3446⟩,⟨⟨(R u71 Z736 71),Z5452,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u116 Z1852 116),(R Z6865 u68 68),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7734 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4338,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,(R (R Z5716 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u121 Z2125 121),(R Z7097 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z2851 u53 53) u63 63)⟩,⟨⟨(R u7 Z336 7),Z4666,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1393,(R (R Z5861 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2256,(R Z7284 u104 104),Z2256,Z2256⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z605,(R (R Z5046 u63 63) u127 127),Z605,Z605⟩,⟨Z1749,(R Z6789 u68 68),Z1749,Z1749⟩,⟨Z2405,(R (R Z7524 u28 28) u82 82),Z2405,Z2405⟩,Z3531⟩,⟨⟨(R u96 Z794 96),(R (R Z5487 u63 63) u127 127),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1924,(R Z6891 u28 28),Z1924,Z1924⟩,⟨Z2625,(R Z7763 u28 28),Z2625,Z2625⟩,Z3789⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4472,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u71 Z1169 71),(R (R Z5751 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2180,(R Z7174 u82 82),Z2180,Z2180⟩,(R u116 Z2911 116)⟩,⟨⟨(R u65 Z415 65),(R (R Z4732 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1574 u32 32),(R Z6719 u68 68),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2285,Z7332,Z2285,Z2285⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z654,Z5258,Z654,Z654⟩,⟨Z1765,(R Z6818 u68 68),Z1765,Z1765⟩,⟨(R Z2452 u127 127),(R Z7573 u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3644⟩,⟨⟨(R Z859 u82 82),(R Z5542 u93 93),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1974 u104 104),Z6911,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2665,Z7831,Z2665,Z2665⟩,Z3859⟩⟩,⟨⟨⟨Z269,(R (R Z4550 u63 63) u127 127),Z269,Z269⟩,⟨(R u57 Z1248 57),(R (R Z5782 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,(R Z7203 u82 82),Z2219,Z2219⟩,(R u121 Z2961 121)⟩,⟨⟨(R u90 Z483 90),(R (R Z4965 u63 63) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1659,(R Z6742 u68 68),Z1659,Z1659⟩,⟨Z2336,Z7411,Z2336,Z2336⟩,Z3378⟩,⟨⟨(R Z701 u94 94),Z5296,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1818,(R (R (R Z6843 u28 28) u68 68) u104 104),Z1818,Z1818⟩,⟨(R Z2501 u104 104),Z7614,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3691⟩,⟨⟨Z969,(R (R (R Z5586 u63 63) u93 93) u127 127),Z969,Z969⟩,⟨(R u71 Z2019 71),(R Z6948 u82 82),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u116 (R Z2718 u84 84) 116),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4062,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5662 u63 63) u127 127),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z2035,(R Z6961 u28 28),Z2035,Z2035⟩,(R u117 Z2758 117)⟩,⟨⟨Z289,Z4560,Z289,Z289⟩,⟨(R u90 Z1317 90),(R (R Z5795 u63 63) u127 127),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2224,Z7215,Z2224,Z2224⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u12 Z496 12),(R Z4974 u93 93),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u1 Z1674 1),(R Z6748 u68 68),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2346 u125 125),Z7420,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3386⟩,⟨⟨(R u7 Z707 7),(R (R Z5306 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1825,(R (R Z6851 u68 68) u104 104),Z1825,Z1825⟩,⟨(R Z2506 u104 104),(R Z7693 u28 28),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4210,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,(R (R Z5701 u63 63) u127 127),Z1088,Z1088⟩,⟨Z2083,Z7055,Z2083,Z2083⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u71 Z324 71),(R (R Z4618 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1372,(R (R Z5836 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2245,(R Z7254 u28 28),Z2245,Z2245⟩,Z3071⟩,⟨⟨(R u12 Z555 12),(R (R Z5020 u63 63) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1726,(R Z6772 u68 68),Z1726,Z1726⟩,⟨(R u126 Z2384 126),(R (R Z7491 u28 28) u82 82),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3458⟩,⟨⟨(R u71 Z746 71),Z5458,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1893,(R (R Z6874 u68 68) u104 104),Z1893,Z1893⟩,⟨Z2560,(R Z7741 u28 28),Z2560,Z2560⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4348,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),Z5727,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2159,(R (R Z7132 u28 28) u104 104),Z2159,Z2159⟩,(R u117 Z2863 117)⟩,⟨⟨(R u7 Z341 7),(R (R Z4691 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1450,(R Z5957 u68 68),Z1450,Z1450⟩,⟨(R u12 Z2261 12),Z7298,(R u12 Z2261 12),(R u12 Z2261 12)⟩,(R u62 Z3189 62)⟩,⟨⟨Z621,Z5216,Z621,Z621⟩,⟨Z1754,(R (R Z6797 u68 68) u82 82),Z1754,Z1754⟩,⟨Z2428,(R Z7535 u82 82),Z2428,Z2428⟩,Z3591⟩,⟨⟨(R Z806 u76 76),Z5501,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1945,(R Z6896 u104 104),Z1945,Z1945⟩,⟨(R u116 Z2640 116),Z7799,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4494,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R (R Z5760 u63 63) u127 127),Z1182,Z1182⟩,⟨(R Z2188 u122 122),Z7185,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u65 Z427 65),Z4931,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1638 96),(R Z6727 u68 68),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2294 u76 76),(R Z7353 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3319⟩,⟨⟨Z677,(R (R Z5267 u63 63) u127 127),Z677,Z677⟩,⟨Z1790,(R Z6828 u68 68),Z1790,Z1790⟩,⟨Z2463,(R Z7588 u28 28),Z2463,Z2463⟩,Z3653⟩,⟨⟨(R u20 Z919 20),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u7 Z1984 7),Z6921,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u116 Z2698 116),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4080,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1044,Z5669,Z1044,Z1044⟩,⟨Z2042,(R (R Z6996 u28 28) u104 104),Z2042,Z2042⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨Z293,Z4568,Z293,Z293⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5805,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2232,Z7223,Z2232,Z2232⟩,(R u57 Z3021 57)⟩,⟨⟨(R u12 Z503 12),(R (R Z5001 u63 63) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u65 Z1694 65),(R Z6752 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2354 62),(R (R Z7448 u28 28) u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3427⟩,⟨⟨(R u7 Z716 7),(R Z5429 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1833,(R Z6856 u68 68),Z1833,Z1833⟩,⟨(R u57 Z2516 57),Z7705,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4250 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1106,Z5708,Z1106,Z1106⟩,⟨(R u57 Z2095 57),Z7071,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 Z328 71),Z4642,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1378,(R (R Z5842 u63 63) u127 127),Z1378,Z1378⟩,⟨(R u12 Z2249 12),Z7266,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u12 Z564 12),Z5033,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1735,(R Z6780 u68 68),Z1735,Z1735⟩,⟨(R u126 Z2391 126),(R Z7501 u82 82),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3505⟩,⟨⟨Z758,Z5467,Z758,Z758⟩,⟨(R u117 Z1900 117),Z6884,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2585,(R (R Z7749 u28 28) u104 104),Z2585,Z2585⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4366 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),Z5733,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2164,(R Z7153 u104 104),Z2164,Z2164⟩,Z2888⟩,⟨⟨(R u71 Z362 71),(R (R Z4706 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1472,Z6245,Z1472,Z1472⟩,⟨Z2271,(R Z7308 u82 82),Z2271,Z2271⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z638,(R Z5229 u93 93),Z638,Z638⟩,⟨Z1758,(R Z6806 u68 68),Z1758,Z1758⟩,⟨Z2434,(R Z7553 u82 82),Z2434,Z2434⟩,Z3608⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1956,Z6901,Z1956,Z1956⟩,⟨(R u116 Z2645 116),(R Z7818 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4516,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 Z1210 96),Z5768,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2198,Z7193,Z2198,Z2198⟩,(R u57 Z2943 57)⟩,⟨⟨Z436,(R Z4952 u93 93),Z436,Z436⟩,⟨(R u96 Z1650 96),(R (R Z6734 u68 68) u82 82),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2310,(R Z7398 u82 82),Z2310,Z2310⟩,Z3328⟩,⟨⟨Z682,Z5275,Z682,Z682⟩,⟨Z1805,(R (R Z6834 u68 68) u104 104),Z1805,Z1805⟩,⟨(R Z2480 u64 64),(R (R Z7592 u28 28) u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3663⟩,⟨⟨(R u20 Z926 20),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1992 7),Z6928,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u116 Z2706 116),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4098,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),Z5678,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2047,Z7038,Z2047,Z2047⟩,Z2772⟩,⟨⟨Z297,(R (R Z4587 u63 63) u127 127),Z297,Z297⟩,⟨Z1358,Z5814,Z1358,Z1358⟩,⟨Z2237,(R Z7243 u104 104),Z2237,Z2237⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z541 u76 76),Z5005,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1701 65),(R Z6757 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2362 62),Z7461,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3439⟩,⟨⟨(R u7 Z723 7),Z5445,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1844 u52 52),(R Z6862 u68 68),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7723 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4330,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1126 u94 94),Z5712,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2119 121),Z7079,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z332 71),Z4652,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1389,Z5855,Z1389,Z1389⟩,⟨Z2253,Z7275,Z2253,Z2253⟩,Z3116⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5040,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1743,(R Z6785 u68 68),Z1743,Z1743⟩,⟨Z2401,(R Z7515 u82 82),Z2401,Z2401⟩,Z3521⟩,⟨⟨(R Z782 u32 32),Z5479,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u117 Z1911 117),Z6888,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u116 Z2598 116),(R (R Z7759 u28 28) u104 104),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5742 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2173,(R Z7163 u104 104),Z2173,Z2173⟩,(R u116 Z2905 116)⟩,⟨⟨(R u1 Z389 1),(R (R Z4729 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1520 62),(R Z6716 u68 68),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2279,Z7320,Z2279,Z2279⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R Z651 u93 93),Z5248,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1762,(R (R Z6813 u68 68) u104 104),Z1762,Z1762⟩,⟨Z2449,(R Z7568 u28 28),Z2449,Z2449⟩,Z3620⟩,⟨⟨(R u65 Z853 65),(R Z5537 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1971 u104 104),Z6905,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u116 Z2649 116),(R Z7823 u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3840⟩⟩,⟨⟨⟨Z262,Z4530,Z262,Z262⟩,⟨(R u96 Z1228 96),(R (R Z5773 u63 63) u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2213,Z7198,Z2213,Z2213⟩,(R u121 Z2955 121)⟩,⟨⟨(R u12 Z455 12),Z4960,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z6739 u68 68),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2323,(R Z7404 u82 82),Z2323,Z2323⟩,Z3372⟩,⟨⟨Z693,(R (R Z5291 u63 63) u127 127),Z693,Z693⟩,⟨Z1815,(R (R Z6840 u28 28) u68 68),Z1815,Z1815⟩,⟨Z2487,Z7605,Z2487,Z2487⟩,Z3677⟩,⟨⟨(R Z966 u84 84),(R Z5579 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),Z6938,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u116 (R Z2715 u84 84) 116),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4117 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1077,(R (R Z5686 u63 63) u127 127),Z1077,Z1077⟩,⟨Z2052,Z7046,Z2052,Z2052⟩,(R u62 Z2789 62)⟩,⟨⟨(R u71 Z319 71),Z4598,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1365 u28 28),Z5821,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2241,(R Z7249 u28 28),Z2241,Z2241⟩,(R u121 Z3058 121)⟩,⟨⟨(R u12 Z548 12),(R (R Z5011 u63 63) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1712,(R Z6764 u68 68),Z1712,Z1712⟩,⟨(R u62 Z2368 62),Z7471,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3449⟩,⟨⟨(R u71 Z739 71),(R (R Z5453 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u116 Z1858 116),(R Z6866 u68 68),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2547 121),(R Z7735 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4340,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),Z5717,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z7100,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u117 Z2852 117)⟩,⟨⟨(R u7 Z337 7),(R (R Z4670 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R (R Z5862 u63 63) u127 127),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u12 Z2257 12),Z7287,(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z609,(R (R Z5050 u63 63) u127 127),Z609,Z609⟩,⟨Z1750,(R Z6790 u68 68),Z1750,Z1750⟩,⟨Z2412,(R (R (R Z7526 u28 28) u82 82) u104 104),Z2412,Z2412⟩,Z3572⟩,⟨⟨(R u96 Z798 96),Z5489,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1925,Z6892,Z1925,Z1925⟩,⟨Z2630,(R Z7767 u28 28),Z2630,Z2630⟩,Z3792⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4474,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u71 Z1171 71),(R (R Z5752 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2183 u122 122),Z7176,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z2913⟩,⟨⟨(R u65 Z418 65),Z4922,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1579 u63 63),(R Z6720 u68 68),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2290 u76 76),(R Z7333 u28 28),(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u126 Z3304 126)⟩,⟨⟨Z655,Z5260,Z655,Z655⟩,⟨Z1773,(R Z6820 u68 68),Z1773,Z1773⟩,⟨(R Z2453 u127 127),Z7577,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3645⟩,⟨⟨(R u20 Z868 20),(R Z5543 u93 93),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1975,(R Z6912 u104 104),Z1975,Z1975⟩,⟨(R u116 Z2693 116),(R Z7834 u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3860⟩⟩,⟨⟨⟨Z270,(R (R Z4551 u63 63) u127 127),Z270,Z270⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5787 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2220,(R Z7204 u82 82),Z2220,Z2220⟩,(R u121 Z2962 121)⟩,⟨⟨(R u90 Z485 90),(R Z4968 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u1 Z1663 1),(R (R Z6743 u68 68) u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2339,Z7412,Z2339,Z2339⟩,Z3380⟩,⟨⟨(R Z702 u94 94),(R (R Z5297 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1819,(R (R Z6844 u28 28) u68 68),Z1819,Z1819⟩,⟨(R Z2502 u104 104),(R Z7623 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3694⟩,⟨⟨(R u20 Z971 20),Z5653,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2021 71),(R (R Z6949 u28 28) u82 82),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u117 Z2748 117),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4064,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5663,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z2036,Z6983,Z2036,Z2036⟩,(R u117 Z2761 117)⟩,⟨⟨Z290,Z4562,Z290,Z290⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5796,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2225,Z7216,Z2225,Z2225⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u12 Z497 12),(R Z4977 u93 93),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u1 Z1675 1),(R Z6749 u68 68),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2347 u125 125),Z7440,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3388⟩,⟨⟨(R u7 Z710 7),(R (R Z5311 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1827,(R Z6852 u68 68),Z1827,Z1827⟩,⟨Z2507,(R Z7696 u28 28),Z2507,Z2507⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4214,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1098,Z5705,Z1098,Z1098⟩,⟨(R u57 Z2086 57),Z7064,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u71 Z325 71),Z4624,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1373,(R (R Z5837 u63 63) u127 127),Z1373,Z1373⟩,⟨(R u12 Z2246 12),(R Z7256 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u12 Z557 12),(R (R Z5028 u63 63) u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1729,(R (R Z6774 u68 68) u104 104),Z1729,Z1729⟩,⟨(R u126 Z2386 126),(R Z7492 u82 82),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3469⟩,⟨⟨(R u71 Z748 71),Z5462,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1894 u53 53),(R (R Z6875 u68 68) u104 104),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2566,(R Z7742 u28 28),Z2566,Z2566⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4350,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),Z5729,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2160,(R Z7133 u28 28),Z2160,Z2160⟩,(R u117 Z2864 117)⟩,⟨⟨(R u7 Z342 7),(R (R Z4692 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,(R Z5959 u68 68),Z1461,Z1461⟩,⟨(R u12 Z2262 12),Z7299,(R u12 Z2262 12),(R u12 Z2262 12)⟩,(R u62 Z3191 62)⟩,⟨⟨Z623,Z5220,Z623,Z623⟩,⟨Z1755,(R (R Z6799 u68 68) u82 82),Z1755,Z1755⟩,⟨Z2429,(R (R Z7541 u82 82) u104 104),Z2429,Z2429⟩,Z3593⟩,⟨⟨Z811,(R (R Z5502 u63 63) u127 127),Z811,Z811⟩,⟨Z1948,Z6897,Z1948,Z1948⟩,⟨(R u116 Z2642 116),Z7800,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4502,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z1189 20),Z5761,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2189,Z7189,Z2189,Z2189⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z428 65),Z4932,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1639 96),(R Z6731 u68 68),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2295,(R (R Z7357 u28 28) u104 104),Z2295,Z2295⟩,Z3321⟩,⟨⟨Z678,Z5270,Z678,Z678⟩,⟨Z1791,(R (R Z6829 u28 28) u68 68),Z1791,Z1791⟩,⟨Z2472,(R Z7589 u28 28),Z2472,Z2472⟩,Z3656⟩,⟨⟨(R u20 Z921 20),(R Z5551 u93 93),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u7 Z1986 7),(R Z6922 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u116 Z2700 116),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4086,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1046 u53 53),Z5670,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2044,(R Z6997 u28 28),Z2044,Z2044⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨Z294,Z4570,Z294,Z294⟩,⟨Z1341,(R (R Z5806 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2233,Z7224,Z2233,Z2233⟩,(R u57 Z3022 57)⟩,⟨⟨Z519,Z5002,Z519,Z519⟩,⟨(R u65 Z1695 65),(R Z6753 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2356 62),(R Z7449 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3430⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1836,(R (R Z6858 u68 68) u104 104),Z1836,Z1836⟩,⟨(R u57 Z2521 57),(R Z7713 u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4252 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1118,Z5709,Z1118,Z1118⟩,⟨(R u121 Z2112 121),(R Z7072 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z329 71),(R (R Z4646 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1385,(R (R Z5846 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2250,(R Z7267 u104 104),Z2250,Z2250⟩,(R u116 Z3105 116)⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5034,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1739,(R Z6781 u68 68),Z1739,Z1739⟩,⟨(R u126 Z2393 126),(R Z7503 u82 82),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3512⟩,⟨⟨(R u12 Z765 12),Z5471,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1902,Z6885,Z1902,Z1902⟩,⟨(R Z2586 u52 52),(R Z7750 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4367 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5737 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2166,Z7154,Z2166,Z2166⟩,(R (R Z2899 u52 52) u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R Z4707 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1473,(R Z6411 u28 28),Z1473,Z1473⟩,⟨Z2273,(R Z7309 u82 82),Z2273,Z2273⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z646 u93 93),(R Z5230 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1759,(R (R Z6808 u28 28) u68 68),Z1759,Z1759⟩,⟨Z2438,(R (R Z7557 u82 82) u104 104),Z2438,Z2438⟩,Z3610⟩,⟨⟨(R u1 Z827 1),(R Z5532 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1957,Z6902,Z1957,Z1957⟩,⟨(R u116 Z2646 116),Z7819,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4518,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u96 Z1217 96),Z5769,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2207,Z7195,Z2207,Z2207⟩,(R u57 Z2945 57)⟩,⟨⟨Z440,Z4954,Z440,Z440⟩,⟨(R u96 Z1651 96),(R Z6735 u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2316,(R Z7399 u82 82),Z2316,Z2316⟩,Z3335⟩,⟨⟨Z683,(R (R Z5276 u63 63) u127 127),Z683,Z683⟩,⟨Z1808,(R Z6835 u68 68),Z1808,Z1808⟩,⟨Z2481,(R Z7593 u28 28),Z2481,Z2481⟩,Z3665⟩,⟨⟨Z943,(R Z5570 u93 93),Z943,Z943⟩,⟨(R u7 Z1993 7),(R Z6932 u82 82),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u116 Z2709 116),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4100,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1062 117),(R (R Z5679 u63 63) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2048,Z7040,Z2048,Z2048⟩,(R u62 Z2783 62)⟩,⟨⟨Z298,(R (R Z4588 u63 63) u127 127),Z298,Z298⟩,⟨Z1361,(R (R Z5815 u63 63) u127 127),Z1361,Z1361⟩,⟨Z2238,Z7244,Z2238,Z2238⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z543 u76 76),Z5006,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u65 Z1703 65),(R (R Z6759 u68 68) u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2364 62),(R Z7463 u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3441⟩,⟨⟨(R u7 Z725 7),Z5447,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1846,(R Z6863 u68 68),Z1846,Z1846⟩,⟨(R u121 Z2541 121),Z7729,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4332,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5714,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u121 Z2121 121),(R Z7088 u82 82),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2825⟩,⟨⟨(R u71 Z333 71),Z4654,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1391,(R (R Z5856 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2254,(R Z7278 u104 104),Z2254,Z2254⟩,(R u116 Z3117 116)⟩,⟨⟨Z599,(R (R Z5041 u63 63) u127 127),Z599,Z599⟩,⟨Z1744,(R Z6786 u68 68),Z1744,Z1744⟩,⟨Z2402,(R Z7518 u82 82),Z2402,Z2402⟩,Z3524⟩,⟨⟨(R u96 Z787 96),(R (R Z5480 u63 63) u127 127),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u117 Z1914 117),Z6889,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2611 u82 82) u122 122),(R (R Z7760 u28 28) u104 104),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5746 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2175,Z7167,Z2175,Z2175⟩,Z2908⟩,⟨⟨(R u1 Z392 1),(R (R Z4730 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,(R (R Z6717 u68 68) u82 82),Z1553,Z1553⟩,⟨Z2280,(R Z7322 u28 28),Z2280,Z2280⟩,(R u126 Z3301 126)⟩,⟨⟨Z652,Z5249,Z652,Z652⟩,⟨Z1763,(R Z6814 u68 68),Z1763,Z1763⟩,⟨(R Z2450 u127 127),Z7569,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3632⟩,⟨⟨(R u65 Z854 65),(R Z5540 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1972 u104 104),Z6906,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2655,(R Z7824 u104 104),Z2655,Z2655⟩,Z3854⟩⟩,⟨⟨⟨Z267,Z4532,Z267,Z267⟩,⟨(R Z1231 u84 84),Z5777,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2216,Z7199,Z2216,Z2216⟩,(R u121 Z2956 121)⟩,⟨⟨(R u90 Z472 90),Z4963,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z6740 u68 68),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2330,(R Z7407 u82 82),Z2330,Z2330⟩,Z3373⟩,⟨⟨Z696,Z5292,Z696,Z696⟩,⟨Z1816,(R (R Z6841 u28 28) u68 68),Z1816,Z1816⟩,⟨Z2493,(R Z7607 u104 104),Z2493,Z2493⟩,Z3689⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5580 u63 63) u93 93) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2016 71),Z6942,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u116 (R Z2716 u84 84) 116),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4118 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1079,Z5691,Z1079,Z1079⟩,⟨Z2053,Z7049,Z2053,Z2053⟩,(R u62 Z2790 62)⟩,⟨⟨(R u71 Z320 71),Z4602,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1368,(R (R Z5822 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2242,(R Z7250 u28 28),Z2242,Z2242⟩,(R u121 Z3059 121)⟩,⟨⟨(R u12 Z550 12),Z5013,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1720,(R Z6767 u68 68),Z1720,Z1720⟩,⟨(R u126 Z2377 126),(R Z7479 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3451⟩,⟨⟨(R u71 Z740 71),Z5454,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6868 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u121 Z2548 121),(R (R Z7736 u28 28) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4342,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1135 7),Z5718,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R Z7102 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u117 Z2854 117)⟩,⟨⟨(R u7 Z338 7),Z4674,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1424 90),(R (R Z5867 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u12 Z2258 12),(R Z7293 u82 82),(R u12 Z2258 12),(R u12 Z2258 12)⟩,(R u62 Z3181 62)⟩,⟨⟨Z615,(R (R Z5055 u63 63) u127 127),Z615,Z615⟩,⟨Z1751,(R (R Z6794 u68 68) u82 82),Z1751,Z1751⟩,⟨Z2423,(R (R Z7527 u28 28) u82 82),Z2423,Z2423⟩,Z3574⟩,⟨⟨Z799,(R (R Z5493 u63 63) u127 127),Z799,Z799⟩,⟨Z1928,Z6893,Z1928,Z1928⟩,⟨Z2632,Z7769,Z2632,Z2632⟩,Z3823⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4478,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u71 Z1172 71),Z5754,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2185 u122 122),(R Z7178 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u116 Z2917 116)⟩,⟨⟨(R u65 Z421 65),Z4926,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1585 96),(R (R Z6721 u28 28) u68 68),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2291 u76 76),Z7334,(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z657,Z5262,Z657,Z657⟩,⟨Z1787,(R Z6822 u68 68),Z1787,Z1787⟩,⟨Z2454,(R Z7578 u28 28),Z2454,Z2454⟩,Z3647⟩,⟨⟨(R u20 Z876 20),(R Z5544 u93 93),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R Z1976 u104 104),(R Z6918 u82 82),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u116 Z2694 116),(R Z7836 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3861⟩⟩,⟨⟨⟨Z284,(R (R Z4552 u63 63) u127 127),Z284,Z284⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5788 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2221,(R (R Z7205 u28 28) u82 82),Z2221,Z2221⟩,(R u121 Z2963 121)⟩,⟨⟨(R u90 Z486 90),(R Z4969 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u1 Z1666 1),(R Z6744 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2342 u125 125),(R Z7413 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3382⟩,⟨⟨(R Z703 u94 94),Z5300,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1820,(R (R Z6845 u28 28) u68 68),Z1820,Z1820⟩,⟨Z2503,Z7627,Z2503,Z2503⟩,Z3696⟩,⟨⟨(R u20 Z973 20),Z5654,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2022 71),(R Z6950 u82 82),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u117 Z2749 117),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4074,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5665,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z2038,(R Z6993 u28 28),Z2038,Z2038⟩,(R u117 Z2764 117)⟩,⟨⟨Z291,Z4564,Z291,Z291⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5800,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2226,(R Z7217 u28 28),Z2226,Z2226⟩,Z3018⟩,⟨⟨(R u12 Z499 12),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u65 Z1689 65),(R (R Z6750 u68 68) u82 82),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2348,(R Z7445 u28 28),Z2348,Z2348⟩,Z3390⟩,⟨⟨(R u7 Z713 7),(R (R Z5312 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1829,(R Z6853 u68 68),Z1829,Z1829⟩,⟨(R u57 Z2509 57),Z7698,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4218,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1099,(R (R Z5706 u63 63) u127 127),Z1099,Z1099⟩,⟨(R u57 Z2089 57),(R Z7068 u82 82),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u71 Z326 71),Z4628,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1374,Z5840,Z1374,Z1374⟩,⟨Z2247,Z7258,Z2247,Z2247⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u12 Z559 12),Z5029,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1731,(R Z6775 u68 68),Z1731,Z1731⟩,⟨(R u126 Z2388 126),(R Z7494 u82 82),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3501⟩,⟨⟨(R u71 Z749 71),(R (R Z5463 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1897 u53 53),(R (R Z6877 u68 68) u104 104),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2581 u52 52),(R (R Z7743 u28 28) u104 104),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4358,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u7 Z1145 7),(R (R Z5731 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2161,(R Z7134 u28 28),Z2161,Z2161⟩,(R Z2876 u127 127)⟩,⟨⟨(R u7 Z343 7),Z4698,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1469,(R (R Z6009 u68 68) u104 104),Z1469,Z1469⟩,⟨Z2269,Z7303,Z2269,Z2269⟩,(R u62 Z3192 62)⟩,⟨⟨Z629,(R (R Z5221 u63 63) u127 127),Z629,Z629⟩,⟨Z1756,(R (R (R Z6801 u68 68) u82 82) u104 104),Z1756,Z1756⟩,⟨Z2431,(R (R Z7547 u82 82) u104 104),Z2431,Z2431⟩,Z3595⟩,⟨⟨(R u1 Z814 1),(R (R Z5507 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1950,Z6898,Z1950,Z1950⟩,⟨(R u116 Z2643 116),(R Z7808 u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4510 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1195 20),Z5766,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2194,Z7191,Z2194,Z2194⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z430 65),Z4935,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1640 96),(R Z6732 u68 68),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2299,(R Z7359 u28 28),Z2299,Z2299⟩,Z3326⟩,⟨⟨Z679,Z5271,Z679,Z679⟩,⟨Z1793,(R Z6830 u68 68),Z1793,Z1793⟩,⟨(R Z2475 u64 64),(R Z7590 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3658⟩,⟨⟨(R u20 Z922 20),(R Z5557 u93 93),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1987 7),Z6924,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u116 Z2703 116),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4090,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1049 u53 53),(R (R Z5671 u63 63) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2045,Z7018,Z2045,Z2045⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨Z295,Z4582,Z295,Z295⟩,⟨Z1353,Z5809,Z1353,Z1353⟩,⟨Z2235,Z7227,Z2235,Z2235⟩,(R u57 Z3032 57)⟩,⟨⟨Z535,Z5003,Z535,Z535⟩,⟨(R u65 Z1698 65),(R (R Z6754 u28 28) u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2358 62),(R Z7450 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3433⟩,⟨⟨(R u7 Z720 7),Z5443,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1839 u52 52),(R Z6859 u68 68),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2522 57),Z7714,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3722⟩⟩,⟨⟨⟨Z35,Z4322,Z35,Z35⟩,⟨(R (R Z1123 u82 82) u94 94),Z5710,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u121 Z2115 121),Z7075,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z4648 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1386,(R (R Z5851 u63 63) u127 127),Z1386,Z1386⟩,⟨(R u12 Z2251 12),(R Z7273 u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u116 Z3114 116)⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5035 u63 63) u127 127),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1740,(R Z6782 u68 68),Z1740,Z1740⟩,⟨(R u126 Z2394 126),(R (R Z7512 u28 28) u82 82),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3515⟩,⟨⟨(R u12 Z771 12),(R (R Z5472 u63 63) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u117 Z1903 117),Z6886,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 Z2587 116),(R Z7751 u28 28),(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4368 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),Z5740,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2169,Z7155,Z2169,Z2169⟩,(R (R Z2900 u52 52) u64 64)⟩,⟨⟨(R u71 Z368 71),(R (R Z4726 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 Z1509 62),(R Z6713 u68 68),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2274,(R (R Z7310 u28 28) u82 82),Z2274,Z2274⟩,(R u126 Z3202 126)⟩,⟨⟨Z647,(R Z5233 u93 93),Z647,Z647⟩,⟨Z1760,(R Z6810 u68 68),Z1760,Z1760⟩,⟨Z2440,(R Z7561 u82 82),Z2440,Z2440⟩,Z3611⟩,⟨⟨(R u65 Z849 65),(R Z5534 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1968,(R Z6903 u82 82),Z1968,Z1968⟩,⟨(R u116 Z2647 116),Z7820,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4524,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 Z1222 96),Z5771,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2210,Z7196,Z2210,Z2210⟩,(R u57 Z2946 57)⟩,⟨⟨(R u12 Z444 12),Z4955,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u96 Z1652 96),(R Z6737 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2318,(R Z7400 u82 82),Z2318,Z2318⟩,Z3337⟩,⟨⟨Z689,(R (R Z5284 u63 63) u127 127),Z689,Z689⟩,⟨Z1813,(R Z6838 u68 68),Z1813,Z1813⟩,⟨Z2484,(R Z7594 u28 28),Z2484,Z2484⟩,Z3670⟩,⟨⟨Z956,(R (R (R Z5571 u63 63) u93 93) u127 127),Z956,Z956⟩,⟨(R u7 Z1995 7),Z6933,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u116 Z2713 116),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4110,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1070 u93 93),Z5680,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2049,Z7042,Z2049,Z2049⟩,(R u62 Z2786 62)⟩,⟨⟨(R u7 Z317 7),Z4590,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1363 u28 28),(R (R Z5816 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2239,Z7245,Z2239,Z2239⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z544 u76 76),Z5009,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u65 Z1704 65),(R Z6760 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2365 62),(R Z7469 u104 104),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3443⟩,⟨⟨(R u71 Z733 71),Z5451,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u116 Z1847 116),(R (R Z6864 u68 68) u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2542 121),(R Z7733 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4334,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5715,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u121 Z2123 121),(R (R Z7090 u82 82) u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z2850 u63 63)⟩,⟨⟨(R u7 Z335 7),Z4662,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1392,Z5860,Z1392,Z1392⟩,⟨(R u12 Z2255 12),(R Z7283 u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R Z3120 u122 122)⟩,⟨⟨Z602,Z5045,Z602,Z602⟩,⟨Z1746,(R (R Z6788 u68 68) u104 104),Z1746,Z1746⟩,⟨Z2403,(R (R Z7522 u28 28) u82 82),Z2403,Z2403⟩,Z3528⟩,⟨⟨Z788,Z5482,Z788,Z788⟩,⟨Z1919,Z6890,Z1919,Z1919⟩,⟨Z2613,(R (R Z7762 u28 28) u104 104),Z2613,Z2613⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4470,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),Z5750,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,Z7173,Z2177,Z2177⟩,(R u116 Z2909 116)⟩,⟨⟨(R u1 Z398 1),(R (R Z4731 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1564,(R Z6718 u68 68),Z1564,Z1564⟩,⟨Z2282,Z7324,Z2282,Z2282⟩,(R u126 Z3302 126)⟩,⟨⟨Z653,(R (R Z5257 u63 63) u127 127),Z653,Z653⟩,⟨Z1764,(R Z6815 u68 68),Z1764,Z1764⟩,⟨(R Z2451 u127 127),Z7572,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3635⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1973 u104 104),Z6909,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2659,Z7827,Z2659,Z2659⟩,Z3858⟩⟩,⟨⟨⟨Z268,Z4542,Z268,Z268⟩,⟨Z1235,(R (R Z5778 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2217,(R Z7202 u82 82),Z2217,Z2217⟩,(R u121 Z2957 121)⟩,⟨⟨(R u90 Z476 90),Z4964,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z6741 u68 68),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2334,(R Z7408 u82 82),Z2334,Z2334⟩,Z3376⟩,⟨⟨(R Z699 u94 94),Z5295,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1817,(R (R Z6842 u28 28) u68 68),Z1817,Z1817⟩,⟨Z2499,(R Z7613 u104 104),Z2499,Z2499⟩,Z3690⟩,⟨⟨(R Z968 u84 84),(R (R (R Z5585 u63 63) u93 93) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2018 71),(R Z6947 u82 82),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u116 (R Z2717 u84 84) 116),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4119 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,(R (R Z5692 u63 63) u127 127),Z1082,Z1082⟩,⟨Z2054,Z7050,Z2054,Z2054⟩,(R u62 Z2792 62)⟩,⟨⟨(R u71 Z321 71),Z4610,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1369,(R (R Z5827 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2243,(R (R Z7252 u28 28) u104 104),Z2243,Z2243⟩,(R u121 Z3060 121)⟩,⟨⟨(R u12 Z551 12),Z5014,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1723,(R (R Z6769 u28 28) u68 68),Z1723,Z1723⟩,⟨(R u126 Z2380 126),(R Z7480 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3454⟩,⟨⟨(R u71 Z742 71),Z5456,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,(R (R Z6869 u68 68) u104 104),Z1871,Z1871⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7738 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4344,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),(R (R Z5724 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2131,(R Z7123 u104 104),Z2131,Z2131⟩,(R u117 Z2855 117)⟩,⟨⟨(R u7 Z339 7),(R (R Z4689 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1427 96),(R (R Z5868 u63 63) u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2259,Z7294,Z2259,Z2259⟩,(R u62 Z3182 62)⟩,⟨⟨Z618,(R (R Z5056 u63 63) u127 127),Z618,Z618⟩,⟨Z1752,(R (R Z6795 u68 68) u82 82),Z1752,Z1752⟩,⟨(R Z2426 u63 63),(R (R Z7528 u28 28) u82 82),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3579⟩,⟨⟨(R u96 Z800 96),Z5497,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1931,Z6894,Z1931,Z1931⟩,⟨(R Z2635 u52 52),(R Z7771 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3824⟩⟩,⟨⟨⟨Z194,Z4486,Z194,Z194⟩,⟨(R u71 Z1174 71),Z5755,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2186 u122 122),Z7179,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u116 Z2922 116)⟩,⟨⟨(R u65 Z422 65),Z4927,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6724 u68 68),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2292 u76 76),Z7337,(R Z2292 u76 76),(R Z2292 u76 76)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z663,Z5265,Z663,Z663⟩,⟨Z1788,(R (R Z6824 u68 68) u104 104),Z1788,Z1788⟩,⟨Z2459,Z7581,Z2459,Z2459⟩,Z3649⟩,⟨⟨(R u20 Z877 20),(R Z5546 u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1977,Z6919,Z1977,Z1977⟩,⟨(R u116 Z2695 116),(R Z7843 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3862⟩⟩,⟨⟨⟨Z287,Z4554,Z287,Z287⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5790,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2222,(R (R Z7210 u82 82) u104 104),Z2222,Z2222⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R Z488 u76 76),(R Z4971 u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1669 1),(R Z6745 u68 68),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2344 u125 125),Z7416,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3384⟩,⟨⟨(R Z704 u94 94),Z5301,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1822,(R (R Z6847 u28 28) u68 68),Z1822,Z1822⟩,⟨(R Z2504 u104 104),(R Z7688 u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3707⟩,⟨⟨(R u20 Z976 20),Z5656,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2023 71),Z6959,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u117 Z2755 117),Z3955⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24060 ok24060)
